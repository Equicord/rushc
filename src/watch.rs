use crate::cargo;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::thread::sleep;
use std::time::{Duration, Instant, SystemTime};

type Snapshot = BTreeMap<PathBuf, (SystemTime, u64)>;

const POLL: Duration = Duration::from_millis(100);

fn json_strings(json: &str, key: &str) -> Vec<String> {
    json.split(&format!("\"{key}\":\""))
        .skip(1)
        .map(|rest| {
            let mut value = String::new();
            let mut chars = rest.chars();
            while let Some(c) = chars.next() {
                match c {
                    '"' => break,
                    '\\' => value.extend(chars.next()),
                    _ => value.push(c),
                }
            }
            value
        })
        .collect()
}

fn dep_info_paths(text: &str) -> Vec<PathBuf> {
    let mut paths = Vec::new();
    for line in text.lines() {
        let Some((_, deps)) = line.split_once(": ") else {
            continue;
        };
        let mut path = String::new();
        let mut chars = deps.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '\\' if chars.peek() == Some(&' ') => path.extend(chars.next()),
                ' ' => paths.push(std::mem::take(&mut path).into()),
                _ => path.push(c),
            }
        }
        paths.push(path.into());
    }
    paths
}

fn record(path: PathBuf, snapshot: &mut Snapshot) {
    if let Ok(meta) = fs::metadata(&path)
        && let Ok(modified) = meta.modified()
    {
        snapshot.insert(path, (modified, meta.len()));
    }
}

fn walk(dir: &Path, snapshot: &mut Snapshot) {
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        if kind.is_file() {
            let path = entry.path();
            if path
                .extension()
                .is_some_and(|extension| extension == "rs" || extension == "toml")
            {
                record(path, snapshot);
            }
        } else if kind.is_dir() {
            let name = entry.file_name();
            if name != "target"
                && name != "node_modules"
                && !name.as_encoded_bytes().starts_with(b".")
            {
                walk(&entry.path(), snapshot);
            }
        }
    }
}

fn snapshot(root: &Path, packages: &[PathBuf], target: &Path) -> Snapshot {
    let mut snapshot = Snapshot::new();
    record(root.join("Cargo.toml"), &mut snapshot);
    record(root.join("Cargo.lock"), &mut snapshot);
    for package in packages {
        walk(package, &mut snapshot);
    }
    let outputs = fs::read_dir(target)
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path().join(cargo::PROFILE))
        .chain([target.join(cargo::PROFILE)]);
    for entry in outputs.flat_map(fs::read_dir).flatten().flatten() {
        let path = entry.path();
        if path.extension().is_some_and(|extension| extension == "d") {
            for dep in dep_info_paths(&fs::read_to_string(&path).unwrap_or_default()) {
                record(dep, &mut snapshot);
            }
        }
    }
    snapshot
}

pub fn watch(args: &[OsString]) -> Result<bool, String> {
    let metadata = cargo::metadata()?;
    let path = |key| {
        json_strings(&metadata, key)
            .pop()
            .map(PathBuf::from)
            .ok_or("cargo returned incomplete project data")
    };
    let root = path("workspace_root")?;
    let target = path("target_directory")?;
    let packages: Vec<_> = json_strings(&metadata, "manifest_path")
        .iter()
        .filter_map(|manifest| Path::new(manifest).parent())
        .map(Path::to_path_buf)
        .collect();

    loop {
        let before = snapshot(&root, &packages, &target);
        let start = Instant::now();
        let ok = cargo::fast("build", args)?;
        eprintln!(
            "rushc: {} in {:.1}s, watching",
            if ok { "built" } else { "failed" },
            start.elapsed().as_secs_f32()
        );
        let mut seen = snapshot(&root, &packages, &target);
        if before
            .iter()
            .any(|(path, state)| seen.get(path) != Some(state))
        {
            continue;
        }
        loop {
            sleep(POLL);
            let now = snapshot(&root, &packages, &target);
            if now != seen {
                break;
            }
            seen = now;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_escaped_windows_paths() {
        let json = r#"{"a":[{"manifest_path":"C:\\x y\\Cargo.toml"},{"manifest_path":"D:\\b\\Cargo.toml"}]}"#;
        assert_eq!(
            json_strings(json, "manifest_path"),
            [r"C:\x y\Cargo.toml", r"D:\b\Cargo.toml"]
        );
    }

    #[test]
    fn splits_dep_info_on_unescaped_spaces() {
        let deps = dep_info_paths("C:\\out\\a.dll: C:\\my\\ code\\lib.rs C:\\b.rs\n");
        assert_eq!(
            deps,
            [
                PathBuf::from(r"C:\my code\lib.rs"),
                PathBuf::from(r"C:\b.rs")
            ]
        );
    }
}
