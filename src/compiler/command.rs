use std::collections::HashMap;
use std::path::PathBuf;

#[derive(Debug, Default)]
pub struct Options {
    pub name: String,
    pub root: PathBuf,
    pub edition: u16,
    pub no_std: bool,
    pub test: bool,
    pub crate_types: Vec<String>,
    pub cfg: Vec<String>,
    pub externs: Vec<Extern>,
    pub search: Vec<String>,
    pub links: Vec<String>,
    pub emit: Vec<String>,
    pub out_dir: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub target: Option<String>,
    pub sysroot: Option<PathBuf>,
    pub codegen: Vec<String>,
    pub unstable: Vec<String>,
    pub lints: Vec<(String, String)>,
    pub check_cfg: Vec<String>,
    pub error_format: Option<String>,
    pub json: Vec<String>,
    pub env: HashMap<String, String>,
}

#[derive(Debug, PartialEq)]
pub struct Extern {
    pub name: String,
    pub path: Option<PathBuf>,
    pub in_prelude: bool,
}

const SHORT: [(&str, &str); 11] = [
    ("-C", "codegen"),
    ("-Z", "unstable"),
    ("-L", "search"),
    ("-l", "link"),
    ("-o", "output"),
    ("-A", "allow"),
    ("-W", "warn"),
    ("-D", "deny"),
    ("-F", "forbid"),
    ("-O", "optimize"),
    ("-g", "debug"),
];

impl Options {
    pub fn parse(args: impl IntoIterator<Item = String>) -> Result<Self, String> {
        let mut options = Options {
            edition: 2015,
            ..Options::default()
        };
        let mut args = args.into_iter();
        while let Some(arg) = args.next() {
            let short = SHORT.iter().find(|(short, _)| arg.starts_with(short));
            let (key, inline) = if let Some(long) = arg.strip_prefix("--") {
                match long.split_once('=') {
                    Some((key, value)) => (key.to_string(), Some(value.to_string())),
                    None => (long.to_string(), None),
                }
            } else if let Some((short, long)) = short {
                let rest = &arg[short.len()..];
                (
                    long.to_string(),
                    (!rest.is_empty()).then(|| rest.to_string()),
                )
            } else if arg.starts_with('-') && arg != "-" {
                return Err(format!("unknown option {arg}"));
            } else if options.root.as_os_str().is_empty() {
                options.root = arg.into();
                continue;
            } else {
                return Err(format!("more than one input file: {arg}"));
            };
            match key.as_str() {
                "test" => {
                    options.test = true;
                    continue;
                }
                "optimize" => {
                    options.codegen.push("opt-level=3".into());
                    continue;
                }
                "debug" => {
                    options.codegen.push("debuginfo=2".into());
                    continue;
                }
                _ => {}
            }
            let Some(value) = inline.or_else(|| args.next()) else {
                return Err(format!("{arg} needs a value"));
            };
            let list = || value.split(',').map(String::from);
            match key.as_str() {
                "crate-name" => options.name = value,
                "crate-type" => options.crate_types.extend(list()),
                "edition" => {
                    options.edition = match value.as_str() {
                        "2015" => 2015,
                        "2018" => 2018,
                        "2021" => 2021,
                        "2024" => 2024,
                        _ => return Err(format!("unknown edition {value}")),
                    }
                }
                "cfg" => options.cfg.push(value),
                "check-cfg" => options.check_cfg.push(value),
                "extern" => {
                    let (name, path) = match value.split_once('=') {
                        Some((name, path)) => (name, Some(path.into())),
                        None => (value.as_str(), None),
                    };
                    let (flags, name) = name.split_once(':').unwrap_or(("", name));
                    options.externs.push(Extern {
                        name: name.into(),
                        path,
                        in_prelude: !flags.split(',').any(|flag| flag == "noprelude"),
                    });
                }
                "search" => options.search.push(value),
                "link" => options.links.push(value),
                "emit" => options.emit.extend(list()),
                "out-dir" => options.out_dir = Some(value.into()),
                "output" => options.output = Some(value.into()),
                "target" => options.target = Some(value),
                "sysroot" => options.sysroot = Some(value.into()),
                "codegen" => options.codegen.push(value),
                "unstable" => options.unstable.push(value),
                "allow" | "warn" | "deny" | "forbid" | "force-warn" | "cap-lints" => {
                    options.lints.push((key, value));
                }
                "error-format" => options.error_format = Some(value),
                "json" => options.json.extend(list()),
                "color" | "diagnostic-width" | "remap-path-prefix" => {}
                _ => return Err(format!("unknown option {arg}")),
            }
        }
        if options.root.as_os_str().is_empty() {
            return Err("no input file".into());
        }
        if options.name.is_empty() {
            let stem = options.root.file_stem().unwrap_or_default();
            options.name = stem.to_string_lossy().replace('-', "_");
        }
        Ok(options)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &str) -> Result<Options, String> {
        Options::parse(args.split_whitespace().map(String::from))
    }

    #[test]
    fn cargo_style() {
        let options = parse(
            "--crate-name a_b --edition=2021 src/lib.rs --crate-type lib,cdylib --emit=metadata,link \
             -C opt-level=3 -Cdebuginfo=2 --cfg feature=\"x\" --extern noprelude,priv:std=C:/x/libstd.rmeta \
             --extern proc_macro -L dependency=/deps -Aunused --cap-lints allow",
        )
        .unwrap();
        assert_eq!(options.name, "a_b");
        assert_eq!(options.edition, 2021);
        assert_eq!(options.root, PathBuf::from("src/lib.rs"));
        assert_eq!(options.crate_types, ["lib", "cdylib"]);
        assert_eq!(options.codegen, ["opt-level=3", "debuginfo=2"]);
        assert_eq!(options.cfg, ["feature=\"x\""]);
        assert_eq!(
            options.externs,
            [
                Extern {
                    name: "std".into(),
                    path: Some("C:/x/libstd.rmeta".into()),
                    in_prelude: false,
                },
                Extern {
                    name: "proc_macro".into(),
                    path: None,
                    in_prelude: true,
                },
            ]
        );
    }

    #[test]
    fn rejects() {
        for args in [
            "",
            "a.rs b.rs",
            "a.rs --nope",
            "a.rs --edition 2020",
            "a.rs -C",
        ] {
            assert!(parse(args).is_err(), "{args}");
        }
        assert_eq!(parse("dir/some-name.rs").unwrap().name, "some_name");
    }
}
