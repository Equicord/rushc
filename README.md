# rushc

Recompile Until Something Happens. Fast rebuilds with the real rustc.

```
cargo install --locked --path .
```

| Command | Does |
| --- | --- |
| `rushc build` | Fast build into `target/rushc` |
| `rushc run` | Fast build, then run |
| `rushc check` | Type-check only |
| `rushc watch` | Fast build on every save |
| `rushc release` | The project's own release build, for shipping |

Extra arguments go to cargo. The project's files are never changed.

## Security

- Building a project runs its build scripts and macros, same as cargo. Only build code you trust.
- Ship `rushc release` output only. It uses the project's own profile and lockfile, and refuses `--config` and `--profile`.
- No dependencies, no unsafe code, no background service, no shared cache.
