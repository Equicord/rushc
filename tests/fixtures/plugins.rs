use rquickjs::{Context, Runtime};

include!(concat!(env!("OUT_DIR"), "/builtin.rs"));
const PRELUDE: &str = include_str!(concat!(env!("OUT_DIR"), "/prelude.min.js"));

fn main() {
    let runtime = Runtime::new().unwrap();
    for _ in 0..3 {
        let mut failures = 0;
        for &(file, text) in BUILTIN {
            let name = text
                .lines()
                .next()
                .unwrap()
                .strip_prefix("// @name ")
                .unwrap();
            let context = Context::full(&runtime).unwrap();
            context.with(|ctx| {
                ctx.globals().set("manifestName", name).unwrap();
                let result = ctx
                    .eval::<rquickjs::Function, _>(PRELUDE)
                    .and_then(|init| ctx.globals().set("init", init))
                    .and_then(|_| {
                        ctx.eval::<(), _>(
                            r#"
                        let registered = 0;
                        const host = new Proxy({
                            natives() { return []; },
                            soundpacks() { return []; },
                            settingsOp(op) { return op === "stored" ? '{"value":[]}' : '{}'; },
                            defineSettings(text) { JSON.parse(text); registered++; }
                        }, { get: (obj,key) => obj[key] ?? (() => undefined) });
                        const bridge = init(host, { name: manifestName });
                    "#,
                        )
                    })
                    .and_then(|_| ctx.eval::<(), _>(text))
                    .and_then(|_| {
                        ctx.eval::<(), _>(
                            "if (registered !== 1) throw Error('registration count ' + registered)",
                        )
                    });
                if result.is_err() {
                    eprintln!("{file} {:?}", ctx.catch());
                    failures += 1;
                }
            });
        }
        runtime.run_gc();
        println!("{} bundles, {failures} failures", BUILTIN.len());
        if failures != 0 || BUILTIN.is_empty() {
            std::process::exit(1);
        }
    }
}
