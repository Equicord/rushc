use iced_x86::{Decoder, DecoderOptions, Encoder};
use rquickjs::{Context, Runtime};

include!(concat!(env!("OUT_DIR"), "/builtin.rs"));
const PRELUDE: &str = include_str!(concat!(env!("OUT_DIR"), "/prelude.min.js"));

fn main() {
    let bytes = [0x48, 0x89, 0xd8];
    let instruction = Decoder::new(64, &bytes, DecoderOptions::NONE).decode();
    let mut encoder = Encoder::new(64);
    encoder.encode(&instruction, 0).unwrap();
    assert_eq!(encoder.take_buffer(), bytes);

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
                    .and_then(|_| ctx.eval::<(), _>(include_str!("host.js")))
                    .and_then(|_| ctx.eval::<(), _>(text))
                    .and_then(|_| {
                        for action in ["bridge.start()", "bridge.stop()"] {
                            ctx.eval::<(), _>(action)?;
                            assert!(ctx.drain_jobs().is_ok(), "{file} failed during {action}");
                        }
                        Ok(())
                    })
                    .and_then(|_| {
                        ctx.eval::<(), _>(
                            r#"
                            if (registered !== 1) throw Error("registration count " + registered);
                            if (errors.length) throw Error(errors.join("\n"));
                            if (subscriptions.size || timers.size) throw Error("subscriptions or timers left after stop");
                            "#,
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
