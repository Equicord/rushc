use crate::{CargoOutput, Error, run};
use std::collections::VecDeque;
use std::process::Command;
use std::sync::Mutex;

pub(crate) fn run_commands_in_parallel(
    output: &CargoOutput,
    commands: &mut dyn Iterator<Item = Result<Command, Error>>,
) -> Result<(), Error> {
    let queue = commands.collect::<Result<VecDeque<_>, _>>()?;
    let jobs = std::env::var("NUM_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1)
        .clamp(1, 16)
        .min(queue.len());
    let queue = Mutex::new(queue);
    std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..jobs {
            workers.push(scope.spawn(|| {
                loop {
                    let next = queue.lock().unwrap().pop_front();
                    let Some(mut cmd) = next else { return Ok(()) };
                    if let Err(error) = run(&mut cmd, output) {
                        queue.lock().unwrap().clear();
                        return Err(error);
                    }
                }
            }));
        }
        for worker in workers {
            worker.join().unwrap()?;
        }
        Ok(())
    })
}
