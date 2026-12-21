// Run with the test harness dependencies. Arguments are the baseline and
// candidate k.wat files. Compilation and instantiation are outside the timer.
use std::{env, hint::black_box, time::Instant};
use wasmtime::{Config, Engine, Instance, Module, Store, TypedFunc};

struct Inverter {
    store: Store<()>,
    inv: TypedFunc<i64, i64>,
}

impl Inverter {
    fn new(engine: &Engine, path: &str) -> anyhow::Result<Self> {
        let module = Module::new(engine, wat::parse_file(path)?)?;
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let inv = instance.get_typed_func(&mut store, "k_inv")?;
        Ok(Self { store, inv })
    }

    fn fuel(&mut self, x: i64) -> anyhow::Result<(i64, u64)> {
        const LIMIT: u64 = 10_000_000;
        self.store.set_fuel(LIMIT)?;
        let result = self.inv.call(&mut self.store, x)?;
        Ok((result, LIMIT - self.store.get_fuel()?))
    }

    fn ns_per_call(&mut self, inputs: &[i64]) -> anyhow::Result<f64> {
        let start = Instant::now();
        for &x in inputs {
            black_box(self.inv.call(&mut self.store, x)?);
        }
        Ok(start.elapsed().as_secs_f64() * 1e9 / inputs.len() as f64)
    }
}

fn main() -> anyhow::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    anyhow::ensure!(args.len() == 2, "expected baseline.wat candidate.wat");
    let inputs: Vec<_> = [0, 1, -1, i64::MIN]
        .into_iter()
        .chain((1..=4092i64).map(|i| i.wrapping_mul(0x61c8864680b583eb)))
        .collect();
    let metered = Engine::new(Config::new().consume_fuel(true))?;
    let mut before = Inverter::new(&metered, &args[0])?;
    let mut after = Inverter::new(&metered, &args[1])?;
    let mut fuel = [0u64; 2];
    for &x in &inputs {
        let (a, fa) = before.fuel(x)?;
        let (b, fb) = after.fuel(x)?;
        anyhow::ensure!(a == b, "different inverses for {x}");
        fuel[0] += fa;
        fuel[1] += fb;
    }

    let engine = Engine::default();
    let mut pair = [
        Inverter::new(&engine, &args[0])?,
        Inverter::new(&engine, &args[1])?,
    ];
    let mut times = [Vec::new(), Vec::new()];
    for inv in &mut pair {
        inv.ns_per_call(&inputs)?;
    }
    // Alternate order to distribute effects of CPU frequency changes.
    for i in 0..21 {
        for j in [i % 2, 1 - i % 2] {
            times[j].push(pair[j].ns_per_call(&inputs)?);
        }
    }
    for i in 0..2 {
        times[i].sort_by(f64::total_cmp);
        println!(
            "{}: {:.2} fuel/call, median {:.1} ns/call",
            args[i],
            fuel[i] as f64 / inputs.len() as f64,
            times[i][times[i].len() / 2]
        );
    }
    Ok(())
}
