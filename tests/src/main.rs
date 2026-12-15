mod cases;
mod execution;
mod replay;
mod wasm;
use anyhow::{Context, Result, bail, ensure};
use cases::Adapter;
use replay::Replay;
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
};
use wasm::Candidate;

include!(concat!(env!("OUT_DIR"), "/adapters.rs"));

const VM: &str = "tests/target/leanVM";
pub struct Options {
    pin: String,
    selection: String,
    ci: bool,
    extended: bool,
    release: bool,
    replay: Option<(PathBuf, Replay)>,
    files: BTreeMap<String, PathBuf>,
    corpus: Option<PathBuf>,
}

impl Options {
    fn proved(&self, id: &str) -> bool {
        self.replay.as_ref().is_some_and(|(_, r)| r.proved(id))
    }
    fn candidate(
        &self,
        id: &str,
        deps: &BTreeMap<String, Vec<String>>,
    ) -> Result<Option<Candidate>> {
        if let Some((dir, replay)) = &self.replay {
            return replay.candidate(dir, id, deps);
        }
        let module = |name: &str| -> Result<Option<PathBuf>> {
            if let Some(path) = self.files.get(name) {
                return Ok(Some(path.clone()));
            }
            let folder = format!("targets/{name}/");
            let config = fs::read_to_string(format!("{folder}verify.conf"))?;
            let paths: Vec<_> = config
                .lines()
                .filter_map(|l| {
                    let words: Vec<_> = l.split_whitespace().collect();
                    match words.as_slice() {
                        ["artifact", _, path] if path.starts_with(&folder) => {
                            Some(PathBuf::from(path))
                        }
                        _ => None,
                    }
                })
                .collect();
            ensure!(paths.len() == 1, "expected one owned module for {name}");
            Ok(paths[0].exists().then(|| paths[0].clone()))
        };
        if module(id)?.is_none() {
            return Ok(None);
        }
        Ok(Some(Candidate::load(id, deps, |name| {
            let path = module(name)?.context("missing provider")?;
            Ok(wat::parse_file(path)?)
        })?))
    }
}

fn main() -> Result<()> {
    let batch = env::args().nth(1).as_deref() == Some("--batch");
    let plan: serde_json::Value = serde_json::from_slice(&fs::read("catalogue.json")?)?;
    let cli: Vec<String> = if batch {
        serde_json::from_str(&env::var("PQAI_BATCH_ARGS")?)?
    } else {
        env::args().skip(1).collect()
    };
    let mut args = cli.into_iter();
    let mut opts = Options {
        pin: plan["upstream"]["commit"].as_str().unwrap().to_string(),
        selection: args.next().context("expected target, milestone or --all")?,
        ci: false,
        extended: false,
        release: false,
        replay: None,
        files: BTreeMap::new(),
        corpus: None,
    };
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--ci" => opts.ci = true,
            "--extended" => opts.extended = true,
            "--release" => {
                opts.extended = true;
                opts.release = true
            }
            "--replay" => {
                let dir = PathBuf::from(args.next().context("missing bundle directory")?);
                let report = Replay::read(&dir)?;
                opts.replay = Some((dir, report));
            }
            "--cases" => {
                opts.corpus = Some(PathBuf::from(
                    args.next().context("missing cases directory")?,
                ))
            }
            "--module" => {
                let arg = args.next().context("expected id=path")?;
                let (name, path) = arg.split_once('=').context("expected id=path")?;
                ensure!(
                    opts.files.insert(name.into(), path.into()).is_none(),
                    "duplicate module"
                );
            }
            _ => bail!("unknown option {flag}"),
        }
    }
    if opts.release {
        ensure!(
            opts.selection == "--all" && opts.replay.is_some(),
            "release requires --all and --replay"
        );
        for t in plan["targets"].as_array().unwrap() {
            for m in t["milestones"].as_array().unwrap() {
                let key = m["id"].as_str().unwrap();
                ensure!(opts.proved(key), "release requires proof of {key}");
            }
        }
    }
    ensure!(
        opts.files.is_empty() || opts.replay.is_none(),
        "cannot override replayed modules"
    );
    let deps: BTreeMap<String, Vec<String>> = plan["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["id"].as_str().unwrap().into(),
                serde_json::from_value(t["requires"].clone()).unwrap(),
            )
        })
        .collect();
    if batch {
        let candidate = if opts.files.contains_key("verifier")
            || Path::new("targets/verifier/verify.conf").is_file()
        {
            opts.candidate("verifier", &deps)?
        } else {
            None
        };
        return execution::batch(
            &opts,
            candidate.as_ref().filter(|c| c.has("verify_execution")),
        );
    }
    let selected = opts.selection.split('.').next().unwrap();
    let all = opts.selection == "--all";
    let mut ran = false;
    let mut used = std::collections::BTreeSet::new();
    for id in deps.keys().filter(|id| all || *id == selected) {
        let registered = Path::new(&format!("targets/{id}/verify.conf")).is_file();
        if !registered && id != "verifier" {
            continue;
        }
        let candidate = if registered || opts.files.contains_key(id) {
            opts.candidate(id, &deps)?
        } else {
            None
        };
        if let Some(c) = &candidate {
            used.extend(c.hashes.keys().cloned());
        }
        if registered {
            if opts.selection.contains('.') {
                let plans: serde_json::Value =
                    serde_json::from_slice(&fs::read(format!("targets/{id}/fixtures.json"))?)?;
                ensure!(
                    plans.get(&opts.selection).is_some(),
                    "unregistered milestone {}",
                    opts.selection
                );
            }
            cases::run(&opts, id, candidate.as_ref(), adapter(id))?;
            ran = true;
        }
        if id == "verifier"
            && (all || opts.selection == "verifier" || opts.selection == "verifier.execution")
        {
            let entry = candidate.as_ref().filter(|c| c.has("verify_execution"));
            ensure!(
                entry.is_some()
                    || !(opts.proved("verifier.execution") || opts.files.contains_key(id)),
                "missing verify_execution"
            );
            execution::run(&opts, entry)?;
            ran = true;
        }
    }
    ensure!(
        opts.files.keys().all(|k| used.contains(k)),
        "unused module argument"
    );
    ensure!(ran, "no registered scope for {}", opts.selection);
    Ok(())
}

#[cfg(test)]
mod tests;
