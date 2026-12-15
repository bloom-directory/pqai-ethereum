use crate::wasm::{Candidate, digest};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

#[derive(Deserialize)]
struct Artifact {
    name: String,
    source: String,
    file: String,
    sha256: String,
}
#[derive(Deserialize)]
struct Milestone {
    id: String,
    status: String,
    artifacts: Vec<String>,
}
#[derive(Deserialize)]
struct Target {
    artifacts: Vec<Artifact>,
    milestones: Vec<Milestone>,
}
#[derive(Deserialize)]
pub struct Replay {
    schema_version: u8,
    revision: String,
    targets: BTreeMap<String, Target>,
}

impl Replay {
    pub fn read(directory: &Path) -> Result<Self> {
        let head = Command::new("git").args(["rev-parse", "HEAD"]).output()?;
        let report: Self = serde_json::from_slice(&fs::read(directory.join("manifest.json"))?)?;
        ensure!(
            head.status.success()
                && report.schema_version == 2
                && report.revision == std::str::from_utf8(&head.stdout)?.trim(),
            "wrong replay revision or schema"
        );
        Ok(report)
    }
    pub fn proved(&self, id: &str) -> bool {
        self.targets
            .get(id.split('.').next().unwrap())
            .is_some_and(|t| {
                t.milestones
                    .iter()
                    .any(|m| m.id == id && m.status == "proved")
            })
    }
    pub fn candidate(
        &self,
        dir: &Path,
        root: &str,
        deps: &BTreeMap<String, Vec<String>>,
    ) -> Result<Option<Candidate>> {
        let target = self.targets.get(root).context("missing target in replay")?;
        if target.artifacts.is_empty() {
            ensure!(
                !target.milestones.iter().any(|m| m.status == "proved"),
                "proved target without bytes"
            );
            return Ok(None);
        }
        let candidate = Candidate::load(root, deps, |id| {
            let mut matches = target
                .artifacts
                .iter()
                .filter(|a| a.source.starts_with(&format!("targets/{id}/")));
            let a = matches.next().context("missing replayed module")?;
            ensure!(
                matches.next().is_none()
                    && a.file == format!("{root}/{}.wasm", a.name)
                    && !a.name.contains('/'),
                "ambiguous replay artifact"
            );
            let owner = self.targets.get(id).context("missing provider")?;
            ensure!(
                owner
                    .artifacts
                    .iter()
                    .any(|o| o.source == a.source && o.name == a.name && o.sha256 == a.sha256),
                "provider replay mismatch"
            );
            if let Some(m) = target
                .milestones
                .iter()
                .find(|m| m.id == "verifier.execution" && m.status == "proved")
            {
                ensure!(m.artifacts.contains(&a.name), "unbound module {id}");
            }
            let bytes = fs::read(dir.join(&a.file))?;
            ensure!(digest(&bytes) == a.sha256, "changed replay bytes for {id}");
            Ok(bytes)
        })?;
        Ok(Some(candidate))
    }
}
