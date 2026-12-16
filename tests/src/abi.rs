// Layouts come from one valid input and the capacities its scope guarantees.
use crate::cases::Inputs;
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum Output {
    ReturnedLength,
    Capacity,
}
#[derive(Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum Scratch {
    Preserve,
    Writable,
}
#[derive(Clone, Copy, Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
pub enum OnError {
    Preserve,
    WithinBuffers,
}
#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Effects {
    pub output: Output,
    pub scratch: Scratch,
    pub on_error: OnError,
}

impl Effects {
    pub const ABI: Self = Self {
        output: Output::Capacity,
        scratch: Scratch::Writable,
        on_error: OnError::WithinBuffers,
    };
}

#[derive(Serialize)]
pub struct Layout {
    pub name: String,
    pub regions: Vec<[u32; 2]>,
    pub expected: i32,
}

pub struct Probe {
    pub inputs: Inputs,
    pub output: u32,
    pub scratch: u32,
}

impl Probe {
    pub fn layouts(&self, answer: usize) -> Result<Vec<Layout>> {
        const END: u64 = 1 << 32;
        ensure!(answer <= self.output as usize, "probe output too small");
        let length = i32::try_from(answer)?;
        let mut regions = vec![];
        let mut offset = 16u64;
        let output = self.inputs.len();
        for size in self
            .inputs
            .iter()
            .map(Vec::len)
            .chain([self.output as usize, self.scratch as usize])
        {
            regions.push([u32::try_from(offset)?, u32::try_from(size)?]);
            offset += (size as u64).next_multiple_of(8) + 16;
        }
        ensure!(offset <= END, "probe needs room for alignment and canaries");
        let mut layouts = vec![];
        let mut add = |name: String, regions: Vec<[u32; 2]>, expected| {
            layouts.push(Layout {
                name,
                regions,
                expected,
            })
        };
        add("minimum-capacity".into(), regions.clone(), length);
        // Gaps leave room for extra output and nonempty scratch, even when
        // the minimum for either region is zero.
        regions[output][1] += 8;
        regions[output + 1][1] += 8;
        add("spare-capacity".into(), regions.clone(), length);
        if self.output > 0 {
            let mut short = regions.clone();
            short[output][1] = self.output - 1;
            add("short-output".into(), short, -1);
        }
        if self.scratch > 0 {
            let mut short = regions.clone();
            short[output + 1][1] = self.scratch - 1;
            add("short-scratch".into(), short, -1);
        }
        for (i, &[_, size]) in regions.iter().enumerate() {
            let mut bad = regions.clone();
            bad[i][0] += 1;
            add(format!("unaligned-{i}"), bad, -2);
            let mut bad = regions.clone();
            bad[i] = [u32::MAX - 7, size.max(9)];
            add(format!("past-end-{i}"), bad, -2);
            if size == 0 {
                continue;
            }
            let mut high = regions.clone();
            let aligned = (size as u64).next_multiple_of(8);
            high[i][0] = (END - aligned) as u32;
            if i >= output {
                high[i][1] = aligned as u32;
            }
            if high
                .iter()
                .enumerate()
                .all(|(j, &[start, n])| i == j || start as u64 + n as u64 <= END - aligned)
            {
                add(format!("high-{i}"), high, length);
            }
            for j in 0..i {
                if regions[j][1] == 0 {
                    continue;
                }
                let mut overlap = regions.clone();
                // Partial overlaps catch implementations that only compare starts.
                overlap[i][0] = regions[j][0] + (regions[j][1] - 1) / 8 * 8;
                add(format!("overlap-{j}-{i}"), overlap, -2);
            }
        }
        Ok(layouts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layouts_cover_all_regions_and_statuses() -> Result<()> {
        let probe = Probe {
            inputs: vec![vec![0; 24], vec![1; 8]],
            output: 24,
            scratch: 8,
        };
        assert!(probe.layouts(25).is_err());
        let layouts = probe.layouts(24)?;
        assert_eq!(layouts.iter().filter(|l| l.expected == -1).count(), 2);
        assert_eq!(layouts.iter().filter(|l| l.expected == -2).count(), 14);
        for i in 0..4 {
            let high = layouts
                .iter()
                .find(|l| l.name == format!("high-{i}"))
                .unwrap();
            assert_eq!(high.expected, 24);
            let [start, size] = high.regions[i];
            assert_eq!(start as u64 + size as u64, 1u64 << 32);
        }
        Ok(())
    }
}
