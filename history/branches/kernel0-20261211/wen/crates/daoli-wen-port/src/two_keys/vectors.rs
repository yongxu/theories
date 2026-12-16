//! Part 1: every `run` vector of `law-1r3/` and `closed_cert/`, from its setup snapshot.
//!
//! A run's snapshot is its `store` frames committed in order on a fresh pair of keys with the
//! run's `limits` (the pinned `vector/0` profile) or the default profile; a run with
//! `after_stop` first submits the stopped run's frame on that snapshot. The run's own frame is
//! then submitted with its outer length (`wire_length` when the stream ends early) and judged
//! by [`super::judge`]; a run that exhausts under a pinned budget is retried with the full
//! budget. The kind is the vector's expected status, a label: the keys are compared with each
//! other and with what the harness derives, not with the vector's expectation.

use super::keys::{Keys, Profile};
use super::mutate::Base;
use super::{read_both, run_case, Tally};
use crate::corpus::wen_dir;
use crate::util::{parse_json, V};
use std::collections::BTreeMap;
use std::rc::Rc;

pub const PART: &str = "1_vectors";

fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hex".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

fn str_of<'a>(v: &'a V, k: &str) -> Result<&'a str, String> {
    v.get(k).and_then(V::as_str).ok_or_else(|| format!("missing {k}"))
}

/// Every vector file of the two directories, by id.
pub fn load() -> Result<BTreeMap<String, V>, String> {
    let mut all = BTreeMap::new();
    for dir in ["spec/kernel_vectors/law-1r3", "tests/kernel0/closed_cert"] {
        let mut paths: Vec<_> = std::fs::read_dir(wen_dir().join(dir))
            .map_err(|e| e.to_string())?
            .map(|e| e.map(|e| e.path()))
            .collect::<Result<_, _>>()
            .map_err(|e| e.to_string())?;
        paths.retain(|p| p.extension().is_some_and(|x| x == "json"));
        paths.sort();
        for p in paths {
            let v = parse_json(&std::fs::read_to_string(&p).map_err(|e| e.to_string())?)?;
            if let Some(id) = v.get("id").and_then(V::as_str).map(String::from) {
                if all.insert(id.clone(), v).is_some() {
                    return Err(format!("duplicate vector id {id}"));
                }
            }
        }
    }
    Ok(all)
}

/// A frame vector's bytes and outer length.
fn frame_of(all: &BTreeMap<String, V>, id: &str) -> Result<(Vec<u8>, u32), String> {
    let f = all.get(id).ok_or_else(|| format!("no frame {id}"))?;
    let bytes = unhex(str_of(f, "frame_hex")?)?;
    let declared = match f.get("wire_length") {
        Some(w) => w.as_u64().ok_or("wire_length")? as u32,
        None => bytes.len() as u32,
    };
    Ok((bytes, declared))
}

fn profile_of(run: &V) -> Option<Profile> {
    let l = run.get("limits")?;
    let n = |k| l.get(k).and_then(V::as_u64).map(|x| x as u32);
    Some(Profile {
        public: n("public")?,
        hidden: n("hidden")?,
        probe: n("probe")?,
        frame: n("frame")?,
    })
}

fn chain_of(run: &V) -> Vec<String> {
    match run.get("store") {
        Some(V::Arr(a)) => a.iter().filter_map(|x| x.as_str().map(String::from)).collect(),
        _ => Vec::new(),
    }
}

/// The keys a run starts from (its store frames committed, then its stopped run if any), and
/// the run's own frame with its outer length: what a test needs to submit one run itself.
pub fn setup(all: &BTreeMap<String, V>, id: &str) -> Result<(Keys, u32, Vec<u8>), String> {
    let run = all.get(id).ok_or_else(|| format!("no run {id}"))?;
    let mut keys = snapshot(all, &mut BTreeMap::new(), &chain_of(run), profile_of(run))?;
    if let Some(stop) = run.get("after_stop").and_then(V::as_str) {
        let stopped = all.get(stop).ok_or("after_stop")?;
        let (bytes, declared) = frame_of(all, str_of(stopped, "frame")?)?;
        keys.submit(declared, &bytes);
    }
    let (bytes, declared) = frame_of(all, str_of(run, "frame")?)?;
    Ok((keys, declared, bytes))
}

/// The keys with `chain` committed under `profile`, built once per prefix.
fn snapshot(
    all: &BTreeMap<String, V>,
    cache: &mut BTreeMap<(Vec<String>, Option<Profile>), Keys>,
    chain: &[String],
    profile: Option<Profile>,
) -> Result<Keys, String> {
    if let Some(k) = cache.get(&(chain.to_vec(), profile)) {
        return Ok(k.clone());
    }
    let keys = match chain.split_last() {
        None => Keys::new(profile),
        Some((last, rest)) => {
            let mut k = snapshot(all, cache, rest, profile)?;
            let (bytes, declared) = frame_of(all, last)?;
            let ex = k.submit(declared, &bytes);
            let (a, b) = read_both(&ex).map_err(|e| e.join("; "))?;
            if a.status != 0 || b.status != 0 {
                return Err(format!("setup frame {last} did not commit in both keys"));
            }
            k
        }
    };
    if keys.heads().0 != keys.heads().1 {
        return Err(format!("setup chain {chain:?} gives two heads"));
    }
    cache.insert((chain.to_vec(), profile), keys.clone());
    Ok(keys)
}

pub fn run(tally: &mut Tally, bases: &mut Vec<Base>) -> Result<(), String> {
    let all = load()?;
    let mut cache = BTreeMap::new();
    let mut runs = 0u64;
    for (id, run) in &all {
        if run.get("kind").and_then(V::as_str) != Some("run") {
            continue;
        }
        runs += 1;
        let profile = profile_of(run);
        let chain = chain_of(run);
        let mut keys = snapshot(&all, &mut cache, &chain, profile)?;
        if let Some(stop) = run.get("after_stop").and_then(V::as_str) {
            let stopped = all.get(stop).ok_or("after_stop")?;
            let (bytes, declared) = frame_of(&all, str_of(stopped, "frame")?)?;
            keys.submit(declared, &bytes);
        }
        let frame_id = str_of(run, "frame")?;
        let (bytes, declared) = frame_of(&all, frame_id)?;
        let kind = run
            .get("expected")
            .and_then(|e| e.get("status"))
            .and_then(V::as_str)
            .unwrap_or("unknown")
            .to_string();
        let setup = format!(
            "vector run {id}: store frames {chain:?} committed in order{}{} on fresh keys, then frame {frame_id}",
            profile.map_or(String::new(), |p| format!(" under limits {p:?}")),
            run.get("after_stop").and_then(V::as_str).map_or(String::new(), |s| format!(", after the stopped run {s}")),
        );
        let (_, _, replies) = run_case(tally, PART, &kind, id, &keys, declared, &bytes, &|| setup.clone(), false);
        let accepted = |r: &super::reply::Reply| r.status == 0 || r.probe().is_some_and(|p| p.outcome == 0);
        let clean = replies.is_some_and(|(a, b)| accepted(&a) && accepted(&b));
        bases.push(Base {
            name: format!("vector:{id}"),
            setup,
            keys: Rc::new(keys),
            declared,
            frame: bytes,
            clean,
        });
    }
    // Every frame vector is some run's frame, so the runs cover every frame.
    let used: std::collections::BTreeSet<&str> = all
        .values()
        .filter(|v| v.get("kind").and_then(V::as_str) == Some("run"))
        .filter_map(|v| v.get("frame").and_then(V::as_str))
        .collect();
    let frames: Vec<&String> = all.iter().filter(|(_, v)| v.get("kind").and_then(V::as_str) == Some("frame")).map(|(id, _)| id).collect();
    if let Some(unused) = frames.iter().find(|id| !used.contains(id.as_str())) {
        return Err(format!("frame vector {unused} is no run's frame"));
    }
    let p = tally.part(PART);
    p.notes.insert("runs".into(), crate::util::J::N(runs));
    p.notes.insert("frames".into(), crate::util::J::N(frames.len() as u64));
    Ok(())
}
