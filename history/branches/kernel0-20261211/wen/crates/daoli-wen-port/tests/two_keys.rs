//! KERNEL-0 step 2.3: the two trusted checkers of law 1 revision 3 on the same bytes
//! (`src/two_keys`). The ledger `wen/spec/two_keys_ledger.json` is written only by the ignored
//! generator, under a switch:
//!
//! ```text
//! WEN_PORT_WRITE_TWO_KEYS=1 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-port \
//!     --test two_keys -- --ignored generate_two_keys_ledger
//! ```
//!
//! `two_keys_ledger_matches` reruns all four parts and requires the ledger byte for byte.
//! `two_keys_agree` requires the DISAGREE bucket to be empty; it is allowed to fail: a
//! disagreement is the finding this comparison exists to produce, and neither key is changed
//! here to make it pass.

use daoli_wen_port::{
    corpus::wen_dir,
    two_keys::{measure, reply, LEDGER, MUTATIONS},
    util::{parse_json, V},
};
use std::{fs, sync::OnceLock, time::Instant};

struct Run {
    json: String,
    disagreements: usize,
}

fn run() -> &'static Run {
    static RUN: OnceLock<Run> = OnceLock::new();
    RUN.get_or_init(|| {
        let start = Instant::now();
        let tally = measure(MUTATIONS).unwrap();
        for (part, t) in &tally.timings {
            eprintln!("two keys: {part} in {:.1} s", t.as_secs_f64());
        }
        eprintln!("two keys: all parts in {:.1} s", start.elapsed().as_secs_f64());
        Run {
            json: tally.json(),
            disagreements: tally.disagree_count(),
        }
    })
}

fn ledger_path() -> std::path::PathBuf {
    wen_dir().join("spec").join(LEDGER)
}

#[test]
#[ignore = "explicit regeneration of the two-keys ledger"]
fn generate_two_keys_ledger() {
    assert_eq!(std::env::var("WEN_PORT_WRITE_TWO_KEYS").as_deref(), Ok("1"));
    fs::write(ledger_path(), &run().json).unwrap();
}

#[test]
fn two_keys_ledger_matches() {
    let committed = fs::read_to_string(ledger_path()).unwrap();
    assert!(
        run().json == committed,
        "the two keys' comparison differs from {LEDGER}; regenerate it with the ignored generator and read the difference"
    );
}

#[test]
fn two_keys_agree() {
    let r = run();
    assert_eq!(
        r.disagreements, 0,
        "{} cases in the DISAGREE bucket; see `disagreements` in {LEDGER}",
        r.disagreements
    );
}

/// Replay mutation cases by index (`TWO_KEYS_CASES=3328,11224`) and print what each key said:
/// how a tolerated row of the ledger is reproduced.
#[test]
#[ignore = "prints the replies of the mutation cases named in TWO_KEYS_CASES"]
fn replay_mutation_cases() {
    use daoli_wen_port::two_keys::{bases, judge, mutate, read_both, request};
    let cases: Vec<usize> = std::env::var("TWO_KEYS_CASES")
        .expect("TWO_KEYS_CASES")
        .split(',')
        .map(|s| s.trim().parse().unwrap())
        .collect();
    let (bases, lib) = bases().unwrap();
    for c in cases {
        let d = mutate::replay(&bases, &lib, mutate::SEED, c);
        let m = &d.mutant;
        let before = d.keys().clone();
        let req = request::Request::new(&before, m.declared, &m.bytes);
        let mut keys = before.clone();
        let ex = keys.submit(m.declared, &m.bytes);
        println!("case {c}: {} of {}: {}", d.kind, d.base.name, m.what);
        match read_both(&ex) {
            Ok((a, b)) => {
                println!("  first:  {}", reply::summary(&a));
                println!("  second: {}", reply::summary(&b));
                println!("  first invalid:  {:?}", reply::validate(&a, &req));
                println!("  second invalid: {:?}", reply::validate(&b, &req));
            }
            Err(e) => println!("  {e:?}"),
        }
        let j = judge(&req, &before, &ex, Vec::new());
        println!("  judged: {:?} {:?} {:?}", j.bucket, j.differences, j.witness);
    }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The third reader against the 37 reply vectors: every wire reads, the status, reason,
/// snapshot head and the number of receipts are those the vector states.
#[test]
fn the_third_reader_reads_every_reply_vector() {
    let dir = wen_dir().join("spec/kernel_vectors/law-1r3");
    let mut n = 0;
    for e in fs::read_dir(dir).unwrap() {
        let path = e.unwrap().path();
        if path.extension().is_none_or(|x| x != "json") {
            continue;
        }
        let v = parse_json(&fs::read_to_string(&path).unwrap()).unwrap();
        if v.get("kind").and_then(V::as_str) != Some("reply") {
            continue;
        }
        let id = v.get("id").and_then(V::as_str).unwrap();
        let r = reply::decode(&unhex(v.get("wire_hex").and_then(V::as_str).unwrap())).unwrap();
        assert_eq!(reply::status_word(r.status), v.get("status").and_then(V::as_str).unwrap(), "{id}");
        let reason = v.get("reason").and_then(V::as_str).unwrap_or("");
        assert_eq!(r.reason, reason.as_bytes(), "{id}");
        assert_eq!(
            daoli_wen_port::two_keys::hex(&r.snapshot),
            v.get("snapshot_head").and_then(V::as_str).unwrap(),
            "{id}"
        );
        let listed = match v.get("receipts") {
            Some(V::Arr(a)) => a.len(),
            _ => 0,
        };
        assert_eq!(r.receipts().len(), listed, "{id}");
        n += 1;
    }
    assert_eq!(n, 37);
}
