//! The elaborator-to-native ledger `wen/spec/elab_native_ledger.json` and the statement tables
//! in `tests/data/`.
//!
//! **The real gate is the ignored test** `full_measurement_matches_the_ledger`: it recomputes
//! everything (elaborating the 58 files takes minutes in a debug build) and compares the
//! ledger and both tables byte for byte; with `WEN_PORT_WRITE_LEDGER=1` it writes them
//! instead. Run it (`cargo test -p daoli-wen-port --test ledger -- --ignored
//! --test-threads=1`) after any change to this crate, to the elaborator or its prelude, to
//! `daoli-wen-li`, `daoli-wen-ti`, `daoli-wen-referee` or `daoli-wen-skin`, or to a `.wen4`
//! file of the fidelity ledger's walk. The default tests below are cheap and catch only part
//! of a stale ledger:
//!
//! - `prelude_and_two_files_match_the_ledger` recomputes the prelude and two files, checks
//!   that their entries appear byte for byte in the committed ledger, and that their theorem
//!   keys, classes and routes are those of `wen/spec/statement_fidelity_ledger.json`;
//! - `ledger_theorems_are_the_fidelity_ledgers` checks, without elaborating, that the
//!   committed statement table has one row per theorem of the fidelity ledger with the same
//!   file, key, class and route, and that the same files fail;
//! - `ledger_totals_are_the_sums_of_its_entries` checks, without elaborating, that every total
//!   of the committed ledger is the sum of its entries and that the statement table has one
//!   row per theorem.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use daoli_wen_port::corpus::{wen_dir, Corpus};
use daoli_wen_port::measure::Measurement;
use daoli_wen_port::report::{file_json, ledger, legend_tsv, prelude_json, statements_tsv, TSV_HEADER};
use daoli_wen_port::util::{jstr, parse_json, J, V};

const FAST_FILES: [&str; 2] = [
    "tests/wen4_algebra_yu_corpus/01_comb_suo_zhe_adjoint.wen4",
    "tests/wen4_corpus/25_dep_tactics_list_tree_induction.wen4",
];

fn ledger_path() -> PathBuf {
    wen_dir().join("spec/elab_native_ledger.json")
}

fn data(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name)
}

fn at(j: &J, ind: usize) -> String {
    let mut s = String::new();
    j.render(&mut s, ind);
    s
}

fn read_json(p: PathBuf) -> V {
    parse_json(&fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display())))
        .unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn field<'a>(v: &'a V, k: &str) -> &'a V {
    v.get(k).unwrap_or_else(|| panic!("missing field {k}"))
}

fn num(v: &V, k: &str) -> u64 {
    field(v, k).as_u64().unwrap_or_else(|| panic!("{k} is not a whole number"))
}

/// The fidelity ledger's rows `(file, key, class, route, disposition)` and its failing files.
struct Fidelity {
    rows: BTreeSet<(String, String, String, String, String)>,
    failed: BTreeSet<String>,
}

fn fidelity() -> Fidelity {
    let j = read_json(wen_dir().join("spec/statement_fidelity_ledger.json"));
    let mut rows = BTreeSet::new();
    let mut failed = BTreeSet::new();
    for (file, e) in field(&j, "files").as_obj().expect("files") {
        if e.get("error").is_some() {
            failed.insert(file.clone());
            continue;
        }
        for (key, t) in field(e, "theorems").as_obj().expect("theorems") {
            let class = field(t, "class").as_str().expect("class");
            let route = field(t, "route").as_str().expect("route");
            rows.insert((file.clone(), key.clone(), String::from(class), String::from(route), String::from(field(t, "disposition").as_str().unwrap())));
        }
    }
    Fidelity { rows, failed }
}

#[test]
fn prelude_and_two_files_match_the_ledger() {
    let mut m = Measurement::prelude();
    m.add_corpus(&Corpus::load(), Some(&FAST_FILES));
    assert_eq!(m.files.len(), 2, "both fast files are in the fidelity ledger's walk");
    let committed = fs::read_to_string(ledger_path()).expect("read the committed ledger");
    let p = format!("\"prelude\": {}", at(&prelude_json(&m), 1));
    assert!(committed.contains(&p), "LEDGER STALE: the prelude entry differs; rerun the full measurement");
    for f in &m.files {
        let e = format!("{}: {}", jstr(&f.rel), at(&file_json(f), 2));
        assert!(committed.contains(&e), "LEDGER STALE: the entry of {} differs", f.rel);
    }
    // The theorem set of these two files is the fidelity ledger's.
    let fid = fidelity();
    for f in &m.files {
        let Ok(b) = &f.body else { panic!("{} elaborates in the fidelity ledger", f.rel) };
        let ours: BTreeSet<(String, String, String, String)> =
            b.theorems.iter().map(|t| (t.key.clone(), String::from(t.class), String::from(t.route), String::from(t.disposition))).collect();
        let theirs: BTreeSet<(String, String, String, String)> =
            fid.rows.iter().filter(|r| r.0 == f.rel).map(|r| (r.1.clone(), r.2.clone(), r.3.clone(), r.4.clone())).collect();
        assert_eq!(ours, theirs, "{}: theorem keys, classes or routes differ from the fidelity ledger", f.rel);
    }
}

#[test]
fn ledger_theorems_are_the_fidelity_ledgers() {
    let fid = fidelity();
    let tsv = fs::read_to_string(data("elab_native_statements.tsv")).expect("read the statement table");
    let mut lines = tsv.lines();
    assert_eq!(Some(TSV_HEADER.trim_end()), lines.next(), "statement table header");
    let rows: Vec<(String, String, String, String, String)> = lines
        .map(|l| {
            let c: Vec<&str> = l.split('\t').collect();
            assert_eq!(c.len(), 9, "a statement row has nine columns: {l}");
            (String::from(c[0]), String::from(c[1]), String::from(c[2]), String::from(c[3]), String::from(c[4]))
        })
        .collect();
    let set: BTreeSet<_> = rows.iter().cloned().collect();
    assert_eq!(set.len(), rows.len(), "no theorem row twice");
    assert_eq!(set, fid.rows, "LEDGER STALE: the statement table's theorems differ from the fidelity ledger");
    let j = read_json(ledger_path());
    let files = field(&j, "files").as_obj().expect("files");
    let failed: BTreeSet<String> =
        files.iter().filter(|(_, e)| e.get("error").is_some()).map(|(k, _)| k.clone()).collect();
    assert_eq!(failed, fid.failed, "LEDGER STALE: the failing files differ from the fidelity ledger");
    let ours: BTreeSet<String> = files.keys().cloned().collect();
    let theirs: BTreeSet<String> = fid.rows.iter().map(|r| r.0.clone()).chain(fid.failed.iter().cloned()).collect();
    assert!(theirs.is_subset(&ours), "LEDGER STALE: a file of the fidelity ledger is missing");
}

/// Every numeric leaf under `v`, by path (objects only: refusal lists are skipped).
fn leaves(v: &V, path: &str, out: &mut BTreeMap<String, u64>) {
    match v {
        V::Num(_) => *out.entry(String::from(path)).or_default() += v.as_u64().expect("whole number"),
        V::Obj(m) => {
            for (k, x) in m {
                leaves(x, &format!("{path}/{k}"), out);
            }
        }
        _ => {}
    }
}

fn sums<'a>(vs: impl Iterator<Item = &'a V>) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    vs.for_each(|v| leaves(v, "", &mut out));
    out
}

#[test]
fn ledger_totals_are_the_sums_of_its_entries() {
    let j = read_json(ledger_path());
    let files = field(&j, "files").as_obj().expect("files");
    let tot = field(&j, "totals");
    let ok: Vec<&V> = files.values().filter(|e| e.get("error").is_none()).collect();
    assert_eq!(num(tot, "files"), files.len() as u64);
    assert_eq!(num(tot, "files_failed"), (files.len() - ok.len()) as u64);
    assert_eq!(num(tot, "files_elaborated"), ok.len() as u64);
    for (total, entry) in [
        ("file_declarations_strict", "strict"),
        ("file_declarations_precondition_set_aside", "precondition_set_aside"),
    ] {
        let mine = sums(ok.iter().map(|e| field(e, entry)));
        assert_eq!(sums([field(tot, total)].into_iter()), mine, "LEDGER STALE: totals.{total} is not the sum");
    }
    let fid = fidelity();
    let checked = fid.rows.iter().filter(|row| row.4 == "checks_the_written_sentence").count();
    let thm = field(tot, "kernel_certificates");
    for run in ["strict", "precondition_set_aside"] {
        let mine = sums(ok.iter().map(|e| field(field(e, "kernel_certificates"), run)));
        assert_eq!(sums([field(thm, run)].into_iter()), mine, "LEDGER STALE: totals.theorems.{run} is not the sum");
        let all = field(field(thm, run), "all");
        assert_eq!(num(all, "theorems"), checked as u64);
        assert_eq!(num(all, "not_yet_formalised"), (fid.rows.len() - checked) as u64);
        let classes = field(thm, run).as_obj().expect("classes");
        let parts = sums(classes.iter().filter(|(k, _)| *k != "all").map(|(_, v)| v));
        assert_eq!(sums([&classes["all"]].into_iter()), parts, "theorems.{run}.all is the sum of its classes");
    }
    let hdr: u64 = ok.iter().map(|e| num(e, "certificates_with_precondition_header")).sum();
    assert_eq!(num(tot, "certificates_with_precondition_header"), hdr);
    let p = field(&j, "prelude");
    let secs = field(p, "sections").as_obj().expect("sections");
    assert_eq!(sums([field(p, "totals")].into_iter()), sums(secs.values()), "prelude totals are the sum of its sections");
    let rows = fs::read_to_string(data("elab_native_statements.tsv")).expect("statement table").lines().count() - 1;
    assert_eq!(rows as u64, num(field(field(thm, "strict"), "all"), "certificates"), "one row per certificate");
}

#[test]
#[ignore]
fn full_measurement_matches_the_ledger() {
    let t0 = Instant::now();
    let mut m = Measurement::prelude();
    let tp = t0.elapsed();
    m.add_corpus(&Corpus::load(), None);
    let all = t0.elapsed();
    let outputs = [
        (ledger_path(), ledger(&m).to_string_pretty()),
        (data("elab_native_statements.tsv"), statements_tsv(&m)),
        (data("elab_native_placeholders.tsv"), legend_tsv(&m)),
    ];
    let t = &m.timings;
    println!(
        "timings: prelude {:?}; all {:?}; elaborate {:?}; translate {:?}; wen-li admission {:?}; referee {:?}; faithfulness {:?}; classical {:?}",
        tp, all, t.elaborate, t.translate, t.admit, t.referee, t.faith, t.classical
    );
    let mut curve = t.admit_curve.clone();
    curve.sort_by(|a, b| b.2.cmp(&a.2));
    for (l, k, d) in curve.iter().take(8) {
        println!("admission: {d:?} for {k} items of {l}");
    }
    println!("units committed by the prelude: {}; commit attempts: {}", m.base.units.len(), t.admit_curve.len());
    println!("names: {:?}", m.names);
    if std::env::var_os("WEN_PORT_WRITE_LEDGER").is_some() {
        for (p, s) in &outputs {
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, s).unwrap();
        }
        return;
    }
    for (p, s) in &outputs {
        let committed = fs::read_to_string(p).unwrap_or_default();
        assert!(committed == *s, "LEDGER STALE: {} differs; rerun with WEN_PORT_WRITE_LEDGER=1", p.display());
    }
}
