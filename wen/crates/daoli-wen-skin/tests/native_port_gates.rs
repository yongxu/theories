//! Gates of the trunk -> native port (`tests/native_port`):
//!
//! * `native_port_regenerates_byte_for_byte`: `wen/wen-native/*.wenz` and
//!   `wen/spec/native_port_ledger.json` are exactly what the converter makes of
//!   `wen/wen-core/*.wenc` (set `WEN_NATIVE_BLESS=1` to rewrite them), and every
//!   generated declaration re-parses to the trunk's declaration.
//! * `native_port_full_admission_wenli`: every generated unit commits through
//!   `Store<Xing, WenLiLaw>`, in order, from an empty store, timed; the units
//!   left out (if any) are refused exactly as recorded. The whole trunk takes a
//!   few seconds in a debug build, so this is a default test, not `#[ignore]`.

mod native_port;

use std::path::PathBuf;
use std::time::Instant;

use daoli_wen_li::WenLiLaw;
use daoli_wen_skin::{admit_unit, parse_wenz, Skin, SkinError, SkinSideTable};
use daoli_wen_ti::{Fuel, Role, Store};

use native_port::overrides::EXCLUDED_UNITS;
use native_port::{check_port, ledger_json, port, render_unit, Port};

fn wen_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn the_port() -> Port {
    let p = port().unwrap_or_else(|e| panic!("port: {}", e));
    check_port(&p).unwrap_or_else(|e| panic!("check: {}", e));
    p
}

#[test]
fn native_port_regenerates_byte_for_byte() {
    let p = the_port();
    let bless = std::env::var_os("WEN_NATIVE_BLESS").is_some();
    let native = wen_dir().join("wen-native");
    let mut outputs: Vec<(PathBuf, String)> =
        p.files.iter().map(|(n, t)| (native.join(n), t.clone())).collect();
    outputs.push((wen_dir().join("spec/native_port_ledger.json"), ledger_json(&p)));
    let mut stale = Vec::new();
    for (path, text) in &outputs {
        if bless {
            std::fs::write(path, text).expect("write");
            continue;
        }
        match std::fs::read_to_string(path) {
            Ok(t) if t == *text => {}
            _ => stale.push(path.display().to_string()),
        }
    }
    assert!(stale.is_empty(), "stale generated files (WEN_NATIVE_BLESS=1 regenerates): {:?}", stale);
    // Nothing else lives in wen/wen-native.
    let mut present: Vec<String> = std::fs::read_dir(&native)
        .expect("wen-native")
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    present.sort();
    let mut expected: Vec<String> = p.files.iter().map(|(n, _)| n.clone()).collect();
    expected.sort();
    assert_eq!(present, expected, "wen/wen-native holds only generated files");
}

#[test]
fn native_port_is_deterministic() {
    let a = the_port();
    let b = the_port();
    assert_eq!(a.files, b.files);
    assert_eq!(ledger_json(&a), ledger_json(&b));
}

/// Admit `units` (indices into `p.units`, in order) one by one; returns the
/// per-unit outcome and elapsed time.
fn admit_units(p: &Port, units: &[usize]) -> Vec<(usize, Result<(), SkinError>, f64)> {
    let mut store = Store::new(WenLiLaw);
    let mut table = SkinSideTable::new();
    let mut fuel = Fuel::new(u64::MAX);
    let mut out = Vec::new();
    for &u in units {
        let mut text = String::new();
        render_unit(p, u, &mut text);
        let t0 = Instant::now();
        let parsed = parse_wenz(&text, Skin::Zh).expect("generated unit parses");
        assert_eq!(parsed.len(), 1);
        let r = admit_unit(&mut store, &mut table, &parsed[0], &mut fuel).map(|_| ());
        out.push((u, r, t0.elapsed().as_secs_f64()));
    }
    out
}

fn report(p: &Port, res: &[(usize, Result<(), SkinError>, f64)]) {
    for (u, r, t) in res {
        let unit = &p.units[*u];
        let laws = unit.items.iter().filter(|&&i| p.items[i].decl.role == Role::Lv).count();
        match r {
            Ok(()) => println!("{:<22} items {:>3} laws {:>3}  {:>7.2}s  admitted", unit.id, unit.items.len(), laws, t),
            Err(e) => println!("{:<22} items {:>3} laws {:>3}  {:>7.2}s  REFUSED {:?}", unit.id, unit.items.len(), laws, t, e),
        }
    }
}

#[test]
fn native_port_full_admission_wenli() {
    let p = the_port();
    let t0 = Instant::now();
    let res = admit_units(&p, &p.full_order);
    let total = t0.elapsed().as_secs_f64();
    report(&p, &res);
    let mut admitted = 0;
    let mut items = 0;
    let mut laws = 0;
    let mut refused = Vec::new();
    for (u, r, _) in &res {
        let unit = &p.units[*u];
        match r {
            Ok(()) => {
                admitted += 1;
                items += unit.items.len();
                laws += unit.items.iter().filter(|&&i| p.items[i].decl.role == Role::Lv).count();
            }
            Err(e) => refused.push((unit.id.clone(), format!("{:?}", e))),
        }
    }
    println!("full: {} of {} units admitted ({} items, {} laws) in {:.1}s", admitted, res.len(), items, laws, total);
    // Exactly the units left out are refused: each recorded refusal is still
    // refused with the recorded error, and its dependents fail with it.
    for (u, r, _) in &res {
        let unit = &p.units[*u];
        match (&unit.excluded, r) {
            (None, Ok(())) => {}
            (None, Err(e)) => panic!("{} refused but not recorded: {:?}", unit.id, e),
            (Some(why), Ok(())) => panic!("{} is recorded as left out ({}) but admits", unit.id, why),
            (Some(_), Err(e)) => {
                if let Some(x) = EXCLUDED_UNITS.iter().find(|x| x.unit == unit.id) {
                    let got = format!("{:?}", e);
                    assert!(got.contains(x.error), "{}: recorded error `{}` not in `{}`", unit.id, x.error, got);
                }
            }
        }
    }
}
