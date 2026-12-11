//! The second key and the Lean export, per unit, as observed by
//! `daoli-wen-referee/tests/native_corpus_e2e.rs` and recorded here by hand so
//! that the ledger stays a pure function of its sources. That test reads the
//! ledger back and fails when a recorded value differs from what it observes.
//!
//! * `second_key`: `verified` when every `Out` item of the unit is verified by
//!   the frozen `daoli-kernel-v2` through `daoli-wen-referee` (all pure units are
//!   checked in one certificate). A unit with a walled item, which the referee
//!   does not certify by design, is put to the referee on its own, and its
//!   observed refusal is recorded: the error and the item it names (for the
//!   specimens unit, `PositedBody` at its first posit, which the referee meets
//!   before any wall).
//! * `own_cones`: the unit's pure laws whose cone is exported to
//!   `wen/bridges/export/NativeCorpus.lean` as `WenCone.<law>`.
//! * `covered_by_primary`: the unit's pure laws declared inside the first cone
//!   (`WenCone.tier5_emergence_master`) and therefore given no cone of their own.

pub struct UnitKeys {
    pub unit: &'static str,
    pub second_key: &'static str,
    pub own_cones: usize,
    pub covered_by_primary: usize,
}

const fn v(unit: &'static str, own_cones: usize, covered_by_primary: usize) -> UnitKeys {
    UnitKeys { unit, second_key: "verified", own_cones, covered_by_primary }
}

pub const SECOND_KEY: &[UnitKeys] = &[
    v("C1-LOGIC", 4, 8),
    v("F00-S4", 0, 0),
    v("C1-NAT", 40, 25),
    v("C1-SCALE", 3, 1),
    v("C2-UNFOLD", 4, 0),
    v("C2-HORIZON", 16, 2),
    v("C2-PERSIST", 7, 10),
    v("C2-SURGERY", 5, 0),
    v("C2-COVER", 37, 0),
    v("C2-OPEN", 12, 0),
    v("C2-FIREWALL", 2, 0),
    UnitKeys { unit: "C2-FIREWALL-WALLED", second_key: "refused: PositedBody at 验录样", own_cones: 0, covered_by_primary: 0 },
    v("C2-ISO", 2, 0),
    v("C3-ZI", 10, 0),
    v("C4-DBLIND", 3, 0),
    v("C4-HE", 4, 0),
    v("C4-KAIWEI", 8, 0),
    v("C1-INT-RAT", 90, 0),
    v("F03-S1b", 2, 0),
    v("C3-LIN", 28, 0),
    v("C3-TUI", 4, 0),
    v("C5-COALIGN", 14, 0),
    v("C5-ATTN-COMP", 38, 0),
    v("C5-ADAPT", 11, 2),
    v("C5-ORGANS", 18, 3),
    v("F03-S7", 1, 0),
    v("C2-POSET", 13, 0),
    v("C3-MING-YU", 8, 0),
];

/// The measured run of the second key and the export (recorded by hand; a clock
/// reading cannot be part of a byte-for-byte regenerated file).
pub const RECORDED_REFEREE: &str = "kernel-v2 through daoli-wen-referee verified the 925 Out items of the 27 pure units \
     (435 pure laws) in one certificate in 3.5 s; the Lean export of their cones (384 cones, 51 laws covered by the \
     first, 6876665 bytes) took 2.4 s; the whole test, admission (2.9 s) included, 9.5 s, debug build \
     (native_corpus_both_keys_and_lean_export, 2026-12-11, load average about 5 on a shared 12-core Mac)";

/// Lean on the export (recorded by hand from `wen/bridges/verify_bridges.py`).
pub const RECORDED_LEAN: &str = "Lean v4.30.0-rc2 compiled wen/bridges/export/NativeCorpus.lean in 28.9 s, one thread \
     (verify_bridges.py --update-export --require-fresh, 2026-12-11; peak memory not re-measured, about 2.6 GB at the \
     previous export); the six bridges then compile in about 2 s each";
