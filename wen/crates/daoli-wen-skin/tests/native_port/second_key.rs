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
    v("C1-NAT", 42, 25),
    v("C1-SCALE", 3, 1),
    v("C2-UNFOLD", 7, 0),
    v("C2-HORIZON", 31, 2),
    v("C2-PERSIST", 19, 10),
    v("C2-JOINT", 36, 0),
    v("C2-SURGERY", 5, 0),
    v("C2-COVER", 37, 0),
    v("C2-OPEN", 12, 0),
    v("C2-FIREWALL", 6, 0),
    UnitKeys { unit: "C2-FIREWALL-WALLED", second_key: "refused: PositedBody at 验录样", own_cones: 0, covered_by_primary: 0 },
    v("C2-ISO", 2, 0),
    v("C3-ZI", 10, 0),
    v("C4-DBLIND", 3, 0),
    v("C4-HE", 4, 0),
    v("C4-KAIWEI", 8, 0),
    v("C3-UNIT", 4, 0),
    v("C3-POOL", 25, 0),
    v("C1-INT-RAT", 90, 0),
    v("F03-S1b", 2, 0),
    v("C3-LIN", 28, 0),
    v("C3-TUI", 4, 0),
    v("C5-COALIGN", 14, 0),
    v("C5-ATTN-COMP", 41, 0),
    v("C5-ADAPT", 11, 2),
    v("C5-ORGANS", 18, 3),
    v("F03-S7", 1, 0),
    v("C2-POSET", 13, 0),
    v("C3-MING-YU", 8, 0),
];

/// The measured run of the second key and the export (recorded by hand; a clock
/// reading cannot be part of a byte-for-byte regenerated file).
pub const RECORDED_REFEREE: &str = "kernel-v2 verified 1093 Out goals in 30 pure units (539 laws) in 4.03 s; \
     exporting 488 cones with 51 laws covered by the primary took 2.75 s (8088774 bytes). Admission took 3.26 s, \
     total 10.97 s (native_corpus_both_keys_and_lean_export, debug build, 2026-12-11)";

/// Measured by the fresh-export bridge verifier.
pub const RECORDED_LEAN: &str = "Lean v4.30.0-rc2 compiled the 8088774-byte NativeCorpus.lean in 51.2 s, one thread \
     (verify_bridges.py --update-export --require-fresh, 2026-12-11)";
