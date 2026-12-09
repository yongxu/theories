//! `daoli-elab`: Tri-Surface Elaborator & LCF-style Tactic Engine for `Daoli-μCIC`.
//!
//! Zero external dependencies, `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats.
//! Zero TCB expansion: every elaborated term or tactic script produces a raw
//! `Term`/`DCERT\x01` bundle that MUST pass `daoli_kernel::verify_dcert_against_goal_bundle`.
//!
//! `M5.3`: multi-file `引` modules (`module_graph`), `构`/`类`/`例` structures, classes and
//! bounded instances (`elab`), `化`/`得`/`链` tactics (`tactic`), and `算` through the
//! `daoli-smt` oracle with kernel-checked reconstruction (`smt_bridge`).

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ast;
pub mod bundle;
pub mod cgg_hooks;
pub mod core7_print;
pub mod elab;
pub mod error;
pub mod fiber_ir;
pub mod module_graph;
pub mod sitop_s1_seal;
pub mod slot_dispatch;
pub mod smt_bridge;
pub mod surface;
pub mod tactic;
pub mod unify;
pub mod wall_suite;

pub use bundle::{compile_and_verify, module_uses_m53, CompiledProof};
pub use core7_print::{render_dcert_core7, render_term_core7, CORE7_GLYPHS};
pub use sitop_s1_seal::{escape_goal_ident, seal_sitop_s1_json, SitopSealError, SitopSealedProof};
pub use elab::{elaborate_module_ext, ImportSeed, TcRegistry, MAX_INSTANCE_DEPTH};
pub use fiber_ir::{
    DebtSlot, DebtTelescope, EpistemicStatus, FiberError, FiberMode, FiberReport, FiberUnit,
    GateCheck, LueGuard, SealGate, SealOutcome, StaticFiberKind, StepRetired,
};
pub use module_graph::{compile_module_graph, CacheEntry, GraphProof, ModuleArtifact};
pub use slot_dispatch::{
    analyze_classical_clause, audit_slot_table_disjoint, desugar_classical_wen,
    resolve_glyph_in_slot, resolve_glyph_opt, ClauseAnalysis, Fw2TaintSummary, GlyphPolicy,
    SlotAuditReport, SlotResolution, SlotSenseEntry, SlotTokenDispatch, SyntacticSlot,
    ALL_SYNTACTIC_SLOTS, GLYPH_POLICIES, SLOT_FIBER_TABLE,
};
pub use cgg_hooks::{
    cgg_hook_specs, elaborate_cgg_hook, find_cgg_hook, run_cgg_hooks_suite, CggHookOutcome,
    CggHookSpec, CGG_OP8_HOOK_IDS,
};
pub use elab::{elaborate_module, install_prelude};
pub use error::ElabError;
pub use surface::{parse_expr, parse_module, tokenize};
pub use wall_suite::{run_wall_suite, WallCaseReport, WallSuiteReport};
