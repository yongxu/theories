//! `daoli-elab`: Tri-Surface Elaborator & LCF-style Tactic Engine for `Daoli-μCIC`.
//!
//! Zero external dependencies, `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats.
//! Zero TCB expansion: every elaborated term or tactic script produces a raw
//! `Term`/`DCERT\x01` bundle that MUST pass `daoli_kernel::verify_dcert_against_goal_bundle`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ast;
pub mod bundle;
pub mod elab;
pub mod error;
pub mod surface;
pub mod tactic;
pub mod unify;
pub mod wall_suite;

pub use bundle::{compile_and_verify, CompiledProof};
pub use elab::{elaborate_module, install_prelude};
pub use error::ElabError;
pub use surface::{parse_expr, parse_module, tokenize};
pub use wall_suite::{run_wall_suite, WallCaseReport, WallSuiteReport};
