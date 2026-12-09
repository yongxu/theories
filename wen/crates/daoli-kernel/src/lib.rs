//! `Daoli-μCIC`: Independent, zero-dependency, `#![no_std]` + `alloc`,
//! `#![forbid(unsafe_code)]` micro-kernel for Seeing the Way (见道) Phase 4.
//!
//! Permanent dual-referee TCB (never replaced by self-hosting).

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod budget;
pub mod check;
pub mod dcert;
pub mod decimal;
pub mod env;
pub mod error;
pub mod lean_export;
pub mod level;
pub mod sha256;
pub mod taint;
pub mod term;

pub use budget::KernelBudget;
pub use check::{check_closed_term, infer_type_with_ctx, is_def_eq_with_ctx, whnf_with_ctx};
pub use dcert::{decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, CertBundle, VerifiedCert};
pub use env::{CtorInput, Decl, DeclInput, DeclKind, Env, InductiveInput, Totality};
pub use error::KernelError;
pub use lean_export::export_env_to_lean4;
pub use level::{
    check_constraints_acyclic, level_can_be_zero, level_eq, level_is_always_zero, level_leq, Level,
};
pub use sha256::Sha256;
pub use taint::{EffVarId, MetadataTable, OfferId, ReadingId, Stratum, TaintEffect};
pub use term::{ConstId, RoleSlot, Term};
