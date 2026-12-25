//! The classical skin (文言皮).
//!
//! Live `daoli-wen-skin` hosts [`general`], the full-dependent-type formal
//! Classical Chinese authoring and self-extension layer (`.gwen`).
//!
//! Earlier layers have been moved out of this crate:
//! - The frozen bracketless classical signature skin (S0–S3) now lives in the
//!   compatibility crate `daoli-wen-skin-legacy` (`wen/crates/daoli-wen-skin-legacy/`).
//! - The Stage-0 single-domain `art` prototype is archived at
//!   `wen/history/wen-skin-art-archive/` (salvage ref
//!   `refs/salvage/wen-skin-art-pre-archive-20261225`).

/// General full-dependent-type formal Classical Chinese authoring & self-extension layer.
pub mod general;
