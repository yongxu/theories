//! Untrusted counterexample oracle interface and tiny pure-`理` certifier.
//!
//! Architecture: **Untrusted Search + Tiny Checked Certificate**.
//!
//! Any external search engine (e.g., exact linear-rational search,
//! bounded exhaustive search, or an AI/human-proposed JSON payload) implements
//! [`CounterexampleOracle`]. Crucially, [`OracleOutcome`] has **no `Proved`
//! variant**: an oracle can only propose an untrusted [`OracleCandidate`],
//! report bounded exhaustion, or hit a resource budget.
//!
//! [`certify_oracle_candidate`] never trusts the oracle:
//! 1. It independently validates every arithmetic, ordering, step-relation,
//!    and safety-table requirement of the exact [`OracleQuery`] predicate
//!    using overflow-free exact rational arithmetic (zero floats).
//! 2. It emits a genuinely non-vacuous pure-`理` `.gwen` witness document
//!    encoding the actual scaled digit coordinates (`DwDigits` + 4-state
//!    `DwVerdict`, reusing `grammar_runtime::emit_drift_witness_gwen` and
//!    `counterexample::emit_gwen` directly whenever applicable — zero dummy
//!    boolean placeholders and zero `立据` axioms).
//! 3. It compiles the witness through [`daoli_wen_skin::classical::general::GeneralSession::with_bootstrap`]
//!    and returns [`CertifiedVerdict::BeiCertified`] **only** when
//!    `wall_bits == 0 && dual_edition_verified`.
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, zero floating-point
//! arithmetic, and zero external solver dependencies in `[dependencies]`.

pub mod certify;
pub mod oracles;
pub mod query;

pub use certify::{certify_oracle_candidate, run_oracle_and_certify};
pub use oracles::{ExactLinearRationalOracle, FiniteExhaustiveOracle, JsonCandidateOracle};
pub use query::{
    CertifiedVerdict, CounterexampleOracle, OracleCandidate, OracleOutcome, OracleQuery,
};
