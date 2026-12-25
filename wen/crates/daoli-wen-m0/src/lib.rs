//! `daoli-wen-m0` — Native M0 dynamic and interactive heart of 「文」.
//!
//! Built directly atop the pure `no_std` native Rust stack (`daoli-wen-ti` 体,
//! `daoli-wen-li` 理, `daoli-wen-dong` 懂/说, `daoli-wen-skin` 皮), supplying the missing
//! dynamic/interactive organs proven necessary by `Dao.Core.Communication.SerialStream` and
//! `Dao.Core.Communication.OperatorGenesis`:
//!
//! * [`stream`]: quad-keyed intake `(Cover, w_t, Prior₀, Alt)`, non-tree `CoverSite` span
//!   gluing + overlap-scoped `CoverTwistHolonomy` detection, reversible `ScopedCharts` (exact
//!   rollback of assignments & seals vs lossy-seal `Que` tainting preserving outer scopes),
//!   and irreversible `WorldCell::irrev_cut` gated on a proof-carrying [`CutPermit`].
//! * [`genesis`]: Contracts `(C1)` & `(C2)` — black-box no-oracle action-word probes,
//!   step-checked `"halted"` canary prefix blacklisting across target & prior incidents, integer
//!   `earns_coalescence` MDL gating, Phase-2 recursive macro lift, and bounded `RequiresExogenousSensor`.
//! * [`focusing`]: Contract `(C3)` — `Prior₀` SHA-256 handshake, `B^T >= |R|` capacity lower
//!   bound, heterogeneous `CoordFocusAgent` axis coverage, and external joint-outcome symmetry
//!   breaking before minting an unforgeable [`CutPermit`].
//! * [`reality`]: live bridge into `Store<Xing, WenLiLaw>` + `daoli-wen-dong` proof cones,
//!   auditing BOTH `sup.posits` AND `sup.cone` for `Wall::YAN` empirical receipts and ungrounded
//!   `YUAN`/`YUN`/`WEN` walls, reopening `定` into `ReopenedQue` on any discrepancy.
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero floating-point arithmetic.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod evolve;
pub mod focusing;
pub mod genesis;
pub mod governance;
pub mod reality;
pub mod receipt_io;
pub mod stream;
pub mod workspace;

pub use evolve::{
    evolve_on_collision, EvolutionOutcome, EvolutionProposal, EvolutionRecord, EvolveError,
};
pub use focusing::{
    check_bandwidth_capacity, check_prior_handshake, prior_hash_of_items, AlphabetSymmetry,
    CoordFocusAgent, CutPermit, FocusVerdict, GroundingGate,
};
pub use genesis::{
    discover_operator, earns_coalescence, GenesisError, GenesisOutcome, MacroSymbol,
    OperatorLibrary, TransitionEnv, SEARCH_BUDGET,
};
pub use governance::{
    parse_gov_action_json, AttemptStage, Availability, BrakeStatus, DepEntry, GovAction, GovState,
    GovStepResult, OutsideProofAction, PendingAttempt, ReceiptToken, GOVERNANCE_SCHEMA,
};
pub use reality::{
    ActualState, BinderExplanation, CandidateAnswerSummary, DomainOp, DomainRule, DomainSpec, DomainVal,
    DomainWitness, EmpiricalReceipt, GroundedStore, GroundedVerdict, ItemExplanation, RealityError,
    ReceiptFailure,
};
pub use receipt_io::{
    hex32_lower, parse_alt_entries, parse_cover_check_json, parse_domain_bundle_json,
    parse_dong_audit_request_json, parse_evolution_proposal_json, parse_exact_rational,
    parse_genesis_env_json, parse_hex_32, parse_quad_draft_json, parse_receipt_json,
    prior_hash_from_label, push_json_escaped, CoverChartOp, CoverCheckPatchSpec, CoverCheckSpec,
    DomainBundle, DongAuditDeadlineSpec, DongAuditFiberSplitSpec, DongAuditFrontierCandidate,
    DongAuditKernelSplitSpec, DongAuditLawSpec, DongAuditRequest, DongAuditStancePreference,
    DongAuditWorldTrace, DongAuditYuanFrontierSpec, DongAuditYuanStance, DraftIntakeError,
    GenesisEnvSpec, ParsedEvolutionProposal, ParsedReceipt, QuadDraft, ReceiptParseError,
};
pub use stream::{
    CoverPatch, CoverSite, CutRecord, ScopeError, ScopedCharts, SerialTurn, StreamVerdict,
    WorldCell,
};
pub use workspace::{
    WorkspaceError, WorkspaceEvolution, WorkspaceGwenSource, WorkspaceManifest, WorkspaceReceipt,
    WorkspaceRetirement, WorkspaceSource, WORKSPACE_SCHEMA,
};
