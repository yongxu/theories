//! `daoli-wen4-goal`: Independent `#![no_std]`, `#![forbid(unsafe_code)]`, zero-elab-dependency
//! bracketless Classical Chinese goal decoder natively targeting `daoli-kernel-v2` (`"DGOAL\x02"`).
//!
//! Architectural guarantees:
//! - Depends ONLY on `daoli-kernel-v2` (strictly ZERO `daoli-wen4-elab`, `daoli-elab`, `daoli-seed`, `daoli-smt` dependency).
//! - Rejects any Western bracket/ASCII skeleton or retired token (`称/迭/略/谬/并证/本身` and standalone `化`).
//! - Enforces explicit `之` projection (`E-WEN4-MISSING-ZHI`) and unique matching `其` pronoun resolution (`E-WEN4-PRONOUN-AMBIG`).
//! - Runs single-counter $O(n)$ `SkipProofBody` (`证：…毕。` with `先证…小毕`) and `SkipExecDecl`
//!   (`立运曰…乃止。`), keeping only the checked countdown shape for promotion, discarding proof bodies completely (`G-ATK-2` 0-bit isolation) and blocking
//!   any unpromoted `运[Eff]` reference inside `立律曰` (`E-TOTALITY-LEAK`).
//! - Exports shared 30-line stateless `pub mod universe_head` (`E-WALL4-STRATA` on `v >= n`).
//! - Emits native `"DGOAL\x02"` `GoalFrameV2` frames directly verifiable against `"DCERT\x02"` bundles
//!   via `daoli_kernel_v2::verify_dcert_v2` / `verify_dcert_v2_against_goal`.
//!   For a 归图 template, use [`verify_guitu_anchor`] to bind the opaque constants to their host.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod combinator;
pub mod compiler;
mod countdown;
pub mod dep_expr;
pub mod diff_expr;
pub mod lex;
pub mod module_loader;
pub mod prelude;
pub mod universe_head;
pub mod walls_and_fibers;

use alloc::{format, string::String, vec::Vec};
use daoli_kernel_v2::{GoalFrameV2, KernelErrorV2, WallTaint};

pub use combinator::{
    build_yu_precond_header, compile_suo_or_zhe_to_ucic, compose_yu_ledgers,
    find_yu_discarded_violation, lower_to_comb_expr, parse_yu_decl, resolve_comb_expr, CombExpr,
    CombSymbolTable, FocusEntry, FocusError, FocusOrigin, FocusResolution, FocusStack,
    ParsedYuDecl, YuBridgeRecord,
};

pub use countdown::verify_countdown;
pub use module_loader::{MapModuleResolver, ModuleResolver, NoopModuleResolver};
pub use universe_head::{
    assign_universe_header, parse_chinese_nat, HeaderDirective, QuoteSeamBinding, UniverseHeader,
};
pub use walls_and_fibers::{
    classify_declaration_track, ChronicleNode, ChronicleNodeKind, ExecDeclHeader, OpenOperatorDecl,
    SemanticTrackClassification,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wen4GoalError {
    pub code: &'static str,
    pub detail: String,
}

impl Wen4GoalError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl From<KernelErrorV2> for Wen4GoalError {
    fn from(e: KernelErrorV2) -> Self {
        Self {
            code: e.code(),
            detail: format!("{:?}", e),
        }
    }
}

/// Full lossless structural report decoded from a Wen 4.0 module into native `daoli-kernel-v2` `"DGOAL\x02"`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wen4GoalReport {
    /// Root Track A `"DGOAL\x02"` goal frame bytes if the module declares at least one `立律曰`.
    pub goal_v2_bytes: Option<Vec<u8>>,
    /// Decoded root `GoalFrameV2`.
    pub goal_frame: Option<GoalFrameV2>,
    /// Every `(theorem_name, dgoal_v2_bytes)` pair in declaration order.
    pub all_goal_v2_bytes: Vec<(String, Vec<u8>)>,
    /// Every `(theorem_name, GoalFrameV2)` pair in declaration order.
    pub all_goal_frames: Vec<(String, GoalFrameV2)>,
    /// Deterministic universe assignment from `universe_head`.
    pub universe_header: UniverseHeader,
    /// Native 4-dimensional orthogonal `WallTaint` lattice.
    pub wall_taint: WallTaint,
    /// Track A / B / C classification and Lean 4 `0`-ax export gate.
    pub track_classification: SemanticTrackClassification,
    /// Track B Turing execution headers (`立运曰…乃止。`).
    pub exec_decls: Vec<ExecDeclHeader>,
    /// Track C chronicle / commentary / hearsay / stance / atlas nodes.
    pub chronicle_nodes: Vec<ChronicleNode>,
    /// Open anti-monotonically refined L1 operator precondition fibers (`PrecondHeader`).
    pub open_operators: Vec<OpenOperatorDecl>,
    /// First-class `喻` lax functor dual-ledger bridges registered in this module (`立喻曰`).
    pub yu_bridges: Vec<YuBridgeRecord>,
    /// Dependency modules (`引`) in exact deterministic topological load order.
    pub imported_modules: Vec<String>,
}

/// Decode a Wen 4.0 module into its full lossless native `daoli-kernel-v2` `Wen4GoalReport`.
pub fn decode_wen4_module(source: &str) -> Result<Wen4GoalReport, Wen4GoalError> {
    decode_wen4_module_with_resolver(source, &NoopModuleResolver)
}

/// Decode a Wen 4.0 module whose `引` imports are resolved by `resolver`; only the root module's
/// own theorems are emitted, after every dependency is compiled in topological load order.
pub fn decode_wen4_module_with_resolver(
    source: &str,
    resolver: &dyn ModuleResolver,
) -> Result<Wen4GoalReport, Wen4GoalError> {
    compiler::GoalCompiler::new()?.compile_source_with_resolver(source, resolver)
}

/// Replay the historical 归图 template against its source declarations. DGOAL alone
/// carries an opaque proposition id, which can stay identical when 验于 changes.
/// This checks the anchor and its witness. The written sentence remains unformalised.
pub fn verify_guitu_anchor(
    source: &str,
    resolver: &dyn ModuleResolver,
    name: &str,
    cert: &[u8],
    budget: &mut daoli_kernel_v2::KernelBudget,
) -> Result<daoli_kernel_v2::VerifiedCertV2, Wen4GoalError> {
    use daoli_kernel_v2::{dcert::verify_dcert_v2_against_goal_with, DeclKindV2, Term};

    let (report, bindings) = compiler::GoalCompiler::new()?.compile_for_replay(source, resolver)?;
    let mut goals = report.all_goal_frames.iter().filter(|(n, _)| n == name);
    let mismatch = |why| Wen4GoalError::new("E-CERT-ROOT-MISMATCH", why);
    let (Some((_, goal)), None) = (goals.next(), goals.next()) else {
        return Err(mismatch("missing or ambiguous theorem name"));
    };
    let Term::Const(prop, _) = &goal.expected_ty else {
        return Err(mismatch("not a 归图 proposition"));
    };
    verify_dcert_v2_against_goal_with(cert, goal, budget, |env, _| {
        let root = env
            .get(goal.root_id)
            .ok_or_else(|| mismatch("missing theorem"))?;
        let DeclKindV2::Theorem {
            proof: Term::Const(witness, _),
        } = &root.kind
        else {
            return Err(mismatch("not a direct 归图 witness"));
        };
        for id in [*prop, *witness] {
            let decl = bindings
                .source_env
                .get(id)
                .ok_or_else(|| mismatch("missing 归图 declaration"))?;
            if !matches!(decl.kind, DeclKindV2::HostAnalysisBridge { .. })
                || env.get(id) != Some(decl)
            {
                return Err(mismatch("归图 anchor differs from source"));
            }
        }
        Ok(())
    })
}

/// Encode the root Track A `立律曰` of a Wen 4.0 module into native `"DGOAL\x02"` bytes.
pub fn encode_wen4_goal_v2(source: &str) -> Result<Vec<u8>, Wen4GoalError> {
    let report = decode_wen4_module(source)?;
    report.goal_v2_bytes.ok_or_else(|| {
        Wen4GoalError::new(
            "E-CERT-ROOT-MISMATCH",
            "module contains no Track A 立律曰 goal declaration",
        )
    })
}

/// Encode every Track A `立律曰` in a Wen 4.0 module into `(theorem_name, dgoal_v2_bytes)`.
pub fn encode_all_wen4_goal_v2(source: &str) -> Result<Vec<(String, Vec<u8>)>, Wen4GoalError> {
    Ok(decode_wen4_module(source)?.all_goal_v2_bytes)
}
