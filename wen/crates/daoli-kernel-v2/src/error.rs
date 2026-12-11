//! Structured error types and canonical diagnostic codes for `daoli-kernel-v2`.

use alloc::string::String;
use core::fmt;

use crate::taint::WallTaint;
use crate::term::ConstId;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelErrorV2 {
    // --- Four-wall, totality, and Wall-4 stratification iron gates ---
    TotalityLeak { caller: ConstId, target: ConstId },
    ReadImport { caller: ConstId, target: ConstId },
    Fw2Smuggle { caller: ConstId, target: ConstId },
    Fw2TaintDrop { declared: WallTaint, inferred: WallTaint },
    Wall4Strata { meta_stratum: u32, target_stratum: u32 },
    InvalidRankProof { decl_id: ConstId, reason: String },
    ExportTaintedDecl { id: ConstId, taint: WallTaint },
    ExportHostAxioms { id: ConstId, host_anchor: String },
    /// A constant declared under pure `理 [S1]` with a type and no inhabitant (a posit):
    /// an `AnalogyBridge` for which no value of its type could be constructed and checked.
    PositUnderLi { id: ConstId, name: String },

    // --- Cross-stage dimension expansion (`开维`) gates ---
    InvalidStageOpen { decl_id: ConstId, reason: String },
    StageOpenNoBlindspot { decl_id: ConstId, reason: String },
    StageGluingObstruction { decl_id: ConstId, reason: String },

    // --- Open precondition fiber header gates ---
    PrecondRefineWeaken { decl_id: ConstId, parent_id: ConstId },
    CertPrecondMismatch { root_id: ConstId },

    // --- First-class `喻` lax functor boundary gate (`喻逾其界`) ---
    YuBeyondBound { yu_name: String, dim: String },

    // --- Certificate & goal frame integrity gates ---
    CertBadMagic,
    CertUnsupportedVersion { version: u32 },
    CertBadChecksum,
    CertTrailingBytes { remaining: usize },
    CertUnexpectedEof,
    CertInvalidTag { tag: u8 },
    CertInvalidUtf8,
    CertMissingRoot { root_id: ConstId },
    CertRootMismatch { expected_root: ConstId, got_root: ConstId },

    // --- Core μCIC typechecking & inductive gates ---
    UnknownConst { id: ConstId },
    DuplicateConst { id: ConstId },
    ForwardConstRef { caller: ConstId, target: ConstId },
    UnboundVar { index: u32, ctx_len: usize },
    LevelParamOutOfScope { param: u32, scope: u32 },
    LevelArityMismatch { expected: usize, got: usize },
    LevelConstraintCycle,
    TypeMismatch { detail: String },
    NotAFunction,
    NotASort,
    NonPositiveInductive { ind_id: ConstId, ctor_id: ConstId },
    /// An occurrence of the family whose parameter arguments are not exactly the
    /// constructor's own parameter variables in order, or whose level arguments are not
    /// exactly the family's own level parameters in order (SPEC-0 rule 3.4).
    NonUniformInductive { ind_id: ConstId, ctor_id: ConstId, detail: String },
    /// A constructor type that is not a literal Π-telescope ending in a literal
    /// application of the family (SPEC-0 rule 3.2): nothing is reduced while reading it.
    CtorNotLiteral { id: ConstId, detail: String },
    LargeElimForbidden { ind_id: ConstId },
    InvalidInductive { id: ConstId, detail: String },
    InvalidCtor { id: ConstId, detail: String },

    // --- Iterative safety guard ---
    BudgetStepsExceeded,
    BudgetTraversalsExceeded,
    BudgetDepthExceeded,
    BudgetLevelBranchesExceeded,
}

impl KernelErrorV2 {
    /// Canonical diagnostic code used across tests, verifiers, and Wen 4.0 tools.
    pub fn code(&self) -> &'static str {
        match self {
            Self::TotalityLeak { .. } => "E-TOTALITY-LEAK",
            Self::ReadImport { .. } => "E-READ-IMPORT",
            Self::Fw2Smuggle { .. } => "E-FW2-SMUGGLE",
            Self::Fw2TaintDrop { .. } => "E-FW2-TAINT-DROP",
            Self::Wall4Strata { .. } => "E-WALL4-STRATA",
            Self::InvalidRankProof { .. } => "E-RANK-PROOF-INVALID",
            Self::ExportTaintedDecl { .. } => "E-EXPORT-TAINTED",
            Self::InvalidStageOpen { .. } => "E-STAGE-OPEN-INVALID",
            Self::StageOpenNoBlindspot { .. } => "E-STAGE-NO-BLINDSPOT",
            Self::StageGluingObstruction { .. } => "E-STAGE-GLUING-OBSTRUCTION",
            Self::ExportHostAxioms { .. } => "E-EXPORT-HOST-AXIOMS",
            Self::PositUnderLi { .. } => "E-POSIT-UNDER-LI",
            Self::PrecondRefineWeaken { .. } => "E-PRECOND-REFINE-WEAKEN",
            Self::CertPrecondMismatch { .. } => "E-CERT-PRECOND-MISMATCH",
            Self::YuBeyondBound { .. } => "E-YU-BEYOND-BOUND",
            Self::CertBadMagic => "E-CERT-BAD-MAGIC",
            Self::CertUnsupportedVersion { .. } => "E-CERT-UNSUPPORTED-VERSION",
            Self::CertBadChecksum => "E-CERT-BAD-CHECKSUM",
            Self::CertTrailingBytes { .. } => "E-CERT-TRAILING-BYTES",
            Self::CertUnexpectedEof => "E-CERT-UNEXPECTED-EOF",
            Self::CertInvalidTag { .. } => "E-CERT-INVALID-TAG",
            Self::CertInvalidUtf8 => "E-CERT-INVALID-UTF8",
            Self::CertMissingRoot { .. } => "E-CERT-MISSING-ROOT",
            Self::CertRootMismatch { .. } => "E-CERT-ROOT-MISMATCH",
            Self::UnknownConst { .. } => "E-UNKNOWN-CONST",
            Self::DuplicateConst { .. } => "E-DUPLICATE-CONST",
            Self::ForwardConstRef { .. } => "E-FORWARD-CONST-REF",
            Self::UnboundVar { .. } => "E-UNBOUND-VAR",
            Self::LevelParamOutOfScope { .. } => "E-LEVEL-PARAM-OUT-OF-SCOPE",
            Self::LevelArityMismatch { .. } => "E-LEVEL-ARITY-MISMATCH",
            Self::LevelConstraintCycle => "E-LEVEL-CONSTRAINT-CYCLE",
            Self::TypeMismatch { .. } => "E-TYPE-MISMATCH",
            Self::NotAFunction => "E-NOT-A-FUNCTION",
            Self::NotASort => "E-NOT-A-SORT",
            Self::NonPositiveInductive { .. } => "E-NON-POSITIVE-INDUCTIVE",
            Self::NonUniformInductive { .. } => "E-NON-UNIFORM-INDUCTIVE",
            Self::CtorNotLiteral { .. } => "E-CTOR-NOT-LITERAL",
            Self::LargeElimForbidden { .. } => "E-LARGE-ELIM-FORBIDDEN",
            Self::InvalidInductive { .. } => "E-INVALID-INDUCTIVE",
            Self::InvalidCtor { .. } => "E-INVALID-CTOR",
            Self::BudgetStepsExceeded => "E-LIMIT-STEPS",
            Self::BudgetTraversalsExceeded => "E-LIMIT-TRAVERSALS",
            Self::BudgetDepthExceeded => "E-LIMIT-DEPTH",
            Self::BudgetLevelBranchesExceeded => "E-LIMIT-LEVEL-BRANCHES",
        }
    }
}

impl fmt::Display for KernelErrorV2 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PositUnderLi { id, name } => write!(
                f,
                "{}: AnalogyBridge `{}` (id {}) is declared pure 理 [S1] but no inhabitant of its type was constructed; a posit is refused under pure 理",
                self.code(),
                name,
                id
            ),
            _ => write!(f, "{}", self.code()),
        }
    }
}
