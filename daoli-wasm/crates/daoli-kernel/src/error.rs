//! Machine-readable kernel errors matching DESIGN.md v2.0.

use core::fmt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelError {
    // Universe level errors (K-ATK-1)
    LevelCycle,
    LevelParamOutOfScope { param: u32, scope: u32 },
    LevelArityMismatch { expected: usize, got: usize },
    LevelOverflow,

    // Firewall 2 & Taint lattice errors (K-ATK-5, K-ATK-6, K-ATK-7, K-ATK-8)
    TaintDrop,
    ReadImport,
    OfferInLogicalEnv,
    OfferLeanAnchor,
    EffVarOutOfScope { var: u32, scope: u32 },
    EffArityMismatch { expected: usize, got: usize },
    InvalidStratumUpgrade,

    // Totality / partial isolation errors (K-ATK-4)
    PartialInLogicalEnv,

    // Inductive & subsingleton errors (K-ATK-2, K-ATK-3)
    NonStrictlyPositive,
    UnsupportedMutualOrNested,
    SubsingletonElimForbidden,
    InvalidInductiveHead,
    InvalidUniformParam,
    InductiveNotSort,
    InvalidConstructorType,
    InvalidRecursorApplication,

    // Core type-checking & environment errors
    UnboundVar { index: u32, ctx_len: usize },
    UnknownConst { id: u32 },
    DuplicateConstId { id: u32 },
    ForwardConstRef { caller: u32, target: u32 },
    NotAFunction,
    NotASort,
    TypeMismatch,
    RoleMismatch,
    DomEffMismatch,
    CaptureEffMismatch,
    InvalidLetType,
    ProofIrrelevanceTypeMismatch,

    // Shared resource budget errors (K-ATK-10)
    LimitSteps,
    LimitLevelBranch,
    LimitTraversal,
    LimitMemoryBudget,
    LimitDepth,

    // Certificate (.dcert) errors (K-ATK-11)
    CertBadMagic,
    CertBadVersion { got: u32 },
    CertBadChecksum,
    CertTrailingBytes { extra: usize },
    CertTruncated,
    CertInvalidTag { tag: u8 },
    CertInvalidUtf8,
    CertRootGoalMismatch,
    CertMissingRoot { root_id: u32 },
}

impl KernelError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::LevelCycle => "E-KERNEL-LEVEL-CYCLE",
            Self::LevelParamOutOfScope { .. } => "E-KERNEL-LEVEL-SCOPE",
            Self::LevelArityMismatch { .. } => "E-KERNEL-LEVEL-ARITY",
            Self::LevelOverflow => "E-LIMIT:LEVEL_OVERFLOW",
            Self::TaintDrop => "E-FW2-TAINT-DROP",
            Self::ReadImport => "E-READ-IMPORT",
            Self::OfferInLogicalEnv => "E-FW2-OFFER-LOGICAL",
            Self::OfferLeanAnchor => "E-FW2-OFFER-LEAN-ANCHOR",
            Self::EffVarOutOfScope { .. } => "E-KERNEL-EFF-SCOPE",
            Self::EffArityMismatch { .. } => "E-KERNEL-EFF-ARITY",
            Self::InvalidStratumUpgrade => "E-FW2-STRATUM-UPGRADE",
            Self::PartialInLogicalEnv => "E-KERNEL-PARTIAL-LOGICAL",
            Self::NonStrictlyPositive => "E-KERNEL-NON-POSITIVE",
            Self::UnsupportedMutualOrNested => "E-KERNEL-UNSUPPORTED-MUTUAL-NESTED",
            Self::SubsingletonElimForbidden => "E-KERNEL-SUBSINGLETON-ELIM",
            Self::InvalidInductiveHead => "E-KERNEL-IND-HEAD",
            Self::InvalidUniformParam => "E-KERNEL-IND-UNIFORM-PARAM",
            Self::InductiveNotSort => "E-KERNEL-IND-SORT",
            Self::InvalidConstructorType => "E-KERNEL-CTOR-TYPE",
            Self::InvalidRecursorApplication => "E-KERNEL-REC-APP",
            Self::UnboundVar { .. } => "E-KERNEL-UNBOUND-VAR",
            Self::UnknownConst { .. } => "E-KERNEL-UNKNOWN-CONST",
            Self::DuplicateConstId { .. } => "E-KERNEL-DUPLICATE-CONST",
            Self::ForwardConstRef { .. } => "E-KERNEL-FORWARD-REF",
            Self::NotAFunction => "E-KERNEL-NOT-FN",
            Self::NotASort => "E-KERNEL-NOT-SORT",
            Self::TypeMismatch => "E-KERNEL-TYPE-MISMATCH",
            Self::RoleMismatch => "E-KERNEL-ROLE-MISMATCH",
            Self::DomEffMismatch => "E-KERNEL-DOM-EFF-MISMATCH",
            Self::CaptureEffMismatch => "E-KERNEL-CAPTURE-EFF-MISMATCH",
            Self::InvalidLetType => "E-KERNEL-LET-TYPE",
            Self::ProofIrrelevanceTypeMismatch => "E-KERNEL-PROOF-IRREL",
            Self::LimitSteps => "E-LIMIT:STEPS",
            Self::LimitLevelBranch => "E-LIMIT:LEVEL_BRANCH",
            Self::LimitTraversal => "E-LIMIT:TRAVERSAL",
            Self::LimitMemoryBudget => "E-LIMIT:MEMORY_BUDGET",
            Self::LimitDepth => "E-LIMIT:DEPTH",
            Self::CertBadMagic => "E-CERT-BAD-MAGIC",
            Self::CertBadVersion { .. } => "E-CERT-BAD-VERSION",
            Self::CertBadChecksum => "E-CERT-BAD-CHECKSUM",
            Self::CertTrailingBytes { .. } => "E-CERT-TRAILING-BYTES",
            Self::CertTruncated => "E-CERT-TRUNCATED",
            Self::CertInvalidTag { .. } => "E-CERT-INVALID-TAG",
            Self::CertInvalidUtf8 => "E-CERT-INVALID-UTF8",
            Self::CertRootGoalMismatch => "E-CERT-ROOT-MISMATCH",
            Self::CertMissingRoot { .. } => "E-CERT-MISSING-ROOT",
        }
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({:?})", self.code(), self)
    }
}
