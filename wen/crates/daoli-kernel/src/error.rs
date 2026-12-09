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
    /// Write the structured ABI diagnostic without linking the formatting machinery.
    pub fn push_detail(&self, out: &mut alloc::string::String) {
        use crate::decimal::push_decimal;
        match self {
            Self::LevelCycle => out.push_str("LevelCycle"),
            Self::LevelParamOutOfScope { param, scope } => {
                out.push_str("LevelParamOutOfScope { param: ");
                push_decimal(out, *param as u64);
                out.push_str(", scope: ");
                push_decimal(out, *scope as u64);
                out.push_str(" }");
            }
            Self::LevelArityMismatch { expected, got } => {
                out.push_str("LevelArityMismatch { expected: ");
                push_decimal(out, *expected as u64);
                out.push_str(", got: ");
                push_decimal(out, *got as u64);
                out.push_str(" }");
            }
            Self::LevelOverflow => out.push_str("LevelOverflow"),
            Self::TaintDrop => out.push_str("TaintDrop"),
            Self::ReadImport => out.push_str("ReadImport"),
            Self::OfferInLogicalEnv => out.push_str("OfferInLogicalEnv"),
            Self::OfferLeanAnchor => out.push_str("OfferLeanAnchor"),
            Self::EffVarOutOfScope { var, scope } => {
                out.push_str("EffVarOutOfScope { var: ");
                push_decimal(out, *var as u64);
                out.push_str(", scope: ");
                push_decimal(out, *scope as u64);
                out.push_str(" }");
            }
            Self::EffArityMismatch { expected, got } => {
                out.push_str("EffArityMismatch { expected: ");
                push_decimal(out, *expected as u64);
                out.push_str(", got: ");
                push_decimal(out, *got as u64);
                out.push_str(" }");
            }
            Self::InvalidStratumUpgrade => out.push_str("InvalidStratumUpgrade"),
            Self::PartialInLogicalEnv => out.push_str("PartialInLogicalEnv"),
            Self::NonStrictlyPositive => out.push_str("NonStrictlyPositive"),
            Self::UnsupportedMutualOrNested => out.push_str("UnsupportedMutualOrNested"),
            Self::SubsingletonElimForbidden => out.push_str("SubsingletonElimForbidden"),
            Self::InvalidInductiveHead => out.push_str("InvalidInductiveHead"),
            Self::InvalidUniformParam => out.push_str("InvalidUniformParam"),
            Self::InductiveNotSort => out.push_str("InductiveNotSort"),
            Self::InvalidConstructorType => out.push_str("InvalidConstructorType"),
            Self::InvalidRecursorApplication => out.push_str("InvalidRecursorApplication"),
            Self::UnboundVar { index, ctx_len } => {
                out.push_str("UnboundVar { index: ");
                push_decimal(out, *index as u64);
                out.push_str(", ctx_len: ");
                push_decimal(out, *ctx_len as u64);
                out.push_str(" }");
            }
            Self::UnknownConst { id } => {
                out.push_str("UnknownConst { id: ");
                push_decimal(out, *id as u64);
                out.push_str(" }");
            }
            Self::DuplicateConstId { id } => {
                out.push_str("DuplicateConstId { id: ");
                push_decimal(out, *id as u64);
                out.push_str(" }");
            }
            Self::ForwardConstRef { caller, target } => {
                out.push_str("ForwardConstRef { caller: ");
                push_decimal(out, *caller as u64);
                out.push_str(", target: ");
                push_decimal(out, *target as u64);
                out.push_str(" }");
            }
            Self::NotAFunction => out.push_str("NotAFunction"),
            Self::NotASort => out.push_str("NotASort"),
            Self::TypeMismatch => out.push_str("TypeMismatch"),
            Self::RoleMismatch => out.push_str("RoleMismatch"),
            Self::DomEffMismatch => out.push_str("DomEffMismatch"),
            Self::CaptureEffMismatch => out.push_str("CaptureEffMismatch"),
            Self::InvalidLetType => out.push_str("InvalidLetType"),
            Self::ProofIrrelevanceTypeMismatch => out.push_str("ProofIrrelevanceTypeMismatch"),
            Self::LimitSteps => out.push_str("LimitSteps"),
            Self::LimitLevelBranch => out.push_str("LimitLevelBranch"),
            Self::LimitTraversal => out.push_str("LimitTraversal"),
            Self::LimitMemoryBudget => out.push_str("LimitMemoryBudget"),
            Self::LimitDepth => out.push_str("LimitDepth"),
            Self::CertBadMagic => out.push_str("CertBadMagic"),
            Self::CertBadVersion { got } => {
                out.push_str("CertBadVersion { got: ");
                push_decimal(out, *got as u64);
                out.push_str(" }");
            }
            Self::CertBadChecksum => out.push_str("CertBadChecksum"),
            Self::CertTrailingBytes { extra } => {
                out.push_str("CertTrailingBytes { extra: ");
                push_decimal(out, *extra as u64);
                out.push_str(" }");
            }
            Self::CertTruncated => out.push_str("CertTruncated"),
            Self::CertInvalidTag { tag } => {
                out.push_str("CertInvalidTag { tag: ");
                push_decimal(out, *tag as u64);
                out.push_str(" }");
            }
            Self::CertInvalidUtf8 => out.push_str("CertInvalidUtf8"),
            Self::CertRootGoalMismatch => out.push_str("CertRootGoalMismatch"),
            Self::CertMissingRoot { root_id } => {
                out.push_str("CertMissingRoot { root_id: ");
                push_decimal(out, *root_id as u64);
                out.push_str(" }");
            }
        }
    }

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
