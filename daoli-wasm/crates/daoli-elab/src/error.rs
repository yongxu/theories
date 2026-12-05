//! Machine-readable errors and wall verdicts for `daoli-elab`.

use alloc::string::String;
use daoli_kernel::KernelError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ElabError {
    /// Outside-wall honest stop: higher-order non-Miller unification is outside
    /// the decidable Miller pattern fragment and must delegate rather than guess.
    HigherOrderUnification(String),
    /// Independent `daoli-kernel` rejection (never bypassed by elaborator/tactics).
    Kernel(KernelError),
    Syntax { pos: usize, msg: String },
    UnknownIdent(String),
    DuplicateDecl(String),
    TypeMismatch(String),
    RoleMismatch(String),
    OccursCheck,
    UnifyScope(String),
    UnsolvedMeta(u32),
    UnsolvedGoals(usize),
    TacticFailed(String),
    DecideFailed(String),
    SubsingletonForbidden(String),
    TaintDrop(String),
    ReadImport(String),
    OfferInLogical(String),
    OfferLeanAnchor(String),
    PartialInLogical(String),
    MissingGoalRoot(String),
    UnknownCggHook(String),
    LimitExceeded(&'static str),
    /// `M5.3`: `引` import graph contains a cycle (`E-MODULE-CYCLE`).
    ModuleCycle(String),
    /// `M5.3`: `引` names a module absent from the supplied module map.
    UnknownModule(String),
    /// `M5.3`: cached `DCERT\x01` bytes, checksum, or content digest were tampered.
    CacheCorrupt(String),
    /// `M5.3`: bounded `类`/`例` instance search exceeded `MAX_INSTANCE_DEPTH`.
    InstanceDepth(String),
    /// `M5.3`: more than one `例` instance resolves the same `类` goal.
    InstanceAmbiguous(String),
    /// `M5.3`: no `例` instance resolves the `类` goal.
    InstanceNotFound(String),
    /// `M5.3`: `算` goal outside the decidable, kernel-reconstructible fragment,
    /// or refuted by a counter-model (honest stop, never a guess).
    UndecidableDelegate(String),
}

impl ElabError {
    pub fn verdict(&self) -> &'static str {
        match self {
            Self::HigherOrderUnification(_) | Self::UndecidableDelegate(_) => {
                "WALL_UNDECIDABLE_DELEGATE"
            }
            Self::InstanceDepth(_) => "WALL_INSTANCE_DEPTH",
            Self::InstanceAmbiguous(_) => "WALL_INSTANCE_AMBIGUOUS",
            _ => "REJECTED",
        }
    }

    pub fn code(&self) -> &'static str {
        match self {
            Self::HigherOrderUnification(_) => "E-ELAB-HIGHER-ORDER-UNIFICATION",
            Self::Kernel(k) => k.code(),
            Self::Syntax { .. } => "E-ELAB-SYNTAX",
            Self::UnknownIdent(_) => "E-ELAB-UNKNOWN-IDENT",
            Self::DuplicateDecl(_) => "E-ELAB-DUPLICATE-DECL",
            Self::TypeMismatch(_) => "E-ELAB-TYPE-MISMATCH",
            Self::RoleMismatch(_) => "E-ELAB-ROLE-MISMATCH",
            Self::OccursCheck => "E-ELAB-OCCURS-CHECK",
            Self::UnifyScope(_) => "E-ELAB-UNIFY-SCOPE",
            Self::UnsolvedMeta(_) => "E-ELAB-UNSOLVED-META",
            Self::UnsolvedGoals(_) => "E-ELAB-UNSOLVED-GOALS",
            Self::TacticFailed(_) => "E-ELAB-TACTIC",
            Self::DecideFailed(_) => "E-ELAB-DECIDE",
            Self::SubsingletonForbidden(_) => "E-KERNEL-SUBSINGLETON-ELIM",
            Self::TaintDrop(_) => "E-FW2-TAINT-DROP",
            Self::ReadImport(_) => "E-READ-IMPORT",
            Self::OfferInLogical(_) => "E-FW2-OFFER-LOGICAL",
            Self::OfferLeanAnchor(_) => "E-FW2-OFFER-LEAN-ANCHOR",
            Self::PartialInLogical(_) => "E-KERNEL-PARTIAL-LOGICAL",
            Self::MissingGoalRoot(_) => "E-CERT-ROOT-MISMATCH",
            Self::UnknownCggHook(_) => "E-CGG-HOOK-UNKNOWN",
            Self::LimitExceeded(code) => code,
            Self::ModuleCycle(_) => "E-MODULE-CYCLE",
            Self::UnknownModule(_) => "E-MODULE-UNKNOWN",
            Self::CacheCorrupt(_) => "E-CACHE-CORRUPT",
            Self::InstanceDepth(_) => "WALL_INSTANCE_DEPTH",
            Self::InstanceAmbiguous(_) => "WALL_INSTANCE_AMBIGUOUS",
            Self::InstanceNotFound(_) => "E-ELAB-INSTANCE-NOT-FOUND",
            Self::UndecidableDelegate(_) => "WALL_UNDECIDABLE_DELEGATE",
        }
    }

    pub fn detail(&self) -> String {
        use alloc::format;
        match self {
            Self::HigherOrderUnification(s) => s.clone(),
            Self::Kernel(k) => {
                let mut out = String::new();
                k.push_detail(&mut out);
                out
            }
            Self::Syntax { pos, msg } => format!("at byte {}: {}", pos, msg),
            Self::UnknownIdent(name) => format!("unknown identifier: {}", name),
            Self::DuplicateDecl(name) => format!("duplicate declaration: {}", name),
            Self::TypeMismatch(s) => s.clone(),
            Self::RoleMismatch(s) => s.clone(),
            Self::OccursCheck => String::from("metavariable occurs check failed"),
            Self::UnifyScope(s) => s.clone(),
            Self::UnsolvedMeta(id) => format!("unsolved metavariable ?m{}", id),
            Self::UnsolvedGoals(n) => format!("{} unsolved goal(s) remain", n),
            Self::TacticFailed(s) => s.clone(),
            Self::DecideFailed(s) => s.clone(),
            Self::SubsingletonForbidden(s) => s.clone(),
            Self::TaintDrop(s) => s.clone(),
            Self::ReadImport(s) => s.clone(),
            Self::OfferInLogical(s) => s.clone(),
            Self::OfferLeanAnchor(s) => s.clone(),
            Self::PartialInLogical(s) => s.clone(),
            Self::MissingGoalRoot(s) => s.clone(),
            Self::UnknownCggHook(s) => s.clone(),
            Self::LimitExceeded(code) => String::from(*code),
            Self::ModuleCycle(s)
            | Self::UnknownModule(s)
            | Self::CacheCorrupt(s)
            | Self::InstanceDepth(s)
            | Self::InstanceAmbiguous(s)
            | Self::InstanceNotFound(s)
            | Self::UndecidableDelegate(s) => s.clone(),
        }
    }
}

impl From<KernelError> for ElabError {
    fn from(e: KernelError) -> Self {
        Self::Kernel(e)
    }
}
