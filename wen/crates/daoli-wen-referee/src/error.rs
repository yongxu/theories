//! Why the referee refused.

use core::fmt;

use daoli_kernel_v2::{ConstId, KernelErrorV2};
use daoli_wen_ti::{FaceId, Import, ImportIdx, ItemIdx, LawId, Local, Wall};

use alloc::string::String;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefereeError {
    /// No target was given.
    EmptyTargets,
    /// A target or a transitive dependency is not in the source.
    MissingFace(FaceId),
    /// The unit was admitted under another law than `WenLiLaw`.
    LawMismatch { face: FaceId, found: LawId },
    /// An item's wall is not pure 理 (`验 愿 闻 运 归` all refused).
    NotPureLi { face: FaceId, item: ItemIdx, wall: Wall },
    /// An item has no body (立).
    PositedBody { face: FaceId, item: ItemIdx },
    /// A `Xing::Fix` node (运 recursion) occurs in the unit.
    FixForbidden { face: FaceId, local: Local },
    /// A node, item signature or body names a node that is not strictly earlier.
    NodeOutOfRange { face: FaceId, local: Local },
    ImportOutOfRange { face: FaceId, import: ImportIdx },
    /// An import names an item that was not linearized.
    UnresolvedImport { face: FaceId, import: Import },
    /// An import names an `In` item of another unit.
    ImportOfInItem { face: FaceId, import: Import },
    /// `ItemRef`/`ItemCtor`/`ItemRec` to the current or a later item.
    ForwardItemRef { face: FaceId, item: ItemIdx, target: ItemIdx },
    ItemOutOfRange { face: FaceId, item: ItemIdx },
    /// A constructor or recursor of an item that is not an inductive.
    NotAnInductiveTarget { face: FaceId, item: ItemIdx, target_face: FaceId, target_item: ItemIdx },
    /// A constructor or recursor of a hidden inductive.
    HiddenInductiveTarget { face: FaceId, item: ItemIdx, target_face: FaceId, target_item: ItemIdx },
    CtorOutOfRange { face: FaceId, item: ItemIdx, ctor_idx: u16, count: usize },
    /// `Xing::Ind` somewhere other than an item body's root.
    IndNotAtRoot { face: FaceId, item: ItemIdx },
    /// `Xing::SelfInd` outside a constructor type.
    SelfIndEscape { face: FaceId, item: ItemIdx },
    LevelTooDeep { face: FaceId, item: ItemIdx },
    TermTooDeep { face: FaceId, item: ItemIdx, depth: u32 },
    TermTooLarge { face: FaceId, item: ItemIdx, size: u64 },
    /// The whole linearization exceeds [`crate::Limits::max_total_size`].
    CertTooLarge { size: u64 },
    TooManyUnits { limit: usize },
    TooManyConsts { limit: u32 },
    DependencyCycle(FaceId),
    /// A requested symbol is not a usable Lean 4 identifier.
    InvalidName(String),
    /// Two declarations would get the same Lean 4 identifier.
    DuplicateName(String),
    TargetItemMissing { face: FaceId, item: ItemIdx },
    /// A goal can only be read from an `Out` item's face signature.
    TargetNotOut { face: FaceId, item: ItemIdx },
    /// The face signature reaches outside the face band.
    GoalOutsideFace { face: FaceId, item: ItemIdx },
    /// The kernel verified a different root than asked.
    RootMismatch { expected: ConstId, got: ConstId },
    /// The verified root is not pure `理 [S1]` or rests on host analysis.
    ImpureRoot { id: ConstId },
    /// A verified declaration's type differs from the face goal or item signature.
    SignatureMismatch { id: ConstId },
    /// The frozen kernel refused.
    Kernel(KernelErrorV2),
    /// The exported Lean text failed the zero-axiom gate.
    ExportRejected(&'static str),
    /// A referee invariant broke (never expected).
    Internal(&'static str),
}

impl From<KernelErrorV2> for RefereeError {
    fn from(e: KernelErrorV2) -> Self {
        RefereeError::Kernel(e)
    }
}

impl fmt::Display for RefereeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}
