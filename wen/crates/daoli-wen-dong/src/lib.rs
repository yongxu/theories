//! `daoli-wen-dong` — 懂 · 辨认 · 说: understanding, recognition and speaking
//! over the native stack (`daoli-wen-ti` 体, `daoli-wen-li` 理).
//!
//! One object, three readings (`docs/design/wen-unification/ONE-WEN.zh.md`):
//! `境 Γ ⊢ 路 p : 结论 C`. The law decides 证. This crate derives the other two
//! readings from terms the law has already checked:
//!
//! * [`telescope`] splits an item's signature into its 境 (ordered, typed,
//!   dependent entries) and its conclusion;
//! * [`usage`] (重建境) reads which entries a proof body really cites, and where;
//! * [`shift`] (移境) drops an entry and reports what breaks, as typed holes and
//!   as a weaker law the law itself checks;
//! * [`recognize`] (辨认) matches a law's 境 against a given context, in whole
//!   or in part, and states what is still missing as a checked residual law;
//! * [`situation`] (处境) asks a law about posits in the store: the answer
//!   over the posits (定) or the residual law (未), the exact posits an
//!   answer stands on, and the closed conditional law they abstract to;
//! * [`proofs`] keeps several checked proofs of one face apart: each reading
//!   names the root it read;
//! * [`speak`] (说) runs recognition over every law of a store and returns
//!   candidates and frontiers, never a winner.
//!
//! **Nothing here is trusted and nothing is stored.** Every analysis works in a
//! [`pool::Pool`], a transient hash-consed arena into which checked nodes are
//! grafted; there is no second tree beside the store. Every answer is a
//! [`verdict::Verdict`]: 定, 缺 and 悖 carry a [`verdict::Witness`], a sealed
//! unit that [`verdict::Witness::recheck`] puts before `WenLiLaw` through the
//! store's own gates inside a scoped rehearsal (`Store::lin`), so the corpus is
//! never mutated; 未 carries its obligations. No answer is a bare boolean.
//!
//! Questions to the law that are not admissions (the type of a subterm in its
//! local context, convertibility of two terms) go through [`ask`], a thin layer
//! over `daoli_wen_li::probe`: the law's own evaluator answers, and the answer
//! is only ever a hint for building a witness.
//!
//! `no_std`, no `unsafe`, no floats; every recursive walk is bounded by
//! [`MAX_DEPTH`], and every rewriting walk and every question to the law
//! charges [`daoli_wen_ti::Fuel`].
//!
//! The design, what was built and what is not, and the pinned expected
//! results are in `DESIGN.md` beside this crate's manifest; `README.md`
//! says how to run the tests.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ablate;
pub mod ask;
pub mod audit_exec;
pub mod pool;
pub mod probe_split;
pub mod proofs;
pub mod recognize;
pub mod shift;
pub mod situation;
pub mod speak;
pub mod telescope;
pub mod usage;
pub mod verdict;

use daoli_wen_li::{LiError, WenLiLaw, Xing};
use daoli_wen_ti::{BudgetExhausted, FaceId, ItemIdx, Store, StoreView, TiError};

pub use ablate::{
    ablate_all_entries, certify_ablation_bei, plan_ablation, plan_ablation_with, AblationPlan,
    AblationStatus,
};
pub use pool::{Draft, DraftBody, Home, Pool, Shape, Sub, Tm};
pub use probe_split::{
    certify_fiber_split_que, compare_history_vs_memoryless, evaluate_deadline,
    extract_coarsest_probe, extract_probe_frontier, obs_fiber, select_with_yuan_stance,
    step_belief, three_layer_frontier, wall_purity_rank, BeliefState, BeliefTransition,
    CoarseProbe, DeadlineAlert, DeadlineSpec, FrontierEntry, HistoryVsMemoryless,
    ProbeFrontier, SelectedByStance, StanceError, StancePreference, WorldTrace, YuanStance,
};
pub use recognize::{Context, ContextEntry, Limits, MatchRule, Recognition, Report, Sigma};
pub use proofs::{AnswerEvidence, Conjunct, Evidence, EvidenceError, Parts, Proofs, Shared};
pub use shift::{
    drop_entry, drop_entry_inlining, drop_entry_with_options, dropped_claim, inline_same_unit_in,
    DropClass, Hole, ShiftOptions, Shifted,
};
pub use situation::{Answer, Posit, Situation, Support};
pub use speak::{Candidate, Spoken};
pub use telescope::{telescope, Entry, EntryKind, Split, Telescope};
pub use usage::{Citation, EntryUse, Frame, Path, Site, Usage};
pub use verdict::{
    attest_bei, attest_ding, attest_que, attest_yu, is_falsum, seal_checked, Checked, Claim, Floor,
    Obligation, Refusal, Residue, ShapeError, Source, Verdict, Witness,
};

/// The store every analysis reads: `Xing` units under `WenLiLaw`.
pub type WenStore = Store<Xing, WenLiLaw>;

/// A read-only view of that store.
pub type View<'a> = StoreView<'a, Xing>;

/// The `format_version` derived units are sealed with (the skin's own value;
/// a test holds the two equal).
pub const FORMAT_VERSION: u32 = 1;

/// Bound on nested steps of any term walk in this crate.
pub const MAX_DEPTH: u32 = 512;

/// One item of a committed unit, named by the unit's face.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ItemAt {
    pub face: FaceId,
    pub item: ItemIdx,
}

impl ItemAt {
    pub const fn new(face: FaceId, item: ItemIdx) -> Self {
        Self { face, item }
    }
}

/// Why an analysis could not go on. Not a verdict: a verdict is about the
/// question asked, an error is about the analysis itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DongError {
    Budget(BudgetExhausted),
    /// A term nested deeper than [`MAX_DEPTH`].
    TooDeep,
    /// More nodes, imports or variables than the index types can hold.
    Capacity,
    /// The unit or the item is not in the store.
    UnknownItem(ItemAt),
    NodeOutOfRange,
    /// A foreign node array whose children do not come before their parents.
    NotTopological,
    /// A same-unit reference (`ItemRef`, `ItemCtor`, `ItemRec`) met where no
    /// home unit was given.
    UnitRelative,
    /// A same-unit reference to an `In` item: a derived unit cannot import it.
    InteriorItem(ItemAt),
    /// `Ind` or `SelfInd`: a declaration node, not a term.
    NotATerm,
    /// A free variable with no image under a rebinding (it would escape).
    Escapes { var: u16 },
    /// A closed term was needed; `free_bound` is one more than its largest
    /// free index.
    Open { free_bound: u16 },
    /// `Split::At(asked)` on a signature with fewer leading Π binders.
    SplitBeyond { asked: usize, available: usize },
    /// An entry index past the end of a telescope of `len` entries.
    NoSuchEntry { entry: usize, len: usize },
    /// The item is posited: it has no body to read.
    Posited(ItemAt),
    /// The membrane refused to seal a derived unit.
    Seal(TiError),
    /// The law's evaluator answered a probe with an error.
    Law(LiError),
    /// A type's type did not read back as a sort.
    NotASort,
    /// The item is not an empty inductive proposition.
    NotFalsum(ItemAt),
    /// The law refused a witness this crate built for itself.
    Refused(Refusal),
    /// Not a posit: unknown, interior, with a body, under `理`, or with
    /// universe parameters (a situation holds monomorphic posits only).
    NotAPosit(ItemAt),
    /// A posit given twice to one situation.
    PositRepeated(ItemAt),
    /// A posit whose type cites a posit that does not come before it.
    PositOrder(ItemAt),
    /// A stage that is designed (see `DESIGN.md`) and not built yet.
    NotYet(&'static str),
}

impl From<BudgetExhausted> for DongError {
    fn from(b: BudgetExhausted) -> Self {
        DongError::Budget(b)
    }
}

impl From<TiError> for DongError {
    fn from(e: TiError) -> Self {
        DongError::Seal(e)
    }
}

impl From<LiError> for DongError {
    fn from(e: LiError) -> Self {
        match e {
            LiError::Budget(b) => DongError::Budget(b),
            other => DongError::Law(other),
        }
    }
}

impl core::fmt::Display for DongError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self, f)
    }
}
