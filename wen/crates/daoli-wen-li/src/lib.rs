//! `daoli-wen-li` — Wen Layer 1 pluggable judgment law (理).
//!
//! A dependent type theory with universe polymorphism (`imax`, impredicative
//! `Prop`), inductive families with synthesized recursors, `let`, and a
//! 运-walled fixpoint, plugged into the logic-blind `daoli-wen-ti` membrane as
//! [`WenLiLaw`]. Terms are [`Xing`] nodes; names are positions only.
//!
//! **Conversion** is exactly `β + ζ + δ + ι + Π-η` (no Σ-η, no proof
//! irrelevance, no cumulativity), the relation of `daoli-kernel-v2`, decided by
//! normalisation by evaluation: values use de Bruijn *levels*, closures carry
//! their environment, so nothing is ever shifted or substituted. δ unfolds only
//! `Body::Shown` items; `Hidden` and `Posited` bodies stay opaque. `Fix` never
//! unfolds.
//!
//! **Inductives** are admitted the Lean 4 way: Π-telescope arity ending in a
//! sort, constructors returning `SelfInd params indices` with the declared
//! parameters, strict positivity with uniform parameters, field universes
//! bounded unless the type is in `Prop`, and large elimination out of `Prop`
//! only for subsingletons (≤ 1 constructor, where every non-`Prop` field
//! appears literally as a return index variable, e.g. `Acc.intro`; unindexed
//! non-`Prop` fields such as `Exists.intro`'s witness still block large
//! elimination). The synthesized recursor type is itself re-checked to be a
//! type.
//!
//! Every step charges [`daoli_wen_ti::Fuel`]; native recursion is bounded by
//! [`MAX_DEPTH`] nested steps, so a `wasm32` host cannot be driven into stack
//! exhaustion by an admitted or rejected unit. `no_std`, no `unsafe`, no floats.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

/// Run `$e` one nesting level deeper (charges one step, bounds the depth).
macro_rules! nest {
    ($s:ident, $e:expr) => {{
        $s.enter()?;
        let r = $e;
        $s.depth -= 1;
        r
    }};
}

mod check;
mod inductive;
mod law;
pub mod level;
mod nbe;
pub mod probe;
pub mod xing;

pub use law::{Rejection, WenLiLaw, LAW_TAG};
pub use level::Level;
pub use nbe::MAX_DEPTH;
pub use xing::Xing;

use daoli_wen_ti::{BudgetExhausted, ItemIdx};

/// Why the law refused a unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiError {
    Budget(BudgetExhausted),
    /// More than [`MAX_DEPTH`] nested evaluation/checking steps.
    DepthExceeded,
    LevelTooDeep,
    LevelParamOutOfRange { param: u16, bound: usize },
    LevelArity { expected: usize, found: usize },
    UnboundVar(u16),
    NodeOutOfRange,
    ImportOutOfRange,
    ItemOutOfRange,
    UnknownFace,
    /// An `ItemRef`/`ItemCtor`/`ItemRec` to the current or a later item.
    ForwardItemRef { target: ItemIdx },
    /// A face node names an `In` item of its own unit.
    FaceRefersInterior { target: ItemIdx },
    /// A committed unit's interior (an `In` item, a hidden body) was asked for.
    InteriorAccess,
    SelfIndEscape,
    IndNotAtRoot,
    NotAnInductive,
    /// Constructors and recursors of a `Hidden` inductive are not exposed.
    HiddenInductive,
    CtorOutOfRange { ctor_idx: u16, count: usize },
    NotASort,
    NotAFunction,
    TypeMismatch,
    BadArity,
    BadCtor { ctor: usize },
    CtorParamMismatch { ctor: usize, param: usize },
    CtorUniverse { ctor: usize, field: usize },
    BadCtorReturn,
    NonPositive { ctor: usize, field: usize },
    FixOutsideYun,
    FixInHiddenLv,
    PositedUnderLi,
    /// A `Role::Lv` item whose signature is not a proposition.
    LvNotProp,
    ScratchOverflow,
}
