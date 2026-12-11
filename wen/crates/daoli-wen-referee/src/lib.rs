//! `daoli-wen-referee` — the independent referee bridge (证).
//!
//! A committed `daoli-wen-li` unit (`字`, [`Zi`](daoli_wen_ti::Zi)) was admitted
//! by one checker, [`WenLiLaw`](daoli_wen_li::WenLiLaw). This crate hands the
//! same content to a second, independently written checker, the frozen
//! `daoli-kernel-v2`, and to Lean 4:
//!
//! 1. [`linearize`] walks the transitive import cone of the targets in strict
//!    topological order (dependencies first) and turns **every** item `0 .. n`
//!    of every unit — `Out` and `In`, shown and hidden — into a
//!    [`DeclInputV2`](daoli_kernel_v2::DeclInputV2) with a sequential
//!    [`ConstId`](daoli_kernel_v2::ConstId). The map
//!    `(FaceId, ItemIdx) ↦ ConstId` (plus constructor and recursor ids) is
//!    returned in [`Linearization::items`].
//! 2. [`referee_verify_zi`] / [`verify_unit_cone`] encode the declarations as a
//!    `DCERT\x02` certificate and check it with
//!    [`verify_dcert_v2_against_goal`](daoli_kernel_v2::verify_dcert_v2_against_goal)
//!    against a goal read from the target's **face band only** (the public
//!    statement the store vouches for).
//! 3. [`export_pure_li_to_lean4`] runs the kernel's own `import Init` exporter on
//!    the verified environment and gates the text (no foreign import, no
//!    `axiom`, no `sorry`).
//! 4. [`export_named_cones`] puts many such exports into one Init-only file,
//!    each theorem's cone in its own namespace `WenCone.<theorem>`, named by
//!    [`english_symbol_names`] from the skin's English halves.
//!
//! **Fail closed.** A missing unit, a unit built under another law, any item
//! whose wall is not pure 理 (`验 愿 闻 运 归`), any posited body, any
//! `Xing::Fix` anywhere, a constructor or recursor of a hidden or
//! non-inductive item, and any exceeded [`Limits`] bound is a
//! [`RefereeError`]; nothing is skipped or approximated.
//!
//! **Emitted declarations** are only `Def`, `Theorem` and `Inductive`:
//!
//! | item | kernel declaration |
//! |---|---|
//! | body an `Xing::Ind` node | `Inductive` (`SelfInd` ↦ `Const(ind, [u₀ … uₙ])`) |
//! | `Body::Shown` | `Def { transparent: true }` |
//! | `Body::Hidden`, `Role::Lv` | `Theorem` |
//! | `Body::Hidden`, other roles | `Def { transparent: false }` |
//!
//! The kernel's δ then unfolds exactly what `WenLiLaw` unfolds (shown,
//! non-inductive items). A shown `Role::Lv` item becomes a transparent `Def`
//! rather than a `Theorem` because kernel-v2 never unfolds a `Theorem`, while
//! `WenLiLaw` unfolds every shown item; a proof that computes through a shown
//! law (ι on a shown witness) would otherwise be refused.
//!
//! `Xing::Let` stays `Term::Let` (never substituted), and every term is built
//! with an explicit heap stack whose size and depth are measured on the node
//! DAG *before* building, so a shared DAG cannot blow up into an exponential
//! tree unnoticed. `no_std`, no `unsafe`, no floats.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod cones;
mod error;
mod linearize;
mod names;
mod source;
mod verify;

pub use cones::{
    cone_namespace, english_symbol_names, export_named_cones, CorpusExport, CoveredTheorem,
    EnglishItem, ExportedCone, CONE_NAMESPACE,
};
pub use error::RefereeError;
pub use linearize::{linearize, linearize_with, InductiveSignature, ItemConsts, ItemKind, Limits, Linearization};
pub use names::{is_lean_ident, synthetic_item_name, SymbolNames};
pub use source::ZiSource;
pub use verify::{
    export_pure_li_to_lean4, face_goal, generous_budget, referee_verify_zi, referee_verify_zi_with,
    verify_unit_cone, verify_unit_cone_with, ConeVerdict, ItemGoal, RefereeVerdict,
};
