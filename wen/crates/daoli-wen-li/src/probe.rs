//! Read-only questions to the law's own evaluator, for analyses that are not
//! trusted (`daoli-wen-dong`: usage, shifting, recognition).
//!
//! Nothing here admits anything. An analysis seals a scratch candidate that
//! holds closed terms and asks what the checker infers or whether it converts
//! them; whatever the analysis then concludes must still be put before
//! [`crate::WenLiLaw`] as an ordinary unit. A wrong answer here can therefore
//! mislead a search and can never make the law accept anything.
//!
//! The candidate is read as it stands: its imports must name `Out` items of
//! committed units in `view`, and items of the candidate itself are taken as
//! declared (their bodies are not checked, and an inductive declared in the
//! candidate exposes no constructor or recursor here). Probe candidates
//! therefore reach everything through imports.

use alloc::vec::Vec;

use daoli_wen_ti::{CandidateZi, Fuel, Import, Local, StoreView};

use crate::check::Ctx;
use crate::nbe::{Li, Scope, Seg};
use crate::xing::Xing;
use crate::LiError;

/// Syntax read back from the checker's scratch arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Readback {
    /// Topologically ordered nodes (every child has a smaller [`Local`]).
    /// Committed items appear as `Ext`/`ExtCtor`/`ExtRec` into `imports`,
    /// items of the probed candidate as `ItemRef`/`ItemCtor`/`ItemRec`.
    pub nodes: Vec<Xing>,
    /// What the import slots of `nodes` name.
    pub imports: Vec<Import>,
    /// The answer, as an index into `nodes`.
    pub root: Local,
}

/// The type the checker infers for the closed term at node `term` of `cand`,
/// read back β-normal (δ and ι are not forced). The term is type-checked on
/// the way, so an ill-typed term is an `Err`.
///
/// For a term `t` in a local context `Γ`, probe `λ Γ. t`: the answer is
/// `Π Γ. T`.
pub fn infer_closed(
    view: &StoreView<'_, Xing>,
    cand: &CandidateZi<Xing>,
    term: Local,
    fuel: &mut Fuel,
) -> Result<Readback, LiError> {
    let mut li = Li::new(*view, cand, fuel);
    let cx = Ctx::new(Scope::new(Seg::Cand, None, None));
    let ty = li.infer(&cx, term)?;
    let root = li.quote(0, &ty)?;
    let Li { scratch, scratch_imports, .. } = li;
    Ok(Readback { nodes: scratch, imports: scratch_imports, root })
}

/// Whether the closed terms at nodes `a` and `b` of `cand` are convertible
/// under the law's own relation (`β ζ δ ι Π-η`). Neither term is type-checked;
/// on ill-typed input the answer is unspecified but still bounded by `fuel`.
///
/// For terms in a local context `Γ`, probe `λ Γ. a` and `λ Γ. b`.
pub fn conv_closed(
    view: &StoreView<'_, Xing>,
    cand: &CandidateZi<Xing>,
    a: Local,
    b: Local,
    fuel: &mut Fuel,
) -> Result<bool, LiError> {
    let mut li = Li::new(*view, cand, fuel);
    let cx = Ctx::new(Scope::new(Seg::Cand, None, None));
    let va = li.eval_in(&cx, a)?;
    let vb = li.eval_in(&cx, b)?;
    li.conv(0, va, vb)
}
