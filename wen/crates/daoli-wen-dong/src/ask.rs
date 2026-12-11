//! 问 (asking the law): questions that are not admissions.
//!
//! The law's public gate, `WenLiLaw::admit`, answers yes or no about a whole
//! unit. Understanding also needs to *read* two things the checker computes on
//! its way: the type of a subterm in its local context, and whether two terms
//! are convertible. This module puts those questions to the law's own
//! evaluator through `daoli_wen_li::probe`: it seals the terms into a scratch
//! unit and reads the answer back onto the desk.
//!
//! The answers are hints. A wrong hint can make a search miss something or
//! build a witness the law then refuses; it can never make the law accept.
//!
//! A local context is a slice of types `ctx`, outermost first, each written in
//! the context of the ones before it; a term "in `ctx`" sees `ctx[i]` as the
//! de Bruijn index `ctx.len() - 1 - i`.

use alloc::vec::Vec;

use daoli_wen_li::level::{level_can_be_zero, level_is_always_zero};
use daoli_wen_li::{probe, Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, Fuel, Local, Reach, Role, Wall};

use crate::pool::{Draft, DraftBody, Pool, Shape, Tm};
use crate::telescope::EntryKind;
use crate::{DongError, View};

/// Seal closed terms into a scratch unit, one `Shown` body each, and return
/// where each landed. The signatures are placeholders: a probe never reads them.
fn scratch(pool: &mut Pool, closed: &[Tm]) -> Result<(CandidateZi<Xing>, Vec<Local>), DongError> {
    for t in closed {
        let free_bound = pool.free_bound(*t);
        if free_bound != 0 {
            return Err(DongError::Open { free_bound });
        }
    }
    let placeholder = pool.prop();
    let drafts: Vec<Draft> = closed
        .iter()
        .map(|t| Draft {
            sig: placeholder,
            body: DraftBody::Shown(*t),
            role: Role::Yong,
            reach: Reach::Out,
            wall: Wall::LI,
            stratum: 0,
            univ_params: 0,
        })
        .collect();
    let cand = pool.seal(&drafts)?;
    let at = cand
        .items()
        .iter()
        .map(|m| match m.body {
            Body::Shown(l) | Body::Hidden(l) => Ok(l),
            Body::Posited => Err(DongError::NodeOutOfRange),
        })
        .collect::<Result<Vec<Local>, DongError>>()?;
    Ok((cand, at))
}

/// The type the law infers for a closed term, β-normal. The term is
/// type-checked on the way: an ill-typed term is `Err(DongError::Law(_))`.
///
/// For a term under λ and `let` binders, close it with those very binders:
/// the answer is a Π for every λ, and a `let` leaves no binder behind (its
/// value is already substituted in what follows).
pub fn type_of_closed(view: View<'_>, pool: &mut Pool, closed: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
    let (cand, at) = scratch(pool, &[closed])?;
    let rb = probe::infer_closed(&view, &cand, at[0], fuel)?;
    pool.graft_readback(&rb)
}

/// The type of `term` in the local context `ctx`, itself a term in `ctx`.
pub fn type_in(view: View<'_>, pool: &mut Pool, ctx: &[Tm], term: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
    let closed = pool.lams(ctx, term);
    let ty = type_of_closed(view, pool, closed, fuel)?;
    // One Π per λ of the closing prefix; their domains are the β-normal forms
    // of `ctx` and are not needed.
    match pool.strip_pis(ty, ctx.len()) {
        Some((_, cod)) => Ok(cod),
        None => Err(DongError::Law(daoli_wen_li::LiError::NotAFunction)),
    }
}

/// The universe of the type `ty` in `ctx` (`ty : Sort l`), up to level
/// equality. Asked as the sort of `Π (_ : ty). ty`, so that the checker itself
/// reduces the type of `ty` to a sort.
pub fn sort_in(view: View<'_>, pool: &mut Pool, ctx: &[Tm], ty: Tm, fuel: &mut Fuel) -> Result<Level, DongError> {
    let under = pool.lift(ty, 1, fuel)?;
    let arrow = pool.pi(ty, under);
    let sort = type_in(view, pool, ctx, arrow, fuel)?;
    match pool.shape(sort) {
        Shape::Sort(l) => Ok(l.clone()),
        _ => Err(DongError::NotASort),
    }
}

/// Whether a type of universe `sort` is a hypothesis (always a proposition),
/// data (never one), or undecided (it depends on a universe parameter).
pub fn kind_of_sort(sort: &Level, fuel: &mut Fuel) -> Result<EntryKind, DongError> {
    if level_is_always_zero(sort, fuel)? {
        Ok(EntryKind::Hypothesis)
    } else if !level_can_be_zero(sort, fuel)? {
        Ok(EntryKind::Data)
    } else {
        Ok(EntryKind::Undecided)
    }
}

/// Whether `a` and `b`, terms in `ctx`, are convertible under the law's own
/// relation (`β ζ δ ι Π-η`). Equal handles are answered without asking.
/// Neither term is type-checked by this question.
pub fn convertible_in(
    view: View<'_>,
    pool: &mut Pool,
    ctx: &[Tm],
    a: Tm,
    b: Tm,
    fuel: &mut Fuel,
) -> Result<bool, DongError> {
    if a == b {
        return Ok(true);
    }
    let ca = pool.lams(ctx, a);
    let cb = pool.lams(ctx, b);
    let (cand, at) = scratch(pool, &[ca, cb])?;
    Ok(probe::conv_closed(&view, &cand, at[0], at[1], fuel)?)
}
