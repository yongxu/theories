//! 删证 (premise ablation): inspect each premise of a law via [`crate::shift`]
//! and certify, through `Store::lin` rehearsal, that it cannot simply be
//! deleted (`悖`).
//!
//! That one proof cites an entry settles nothing: another proof might not. Only
//! a law-checked counter-unit proving `dropped_claim → F` (for an empty
//! inductive proposition `F`) shows that the claim is false once the entry is
//! gone and nothing is put in its place ([`Verdict::Bei`]). It does not show
//! that the claim needs *this* premise: a weaker or a different one may do.
//!
//! Every candidate counter-unit is **untrusted**: [`certify_ablation_bei`]
//! runs it through [`Witness::recheck`] (real `Store::lin` rehearsal, or
//! `Store::recheck_twin` when the store already holds the face), verifies the
//! item is not posited and refutes an empty proposition, confirms the refuted
//! domain actually matches `dropped_claim` (up to universe instantiation and
//! law-checked conversion), and certifies via [`crate::verdict::attest_bei`]
//! whenever the counter-unit is already committed in the store.

use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_eq;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, CommitError, Fuel, ItemIdx, Reach, Wall};

use crate::ask;
use crate::pool::{Pool, Shape, Tm};
use crate::shift::{
    drop_entry_with_options, dropped_claim, inline_same_unit_in, DropClass, Hole, ShiftOptions,
};
use crate::telescope::{telescope, Split};
use crate::verdict::{attest_bei, Claim, Obligation, Refusal, ShapeError, Verdict, Witness};
use crate::{DongError, ItemAt, View, WenStore, MAX_DEPTH};

/// Outcome of trying to drop one premise entry of a law.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AblationStatus {
    /// Entry was unused and dropping it was re-checked by the law (`Verdict::Ding`).
    Eliminable(Verdict),
    /// Entry was cited in the proof only; `holes` lists the citing steps and
    /// `residual_law` holds the checked residual `未` law when constructible.
    HoleLeft {
        drop_class: DropClass,
        holes: Vec<Hole>,
        residual_law: Option<Witness>,
        obligations: Vec<Obligation>,
    },
    /// Entry appears in a later entry's type or in the conclusion; no
    /// statement exists without it.
    InStatement {
        obligations: Vec<Obligation>,
    },
    /// Entry could not be read against the proof body (posited item, or
    /// floorable sealing failure on an unused entry).
    Unread,
}

/// Result of planning the ablation of a single premise entry of `law`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AblationPlan {
    pub law: ItemAt,
    pub entry_idx: usize,
    pub status: AblationStatus,
    /// `Π (entries ≠ entry_idx). conclusion`, when constructible (i.e. when
    /// `entry_idx` does not escape into a later type or the conclusion).
    pub dropped_claim: Option<Claim>,
}

/// Plan the ablation of `entry_idx` on `law` (splitting maximally) and prepare
/// `dropped_claim` when constructible.
///
/// The store is borrowed mutably only to rehearse derived units (`Store::lin`);
/// it is left unchanged on return.
pub fn plan_ablation(
    store: &mut WenStore,
    pool: &mut Pool,
    law: ItemAt,
    entry_idx: usize,
    fuel: &mut Fuel,
) -> Result<AblationPlan, DongError> {
    plan_ablation_with(store, pool, law, Split::Maximal, entry_idx, ShiftOptions::default(), fuel)
}

/// Plan the ablation of `entry_idx` on `law` with explicit [`Split`] and
/// [`ShiftOptions`] (e.g. opting into same-unit `Reach::In` helper inlining).
pub fn plan_ablation_with(
    store: &mut WenStore,
    pool: &mut Pool,
    law: ItemAt,
    split: Split,
    entry_idx: usize,
    options: ShiftOptions,
    fuel: &mut Fuel,
) -> Result<AblationPlan, DongError> {
    let shifted = drop_entry_with_options(store, pool, law, split, entry_idx, options, fuel)?;
    let tel = telescope(store.view(), pool, law, split, fuel)?;
    let dropped_claim = match dropped_claim(pool, &tel, entry_idx, fuel) {
        Ok(mut claim) => {
            if options.inline_interior {
                claim.statement = inline_same_unit_in(store.view(), pool, law.face, claim.statement, fuel)?;
            }
            Some(claim)
        }
        Err(DongError::Escapes { .. }) => None,
        Err(e) => return Err(e),
    };
    let status = match (shifted.class, shifted.verdict) {
        (DropClass::Unused, v @ Verdict::Ding(_)) => AblationStatus::Eliminable(v),
        (DropClass::Unused, Verdict::Wei(_)) => AblationStatus::Unread,
        (DropClass::ProofOnly, Verdict::Wei(residue)) => AblationStatus::HoleLeft {
            drop_class: DropClass::ProofOnly,
            holes: shifted.holes,
            residual_law: residue.law,
            obligations: residue.obligations,
        },
        (DropClass::InStatement, Verdict::Wei(residue)) => AblationStatus::InStatement {
            obligations: residue.obligations,
        },
        (DropClass::Unread, _) => AblationStatus::Unread,
        // `shift` only produces `Ding` for `Unused` and `Wei` otherwise.
        (_, v @ Verdict::Ding(_)) => AblationStatus::Eliminable(v),
        (_, Verdict::Que { .. } | Verdict::Bei { .. }) => AblationStatus::Unread,
    };
    Ok(AblationPlan { law, entry_idx, status, dropped_claim })
}

/// Scan every premise entry of `law` (splitting maximally) and return the full
/// per-entry [`AblationPlan`] breakdown.
pub fn ablate_all_entries(
    store: &mut WenStore,
    pool: &mut Pool,
    law: ItemAt,
    fuel: &mut Fuel,
) -> Result<Vec<AblationPlan>, DongError> {
    let tel = telescope(store.view(), pool, law, Split::Maximal, fuel)?;
    let n = tel.len();
    let mut plans = Vec::with_capacity(n);
    for entry_idx in 0..n {
        plans.push(plan_ablation(store, pool, law, entry_idx, fuel)?);
    }
    Ok(plans)
}

/// Certify `Verdict::Bei` (`悖`) for dropping `entry_idx` of `law`, using an
/// **untrusted** candidate counter-unit/item proving `dropped_claim → F` (for
/// an empty inductive proposition `F`).
///
/// Rejection conditions (strict — never bypassed):
/// - `entry_idx` is out of range or mentioned in the statement (`Escapes`);
/// - `counter_item` is missing, not `Reach::Out`, or posited (`NoProof`);
/// - `counter_unit` fails `Store::lin` rehearsal (or `Store::recheck_twin` if
///   its face is already held) under `WenLiLaw`;
/// - `counter_item`'s signature is not `Π (_ : claim). F` for an empty
///   inductive proposition `F` (`ShapeError::NotARefutation` / `NotFalsum`);
/// - `claim` does not match `dropped_claim` (up to valid universe parameter
///   instantiation and law-checked conversion, `ShapeError::NotOpposite`).
///
/// When `counter_unit` is already committed in `store`, the returned verdict is
/// produced directly via [`attest_bei`] after the counter-unit passes twin
/// recheck. When `counter_unit` is uncommitted, the counter-unit itself (having
/// passed `Store::lin` and every `ShapeError` gate) is returned as the
/// self-contained witness so `verdict.recheck(store, fuel)` succeeds against
/// the unmodified store.
pub fn certify_ablation_bei(
    store: &mut WenStore,
    pool: &mut Pool,
    law: ItemAt,
    entry_idx: usize,
    counter_unit: &CandidateZi<Xing>,
    counter_item: ItemIdx,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let tel = telescope(store.view(), pool, law, Split::Maximal, fuel)?;
    let dropped = dropped_claim(pool, &tel, entry_idx, fuel)?;
    certify_bei_for_claim(store, pool, law.face, dropped, counter_unit, counter_item, fuel)
}

/// Inner verifier for [`certify_ablation_bei`]: validates `counter_unit` /
/// `counter_item` against `dropped` via `Store::lin` and `attest_bei`.
fn certify_bei_for_claim(
    store: &mut WenStore,
    pool: &mut Pool,
    home: daoli_wen_ti::FaceId,
    dropped: Claim,
    counter_unit: &CandidateZi<Xing>,
    counter_item: ItemIdx,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    // 1. Validate item metadata before rehearsal.
    let meta = match counter_unit.items().get(counter_item.0 as usize) {
        Some(m) if m.reach == Reach::Out => *m,
        _ => return Err(DongError::Refused(Refusal::NoSuchItem(counter_item))),
    };
    if matches!(meta.body, Body::Posited) || meta.wall.contains(Wall::YUN) {
        return Err(DongError::Refused(Refusal::NoProof(counter_item)));
    }

    // 2. Rehearse the untrusted counter-unit against the store and law
    //    (real `Store::lin` or `Store::recheck_twin`). Store is untouched.
    let candidate = Witness { unit: counter_unit.clone(), item: counter_item };
    let checked = candidate.recheck(store, fuel).map_err(DongError::Refused)?;
    if checked.wall.contains(Wall::YUN) {
        return Err(DongError::Refused(Refusal::NoProof(counter_item)));
    }

    // 3. Enforce refutation shape: `Π (_ : counter_dom). F` with `is_falsum(F)`.
    let (counter_dom, falsum_tm) = candidate.refutes(store.view(), pool).map_err(DongError::Refused)?;
    let falsum_at = match pool.shape(falsum_tm) {
        Shape::Const { at, levels } if levels.is_empty() => at,
        _ => return Err(DongError::Refused(Refusal::Shape(ShapeError::NotFalsum))),
    };

    // 4. Confirm `counter_dom` actually matches `dropped` (allowing same-unit
    //    `Reach::In` helper inlining on `dropped` and valid universe level
    //    instantiation into `meta.univ_params`, verified by exact equality or
    //    the law's own conversion check).
    let orig_dropped_statement = dropped.statement;
    let matched_statement = match_dropped_claim(
        store.view(),
        pool,
        home,
        dropped,
        counter_dom,
        meta.univ_params,
        fuel,
    )?
    .ok_or(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite)))?;
    let (dropped_wall, _) =
        pool.standing(store.view(), &[orig_dropped_statement, matched_statement])?;
    if dropped_wall.contains(Wall::YUN) {
        return Err(DongError::Refused(Refusal::NoProof(counter_item)));
    }
    let matched_claim = Claim { statement: matched_statement, univ_params: meta.univ_params };

    // 5. When the counter-unit is already committed in the store, route through
    //    `verdict::attest_bei` so the bridge unit is also checked via `Store::lin`
    //    (which joins the wall of `matched_claim` into the bridge unit).
    let face = counter_unit.face_hash();
    if store.view().item_meta(face, counter_item).is_some() {
        let verdict = attest_bei(store, pool, matched_claim, falsum_at, ItemAt::new(face, counter_item), fuel)?;
        let rechecked = verdict.recheck(store, fuel).map_err(DongError::Refused)?;
        if rechecked.iter().any(|c| c.wall.contains(Wall::YUN)) {
            return Err(DongError::Refused(Refusal::NoProof(counter_item)));
        }
        return Ok(verdict);
    }

    // For a fresh uncommitted candidate, refuse to launder away any wall carried
    // by `dropped_claim`'s cone: if the candidate does not declare at least
    // `dropped_wall`, reject as `TaintDropped`.
    if !meta.wall.contains(dropped_wall) {
        return Err(DongError::Refused(Refusal::Commit(CommitError::TaintDropped {
            item: counter_item,
            inferred: dropped_wall,
            declared: meta.wall,
        })));
    }

    // Verify the exact verdict shape and `Store::lin` acceptance through
    // `Verdict::recheck` without mutating the store.
    let verdict = Verdict::Bei { witness: candidate, yu: None };
    let rechecked = verdict.recheck(store, fuel).map_err(DongError::Refused)?;
    if rechecked.iter().any(|c| c.wall.contains(Wall::YUN)) {
        return Err(DongError::Refused(Refusal::NoProof(counter_item)));
    }
    Ok(verdict)
}

/// Check whether `counter_dom` (over `target_univ_params` universe parameters)
/// matches `dropped.statement` (over `dropped.univ_params` parameters), either
/// directly or after valid universe instantiation and/or law-checked conversion.
/// Returns the instantiated claim term on match, or `None` on mismatch.
fn match_dropped_claim(
    view: View<'_>,
    pool: &mut Pool,
    home: daoli_wen_ti::FaceId,
    dropped: Claim,
    counter_dom: Tm,
    target_univ_params: u8,
    fuel: &mut Fuel,
) -> Result<Option<Tm>, DongError> {
    // Fast path: exact match (same universe arity).
    if dropped.univ_params == target_univ_params && dropped.statement == counter_dom {
        return Ok(Some(dropped.statement));
    }
    // Check with same-unit `Reach::In` helpers inlined only if needed;
    // propagate resource/depth/capacity errors instead of masking them as mismatch.
    let candidates = match inline_same_unit_in(view, pool, home, dropped.statement, fuel) {
        Ok(inlined) if inlined != dropped.statement => vec![dropped.statement, inlined],
        Ok(_) => vec![dropped.statement],
        Err(e @ (DongError::Budget(_) | DongError::TooDeep | DongError::Capacity)) => return Err(e),
        Err(_) => vec![dropped.statement],
    };
    for pat in candidates {
        if let Some(inst) = try_match_instance(view, pool, pat, dropped.univ_params, counter_dom, target_univ_params, fuel)? {
            return Ok(Some(inst));
        }
    }
    Ok(None)
}

fn try_match_instance(
    view: View<'_>,
    pool: &mut Pool,
    pat: Tm,
    pat_univ_params: u8,
    target: Tm,
    target_univ_params: u8,
    fuel: &mut Fuel,
) -> Result<Option<Tm>, DongError> {
    let mut env: Vec<Option<Level>> = vec![None; usize::from(pat_univ_params)];
    if match_term_levels(pool, pat, target, &mut env, fuel, 0)? {
        let ls: Vec<Level> = env.into_iter().map(|l| l.unwrap_or(Level::Zero)).collect();
        if ls.iter().all(|l| level_params_below(l, target_univ_params)) {
            let inst = if pat_univ_params == 0 {
                pat
            } else {
                pool.inst_levels(pat, &ls, fuel)?
            };
            if inst == target {
                return Ok(Some(inst));
            }
            if pool.free_bound(inst) == 0 && pool.free_bound(target) == 0 {
                match ask::convertible_in(view, pool, &[], inst, target, fuel) {
                    Ok(true) => return Ok(Some(inst)),
                    Ok(false) => {}
                    Err(e @ (DongError::Budget(_) | DongError::TooDeep | DongError::Capacity)) => {
                        return Err(e);
                    }
                    Err(_) => {}
                }
            }
        }
    }
    // Fallback when syntactic shape differs up to δ/β conversion: check exact
    // identity substitution (same arity) or all-zero instantiation if convertible.
    if pat_univ_params == target_univ_params
        && pool.free_bound(pat) == 0
        && pool.free_bound(target) == 0
    {
        match ask::convertible_in(view, pool, &[], pat, target, fuel) {
            Ok(true) => return Ok(Some(pat)),
            Ok(false) => {}
            Err(e @ (DongError::Budget(_) | DongError::TooDeep | DongError::Capacity)) => {
                return Err(e);
            }
            Err(_) => {}
        }
    }
    if pat_univ_params > 0 && pool.free_bound(target) == 0 {
        let zeros = vec![Level::Zero; usize::from(pat_univ_params)];
        let inst = pool.inst_levels(pat, &zeros, fuel)?;
        if pool.free_bound(inst) == 0 {
            match ask::convertible_in(view, pool, &[], inst, target, fuel) {
                Ok(true) => return Ok(Some(inst)),
                Ok(false) => {}
                Err(e @ (DongError::Budget(_) | DongError::TooDeep | DongError::Capacity)) => {
                    return Err(e);
                }
                Err(_) => {}
            }
        }
    }
    Ok(None)
}

fn level_params_below(level: &Level, bound: u8) -> bool {
    match level {
        Level::Zero => true,
        Level::Param(p) => *p < u16::from(bound),
        Level::Succ(a) => level_params_below(a, bound),
        Level::Max(a, b) | Level::IMax(a, b) => level_params_below(a, bound) && level_params_below(b, bound),
    }
}

fn match_level(
    pat: &Level,
    tgt: &Level,
    env: &mut [Option<Level>],
    fuel: &mut Fuel,
) -> Result<bool, DongError> {
    fuel.charge(1)?;
    if let Level::Param(p) = pat {
        let idx = usize::from(*p);
        if idx < env.len() {
            return match &env[idx] {
                None => {
                    env[idx] = Some(tgt.clone());
                    Ok(true)
                }
                Some(prev) => Ok(level_eq(prev, tgt, fuel)?),
            };
        }
    }
    match (pat, tgt) {
        (Level::Zero, Level::Zero) => Ok(true),
        (Level::Succ(a), Level::Succ(b)) => match_level(a, b, env, fuel),
        (Level::Max(a1, a2), Level::Max(b1, b2)) => {
            Ok(match_level(a1, b1, env, fuel)? && match_level(a2, b2, env, fuel)?)
        }
        (Level::IMax(a1, a2), Level::IMax(b1, b2)) => {
            Ok(match_level(a1, b1, env, fuel)? && match_level(a2, b2, env, fuel)?)
        }
        _ if env.is_empty() => Ok(level_eq(pat, tgt, fuel)?),
        _ => Ok(false),
    }
}

fn match_term_levels(
    pool: &Pool,
    pat: Tm,
    tgt: Tm,
    env: &mut [Option<Level>],
    fuel: &mut Fuel,
    depth: u32,
) -> Result<bool, DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    fuel.charge(1)?;
    if pat == tgt && env.is_empty() {
        return Ok(true);
    }
    match (pool.shape(pat), pool.shape(tgt)) {
        (Shape::Sort(a), Shape::Sort(b)) => match_level(a, b, env, fuel),
        (Shape::Var(a), Shape::Var(b)) => Ok(a == b),
        (
            Shape::Const { at: a, levels: la },
            Shape::Const { at: b, levels: lb },
        ) if a == b && la.len() == lb.len() => {
            for (x, y) in la.iter().zip(lb.iter()) {
                if !match_level(x, y, env, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Shape::Ctor { at: a, ctor: ca, levels: la },
            Shape::Ctor { at: b, ctor: cb, levels: lb },
        ) if a == b && ca == cb && la.len() == lb.len() => {
            for (x, y) in la.iter().zip(lb.iter()) {
                if !match_level(x, y, env, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Shape::Rec { at: a, levels: la },
            Shape::Rec { at: b, levels: lb },
        ) if a == b && la.len() == lb.len() => {
            for (x, y) in la.iter().zip(lb.iter()) {
                if !match_level(x, y, env, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Shape::Pi { dom: a1, cod: a2 }, Shape::Pi { dom: b1, cod: b2 })
        | (Shape::Lam { dom: a1, body: a2 }, Shape::Lam { dom: b1, body: b2 })
        | (Shape::App { fun: a1, arg: a2 }, Shape::App { fun: b1, arg: b2 })
        | (Shape::Fix { ty: a1, body: a2 }, Shape::Fix { ty: b1, body: b2 }) => {
            Ok(match_term_levels(pool, a1, b1, env, fuel, depth + 1)?
                && match_term_levels(pool, a2, b2, env, fuel, depth + 1)?)
        }
        (
            Shape::Let { ty: a1, val: a2, body: a3 },
            Shape::Let { ty: b1, val: b2, body: b3 },
        ) => Ok(match_term_levels(pool, a1, b1, env, fuel, depth + 1)?
            && match_term_levels(pool, a2, b2, env, fuel, depth + 1)?
            && match_term_levels(pool, a3, b3, env, fuel, depth + 1)?),
        _ => Ok(false),
    }
}
