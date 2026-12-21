//! Kernel-backed LCF dependent tactic proof engine (`GoalStack` + Classical Chinese tactics)
//! for `daoli-wen4-elab`.
//!
//! Every tactic transforms open `(ctx, target)` goals using `daoli_kernel_v2`'s own
//! `whnf_with_ctx`, `infer_type_with_ctx`, and `is_def_eq_with_ctx` and constructs genuine
//! zero-axiom μCIC proof terms (`#print axioms = []`). Any unprovable, incomplete, or
//! inconsistent proof fails closed (`E-WEN4-TACTIC-*` / `E-WEN4-UNPROVABLE-GOAL`).

use alloc::{
    boxed::Box,
    collections::BTreeMap,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{
    infer_type_with_ctx, is_def_eq_with_ctx, level_is_always_zero, whnf_with_ctx, ConstId, Env,
    KernelBudget, Level, LocalEntry, RoleSlot, Term,
};

use crate::ast::ProofStep;
use crate::dep_expr::{
    carrier_slot, check_zero_denom_literal, parse_dep_formula, parse_dep_term,
    resolve_carrier_term, DepRegistry,
};
use crate::diff_expr::prove_term_semiring_eq;
use crate::error::Wen4ElabError;
use crate::farkas_lcf::Carrier;
use crate::setoid_rewrite::{carrier_eq, dint_symm, transport_rewrite, Hole};
use crate::rat_diff_expr::{
    decompose_dint_eq, decompose_dsrat_eq, prove_dint_eq_with_ctx, prove_dsrat_eq_with_ctx,
};
use crate::prelude::{
    apps, bool_ty, dint, dsrat, eq_refl, eq_ty, nat, nat_lit, succ, zero, CID_AND, CID_AND_CONJ,
    CID_AND_LEFT, CID_AND_RIGHT, CID_BFALSE, CID_BOOL, CID_BOOL_REC, CID_BTRUE, CID_EQ,
    CID_EQ_REC, CID_EQ_SYMM, CID_EXISTS, CID_EXISTS_INTRO, CID_FALSE, CID_FALSE_REC, CID_LE,
    CID_LE_REFL, CID_LE_STEP, CID_LE_ZERO, CID_LT, CID_NAT, CID_NAT_REC, CID_OR, CID_OR_INL,
    CID_OR_INR, CID_OR_REC, CID_TRUE, CID_TRUE_INTRO, CID_ZERO,
};

#[derive(Clone, Debug)]
pub struct NamedEntry {
    pub name: String,
    pub role: RoleSlot,
    pub entry: LocalEntry,
}

#[derive(Clone, Debug)]
pub struct Goal {
    /// Outermost (`index 0`) -> innermost (`index len-1`, de Bruijn `Var(0)`).
    pub ctx: Vec<NamedEntry>,
    pub target: Term,
}

impl Goal {
    fn kernel_ctx(&self) -> Vec<LocalEntry> {
        self.ctx.iter().map(|e| e.entry.clone()).collect()
    }

    fn locals(&self) -> Vec<(String, Term)> {
        self.ctx
            .iter()
            .map(|e| (e.name.clone(), e.entry.ty.clone()))
            .collect()
    }

    fn lookup_name_rev(&self, name: &str) -> Option<(u32, &NamedEntry)> {
        self.ctx
            .iter()
            .rev()
            .enumerate()
            .find(|(_, e)| e.name == name)
            .map(|(db, e)| (db as u32, e))
    }

    /// Return the type of `Var(db)` shifted into the full `self.ctx` scope (matching `daoli_kernel_v2`).
    fn var_ty(&self, db: u32, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError> {
        let idx = self.ctx.len() - 1 - (db as usize);
        Ok(self.ctx[idx].entry.ty.shift(db + 1, 0, budget)?)
    }
}

#[derive(Clone, Copy)]
pub struct PriorTheorem<'a> {
    pub name: &'a str,
    pub cid: ConstId,
    pub ty: &'a Term,
    /// The declaration checks the sentence that was written. A sentence that is not yet
    /// formalised stays in the list only so that a citation of its name is refused instead of
    /// falling back to an older theorem of the same name; it is never used as a premise.
    pub checked: bool,
}

struct IndData {
    ind_ty: Term,
    rec_id: ConstId,
    ctors: Vec<IndCtorData>,
}

struct IndCtorData {
    name: String,
    cid: ConstId,
    fields: Vec<(String, Term, bool)>,
}

fn resolve_ind_data(ty: &Term, reg: &DepRegistry<'_>) -> Option<IndData> {
    match ty {
        Term::Const(CID_NAT, _) => Some(IndData {
            ind_ty: nat(),
            rec_id: CID_NAT_REC,
            ctors: vec![
                IndCtorData {
                    name: String::from("零"),
                    cid: CID_ZERO,
                    fields: vec![],
                },
                IndCtorData {
                    name: String::from("继"),
                    cid: crate::prelude::CID_SUCC,
                    fields: vec![(String::from("前"), nat(), true)],
                },
            ],
        }),
        Term::Const(CID_BOOL, _) => Some(IndData {
            ind_ty: bool_ty(),
            rec_id: CID_BOOL_REC,
            ctors: vec![
                IndCtorData {
                    name: String::from("否"),
                    cid: CID_BFALSE,
                    fields: vec![],
                },
                IndCtorData {
                    name: String::from("然"),
                    cid: CID_BTRUE,
                    fields: vec![],
                },
            ],
        }),
        Term::Const(ind_id, _) => {
            let adt = reg.adts.iter().find(|a| a.ind_id == *ind_id)?;
            let mut ctors = Vec::with_capacity(adt.ctors.len());
            for c in &adt.ctors {
                let mut fields = Vec::with_capacity(c.fields.len());
                for (fname, fty_name) in &c.fields {
                    let fty = resolve_carrier_term(fty_name, reg)?;
                    fields.push((fname.clone(), fty, fty_name == &adt.name));
                }
                ctors.push(IndCtorData {
                    name: c.name.clone(),
                    cid: c.cid,
                    fields,
                });
            }
            Some(IndData {
                ind_ty: Term::const_simple(adt.ind_id),
                rec_id: adt.rec_id,
                ctors,
            })
        }
        _ => None,
    }
}

fn decompose_deq(t: &Term) -> Option<(&Level, &Term, &Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if let Term::Const(CID_EQ, lvls) = hd {
        if lvls.len() == 1 && args.len() == 3 {
            return Some((&lvls[0], args[0], args[1], args[2]));
        }
    }
    None
}

fn decompose_dor(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_OR, _)) && args.len() == 2 {
        return Some((args[0], args[1]));
    }
    None
}

fn decompose_dand(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_AND, _)) && args.len() == 2 {
        return Some((args[0], args[1]));
    }
    None
}

fn decompose_dexists(t: &Term) -> Option<(&Level, &Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if let Term::Const(CID_EXISTS, lvls) = hd {
        if lvls.len() == 1 && args.len() == 2 {
            return Some((&lvls[0], args[0], args[1]));
        }
    }
    None
}

fn decompose_dle(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_LE, _)) && args.len() == 2 {
        return Some((args[0], args[1]));
    }
    None
}

fn decompose_dlt(t: &Term) -> Option<(&Term, &Term)> {
    let (hd, args) = t.collect_app_spine();
    if matches!(hd, Term::Const(CID_LT, _)) && args.len() == 2 {
        return Some((args[0], args[1]));
    }
    None
}

fn deq_symm_term(lvl: &Level, ty: Term, a: Term, b: Term, eq_pf: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_SYMM, vec![lvl.clone()]),
        vec![ty, a, b, eq_pf],
    )
}

fn preserve_arith_whnf(
    env: &Env,
    ctx: &[LocalEntry],
    t: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let (hd, args) = t.collect_app_spine();
    if let Term::Const(cid, ls) = hd {
        if matches!(*cid, crate::prelude::CID_ADD | crate::prelude::CID_MUL | crate::prelude::CID_SUB)
            && args.len() == 2
        {
            let a0 = preserve_arith_whnf(env, ctx, args[0], budget)?;
            let a1 = preserve_arith_whnf(env, ctx, args[1], budget)?;
            return Ok(apps(Term::Const(*cid, ls.clone()), vec![a0, a1]));
        }
        if matches!(*cid, crate::prelude::CID_SUCC) && args.len() == 1 {
            let a0 = preserve_arith_whnf(env, ctx, args[0], budget)?;
            return Ok(Term::app(Term::Const(*cid, ls.clone()), a0));
        }
    }
    Ok(whnf_with_ctx(env, ctx, t, budget)?)
}

fn whnf_prop_sides(
    env: &Env,
    ctx: &[LocalEntry],
    t: &Term,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    if let Some((lvl, ty, lhs, rhs)) = decompose_deq(t) {
        let lw = preserve_arith_whnf(env, ctx, lhs, budget)?;
        let rw = preserve_arith_whnf(env, ctx, rhs, budget)?;
        return Ok(eq_ty(lvl.clone(), ty.clone(), lw, rw));
    }
    if let Some((a, b)) = decompose_dle(t) {
        let aw = preserve_arith_whnf(env, ctx, a, budget)?;
        let bw = preserve_arith_whnf(env, ctx, b, budget)?;
        return Ok(apps(Term::const_simple(CID_LE), vec![aw, bw]));
    }
    if let Some((a, b)) = decompose_dlt(t) {
        let aw = preserve_arith_whnf(env, ctx, a, budget)?;
        let bw = preserve_arith_whnf(env, ctx, b, budget)?;
        return Ok(apps(Term::const_simple(CID_LT), vec![aw, bw]));
    }
    Ok(whnf_with_ctx(env, ctx, t, budget)?)
}

fn mentions_free_var(term: &Term, target: u32, depth: u32) -> bool {
    match term {
        Term::Sort(_) | Term::Const(_, _) => false,
        Term::Var(i) => *i == target + depth,
        Term::Pi { dom, cod, .. } | Term::Lam { dom, body: cod, .. } => {
            mentions_free_var(dom, target, depth) || mentions_free_var(cod, target, depth + 1)
        }
        Term::App(f, a) => mentions_free_var(f, target, depth) || mentions_free_var(a, target, depth),
        Term::Let { dom, val, body } => {
            mentions_free_var(dom, target, depth)
                || mentions_free_var(val, target, depth)
                || mentions_free_var(body, target, depth + 1)
        }
        Term::Quote { inner, .. } => mentions_free_var(inner, target, depth),
    }
}

/// Abstract every free occurrence of `Var(db_target)` in `term` into `Var(0)` (so
/// `λ x', abstracted` lives cleanly in the original `ctx` and `(λ x', abstracted) (Var(db_target)) ≡ term`).
fn abstract_var_for_motive(
    term: &Term,
    db_target: u32,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    Ok(match term {
        Term::Sort(l) => Term::Sort(l.clone()),
        Term::Const(id, ls) => Term::Const(*id, ls.clone()),
        Term::Var(i) => {
            if *i == db_target + depth {
                Term::Var(depth)
            } else if *i >= depth {
                Term::Var(*i + 1)
            } else {
                Term::Var(*i)
            }
        }
        Term::Pi { role, dom, cod } => Term::pi(
            *role,
            abstract_var_for_motive(dom, db_target, depth, budget)?,
            abstract_var_for_motive(cod, db_target, depth + 1, budget)?,
        ),
        Term::Lam { role, dom, body } => Term::lam(
            *role,
            abstract_var_for_motive(dom, db_target, depth, budget)?,
            abstract_var_for_motive(body, db_target, depth + 1, budget)?,
        ),
        Term::App(f, a) => Term::app(
            abstract_var_for_motive(f, db_target, depth, budget)?,
            abstract_var_for_motive(a, db_target, depth, budget)?,
        ),
        Term::Let { dom, val, body } => Term::let_in(
            abstract_var_for_motive(dom, db_target, depth, budget)?,
            abstract_var_for_motive(val, db_target, depth, budget)?,
            abstract_var_for_motive(body, db_target, depth + 1, budget)?,
        ),
        Term::Quote {
            meta_stratum,
            target_stratum,
            inner,
        } => Term::quote(
            *meta_stratum,
            *target_stratum,
            abstract_var_for_motive(inner, db_target, depth, budget)?,
        ),
    })
}

/// Abstract occurrences of `needle` (which lives in `ctx` outside `depth == 0`) inside
/// `haystack`, producing `body` for `λ x', body` and returning the replacement count.
/// When `use_def_eq` is true, also checks `is_def_eq_with_ctx` on non-trivial nodes.
fn abstract_subterm_for_motive(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    haystack: &Term,
    needle: &Term,
    depth: u32,
    use_def_eq: bool,
    budget: &mut KernelBudget,
) -> Result<(Term, usize), Wen4ElabError> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    let shifted_needle = needle.shift(depth, 0, budget)?;
    if *haystack == shifted_needle {
        return Ok((Term::Var(depth), 1));
    }
    if use_def_eq && !matches!(haystack, Term::Sort(_)) {
        if let Term::Const(_, _) | Term::App(_, _) | Term::Var(_) = haystack {
            if is_def_eq_with_ctx(env, ctx, haystack, &shifted_needle, budget)? {
                return Ok((Term::Var(depth), 1));
            }
        }
    }
    match haystack {
        Term::Sort(l) => Ok((Term::Sort(l.clone()), 0)),
        Term::Const(id, ls) => Ok((Term::Const(*id, ls.clone()), 0)),
        Term::Var(i) => {
            if *i >= depth {
                Ok((Term::Var(*i + 1), 0))
            } else {
                Ok((Term::Var(*i), 0))
            }
        }
        Term::Pi { role, dom, cod } => {
            let (d, c1) = abstract_subterm_for_motive(
                env, ctx, dom, needle, depth, use_def_eq, budget,
            )?;
            ctx.push(LocalEntry {
                ty: dom.as_ref().clone(),
                val: None,
            });
            let c_res = abstract_subterm_for_motive(
                env,
                ctx,
                cod,
                needle,
                depth + 1,
                use_def_eq,
                budget,
            );
            ctx.pop();
            let (c, c2) = c_res?;
            Ok((Term::pi(*role, d, c), c1 + c2))
        }
        Term::Lam { role, dom, body } => {
            let (d, c1) = abstract_subterm_for_motive(
                env, ctx, dom, needle, depth, use_def_eq, budget,
            )?;
            ctx.push(LocalEntry {
                ty: dom.as_ref().clone(),
                val: None,
            });
            let b_res = abstract_subterm_for_motive(
                env,
                ctx,
                body,
                needle,
                depth + 1,
                use_def_eq,
                budget,
            );
            ctx.pop();
            let (b, c2) = b_res?;
            Ok((Term::lam(*role, d, b), c1 + c2))
        }
        Term::App(f, a) => {
            let (f2, c1) =
                abstract_subterm_for_motive(env, ctx, f, needle, depth, use_def_eq, budget)?;
            let (a2, c2) =
                abstract_subterm_for_motive(env, ctx, a, needle, depth, use_def_eq, budget)?;
            Ok((Term::app(f2, a2), c1 + c2))
        }
        Term::Let { dom, val, body } => {
            let (d, c1) =
                abstract_subterm_for_motive(env, ctx, dom, needle, depth, use_def_eq, budget)?;
            let (v, c2) =
                abstract_subterm_for_motive(env, ctx, val, needle, depth, use_def_eq, budget)?;
            ctx.push(LocalEntry {
                ty: dom.as_ref().clone(),
                val: Some(val.as_ref().clone()),
            });
            let b_res = abstract_subterm_for_motive(
                env,
                ctx,
                body,
                needle,
                depth + 1,
                use_def_eq,
                budget,
            );
            ctx.pop();
            let (b, c3) = b_res?;
            Ok((Term::let_in(d, v, b), c1 + c2 + c3))
        }
        Term::Quote {
            meta_stratum,
            target_stratum,
            inner,
        } => {
            let (inn, c) = abstract_subterm_for_motive(
                env, ctx, inner, needle, depth, use_def_eq, budget,
            )?;
            Ok((Term::quote(*meta_stratum, *target_stratum, inn), c))
        }
    }
}

fn decompose_ground_nat(term: &Term) -> Option<u32> {
    let mut cur = term;
    let mut k = 0u32;
    loop {
        match cur {
            Term::Const(CID_ZERO, _) => return Some(k),
            Term::App(f, a) if matches!(f.as_ref(), Term::Const(crate::prelude::CID_SUCC, _)) => {
                k = k.checked_add(1)?;
                cur = a.as_ref();
            }
            _ => return None,
        }
    }
}

fn build_ground_le_proof(a: u32, b: u32) -> Term {
    if a == b {
        return Term::app(Term::const_simple(CID_LE_REFL), nat_lit(a));
    }
    let mut pf = Term::app(Term::const_simple(CID_LE_REFL), nat_lit(a));
    for cur in a..b {
        pf = apps(
            Term::const_simple(CID_LE_STEP),
            vec![nat_lit(a), nat_lit(cur), pf],
        );
    }
    pf
}

/// Synthesize a zero-axiom `DFalse` proof term from an equality between distinct constructors
/// of `DBool`, `DNat`, or ANY registered monomorphic `立型曰` ADT `I`.
fn try_prove_ctor_clash(
    env: &Env,
    ctx: &[LocalEntry],
    eq_pf: Term,
    eq_ty_term: &Term,
    reg: &DepRegistry<'_>,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let eq_whnf = whnf_with_ctx(env, ctx, eq_ty_term, budget)?;
    let Some((_, carrier_ty, lhs, rhs)) = decompose_deq(&eq_whnf) else {
        return Ok(None);
    };
    let lw = whnf_with_ctx(env, ctx, lhs, budget)?;
    let rw = whnf_with_ctx(env, ctx, rhs, budget)?;
    let c_whnf = whnf_with_ctx(env, ctx, carrier_ty, budget)?;

    // Peel matching `DNat.succ` wrappers via `CID_PRED` if needed
    if c_whnf == nat() {
        let mut cur_pf = eq_pf;
        let mut cur_l = lw;
        let mut cur_r = rw;
        let mut fuel = 32usize;
        while fuel > 0 {
            fuel -= 1;
            let (hl, al) = cur_l.collect_app_spine();
            let (hr, ar) = cur_r.collect_app_spine();
            if matches!(hl, Term::Const(crate::prelude::CID_SUCC, _))
                && matches!(hr, Term::Const(crate::prelude::CID_SUCC, _))
                && al.len() == 1
                && ar.len() == 1
            {
                let pred_fn = Term::const_simple(crate::prelude::CID_PRED);
                cur_pf = apps(
                    Term::const_with(crate::prelude::CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
                    vec![nat(), nat(), pred_fn, cur_l.clone(), cur_r.clone(), cur_pf],
                );
                cur_l = whnf_with_ctx(env, ctx, al[0], budget)?;
                cur_r = whnf_with_ctx(env, ctx, ar[0], budget)?;
            } else {
                break;
            }
        }
        let (hl, al) = cur_l.collect_app_spine();
        let (hr, ar) = cur_r.collect_app_spine();
        let is_zero_succ = matches!(hl, Term::Const(CID_ZERO, _))
            && matches!(hr, Term::Const(crate::prelude::CID_SUCC, _))
            && ar.len() == 1;
        let is_succ_zero = matches!(hr, Term::Const(CID_ZERO, _))
            && matches!(hl, Term::Const(crate::prelude::CID_SUCC, _))
            && al.len() == 1;
        if is_zero_succ || is_succ_zero {
            let (true_at_zero, final_pf) = if is_zero_succ {
                (true, cur_pf)
            } else {
                (
                    false,
                    deq_symm_term(&Level::one(), nat(), cur_l.clone(), cur_r.clone(), cur_pf),
                )
            };
            let _ = true_at_zero;
            let disc = Term::lam(
                RoleSlot::Value,
                nat(),
                apps(
                    Term::const_with(CID_NAT_REC, vec![Level::one()]),
                    vec![
                        Term::lam(RoleSlot::Motive, nat(), Term::prop()),
                        Term::const_simple(CID_TRUE),
                        Term::lam(
                            RoleSlot::Value,
                            nat(),
                            Term::lam(RoleSlot::Premise, Term::prop(), Term::const_simple(CID_FALSE)),
                        ),
                        Term::Var(0),
                    ],
                ),
            );
            let mot = Term::lam(
                RoleSlot::Value,
                nat(),
                Term::lam(
                    RoleSlot::Premise,
                    eq_ty(Level::one(), nat(), zero(), Term::Var(0)),
                    Term::app(disc, Term::Var(1)),
                ),
            );
            let rhs_final = if is_zero_succ { cur_r } else { cur_l };
            let pf = apps(
                Term::const_with(CID_EQ_REC, vec![Level::zero(), Level::one()]),
                vec![
                    nat(),
                    zero(),
                    mot,
                    Term::const_simple(CID_TRUE_INTRO),
                    rhs_final,
                    final_pf,
                ],
            );
            return Ok(Some(pf));
        }
        return Ok(None);
    }

    let Some(ind_data) = resolve_ind_data(&c_whnf, reg) else {
        return Ok(None);
    };
    let (hl, _) = lw.collect_app_spine();
    let (hr, _) = rw.collect_app_spine();
    let (Term::Const(cl_id, _), Term::Const(cr_id, _)) = (hl, hr) else {
        return Ok(None);
    };
    let Some(c_idx_l) = ind_data.ctors.iter().position(|c| c.cid == *cl_id) else {
        return Ok(None);
    };
    let Some(c_idx_r) = ind_data.ctors.iter().position(|c| c.cid == *cr_id) else {
        return Ok(None);
    };
    if c_idx_l == c_idx_r {
        return Ok(None);
    }

    // Build discriminator `disc : I -> Prop` returning `DTrue` on `c_idx_l` and `DFalse` on all other ctors!
    let mut rec_args = Vec::with_capacity(2 + ind_data.ctors.len());
    rec_args.push(Term::lam(
        RoleSlot::Motive,
        ind_data.ind_ty.clone(),
        Term::prop(),
    ));
    for (i, ctor) in ind_data.ctors.iter().enumerate() {
        let mut minor = if i == c_idx_l {
            Term::const_simple(CID_TRUE)
        } else {
            Term::const_simple(CID_FALSE)
        };
        let rec_count = ctor.fields.iter().filter(|(_, _, is_rec)| *is_rec).count();
        for _ in 0..rec_count {
            minor = Term::lam(RoleSlot::Premise, Term::prop(), minor);
        }
        for (_, fty, _) in ctor.fields.iter().rev() {
            minor = Term::lam(RoleSlot::Value, fty.clone(), minor);
        }
        rec_args.push(minor);
    }
    rec_args.push(Term::Var(0));

    let disc = Term::lam(
        RoleSlot::Value,
        ind_data.ind_ty.clone(),
        apps(
            Term::const_with(ind_data.rec_id, vec![Level::one()]),
            rec_args,
        ),
    );
    let mot = Term::lam(
        RoleSlot::Value,
        ind_data.ind_ty.clone(),
        Term::lam(
            RoleSlot::Premise,
            eq_ty(
                Level::one(),
                ind_data.ind_ty.clone(),
                lw.shift(1, 0, budget)?,
                Term::Var(0),
            ),
            Term::app(disc.shift(2, 0, budget)?, Term::Var(1)),
        ),
    );
    let pf = apps(
        Term::const_with(CID_EQ_REC, vec![Level::zero(), Level::one()]),
        vec![
            ind_data.ind_ty,
            lw,
            mot,
            Term::const_simple(CID_TRUE_INTRO),
            rw,
            eq_pf,
        ],
    );
    Ok(Some(pf))
}

/// Detail of the `E-WEN4-TACTIC-APPLY-FAIL` raised when a `由…得…` step finds no justification.
fn deduce_fail_detail(premises: &[String], conclusion: &str) -> String {
    format!("由{:?}得'{}' failed to justify conclusion", premises, conclusion)
}

/// Error code of a step whose written claim is not the proposition the step proves.
pub const E_CLAIM_MISMATCH: &str = "E-WEN4-CLAIM-MISMATCH";

fn claim_mismatch(step: &str, written: &str, why: &str, goal: &Term) -> Wen4ElabError {
    claim_mismatch_vs(step, written, why, "the current goal", goal)
}

fn claim_mismatch_vs(step: &str, written: &str, why: &str, what: &str, goal: &Term) -> Wen4ElabError {
    let g = format!("{:?}", goal);
    let g: String = if g.chars().count() > 600 {
        let mut s: String = g.chars().take(600).collect();
        s.push('…');
        s
    } else {
        g
    };
    Wen4ElabError::new(
        E_CLAIM_MISMATCH,
        format!("{step} claims '{written}', which {why}; {what} is {g}"),
    )
}

/// A closing step's written claim must be the current goal: lowered by the typed reader in the
/// goal's context, it has to equal the goal up to the kernel's conversion. A claim that does not
/// lower is a mismatch too, never a silent pass.
fn require_claim_is_goal(
    env: &Env,
    goal: &Goal,
    step: &str,
    claim: &str,
    reg: &DepRegistry<'_>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    let parsed = if claim.trim() == "悖" {
        Some(Term::const_simple(CID_FALSE))
    } else {
        parse_dep_formula(claim, &goal.locals(), reg)
    };
    let Some(claim_ty) = parsed else {
        return Err(claim_mismatch(step, claim, "does not read as a proposition here", &goal.target));
    };
    if is_def_eq_with_ctx(env, &goal.kernel_ctx(), &claim_ty, &goal.target, budget)? {
        Ok(())
    } else {
        Err(claim_mismatch(step, claim, "is not the current goal", &goal.target))
    }
}

/// A written text that may be a label or a claim (`合证<…>`, a `分…为枝` branch label): when it
/// reads as a proposition it is a claim and must be `expected` up to conversion; otherwise it is
/// only a name.
#[allow(clippy::too_many_arguments)]
fn require_label_claim_if_prop(
    env: &Env,
    goal: &Goal,
    step: &str,
    text: &str,
    what: &str,
    expected: &Term,
    reg: &DepRegistry<'_>,
    budget: &mut KernelBudget,
) -> Result<(), Wen4ElabError> {
    if text.trim().is_empty() {
        return Ok(());
    }
    if let Some(t) = parse_dep_formula(text, &goal.locals(), reg) {
        if !is_def_eq_with_ctx(env, &goal.kernel_ctx(), &t, expected, budget)? {
            return Err(claim_mismatch_vs(step, text.trim(), "is not what this step proves", what, expected));
        }
    }
    Ok(())
}

/// The context a `由<A、B…>，算得…` step may use.
///
/// Every proposition-typed hypothesis that is not among the cited ones has its type replaced by
/// `DTrue`, so no arithmetic procedure can read it. Variables, their domains and `令` definitions
/// stay. "Proposition-typed" is the kernel's decision that the hypothesis's sort is `Prop` under
/// every universe valuation (`level_is_always_zero`), not a syntactic `Sort 0`: an implication or
/// a quantified hypothesis has sort `imax(…)`, which is still `Prop`.
///
/// A cited premise that is not a hypothesis (a prior theorem) is added to the scope as an extra
/// hypothesis after the goal's own context, so citing it makes it readable.
struct ArithScope {
    /// The goal's context, masked, followed by one entry per extra cited term.
    ctx: Vec<NamedEntry>,
    /// De Bruijn indices of the masked entries, in the extended scope.
    masked: Vec<u32>,
    /// Extra cited terms with their types, both in the goal's own context.
    extras: Vec<(Term, Term)>,
}

fn restrict_to_cited(
    env: &Env,
    goal: &Goal,
    cited: &[u32],
    extras: Vec<(String, Term, Term)>,
    budget: &mut KernelBudget,
) -> Result<ArithScope, Wen4ElabError> {
    let kctx = goal.kernel_ctx();
    let n = goal.ctx.len();
    let k = extras.len() as u32;
    let mut ctx = goal.ctx.clone();
    let mut masked = Vec::new();
    for idx in 0..n {
        let db = (n - 1 - idx) as u32;
        if cited.contains(&db) || goal.ctx[idx].entry.val.is_some() {
            continue;
        }
        let sort = infer_type_with_ctx(env, &kctx[..idx], &goal.ctx[idx].entry.ty, budget)?;
        let sort = whnf_with_ctx(env, &kctx[..idx], &sort, budget)?;
        let is_prop = match &sort {
            Term::Sort(l) => level_is_always_zero(l, budget)?,
            _ => false,
        };
        if is_prop {
            ctx[idx].entry.ty = Term::const_simple(CID_TRUE);
            masked.push(db + k);
        }
    }
    let mut kept = Vec::new();
    for (i, (name, term, ty)) in extras.into_iter().enumerate() {
        ctx.push(NamedEntry {
            name,
            role: RoleSlot::Premise,
            entry: LocalEntry {
                ty: ty.shift(i as u32, 0, budget)?,
                val: None,
            },
        });
        kept.push((term, ty));
    }
    Ok(ArithScope {
        ctx,
        masked,
        extras: kept,
    })
}

/// `算得<claim>` with `rest` after it. `scope` is the context the arithmetic may read (the
/// goal's own, or the one `由…` restricted).
#[allow(clippy::too_many_arguments)]
fn arith_step(
    env: &Env,
    goal: &Goal,
    scope: Option<&ArithScope>,
    claim: &str,
    rest: &[ProofStep],
    reg: &DepRegistry<'_>,
    prior_thms: &[PriorTheorem<'_>],
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    check_zero_denom_literal(claim)?;
    // Prove `target` (in the goal's context) from the readable scope; a proof that still names
    // a masked hypothesis is refused (the cited premises were not enough). Extra cited terms
    // are bound back by beta-redexes, so the proof lives in the goal's context.
    let prove = |target: &Term, budget: &mut KernelBudget| -> Result<Option<Term>, Wen4ElabError> {
        let (ctx, masked, extras): (Vec<NamedEntry>, &[u32], &[(Term, Term)]) = match scope {
            Some(sc) => (sc.ctx.clone(), &sc.masked, &sc.extras),
            None => (goal.ctx.clone(), &[], &[]),
        };
        let k = extras.len() as u32;
        let sub = Goal {
            ctx,
            target: target.shift(k, 0, budget)?,
        };
        let proved = try_prove_arith_goal(env, &sub, budget).map_err(|mut e| {
            if scope.is_some() && e.code == "E-WEN4-FARKAS-COUNTERMODEL" {
                e.detail = format!("{} (reading only the premises cited by 由)", e.detail);
            }
            e
        })?;
        let Some(mut pf) = proved else {
            return Ok(None);
        };
        if masked.iter().any(|db| mentions_free_var(&pf, *db, 0)) {
            return Ok(None);
        }
        for (i, (term, ty)) in extras.iter().enumerate().rev() {
            let i = i as u32;
            pf = Term::app(
                Term::lam(RoleSlot::Premise, ty.shift(i, 0, budget)?, pf),
                term.shift(i, 0, budget)?,
            );
        }
        Ok(Some(pf))
    };
    if rest.is_empty() {
        require_claim_is_goal(env, goal, "算得", claim, reg, budget)?;
        if let Some(pf) = prove(&goal.target, budget)? {
            return Ok(pf);
        }
    } else if !claim.is_empty() {
        // A non-final `算得<claim>` proves its claim and pushes it as a hypothesis; a claim
        // that does not read as a proposition states nothing and is refused.
        let locals = goal.locals();
        let Some(claim_ty) = parse_dep_formula(claim, &locals, reg) else {
            return Err(claim_mismatch(
                "算得",
                claim.trim(),
                "does not read as a proposition here",
                &goal.target,
            ));
        };
        if let Some(claim_pf) = prove(&claim_ty, budget)? {
            let mut next_ctx = goal.ctx.clone();
            next_ctx.push(NamedEntry {
                name: String::from(claim.trim()),
                role: RoleSlot::Premise,
                entry: LocalEntry {
                    ty: claim_ty.clone(),
                    val: None,
                },
            });
            let next_goal = Goal {
                ctx: next_ctx,
                target: goal.target.shift(1, 0, budget)?,
            };
            let rest_pf = solve_goal_steps(env, &next_goal, rest, reg, prior_thms, budget, None)?;
            return Ok(Term::app(
                Term::lam(RoleSlot::Premise, claim_ty, rest_pf),
                claim_pf,
            ));
        }
    }
    let cited = if scope.is_some() { " from the cited premises" } else { "" };
    Err(Wen4ElabError::new(
        "E-WEN4-TACTIC-ARITH-FAIL",
        format!("算得 failed to prove '{}'{}", claim, cited),
    ))
}

/// That detail for the synthetic `遂悖` step (`Deduce { premises: [], conclusion: "悖" }`)
/// appended to a `反设` block; `反设` recognises it to report `E-WEN4-TACTIC-REFUTATION-FAIL`.
fn suibei_close_fail_detail() -> String {
    deduce_fail_detail(&[], "悖")
}

fn try_close_false_from_ctx(
    env: &Env,
    goal: &Goal,
    reg: &DepRegistry<'_>,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let kctx = goal.kernel_ctx();
    // 1. Direct `DFalse` hypothesis
    for db in 0..goal.ctx.len() {
        let ty = goal.var_ty(db as u32, budget)?;
        let tw = whnf_with_ctx(env, &kctx, &ty, budget)?;
        if matches!(tw, Term::Const(CID_FALSE, _)) {
            return Ok(Some(Term::Var(db as u32)));
        }
    }
    // 2. Direct contradiction `h_p : P` and `h_np : P -> DFalse`
    for db_np in 0..goal.ctx.len() {
        let np_ty = goal.var_ty(db_np as u32, budget)?;
        let nw = whnf_with_ctx(env, &kctx, &np_ty, budget)?;
        if let Term::Pi { dom, cod, .. } = nw {
            let cw = whnf_with_ctx(env, &kctx, &cod, budget)?;
            if matches!(cw, Term::Const(CID_FALSE, _)) {
                for db_p in 0..goal.ctx.len() {
                    let p_ty = goal.var_ty(db_p as u32, budget)?;
                    if is_def_eq_with_ctx(env, &kctx, &p_ty, &dom, budget)? {
                        return Ok(Some(Term::app(
                            Term::Var(db_np as u32),
                            Term::Var(db_p as u32),
                        )));
                    }
                }
            }
        }
    }
    // 3. Constructor clash in any `DEq` hypothesis
    for db in 0..goal.ctx.len() {
        let h_ty = goal.var_ty(db as u32, budget)?;
        if let Some(pf) = try_prove_ctor_clash(
            env,
            &kctx,
            Term::Var(db as u32),
            &h_ty,
            reg,
            budget,
        )? {
            return Ok(Some(pf));
        }
    }
    // 4. Linear arithmetic refutation (Farkas LCF, constructive, 0-axiom).
    match crate::farkas_lcf::refute_ctx(env, &kctx, budget) {
        Ok(Some(pf)) => return Ok(Some(pf)),
        Ok(None) => {}
        Err(e) if e.code == "E-WEN4-TACTIC-ARITH-FAIL" => {}
        Err(e) => return Err(e),
    }
    Ok(None)
}

fn pat_mentions_meta(t: &Term, depth: u32, num_metas: usize) -> bool {
    match t {
        Term::Sort(_) | Term::Const(_, _) => false,
        Term::Var(i) => *i >= depth && ((*i - depth) as usize) < num_metas,
        Term::Pi { dom, cod, .. } | Term::Lam { dom, body: cod, .. } => {
            pat_mentions_meta(dom, depth, num_metas)
                || pat_mentions_meta(cod, depth + 1, num_metas)
        }
        Term::App(f, a) => {
            pat_mentions_meta(f, depth, num_metas) || pat_mentions_meta(a, depth, num_metas)
        }
        Term::Let { dom, val, body } => {
            pat_mentions_meta(dom, depth, num_metas)
                || pat_mentions_meta(val, depth, num_metas)
                || pat_mentions_meta(body, depth + 1, num_metas)
        }
        Term::Quote { inner, .. } => pat_mentions_meta(inner, depth, num_metas),
    }
}

/// `true` iff `t` mentions one of the `d` innermost bound variables (`Var(0..d)` at the top).
fn mentions_bound_below(t: &Term, d: u32) -> bool {
    fn go(t: &Term, under: u32, d: u32) -> bool {
        match t {
            Term::Var(i) => *i >= under && *i < under + d,
            Term::Sort(_) | Term::Const(..) => false,
            Term::Pi { dom, cod: body, .. } | Term::Lam { dom, body, .. } => {
                go(dom, under, d) || go(body, under + 1, d)
            }
            Term::App(f, a) => go(f, under, d) || go(a, under, d),
            Term::Let { dom, val, body } => go(dom, under, d) || go(val, under, d) || go(body, under + 1, d),
            Term::Quote { inner, .. } => go(inner, under, d),
        }
    }
    go(t, 0, d)
}

/// First-order unification of a pattern term (under `num_metas` outer vars) against a concrete term.
/// `ctx` is the goal context extended by the `depth` binders both sides share; metas live in the
/// goal context, so a meta met under them is assigned the actual term lowered out of the binders,
/// and fails if that term mentions one of them (no higher-order unification).
#[allow(clippy::too_many_arguments)]
fn unify_pattern(
    env: &Env,
    ctx: &[LocalEntry],
    pat: &Term,
    depth: u32,
    num_metas: usize,
    actual: &Term,
    metas: &mut [Option<Term>],
    budget: &mut KernelBudget,
) -> Result<bool, Wen4ElabError> {
    if let Term::Var(i) = pat {
        if *i >= depth {
            let meta_rev = (*i - depth) as usize;
            if meta_rev < num_metas {
                let meta_idx = num_metas - 1 - meta_rev;
                if let Some(ref existing) = metas[meta_idx] {
                    let existing = existing.shift(depth, 0, budget)?;
                    return Ok(is_def_eq_with_ctx(env, ctx, &existing, actual, budget)?);
                }
                if mentions_bound_below(actual, depth) {
                    return Ok(false);
                }
                let mut low = actual.clone();
                for _ in 0..depth {
                    low = low.subst_var(0, &Term::Sort(Level::Zero), budget)?;
                }
                metas[meta_idx] = Some(low);
                return Ok(true);
            }
        }
    }
    let (ph, pargs) = pat.collect_app_spine();
    let (ah, aargs) = actual.collect_app_spine();
    // A pattern head `Var(i)` beyond the metas is a goal-context variable, `num_metas` higher.
    let heads_match = match (ph, ah) {
        (Term::Var(i), Term::Var(j)) if *i >= depth + num_metas as u32 => *j == *i - num_metas as u32,
        _ => ph == ah,
    };
    if pargs.len() == aargs.len() && !pargs.is_empty() && heads_match {
        for (pa, aa) in pargs.iter().zip(aargs.iter()) {
            if !unify_pattern(env, ctx, pa, depth, num_metas, aa, metas, budget)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let binders = match (pat, actual) {
        (Term::Pi { dom: pd, cod: pc, .. }, Term::Pi { dom: ad, cod: ac, .. })
        | (Term::Lam { dom: pd, body: pc, .. }, Term::Lam { dom: ad, body: ac, .. }) => Some((pd, pc, ad, ac)),
        _ => None,
    };
    if let Some((pd, pc, ad, ac)) = binders {
        if unify_pattern(env, ctx, pd, depth, num_metas, ad, metas, budget)? {
            let mut ext = ctx.to_vec();
            ext.push(LocalEntry {
                ty: ad.as_ref().clone(),
                val: None,
            });
            return unify_pattern(env, &ext, pc, depth + 1, num_metas, ac, metas, budget);
        }
    }
    if !pat_mentions_meta(pat, depth, num_metas) {
        // Meta-free: lower the goal-context variables (which sit above the metas) into `ctx`.
        let mut low = pat.clone();
        if num_metas > 0 && crate::rat_diff_expr::has_loose_var(pat, depth + num_metas as u32) {
            for _ in 0..num_metas {
                low = low.subst_var(depth, &Term::Sort(Level::Zero), budget)?;
            }
        }
        if is_def_eq_with_ctx(env, ctx, &low, actual, budget)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `true` iff `t` (a pattern under `num_metas` metas, at binder depth `depth`) mentions a meta
/// that is still unassigned in `metas`.
fn mentions_unassigned_meta(t: &Term, depth: u32, metas: &[Option<Term>]) -> bool {
    let n = metas.len();
    match t {
        Term::Sort(_) | Term::Const(_, _) => false,
        Term::Var(i) => {
            *i >= depth && ((*i - depth) as usize) < n && metas[n - 1 - (*i - depth) as usize].is_none()
        }
        Term::Pi { dom, cod, .. } | Term::Lam { dom, body: cod, .. } => {
            mentions_unassigned_meta(dom, depth, metas) || mentions_unassigned_meta(cod, depth + 1, metas)
        }
        Term::App(f, a) => mentions_unassigned_meta(f, depth, metas) || mentions_unassigned_meta(a, depth, metas),
        Term::Let { dom, val, body } => {
            mentions_unassigned_meta(dom, depth, metas)
                || mentions_unassigned_meta(val, depth, metas)
                || mentions_unassigned_meta(body, depth + 1, metas)
        }
        Term::Quote { inner, .. } => mentions_unassigned_meta(inner, depth, metas),
    }
}

/// A proof of `expected_concl` from `head_term : head_ty` by instantiating `head_ty`'s binders.
/// The whole target is matched first (partial peeling against a Π suffix); failing that, the
/// target's leading binder (`凡`, `若…则`, `非`) is introduced and the body proved under it, so a
/// binder may be instantiated by a term that mentions the target's own bound variable.
fn try_instantiate_to(
    env: &Env,
    goal: &Goal,
    head_term: Term,
    head_ty: &Term,
    expected_concl: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if let Some(t) = instantiate_whole(env, goal, head_term.clone(), head_ty, expected_concl, budget)? {
        return Ok(Some(t));
    }
    let kctx = goal.kernel_ctx();
    let Term::Pi { role, dom, cod } = whnf_with_ctx(env, &kctx, expected_concl, budget)? else {
        return Ok(None);
    };
    let mut ctx = goal.ctx.clone();
    ctx.push(NamedEntry {
        name: String::new(),
        role,
        entry: LocalEntry {
            ty: dom.as_ref().clone(),
            val: None,
        },
    });
    let inner = Goal { ctx, target: cod.as_ref().clone() };
    let body = try_instantiate_to(
        env,
        &inner,
        head_term.shift(1, 0, budget)?,
        &head_ty.shift(1, 0, budget)?,
        &cod,
        budget,
    )?;
    Ok(body.map(|b| Term::lam(role, *dom, b)))
}

/// `try_instantiate_to` without binder introduction: `head_ty` itself, or its Π-suffix after
/// `k` peeled binders, matched against the whole of `expected_concl`.
fn instantiate_whole(
    env: &Env,
    goal: &Goal,
    head_term: Term,
    head_ty: &Term,
    expected_concl: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let kctx = goal.kernel_ctx();
    if is_def_eq_with_ctx(env, &kctx, head_ty, expected_concl, budget)? {
        return Ok(Some(head_term));
    }

    // Peel outer Pi binders (head-reducing a non-Pi rest such as `DNot P` to `P → DFalse`); each
    // domain is sorted under the binders peeled before it. `suffixes[k]` is the type left after
    // peeling `k` binders, in its unreduced form.
    let mut cur = head_ty.clone();
    let mut binder_tys: Vec<(Term, bool)> = Vec::new();
    let mut suffixes: Vec<Term> = vec![cur.clone()];
    let mut binder_ctx = kctx.clone();
    loop {
        let pi = if matches!(cur, Term::Pi { .. }) {
            cur.clone()
        } else {
            let w = whnf_with_ctx(env, &binder_ctx, &cur, budget)?;
            if !matches!(w, Term::Pi { .. }) {
                break;
            }
            w
        };
        let Term::Pi { dom, cod, .. } = pi else {
            break;
        };
        let sort_t = infer_type_with_ctx(env, &binder_ctx, &dom, budget);
        let is_prop = matches!(sort_t, Ok(Term::Sort(l)) if l == Level::Zero);
        binder_ctx.push(LocalEntry {
            ty: dom.as_ref().clone(),
            val: None,
        });
        binder_tys.push((*dom, is_prop));
        cur = *cod;
        suffixes.push(cur.clone());
    }
    if binder_tys.is_empty() {
        return Ok(None);
    }

    // Partial peeling: the conclusion pattern is the Pi-suffix after `k` binders, tried from all
    // binders down to one (an expected `P → DFalse` matches a suffix, not the final `DFalse`).
    for k in (1..=binder_tys.len()).rev() {
        let mut metas: Vec<Option<Term>> = vec![None; k];
        if !unify_pattern(env, &kctx, &suffixes[k], 0, k, expected_concl, &mut metas, budget)? {
            continue;
        }
        if let Some(t) = fill_binders_from_ctx(
            env,
            goal,
            &kctx,
            &head_term,
            &binder_tys[..k],
            0,
            &mut metas,
            expected_concl,
            budget,
        )? {
            return Ok(Some(t));
        }
    }
    Ok(None)
}

/// Hypothesis-driven instantiation of the peeled binders `binders[idx..]`: a `Prop` binder not
/// fixed by the conclusion is filled by a goal-context hypothesis whose type unifies with its
/// domain (a pattern over the earlier binders), which may assign still-unknown value binders.
/// Backtracks over hypotheses; the kernel's `infer_type` + `is_def_eq` on the applied term is
/// the final arbiter.
#[allow(clippy::too_many_arguments)]
fn fill_binders_from_ctx(
    env: &Env,
    goal: &Goal,
    kctx: &[LocalEntry],
    head_term: &Term,
    binders: &[(Term, bool)],
    idx: usize,
    metas: &mut Vec<Option<Term>>,
    expected_concl: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if idx == binders.len() {
        let mut args = Vec::with_capacity(metas.len());
        for m in metas.iter() {
            let Some(a) = m else {
                return Ok(None);
            };
            args.push(a.clone());
        }
        let inst_term = apps(head_term.clone(), args);
        let Ok(inst_ty) = infer_type_with_ctx(env, kctx, &inst_term, budget) else {
            return Ok(None);
        };
        return Ok(if is_def_eq_with_ctx(env, kctx, &inst_ty, expected_concl, budget)? {
            Some(inst_term)
        } else {
            None
        });
    }
    let (dom, is_prop) = &binders[idx];
    if metas[idx].is_some() || !*is_prop {
        // Already fixed, or a value binder that a later `Prop` binder may still determine.
        return fill_binders_from_ctx(env, goal, kctx, head_term, binders, idx + 1, metas, expected_concl, budget);
    }
    let fully_known = !mentions_unassigned_meta(dom, 0, &metas[..idx]);
    let inst_dom = if fully_known {
        // Substitute earlier args into dom, innermost binder first: binder `j` is then `Var(0)`
        // beneath the `j` binders still open, so its goal-context argument is shifted by `j`.
        let mut d = dom.clone();
        for j in (0..idx).rev() {
            let arg = match &metas[j] {
                Some(a) => a.shift(j as u32, 0, budget)?,
                None => Term::Sort(Level::Zero),
            };
            d = d.subst_var(0, &arg, budget)?;
        }
        Some(d)
    } else {
        None
    };
    for db in 0..goal.ctx.len() {
        let h_ty = goal.var_ty(db as u32, budget)?;
        let saved = metas.clone();
        let ok = match &inst_dom {
            Some(d) => is_def_eq_with_ctx(env, kctx, &h_ty, d, budget)?,
            None => unify_pattern(env, kctx, dom, 0, idx, &h_ty, &mut metas[..idx], budget)?,
        };
        if ok {
            metas[idx] = Some(Term::Var(db as u32));
            if let Some(t) = fill_binders_from_ctx(
                env,
                goal,
                kctx,
                head_term,
                binders,
                idx + 1,
                metas,
                expected_concl,
                budget,
            )? {
                return Ok(Some(t));
            }
        }
        *metas = saved;
    }
    Ok(None)
}

fn find_hyp_or_thm(
    env: &Env,
    goal: &Goal,
    name: &str,
    prior_thms: &[PriorTheorem<'_>],
    budget: &mut KernelBudget,
) -> Result<Option<(Term, Term)>, Wen4ElabError> {
    let n = name.trim();
    if let Some((db, _)) = goal.lookup_name_rev(n) {
        return Ok(Some((Term::Var(db), goal.var_ty(db, budget)?)));
    }
    if n == "前设" {
        if let Some((db, _)) = goal.lookup_name_rev("前设一") {
            return Ok(Some((Term::Var(db), goal.var_ty(db, budget)?)));
        }
    }
    if n == "归设" {
        // Unique `<x>归` induction hypothesis in context
        let mut matches: Vec<(Term, Term)> = Vec::new();
        for (db, ne) in goal.ctx.iter().rev().enumerate() {
            if ne.name.ends_with('归') {
                matches.push((Term::Var(db as u32), goal.var_ty(db as u32, budget)?));
            }
        }
        if matches.len() == 1 {
            return Ok(Some(matches.remove(0)));
        }
    }
    if let Some(pt) = prior_thms.iter().rev().find(|t| t.name == n) {
        // The most recent declaration carrying the name is the one a reader means. If it is
        // not yet formalised, the citation is refused: it must not resolve silently to an
        // older (or imported) checked theorem of the same name.
        if !pt.checked {
            return Err(Wen4ElabError::new(
                "E-WEN4-TACTIC-CITES-UNFORMALISED",
                format!(
                    "a proof cites '{}', a sentence that is not yet formalised (its kernel \
                     certificate checks a template or skeleton, not the written sentence)",
                    n
                ),
            ));
        }
        // Closed theorem type shifts seamlessly into any context
        let ty_in_ctx = pt.ty.shift(goal.ctx.len() as u32, 0, budget)?;
        return Ok(Some((Term::const_simple(pt.cid), ty_in_ctx)));
    }
    let _ = env;
    Ok(None)
}

/// Farkas equality (antisymmetry of two linear `≤`) for an identity the ring provers rejected;
/// `None` when it does not follow linearly, so the caller keeps the ring prover's outcome.
fn try_farkas_eq(
    env: &Env,
    kctx: &[LocalEntry],
    goal: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    // Any Farkas failure (countermodel, unsupported shape) leaves the ring outcome standing.
    Ok(crate::farkas_lcf::prove_linear_goal(env, kctx, goal, budget).ok().flatten())
}

/// `DSRatEq lhs rhs` by the field prover, else (on `E-WEN4-TACTIC-ARITH-FAIL` only) by a linear
/// derivation from the hypotheses; when neither works the field prover's error is returned.
fn prove_srat_eq_ring_then_farkas(
    env: &Env,
    kctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    goal: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    match prove_dsrat_eq_with_ctx(env, kctx, lhs, rhs, budget) {
        Ok(pf) => Ok(Some(pf)),
        Err(e) if e.code == "E-WEN4-TACTIC-ARITH-FAIL" => match try_farkas_eq(env, kctx, goal, budget)? {
            Some(pf) => Ok(Some(pf)),
            None => Err(e),
        },
        Err(e) => Err(e),
    }
}

fn try_prove_arith_goal(
    env: &Env,
    goal: &Goal,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    // A goal headed by a defined predicate is proved as the proposition its body states (the
    // kernel accepts the proof at the goal by δ; for bodies headed by an inductive relation this
    // is exactly the target the `whnf` below reached before).
    if let Some(body) = crate::farkas_lcf::unfold_defined_prop(env, &goal.target, budget)? {
        let unfolded = Goal {
            ctx: goal.ctx.clone(),
            target: body,
        };
        return try_prove_arith_goal(env, &unfolded, budget);
    }
    let kctx = goal.kernel_ctx();
    if let Some((lhs, rhs)) = decompose_dsrat_eq(&goal.target) {
        return prove_srat_eq_ring_then_farkas(env, &kctx, lhs, rhs, &goal.target, budget);
    }
    if let Some((lhs, rhs)) = decompose_dint_eq(&goal.target) {
        if let Some(pf) = prove_dint_eq_with_ctx(env, &kctx, lhs, rhs, budget)? {
            return Ok(Some(pf));
        }
        return try_farkas_eq(env, &kctx, &goal.target, budget);
    }
    let tw = if decompose_deq(&goal.target).is_some()
        || decompose_dle(&goal.target).is_some()
        || decompose_dlt(&goal.target).is_some()
    {
        goal.target.clone()
    } else {
        whnf_with_ctx(env, &kctx, &goal.target, budget)?
    };
    if let Some((lhs, rhs)) = decompose_dsrat_eq(&tw) {
        return prove_srat_eq_ring_then_farkas(env, &kctx, lhs, rhs, &tw, budget);
    }
    if let Some((lhs, rhs)) = decompose_dint_eq(&tw) {
        if let Some(pf) = prove_dint_eq_with_ctx(env, &kctx, lhs, rhs, budget)? {
            return Ok(Some(pf));
        }
        return try_farkas_eq(env, &kctx, &tw, budget);
    }
    if let Some((_, ty, lhs, rhs)) = decompose_deq(&tw) {
        if whnf_with_ctx(env, &kctx, ty, budget)? == nat() {
            if let Some(pf) = prove_term_semiring_eq(env, &kctx, lhs, rhs, budget)? {
                return Ok(Some(pf));
            }
            if let Some(pf) = try_farkas_eq(env, &kctx, &tw, budget)? {
                return Ok(Some(pf));
            }
        }
    }
    let tw_sides = whnf_prop_sides(env, &kctx, &tw, budget)?;
    if let Some((a, b)) = decompose_dle(&tw_sides) {
        if is_def_eq_with_ctx(env, &kctx, a, b, budget)? {
            return Ok(Some(Term::app(Term::const_simple(CID_LE_REFL), a.clone())));
        }
        if is_def_eq_with_ctx(env, &kctx, a, &zero(), budget)? {
            return Ok(Some(Term::app(Term::const_simple(CID_LE_ZERO), b.clone())));
        }
        if let (Some(va), Some(vb)) = (decompose_ground_nat(a), decompose_ground_nat(b)) {
            if va <= vb {
                return Ok(Some(build_ground_le_proof(va, vb)));
            }
        }
    }
    if let Some((a, b)) = decompose_dlt(&tw_sides) {
        if let (Some(va), Some(vb)) = (decompose_ground_nat(a), decompose_ground_nat(b)) {
            if va < vb {
                return Ok(Some(build_ground_le_proof(va + 1, vb)));
            }
        }
    }
    // Farkas LCF: linear `≤`/`<` goals over DNat/DInt/DSRat and `DFalse` from linear hypotheses.
    // A satisfiable negation fails closed with `E-WEN4-FARKAS-COUNTERMODEL` (propagated).
    for cand in [&goal.target, &tw] {
        if crate::farkas_lcf::is_linear_goal(cand) {
            return crate::farkas_lcf::prove_linear_goal(env, &kctx, cand, budget);
        }
    }
    Ok(None)
}

fn solve_goal_steps(
    env: &Env,
    goal: &Goal,
    steps: &[ProofStep],
    reg: &DepRegistry<'_>,
    prior_thms: &[PriorTheorem<'_>],
    budget: &mut KernelBudget,
    pending_hint: Option<String>,
) -> Result<Term, Wen4ElabError> {
    if steps.is_empty() {
        return Err(Wen4ElabError::new(
            "E-WEN4-TACTIC-INCOMPLETE-PROOF",
            "tactic block ended with remaining open goal",
        ));
    }

    let step = &steps[0];
    let rest = &steps[1..];
    let kctx = goal.kernel_ctx();

    match step {
        ProofStep::LocalLet { var, expr } => {
            check_zero_denom_literal(expr)?;
            let locals = goal.locals();
            let (val_t, val_ty) = parse_dep_term(expr, &locals, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-TACTIC-PARSE",
                    format!("failed to parse local let '{} = {}'", var, expr),
                )
            })?;
            let mut sub_ctx = goal.ctx.clone();
            sub_ctx.push(NamedEntry {
                name: var.clone(),
                role: carrier_slot(&val_ty),
                entry: LocalEntry {
                    ty: val_ty.clone(),
                    val: Some(val_t.clone()),
                },
            });
            let sub_target = goal.target.shift(1, 0, budget)?;
            let sub_goal = Goal {
                ctx: sub_ctx,
                target: sub_target,
            };
            let body_pf = solve_goal_steps(env, &sub_goal, rest, reg, prior_thms, budget, None)?;
            Ok(Term::let_in(val_ty, val_t, body_pf))
        }

        ProofStep::Refl => {
            if !rest.is_empty() {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-EXTRA-STEPS",
                    "unexpected steps after 得自同",
                ));
            }
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            let Some((lvl, ty, lhs, rhs)) = decompose_deq(&tw) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-REFL-FAIL",
                    "得自同 requires equality goal (DEq)",
                ));
            };
            if !is_def_eq_with_ctx(env, &kctx, lhs, rhs, budget)? {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-REFL-FAIL",
                    "得自同 failed: LHS and RHS are not definitionally equal",
                ));
            }
            Ok(eq_refl(lvl.clone(), ty.clone(), lhs.clone()))
        }

        ProofStep::Arith { claim } => {
            arith_step(env, goal, None, claim, rest, reg, prior_thms, budget)
        }

        ProofStep::Induction { target: var, branches } => {
            if !rest.is_empty() {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-EXTRA-STEPS",
                    "unexpected steps after 循…而归",
                ));
            }
            let Some((db_x, _)) = goal.lookup_name_rev(var) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-UNKNOWN-VAR",
                    format!("循 inducts on unknown variable '{}'", var),
                ));
            };
            let v_idx = goal.ctx.len() - 1 - (db_x as usize);
            let var_ty_shifted = goal.var_ty(db_x, budget)?;
            let ind_ty = whnf_with_ctx(env, &kctx, &var_ty_shifted, budget)?;
            let Some(ind_data) = resolve_ind_data(&ind_ty, reg) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-NON-INDUCTIVE",
                    format!("循 variable '{}' does not have inductive type", var),
                ));
            };

            // Verify branch coverage: exact match on every ctor, no missing, no duplicates
            let mut ordered_branches: Vec<Option<&Vec<ProofStep>>> =
                vec![None; ind_data.ctors.len()];
            for (b_ctor, b_steps) in branches {
                let Some(c_idx) = ind_data.ctors.iter().position(|c| &c.name == b_ctor) else {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-IND-BRANCH",
                        format!("unknown induction branch constructor '{}'", b_ctor),
                    ));
                };
                if ordered_branches[c_idx].is_some() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-IND-BRANCH",
                        format!("duplicate induction branch '{}'", b_ctor),
                    ));
                }
                ordered_branches[c_idx] = Some(b_steps);
            }
            for (c_idx, b) in ordered_branches.iter().enumerate() {
                if b.is_none() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-IND-BRANCH",
                        format!(
                            "missing induction branch for constructor '{}'",
                            ind_data.ctors[c_idx].name
                        ),
                    ));
                }
            }

            // Check if any suffix entry after `v_idx` depends on `Var` at `v_idx`
            let mut suffix_depends = false;
            for k in (v_idx + 1)..goal.ctx.len() {
                let rel_db = (k - 1 - v_idx) as u32;
                if mentions_free_var(&goal.ctx[k].entry.ty, rel_db, 0)
                    || goal.ctx[k]
                        .entry
                        .val
                        .as_ref()
                        .map_or(false, |v| mentions_free_var(v, rel_db, 0))
                {
                    suffix_depends = true;
                    break;
                }
            }

            if suffix_depends {
                // Dependent suffix: revert entries after `v_idx` into `Pi`s on `target`, induct at `v_idx`, re-intro!
                let mut reverted_target = goal.target.clone();
                let reverted_entries: Vec<NamedEntry> = goal.ctx[(v_idx + 1)..].to_vec();
                for ne in reverted_entries.iter().rev() {
                    if let Some(ref val) = ne.entry.val {
                        reverted_target =
                            Term::let_in(ne.entry.ty.clone(), val.clone(), reverted_target);
                    } else {
                        reverted_target =
                            Term::pi(ne.role, ne.entry.ty.clone(), reverted_target);
                    }
                }
                let prefix_ctx: Vec<NamedEntry> = goal.ctx[..=v_idx].to_vec();
                let motive_body = abstract_var_for_motive(&reverted_target, 0, 0, budget)?;
                let motive = Term::lam(RoleSlot::Motive, ind_data.ind_ty.clone(), motive_body.clone());

                let mut minors = Vec::with_capacity(ind_data.ctors.len());
                for (c_idx, ctor) in ind_data.ctors.iter().enumerate() {
                    let b_steps = ordered_branches[c_idx].unwrap();
                    let mut minor_ctx = prefix_ctx.clone();
                    let mut minor_binders: Vec<(RoleSlot, Term)> = Vec::new();
                    for (fname, fty, _) in &ctor.fields {
                        let shifted_fty = fty.shift(prefix_ctx.len() as u32, 0, budget)?;
                        minor_ctx.push(NamedEntry {
                            name: fname.clone(),
                            role: RoleSlot::Value,
                            entry: LocalEntry {
                                ty: shifted_fty.clone(),
                                val: None,
                            },
                        });
                        minor_binders.push((RoleSlot::Value, shifted_fty));
                    }
                    let rec_indices: Vec<usize> = ctor
                        .fields
                        .iter()
                        .enumerate()
                        .filter(|(_, (_, _, is_rec))| *is_rec)
                        .map(|(i, _)| i)
                        .collect();
                    let rec_count = rec_indices.len();
                    for (r_pos, &f_i) in rec_indices.iter().enumerate() {
                        let f_db = (r_pos + ctor.fields.len() - 1 - f_i) as u32;
                        let mot_shifted =
                            motive_body.shift((ctor.fields.len() + r_pos) as u32, 1, budget)?;
                        let ih_ty = mot_shifted.subst_var(0, &Term::Var(f_db), budget)?;
                        minor_ctx.push(NamedEntry {
                            name: format!("{}归", ctor.fields[f_i].0),
                            role: RoleSlot::Premise,
                            entry: LocalEntry {
                                ty: ih_ty.clone(),
                                val: None,
                            },
                        });
                        minor_binders.push((RoleSlot::Premise, ih_ty));
                    }

                    // Build ctor_app in `[prefix_ctx, fields, ihs]`
                    let mut ctor_app = Term::const_simple(ctor.cid);
                    for f_i in 0..ctor.fields.len() {
                        let f_db = (rec_count + ctor.fields.len() - 1 - f_i) as u32;
                        ctor_app = Term::app(ctor_app, Term::Var(f_db));
                    }
                    let mot_shifted_final = motive_body
                        .shift((ctor.fields.len() + rec_count) as u32, 1, budget)?;
                    let mut branch_target =
                        mot_shifted_final.subst_var(0, &ctor_app, budget)?;

                    // Re-introduce reverted entries!
                    let mut reintro_binders: Vec<(RoleSlot, Term)> = Vec::new();
                    for rev_ne in &reverted_entries {
                        if let Term::Pi { role, dom, cod } = branch_target {
                            minor_ctx.push(NamedEntry {
                                name: rev_ne.name.clone(),
                                role,
                                entry: LocalEntry {
                                    ty: dom.as_ref().clone(),
                                    val: None,
                                },
                            });
                            reintro_binders.push((role, *dom));
                            branch_target = *cod;
                        }
                    }

                    let sub_goal = Goal {
                        ctx: minor_ctx,
                        target: branch_target,
                    };
                    let mut pf =
                        solve_goal_steps(env, &sub_goal, b_steps, reg, prior_thms, budget, None)?;
                    for (role, dom) in reintro_binders.into_iter().rev() {
                        pf = Term::lam(role, dom, pf);
                    }
                    for (role, dom) in minor_binders.into_iter().rev() {
                        pf = Term::lam(role, dom, pf);
                    }
                    minors.push(pf);
                }

                let mut rec_args = Vec::with_capacity(2 + minors.len());
                rec_args.push(motive);
                rec_args.extend(minors);
                rec_args.push(Term::Var(db_x));
                let mut pf = apps(
                    Term::const_with(ind_data.rec_id, vec![Level::zero()]),
                    rec_args,
                );
                // Re-apply reverted hypothesis vars (only non-let entries take App)
                for (offset, rev_ne) in reverted_entries.iter().enumerate() {
                    if rev_ne.entry.val.is_none() {
                        let rev_db = (reverted_entries.len() - 1 - offset) as u32;
                        pf = Term::app(pf, Term::Var(rev_db));
                    }
                }
                return Ok(pf);
            }

            // Fast path: no suffix entry depends on `Var(db_x)`
            let motive_body = abstract_var_for_motive(&goal.target, db_x, 0, budget)?;
            let motive = Term::lam(RoleSlot::Motive, ind_data.ind_ty.clone(), motive_body.clone());
            let mut minors = Vec::with_capacity(ind_data.ctors.len());
            for (c_idx, ctor) in ind_data.ctors.iter().enumerate() {
                let b_steps = ordered_branches[c_idx].unwrap();
                let mut minor_ctx = goal.ctx.clone();
                let mut minor_binders: Vec<(RoleSlot, Term)> = Vec::new();
                for (fname, fty, _) in &ctor.fields {
                    let shifted_fty = fty.shift(goal.ctx.len() as u32, 0, budget)?;
                    minor_ctx.push(NamedEntry {
                        name: fname.clone(),
                        role: RoleSlot::Value,
                        entry: LocalEntry {
                            ty: shifted_fty.clone(),
                            val: None,
                        },
                    });
                    minor_binders.push((RoleSlot::Value, shifted_fty));
                }
                let rec_indices: Vec<usize> = ctor
                    .fields
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, _, is_rec))| *is_rec)
                    .map(|(i, _)| i)
                    .collect();
                let rec_count = rec_indices.len();
                for (r_pos, &f_i) in rec_indices.iter().enumerate() {
                    let f_db = (r_pos + ctor.fields.len() - 1 - f_i) as u32;
                    let mot_shifted =
                        motive_body.shift((ctor.fields.len() + r_pos) as u32, 1, budget)?;
                    let ih_ty = mot_shifted.subst_var(0, &Term::Var(f_db), budget)?;
                    minor_ctx.push(NamedEntry {
                        name: format!("{}归", ctor.fields[f_i].0),
                        role: RoleSlot::Premise,
                        entry: LocalEntry {
                            ty: ih_ty.clone(),
                            val: None,
                        },
                    });
                    minor_binders.push((RoleSlot::Premise, ih_ty));
                }
                let mut ctor_app = Term::const_simple(ctor.cid);
                for f_i in 0..ctor.fields.len() {
                    let f_db = (rec_count + ctor.fields.len() - 1 - f_i) as u32;
                    ctor_app = Term::app(ctor_app, Term::Var(f_db));
                }
                let mot_shifted_final =
                    motive_body.shift((ctor.fields.len() + rec_count) as u32, 1, budget)?;
                let branch_target = mot_shifted_final.subst_var(0, &ctor_app, budget)?;
                let sub_goal = Goal {
                    ctx: minor_ctx,
                    target: branch_target,
                };
                let mut pf =
                    solve_goal_steps(env, &sub_goal, b_steps, reg, prior_thms, budget, None)?;
                for (role, dom) in minor_binders.into_iter().rev() {
                    pf = Term::lam(role, dom, pf);
                }
                minors.push(pf);
            }
            let mut rec_args = Vec::with_capacity(2 + minors.len());
            rec_args.push(motive);
            rec_args.extend(minors);
            rec_args.push(Term::Var(db_x));
            Ok(apps(
                Term::const_with(ind_data.rec_id, vec![Level::zero()]),
                rec_args,
            ))
        }

        ProofStep::CaseSplit { target: scrut_s, branches } => {
            if !rest.is_empty() {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-EXTRA-STEPS",
                    "unexpected steps after 分…为枝",
                ));
            }
            let locals = goal.locals();
            let (scrut_t, scrut_ty) = if let Some((db, _)) = goal
                .lookup_name_rev(scrut_s)
                .or_else(|| (scrut_s == "前设").then(|| goal.lookup_name_rev("前设一")).flatten())
            {
                (Term::Var(db), goal.var_ty(db, budget)?)
            } else {
                parse_dep_term(scrut_s, &locals, reg).ok_or_else(|| {
                    Wen4ElabError::new(
                        "E-WEN4-TACTIC-UNKNOWN-VAR",
                        format!("分 cannot resolve target '{}'", scrut_s),
                    )
                })?
            };
            let scrut_ty_w = whnf_with_ctx(env, &kctx, &scrut_ty, budget)?;

            // Mode A: `DOr P Q` hypothesis case split
            if let Some((left_p, right_q)) = decompose_dor(&scrut_ty_w) {
                if branches.len() != 2 {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-CASE-BRANCH",
                        "分 on DOr requires exactly 2 branches",
                    ));
                }
                let find_branch = |keys: &[&str], fallback: usize| -> &(String, Vec<ProofStep>) {
                    branches
                        .iter()
                        .find(|(k, _)| keys.iter().any(|pat| k.contains(pat)))
                        .unwrap_or(&branches[fallback])
                };
                let (l_name, l_steps) = find_branch(&["左"], 0);
                let (r_name, r_steps) = find_branch(&["右"], 1);
                require_label_claim_if_prop(env, goal, "分…为枝", l_name, "the left case", left_p, reg, budget)?;
                require_label_claim_if_prop(env, goal, "分…为枝", r_name, "the right case", right_q, reg, budget)?;
                let shifted_target = goal.target.shift(1, 0, budget)?;
                let l_goal = Goal {
                    ctx: {
                        let mut c = goal.ctx.clone();
                        c.push(NamedEntry {
                            name: l_name.clone(),
                            role: RoleSlot::Premise,
                            entry: LocalEntry {
                                ty: left_p.clone(),
                                val: None,
                            },
                        });
                        c
                    },
                    target: shifted_target.clone(),
                };
                let r_goal = Goal {
                    ctx: {
                        let mut c = goal.ctx.clone();
                        c.push(NamedEntry {
                            name: r_name.clone(),
                            role: RoleSlot::Premise,
                            entry: LocalEntry {
                                ty: right_q.clone(),
                                val: None,
                            },
                        });
                        c
                    },
                    target: shifted_target,
                };
                let l_pf = Term::lam(
                    RoleSlot::Premise,
                    left_p.clone(),
                    solve_goal_steps(env, &l_goal, l_steps, reg, prior_thms, budget, None)?,
                );
                let r_pf = Term::lam(
                    RoleSlot::Premise,
                    right_q.clone(),
                    solve_goal_steps(env, &r_goal, r_steps, reg, prior_thms, budget, None)?,
                );
                let motive = Term::lam(
                    RoleSlot::Motive,
                    scrut_ty_w.clone(),
                    goal.target.shift(1, 0, budget)?,
                );
                return Ok(apps(
                    Term::const_simple(CID_OR_REC),
                    vec![
                        left_p.clone(),
                        right_q.clone(),
                        motive,
                        l_pf,
                        r_pf,
                        scrut_t,
                    ],
                ));
            }

            // Mode B: Inductive value / variable case split (same eliminator as Induction)
            let Some(ind_data) = resolve_ind_data(&scrut_ty_w, reg) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-NON-INDUCTIVE",
                    format!("分 target '{}' is neither DOr nor inductive ADT", scrut_s),
                ));
            };
            // If scrutinee is a plain local variable `Var(db)`, delegate cleanly as non-recursive Induction!
            if matches!(scrut_t, Term::Var(_)) {
                let synth_ind = ProofStep::Induction {
                    target: scrut_s.clone(),
                    branches: branches.clone(),
                };
                return solve_goal_steps(env, goal, &[synth_ind], reg, prior_thms, budget, None);
            }
            // Arbitrary expression scrutinee: constant motive eliminating into `goal.target`
            let mut ordered_branches: Vec<Option<&Vec<ProofStep>>> =
                vec![None; ind_data.ctors.len()];
            for (b_ctor, b_steps) in branches {
                let Some(c_idx) = ind_data.ctors.iter().position(|c| &c.name == b_ctor) else {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-CASE-BRANCH",
                        format!("unknown case branch '{}'", b_ctor),
                    ));
                };
                if ordered_branches[c_idx].is_some() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-CASE-BRANCH",
                        format!("duplicate case branch '{}'", b_ctor),
                    ));
                }
                ordered_branches[c_idx] = Some(b_steps);
            }
            if ordered_branches.iter().any(|b| b.is_none()) {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-CASE-BRANCH",
                    "incomplete case split branches",
                ));
            }
            let motive = Term::lam(
                RoleSlot::Motive,
                ind_data.ind_ty.clone(),
                goal.target.shift(1, 0, budget)?,
            );
            let mut minors = Vec::with_capacity(ind_data.ctors.len());
            for (c_idx, ctor) in ind_data.ctors.iter().enumerate() {
                let b_steps = ordered_branches[c_idx].unwrap();
                let mut minor_ctx = goal.ctx.clone();
                let mut minor_binders: Vec<(RoleSlot, Term)> = Vec::new();
                for (fname, fty, _) in &ctor.fields {
                    let sfty = fty.shift(goal.ctx.len() as u32, 0, budget)?;
                    minor_ctx.push(NamedEntry {
                        name: fname.clone(),
                        role: RoleSlot::Value,
                        entry: LocalEntry {
                            ty: sfty.clone(),
                            val: None,
                        },
                    });
                    minor_binders.push((RoleSlot::Value, sfty));
                }
                let rec_count = ctor.fields.iter().filter(|(_, _, r)| *r).count();
                for (r_i, (fname, _, _)) in ctor
                    .fields
                    .iter()
                    .filter(|(_, _, r)| *r)
                    .enumerate()
                {
                    let ih_ty = goal.target.shift((ctor.fields.len() + r_i) as u32, 0, budget)?;
                    minor_ctx.push(NamedEntry {
                        name: format!("{}归", fname),
                        role: RoleSlot::Premise,
                        entry: LocalEntry {
                            ty: ih_ty.clone(),
                            val: None,
                        },
                    });
                    minor_binders.push((RoleSlot::Premise, ih_ty));
                }
                let br_target = goal
                    .target
                    .shift((ctor.fields.len() + rec_count) as u32, 0, budget)?;
                let mut pf = solve_goal_steps(
                    env,
                    &Goal {
                        ctx: minor_ctx,
                        target: br_target,
                    },
                    b_steps,
                    reg,
                    prior_thms,
                    budget,
                    None,
                )?;
                for (role, dom) in minor_binders.into_iter().rev() {
                    pf = Term::lam(role, dom, pf);
                }
                minors.push(pf);
            }
            let mut rec_args = Vec::with_capacity(2 + minors.len());
            rec_args.push(motive);
            rec_args.extend(minors);
            rec_args.push(scrut_t);
            Ok(apps(
                Term::const_with(ind_data.rec_id, vec![Level::zero()]),
                rec_args,
            ))
        }

        ProofStep::Refutation {
            hyp_label,
            steps: inner,
            ..
        } => {
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            match tw {
                Term::Pi { role, dom, cod } => {
                    // `反设…遂悖` closes the implication; steps written after it would be
                    // silently dropped.
                    if !rest.is_empty() {
                        return Err(Wen4ElabError::new(
                            "E-WEN4-TACTIC-EXTRA-STEPS",
                            "unexpected steps after 反设…遂悖",
                        ));
                    }
                    // A label that reads as a proposition is a claim about the assumption: it
                    // must be the assumption `反设` introduces. Otherwise it is only a name.
                    if let Some(label_ty) = parse_dep_formula(hyp_label, &goal.locals(), reg) {
                        if !is_def_eq_with_ctx(env, &kctx, &label_ty, &dom, budget)? {
                            return Err(claim_mismatch_vs(
                                "反设",
                                hyp_label.trim(),
                                "is not the assumption the goal offers",
                                "the assumption",
                                &dom,
                            ));
                        }
                    }
                    let mut next_ctx = goal.ctx.clone();
                    next_ctx.push(NamedEntry {
                        name: hyp_label.clone(),
                        role,
                        entry: LocalEntry {
                            ty: dom.as_ref().clone(),
                            val: None,
                        },
                    });
                    let sub_goal = Goal {
                        ctx: next_ctx,
                        target: *cod,
                    };
                    let body_pf = if inner.is_empty() {
                        try_close_false_from_ctx(env, &sub_goal, reg, budget)?
                            .ok_or_else(|| {
                                Wen4ElabError::new(
                                    "E-WEN4-TACTIC-REFUTATION-FAIL",
                                    format!("反设{} failed to derive 悖", hyp_label),
                                )
                            })?
                    } else {
                        // `…遂悖`: when the inner steps end by deriving a fact (or run out of
                        // steps), `遂悖` itself closes `悖` from the context they extended. Any
                        // other inner failure propagates unchanged: no silent fallback that could
                        // leave a cited fact unused.
                        // The parser strips the closing `遂悖`, so `…，算得X，遂悖` arrives
                        // ending in `算得X`. When `X` reads as a proposition other than the
                        // block's goal, that step derives `X` and `遂悖` closes; when `X` is the
                        // goal (an implication goal whose conclusion is not `悖`), it closes it
                        // as written; when `X` does not read, the closing check refuses it.
                        let last_derives_fact = match inner.last() {
                            Some(ProofStep::Deduce { conclusion: c, .. }) => {
                                !c.trim().is_empty() && c.trim() != "悖"
                            }
                            Some(ProofStep::Arith { claim: c })
                                if !c.trim().is_empty() && c.trim() != "悖" =>
                            {
                                match parse_dep_formula(c, &sub_goal.locals(), reg) {
                                    Some(x) => !is_def_eq_with_ctx(
                                        env,
                                        &sub_goal.kernel_ctx(),
                                        &x,
                                        &sub_goal.target,
                                        budget,
                                    )?,
                                    None => false,
                                }
                            }
                            _ => false,
                        };
                        let first = if last_derives_fact {
                            None
                        } else {
                            match solve_goal_steps(env, &sub_goal, inner, reg, prior_thms, budget, None) {
                                Ok(pf) => Some(pf),
                                Err(e) if e.code == "E-WEN4-TACTIC-INCOMPLETE-PROOF" => None,
                                Err(e) => return Err(e),
                            }
                        };
                        match first {
                            Some(pf) => pf,
                            None => {
                                let mut closed = inner.clone();
                                closed.push(ProofStep::Deduce {
                                    premises: vec![],
                                    conclusion: String::from("悖"),
                                });
                                match solve_goal_steps(env, &sub_goal, &closed, reg, prior_thms, budget, None) {
                                    Ok(pf) => pf,
                                    Err(e)
                                        if e.code == "E-WEN4-TACTIC-APPLY-FAIL"
                                            && e.detail == suibei_close_fail_detail() =>
                                    {
                                        return Err(Wen4ElabError::new(
                                            "E-WEN4-TACTIC-REFUTATION-FAIL",
                                            format!(
                                                "反设{}: 遂悖 failed to derive 悖 from the facts derived by the inner steps",
                                                hyp_label
                                            ),
                                        ));
                                    }
                                    Err(e) => return Err(e),
                                }
                            }
                        }
                    };
                    Ok(Term::lam(role, *dom, body_pf))
                }
                other => {
                    // Ex falso: try deriving `DFalse` from `ctx`, then `CID_FALSE_REC`
                    if let Some(false_pf) = try_close_false_from_ctx(env, goal, reg, budget)? {
                        let mot = Term::lam(
                            RoleSlot::Motive,
                            Term::const_simple(CID_FALSE),
                            other.shift(1, 0, budget)?,
                        );
                        return Ok(apps(
                            Term::const_with(CID_FALSE_REC, vec![Level::zero()]),
                            vec![mot, false_pf],
                        ));
                    }
                    Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-REFUTATION-FAIL",
                        "反设 requires implication/negation goal or derivable 悖",
                    ))
                }
            }
        }

        ProofStep::SubLemma {
            name,
            claim,
            steps: inner,
        } => {
            // Special case: two consecutive claimless `SubLemma`s followed by `Conjoin` on `DAnd`
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            if claim.is_none() {
                if let Some((a_ty, b_ty)) = decompose_dand(&tw) {
                    if let [ProofStep::SubLemma { steps: s2, .. }, ProofStep::Conjoin { detail }] =
                        rest
                    {
                        require_label_claim_if_prop(
                            env,
                            goal,
                            "合证",
                            detail,
                            "the current goal",
                            &goal.target,
                            reg,
                            budget,
                        )?;
                        let pf_a = solve_goal_steps(
                            env,
                            &Goal {
                                ctx: goal.ctx.clone(),
                                target: a_ty.clone(),
                            },
                            inner,
                            reg,
                            prior_thms,
                            budget,
                            None,
                        )?;
                        let pf_b = solve_goal_steps(
                            env,
                            &Goal {
                                ctx: goal.ctx.clone(),
                                target: b_ty.clone(),
                            },
                            s2,
                            reg,
                            prior_thms,
                            budget,
                            None,
                        )?;
                        return Ok(apps(
                            Term::const_simple(CID_AND_CONJ),
                            vec![a_ty.clone(), b_ty.clone(), pf_a, pf_b],
                        ));
                    }
                }
            }

            let Some(ref claim_str) = claim else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-SUBLEMMA-CLAIM",
                    format!(
                        "先证{} requires explicit ': <claim> :' proposition outside direct conjunction",
                        name
                    ),
                ));
            };
            let locals = goal.locals();
            let claim_ty = parse_dep_formula(claim_str, &locals, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-TACTIC-PARSE",
                    format!("先证{} claim '{}' failed dependent formula parsing", name, claim_str),
                )
            })?;
            let sub_goal = Goal {
                ctx: goal.ctx.clone(),
                target: claim_ty.clone(),
            };
            let claim_pf =
                solve_goal_steps(env, &sub_goal, inner, reg, prior_thms, budget, None)?;

            let mut next_ctx = goal.ctx.clone();
            next_ctx.push(NamedEntry {
                name: name.clone(),
                role: RoleSlot::Premise,
                entry: LocalEntry {
                    ty: claim_ty.clone(),
                    val: None,
                },
            });
            let next_goal = Goal {
                ctx: next_ctx,
                target: goal.target.shift(1, 0, budget)?,
            };
            let rest_pf =
                solve_goal_steps(env, &next_goal, rest, reg, prior_thms, budget, None)?;
            Ok(Term::app(
                Term::lam(RoleSlot::Premise, claim_ty, rest_pf),
                claim_pf,
            ))
        }

        ProofStep::SplitLeft => {
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            let Some((a_ty, b_ty)) = decompose_dor(&tw) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-OR-FAIL",
                    "得左枝 requires disjunction goal (DOr)",
                ));
            };
            let sub_pf = solve_goal_steps(
                env,
                &Goal {
                    ctx: goal.ctx.clone(),
                    target: a_ty.clone(),
                },
                rest,
                reg,
                prior_thms,
                budget,
                None,
            )?;
            Ok(apps(
                Term::const_simple(CID_OR_INL),
                vec![a_ty.clone(), b_ty.clone(), sub_pf],
            ))
        }

        ProofStep::SplitRight => {
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            let Some((a_ty, b_ty)) = decompose_dor(&tw) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-OR-FAIL",
                    "得右枝 requires disjunction goal (DOr)",
                ));
            };
            let sub_pf = solve_goal_steps(
                env,
                &Goal {
                    ctx: goal.ctx.clone(),
                    target: b_ty.clone(),
                },
                rest,
                reg,
                prior_thms,
                budget,
                None,
            )?;
            Ok(apps(
                Term::const_simple(CID_OR_INR),
                vec![a_ty.clone(), b_ty.clone(), sub_pf],
            ))
        }

        ProofStep::Witness { var: _, expr } => {
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            let Some((lvl, dom_ty, pred_lam)) = decompose_dexists(&tw) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-WITNESS-FAIL",
                    "取…同… requires existential goal (DExists)",
                ));
            };
            let locals = goal.locals();
            let (wit_term, wit_ty) = parse_dep_term(expr, &locals, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-TACTIC-PARSE",
                    format!("failed to parse witness expression '{}'", expr),
                )
            })?;
            if !is_def_eq_with_ctx(env, &kctx, &wit_ty, dom_ty, budget)? {
                return Err(Wen4ElabError::new(
                    "E-TYPE-MISMATCH",
                    format!("witness '{}' has wrong type", expr),
                ));
            }
            let body_target =
                whnf_with_ctx(env, &kctx, &Term::app(pred_lam.clone(), wit_term.clone()), budget)?;
            let sub_pf = solve_goal_steps(
                env,
                &Goal {
                    ctx: goal.ctx.clone(),
                    target: body_target,
                },
                rest,
                reg,
                prior_thms,
                budget,
                None,
            )?;
            Ok(apps(
                Term::const_with(CID_EXISTS_INTRO, vec![lvl.clone()]),
                vec![dom_ty.clone(), pred_lam.clone(), wit_term, sub_pf],
            ))
        }

        ProofStep::Conjoin { detail } => {
            require_label_claim_if_prop(env, goal, "合证", detail, "the current goal", &goal.target, reg, budget)?;
            let tw = whnf_with_ctx(env, &kctx, &goal.target, budget)?;
            let Some((a_ty, b_ty)) = decompose_dand(&tw) else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-CONJ-FAIL",
                    "合证 requires conjunction goal (DAnd)",
                ));
            };
            // Check if both A and B already exist in context!
            let mut pf_a = None;
            let mut pf_b = None;
            for db in 0..goal.ctx.len() {
                let h_ty = goal.var_ty(db as u32, budget)?;
                if pf_a.is_none() && is_def_eq_with_ctx(env, &kctx, &h_ty, a_ty, budget)? {
                    pf_a = Some(Term::Var(db as u32));
                }
                if pf_b.is_none() && is_def_eq_with_ctx(env, &kctx, &h_ty, b_ty, budget)? {
                    pf_b = Some(Term::Var(db as u32));
                }
            }
            if let (Some(pa), Some(pb)) = (pf_a, pf_b) {
                if !rest.is_empty() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-EXTRA-STEPS",
                        "unexpected steps after 合证",
                    ));
                }
                return Ok(apps(
                    Term::const_simple(CID_AND_CONJ),
                    vec![a_ty.clone(), b_ty.clone(), pa, pb],
                ));
            }
            // Or if `rest` has `[SubLemma { .. }, SubLemma { .. }]`:
            if let [ProofStep::SubLemma { steps: sa, .. }, ProofStep::SubLemma { steps: sb, .. }] =
                rest
            {
                let pa = solve_goal_steps(
                    env,
                    &Goal {
                        ctx: goal.ctx.clone(),
                        target: a_ty.clone(),
                    },
                    sa,
                    reg,
                    prior_thms,
                    budget,
                    None,
                )?;
                let pb = solve_goal_steps(
                    env,
                    &Goal {
                        ctx: goal.ctx.clone(),
                        target: b_ty.clone(),
                    },
                    sb,
                    reg,
                    prior_thms,
                    budget,
                    None,
                )?;
                return Ok(apps(
                    Term::const_simple(CID_AND_CONJ),
                    vec![a_ty.clone(), b_ty.clone(), pa, pb],
                ));
            }
            Err(Wen4ElabError::new(
                "E-WEN4-TACTIC-CONJ-FAIL",
                "合证 could not close both conjuncts",
            ))
        }

        ProofStep::Deduce {
            premises,
            conclusion,
        } => {
            // Hint for immediate following `Rewrite`: `由<prem>，易…为…`
            if conclusion.is_empty()
                && premises.len() == 1
                && matches!(rest.first(), Some(ProofStep::Rewrite { .. }))
            {
                return solve_goal_steps(
                    env,
                    goal,
                    rest,
                    reg,
                    prior_thms,
                    budget,
                    Some(premises[0].clone()),
                );
            }

            // `由<A、B…>，算得<claim>`: the arithmetic may read the cited premises (and the
            // variables, their domains and `令` definitions), not the other hypotheses.
            if conclusion.trim().is_empty() {
                if let Some(ProofStep::Arith { claim }) = rest.first() {
                    let mut cited = Vec::new();
                    let mut extras = Vec::new();
                    for p_name in premises {
                        let Some((p_term, p_ty)) =
                            find_hyp_or_thm(env, goal, p_name, prior_thms, budget)?
                        else {
                            return Err(Wen4ElabError::new(
                                "E-WEN4-TACTIC-UNKNOWN-PREMISE",
                                format!("unknown premise or prior theorem '{}'", p_name),
                            ));
                        };
                        match p_term {
                            Term::Var(db) => cited.push(db),
                            other => extras.push((String::from(p_name.trim()), other, p_ty)),
                        }
                    }
                    let scope = restrict_to_cited(env, goal, &cited, extras, budget)?;
                    return arith_step(
                        env,
                        goal,
                        Some(&scope),
                        claim,
                        &rest[1..],
                        reg,
                        prior_thms,
                        budget,
                    );
                }
            }

            // Target check: what proposition are we proving? A written conclusion must lower:
            // one that does not read as a proposition is never replaced by the goal.
            let locals = goal.locals();
            let concl_term_opt = if conclusion.trim().is_empty() {
                None
            } else if conclusion.trim() == "悖" {
                Some(Term::const_simple(CID_FALSE))
            } else {
                match parse_dep_formula(conclusion, &locals, reg) {
                    Some(t) => Some(t),
                    None => {
                        return Err(claim_mismatch(
                            "由…得",
                            conclusion.trim(),
                            "does not read as a proposition here",
                            &goal.target,
                        ))
                    }
                }
            };

            // Determine goal to satisfy with premises: `concl_term_opt` if present & `!rest.is_empty()`, else `goal.target`
            let closing_goal = rest.is_empty();
            let target_prop = if closing_goal {
                concl_term_opt.as_ref().unwrap_or(&goal.target).clone()
            } else if let Some(ref c) = concl_term_opt {
                c.clone()
            } else {
                goal.target.clone()
            };

            if closing_goal
                && !is_def_eq_with_ctx(env, &kctx, &target_prop, &goal.target, budget)?
            {
                // Still might derive target via False! Check constructor clash below.
            }

            let mut derived: Option<(Term, Term)> = None;
            if premises.is_empty() && conclusion.trim() == "悖" {
                if let Some(pf) = try_close_false_from_ctx(env, goal, reg, budget)? {
                    derived = Some((pf, Term::const_simple(CID_FALSE)));
                }
            }
            if derived.is_none() && premises.is_empty() {
                // Search all local hypotheses for a direct match or instant instantiation
                for db in 0..goal.ctx.len() {
                    let h_ty = goal.var_ty(db as u32, budget)?;
                    if let Some(pf) = try_instantiate_to(
                        env,
                        goal,
                        Term::Var(db as u32),
                        &h_ty,
                        &target_prop,
                        budget,
                    )? {
                        let ty = infer_type_with_ctx(env, &kctx, &pf, budget)?;
                        derived = Some((pf, ty));
                        break;
                    }
                }
            }
            for p_name in premises {
                if derived.is_some() {
                    break;
                }
                let Some((p_term, p_ty)) = find_hyp_or_thm(env, goal, p_name, prior_thms, budget)?
                else {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-UNKNOWN-PREMISE",
                        format!("unknown premise or prior theorem '{}'", p_name),
                    ));
                };
                if conclusion.trim() == "悖" {
                    if let Some(pf) = try_prove_ctor_clash(env, &kctx, p_term.clone(), &p_ty, reg, budget)? {
                        derived = Some((pf, Term::const_simple(CID_FALSE)));
                        break;
                    }
                }
                if let Some(pf) =
                    try_instantiate_to(env, goal, p_term.clone(), &p_ty, &target_prop, budget)?
                {
                    let ty = infer_type_with_ctx(env, &kctx, &pf, budget)?;
                    derived = Some((pf, ty));
                    break;
                }
                // Check conjunction projections if premise is `DAnd`
                let p_ty_w = whnf_with_ctx(env, &kctx, &p_ty, budget)?;
                if let Some((a, b)) = decompose_dand(&p_ty_w) {
                    let left_pf = apps(
                        Term::const_simple(CID_AND_LEFT),
                        vec![a.clone(), b.clone(), p_term.clone()],
                    );
                    if let Some(pf) = try_instantiate_to(env, goal, left_pf, a, &target_prop, budget)? {
                        let ty = infer_type_with_ctx(env, &kctx, &pf, budget)?;
                        derived = Some((pf, ty));
                        break;
                    }
                    let right_pf = apps(
                        Term::const_simple(CID_AND_RIGHT),
                        vec![a.clone(), b.clone(), p_term.clone()],
                    );
                    if let Some(pf) = try_instantiate_to(env, goal, right_pf, b, &target_prop, budget)? {
                        let ty = infer_type_with_ctx(env, &kctx, &pf, budget)?;
                        derived = Some((pf, ty));
                        break;
                    }
                }
            }

            let Some((step_pf, step_ty)) = derived else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-APPLY-FAIL",
                    deduce_fail_detail(premises, conclusion),
                ));
            };

            if closing_goal {
                if is_def_eq_with_ctx(env, &kctx, &step_ty, &goal.target, budget)? {
                    return Ok(step_pf);
                }
                // The derived fact may still need context hypotheses, e.g. `非「P」` against the
                // goal `悖` once `P` has been introduced as a premise.
                if let Some(pf) =
                    try_instantiate_to(env, goal, step_pf.clone(), &step_ty, &goal.target, budget)?
                {
                    return Ok(pf);
                }
                let stw = whnf_with_ctx(env, &kctx, &step_ty, budget)?;
                if matches!(stw, Term::Const(CID_FALSE, _)) {
                    let mot = Term::lam(
                        RoleSlot::Motive,
                        Term::const_simple(CID_FALSE),
                        goal.target.shift(1, 0, budget)?,
                    );
                    return Ok(apps(
                        Term::const_with(CID_FALSE_REC, vec![Level::zero()]),
                        vec![mot, step_pf],
                    ));
                }
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-APPLY-FAIL",
                    format!(
                        "derived conclusion '{}' does not match current goal",
                        conclusion
                    ),
                ));
            }

            let mut next_ctx = goal.ctx.clone();
            next_ctx.push(NamedEntry {
                name: conclusion.clone(),
                role: RoleSlot::Premise,
                entry: LocalEntry {
                    ty: step_ty.clone(),
                    val: None,
                },
            });
            let next_goal = Goal {
                ctx: next_ctx,
                target: goal.target.shift(1, 0, budget)?,
            };
            let rest_pf =
                solve_goal_steps(env, &next_goal, rest, reg, prior_thms, budget, None)?;
            Ok(Term::app(
                Term::lam(RoleSlot::Premise, step_ty, rest_pf),
                step_pf,
            ))
        }

        ProofStep::Rewrite { lhs, rhs } => {
            let locals = goal.locals();
            let (from_t, from_ty) = parse_dep_term(lhs, &locals, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-TACTIC-PARSE",
                    format!("failed to parse rewrite LHS '{}'", lhs),
                )
            })?;
            let (to_t, to_ty) = parse_dep_term(rhs, &locals, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-TACTIC-PARSE",
                    format!("failed to parse rewrite RHS '{}'", rhs),
                )
            })?;
            // A numeral side (`零`, `一`, …) takes the carrier of the other side, as in formulas.
            let (from_t, from_ty, to_t, to_ty) = if from_ty != to_ty {
                match crate::dep_expr::align_numeric_pair(
                    from_t.clone(),
                    from_ty.clone(),
                    to_t.clone(),
                    to_ty.clone(),
                ) {
                    Some((f, t, ty)) => (f, ty.clone(), t, ty),
                    None => (from_t, from_ty, to_t, to_ty),
                }
            } else {
                (from_t, from_ty, to_t, to_ty)
            };
            if !is_def_eq_with_ctx(env, &kctx, &from_ty, &to_ty, budget)? {
                return Err(Wen4ElabError::new(
                    "E-TYPE-MISMATCH",
                    format!("rewrite LHS '{}' and RHS '{}' have incompatible types", lhs, rhs),
                ));
            }

            // 整数 / 有理: `同` is the setoid `DIntEq` / `DSRatEq`, rewritten by congruence.
            let from_ty_w = whnf_with_ctx(env, &kctx, &from_ty, budget)?;
            let setoid_car = if from_ty_w == dint() {
                Some(Carrier::Int)
            } else if from_ty_w == dsrat() {
                Some(Carrier::Rat)
            } else {
                None
            };
            if let Some(car) = setoid_car {
                return rewrite_setoid(
                    env,
                    goal,
                    rest,
                    reg,
                    prior_thms,
                    budget,
                    pending_hint.as_deref(),
                    car,
                    (&from_t, &to_t),
                    (lhs, rhs),
                );
            }

            // Locate equational proof witness `eq_pf : DEq.{1} from_ty from_t to_t`
            let mut eq_witness: Option<Term> = None;
            let try_match_eq = |cand_pf: Term,
                                cand_ty: &Term,
                                env: &Env,
                                kctx: &[LocalEntry],
                                budget: &mut KernelBudget|
             -> Result<Option<Term>, Wen4ElabError> {
                let cw = whnf_with_ctx(env, kctx, cand_ty, budget)?;
                // Allow instantiation if candidate is quantified (`Pi`)!
                let forward_ty = eq_ty(Level::one(), from_ty.clone(), from_t.clone(), to_t.clone());
                if let Some(pf) =
                    try_instantiate_to(env, goal, cand_pf.clone(), &cw, &forward_ty, budget)?
                {
                    return Ok(Some(pf));
                }
                let backward_ty = eq_ty(Level::one(), from_ty.clone(), to_t.clone(), from_t.clone());
                if let Some(pf) = try_instantiate_to(env, goal, cand_pf, &cw, &backward_ty, budget)?
                {
                    return Ok(Some(deq_symm_term(
                        &Level::one(),
                        from_ty.clone(),
                        to_t.clone(),
                        from_t.clone(),
                        pf,
                    )));
                }
                Ok(None)
            };

            if let Some(ref h_name) = pending_hint {
                let Some((ht, hty)) = find_hyp_or_thm(env, goal, h_name, prior_thms, budget)? else {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-UNKNOWN-PREMISE",
                        format!("rewrite references unknown premise '{}'", h_name),
                    ));
                };
                eq_witness = try_match_eq(ht, &hty, env, &kctx, budget)?;
                if eq_witness.is_none() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-TACTIC-REWRITE-MISMATCH",
                        format!(
                            "premise '{}' does not prove equality between '{}' and '{}'",
                            h_name, lhs, rhs
                        ),
                    ));
                }
            } else {
                // Search context hypotheses first, then prior theorems
                for db in 0..goal.ctx.len() {
                    let h_ty = goal.var_ty(db as u32, budget)?;
                    if let Some(pf) =
                        try_match_eq(Term::Var(db as u32), &h_ty, env, &kctx, budget)?
                    {
                        eq_witness = Some(pf);
                        break;
                    }
                }
                if eq_witness.is_none() {
                    for pt in prior_thms.iter().rev().filter(|t| t.checked) {
                        let ty_in_ctx = pt.ty.shift(goal.ctx.len() as u32, 0, budget)?;
                        if let Some(pf) = try_match_eq(
                            Term::const_simple(pt.cid),
                            &ty_in_ctx,
                            env,
                            &kctx,
                            budget,
                        )? {
                            eq_witness = Some(pf);
                            break;
                        }
                    }
                }
                // Lastly, try 0-ax `DNat` semiring prover if both sides are `DNat`!
                if eq_witness.is_none() && whnf_with_ctx(env, &kctx, &from_ty, budget)? == nat() {
                    eq_witness = prove_term_semiring_eq(env, &kctx, &from_t, &to_t, budget)?;
                }
            }

            let Some(eq_pf_forward) = eq_witness else {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-REWRITE-MISMATCH",
                    format!("no proof of '{} 同 {}' found for 易", lhs, rhs),
                ));
            };

            // Abstract `from_t` in `goal.target` (first syntactic, then WHNF-sides + def-eq fallback!)
            let mut scratch_ctx = kctx.clone();
            let (mut motive_body, mut count) = abstract_subterm_for_motive(
                env,
                &mut scratch_ctx,
                &goal.target,
                &from_t,
                0,
                false,
                budget,
            )?;
            if count == 0 {
                let target_red = whnf_prop_sides(env, &kctx, &goal.target, budget)?;
                let mut sc2 = kctx.clone();
                let res = abstract_subterm_for_motive(
                    env, &mut sc2, &target_red, &from_t, 0, false, budget,
                )?;
                if res.1 > 0 {
                    motive_body = res.0;
                    count = res.1;
                } else {
                    let mut sc3 = kctx.clone();
                    let res3 = abstract_subterm_for_motive(
                        env, &mut sc3, &target_red, &from_t, 0, true, budget,
                    )?;
                    motive_body = res3.0;
                    count = res3.1;
                }
            }
            if count == 0 {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-REWRITE-NO-MATCH",
                    format!("易: term '{}' does not occur in current goal", lhs),
                ));
            }

            let new_target = motive_body.subst_var(0, &to_t, budget)?;
            let sub_pf = solve_goal_steps(
                env,
                &Goal {
                    ctx: goal.ctx.clone(),
                    target: new_target,
                },
                rest,
                reg,
                prior_thms,
                budget,
                None,
            )?;
            // `eq_pf_forward : from_t = to_t` -> `eq_pf_back : to_t = from_t`
            let eq_pf_back = deq_symm_term(
                &Level::one(),
                from_ty.clone(),
                from_t.clone(),
                to_t.clone(),
                eq_pf_forward,
            );
            let mot = Term::lam(
                RoleSlot::Value,
                from_ty.clone(),
                Term::lam(
                    RoleSlot::Premise,
                    eq_ty(
                        Level::one(),
                        from_ty.shift(1, 0, budget)?,
                        to_t.shift(1, 0, budget)?,
                        Term::Var(0),
                    ),
                    motive_body.shift(1, 0, budget)?,
                ),
            );
            Ok(apps(
                Term::const_with(CID_EQ_REC, vec![Level::zero(), Level::one()]),
                vec![from_ty, to_t, mot, sub_pf, from_t, eq_pf_back],
            ))
        }

        other => Err(Wen4ElabError::new(
            "E-WEN4-TACTIC-UNSUPPORTED",
            format!("unsupported tactic step in dependent tactic engine: {:?}", other),
        )),
    }
}

/// `易A为B` along `A ≈ B` over 整数 / 有理 (see [`crate::setoid_rewrite`]): locate the witness
/// (hinted premise, else context, prior theorems, then the ring provers), rewrite the goal
/// `M[A]` to `M[B]`, solve it with `rest`, and transport back by congruence.
#[allow(clippy::too_many_arguments)]
fn rewrite_setoid(
    env: &Env,
    goal: &Goal,
    rest: &[ProofStep],
    reg: &DepRegistry<'_>,
    prior_thms: &[PriorTheorem<'_>],
    budget: &mut KernelBudget,
    hint: Option<&str>,
    car: Carrier,
    (from_t, to_t): (&Term, &Term),
    (lhs, rhs): (&str, &str),
) -> Result<Term, Wen4ElabError> {
    let kctx = goal.kernel_ctx();
    let forward = carrier_eq(car, from_t.clone(), to_t.clone());
    let backward = carrier_eq(car, to_t.clone(), from_t.clone());
    let symm_back = |pf: Term| match car {
        Carrier::Int => dint_symm(to_t, from_t, pf),
        _ => crate::rat_diff_expr::srat_symm(to_t.clone(), from_t.clone(), pf),
    };
    // A candidate proves `A ≈ B` or `B ≈ A` after instantiation, possibly as a conjunct.
    let match_cand = |cand_pf: Term, cand_ty: &Term, budget: &mut KernelBudget| -> Result<Option<Term>, Wen4ElabError> {
        let mut cands = vec![(cand_pf.clone(), cand_ty.clone())];
        let cw = whnf_with_ctx(env, &kctx, cand_ty, budget)?;
        if let Some((a, b)) = decompose_dand(&cw) {
            cands.push((apps(Term::const_simple(CID_AND_LEFT), vec![a.clone(), b.clone(), cand_pf.clone()]), a.clone()));
            cands.push((apps(Term::const_simple(CID_AND_RIGHT), vec![a.clone(), b.clone(), cand_pf]), b.clone()));
        }
        for (pf, ty) in cands {
            if let Some(p) = try_instantiate_to(env, goal, pf.clone(), &ty, &forward, budget)? {
                return Ok(Some(p));
            }
            if let Some(p) = try_instantiate_to(env, goal, pf, &ty, &backward, budget)? {
                return Ok(Some(symm_back(p)));
            }
        }
        Ok(None)
    };
    let witness = if let Some(h_name) = hint {
        let Some((ht, hty)) = find_hyp_or_thm(env, goal, h_name, prior_thms, budget)? else {
            return Err(Wen4ElabError::new(
                "E-WEN4-TACTIC-UNKNOWN-PREMISE",
                format!("rewrite references unknown premise '{}'", h_name),
            ));
        };
        match match_cand(ht, &hty, budget)? {
            Some(p) => p,
            None => {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-REWRITE-MISMATCH",
                    format!(
                        "premise '{}' does not prove equality between '{}' and '{}'",
                        h_name, lhs, rhs
                    ),
                ))
            }
        }
    } else {
        let mut found = None;
        for db in 0..goal.ctx.len() {
            let h_ty = goal.var_ty(db as u32, budget)?;
            if let Some(p) = match_cand(Term::Var(db as u32), &h_ty, budget)? {
                found = Some(p);
                break;
            }
        }
        if found.is_none() {
            for pt in prior_thms.iter().rev().filter(|t| t.checked) {
                let ty_in_ctx = pt.ty.shift(goal.ctx.len() as u32, 0, budget)?;
                if let Some(p) = match_cand(Term::const_simple(pt.cid), &ty_in_ctx, budget)? {
                    found = Some(p);
                    break;
                }
            }
        }
        if found.is_none() {
            found = match car {
                Carrier::Int => prove_dint_eq_with_ctx(env, &kctx, from_t, to_t, budget)?,
                _ => match prove_dsrat_eq_with_ctx(env, &kctx, from_t, to_t, budget) {
                    Ok(p) => Some(p),
                    Err(e) if e.code == "E-WEN4-TACTIC-ARITH-FAIL" || e.code == "E-WEN4-DIFF-ZERO-DENOM" => None,
                    Err(e) => return Err(e),
                },
            };
        }
        found.ok_or_else(|| {
            Wen4ElabError::new(
                "E-WEN4-TACTIC-REWRITE-MISMATCH",
                format!("no proof of '{} 同 {}' found for 易", lhs, rhs),
            )
        })?
    };

    let mut scratch = kctx.clone();
    let (mut motive_body, mut count) =
        abstract_subterm_for_motive(env, &mut scratch, &goal.target, from_t, 0, false, budget)?;
    if count == 0 {
        let mut sc2 = kctx.clone();
        (motive_body, count) =
            abstract_subterm_for_motive(env, &mut sc2, &goal.target, from_t, 0, true, budget)?;
    }
    if count == 0 {
        return Err(Wen4ElabError::new(
            "E-WEN4-TACTIC-REWRITE-NO-MATCH",
            format!("易: term '{}' does not occur in current goal", lhs),
        ));
    }
    let old_target = motive_body.subst_var(0, from_t, budget)?;
    let new_target = motive_body.subst_var(0, to_t, budget)?;
    let sub_pf = solve_goal_steps(
        env,
        &Goal {
            ctx: goal.ctx.clone(),
            target: new_target.clone(),
        },
        rest,
        reg,
        prior_thms,
        budget,
        None,
    )?;
    let hole = Hole {
        car,
        a: from_t.clone(),
        b: to_t.clone(),
        h: witness,
    };
    let pf = transport_rewrite(env, &kctx, &old_target, &new_target, sub_pf, &hole, budget)?;
    Ok(if old_target == goal.target {
        pf
    } else {
        crate::rat_diff_expr::ascribe(goal.target.clone(), pf)
    })
}

/// Elaborate a dependent proposition (`goal_ty : Prop`) using explicit Classical Chinese tactics
/// (`steps`), failing closed unless `daoli_kernel_v2` verifies the synthesized proof term against `goal_ty`.
pub fn prove_with_tactics(
    env: &Env,
    reg: &DepRegistry<'_>,
    prior_thms: &[PriorTheorem<'_>],
    binders: &[(String, String)],
    goal_ty: &Term,
    steps: &[ProofStep],
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let mut ctx: Vec<NamedEntry> = Vec::with_capacity(binders.len());
    let mut introduced_binders: Vec<(RoleSlot, Term)> = Vec::with_capacity(binders.len());
    let mut cur_ty = goal_ty.clone();

    for (b_name, _) in binders {
        let cur_w = whnf_with_ctx(
            env,
            &ctx.iter().map(|e| e.entry.clone()).collect::<Vec<_>>(),
            &cur_ty,
            budget,
        )?;
        match cur_w {
            Term::Pi { role, dom, cod } => {
                ctx.push(NamedEntry {
                    name: b_name.clone(),
                    role,
                    entry: LocalEntry {
                        ty: dom.as_ref().clone(),
                        val: None,
                    },
                });
                introduced_binders.push((role, *dom));
                cur_ty = *cod;
            }
            _ => {
                return Err(Wen4ElabError::new(
                    "E-WEN4-TACTIC-BINDER-MISMATCH",
                    format!("header binder '{}' does not match Pi in goal type", b_name),
                ));
            }
        }
    }

    // Also auto-introduce leading premise implications (`若<H>，则<C>`). When the first tactic is
    // `反设`, the innermost premise (the negated proposition `P → DFalse`) is left for `反设`.
    let refutation_first = matches!(steps.first(), Some(ProofStep::Refutation { .. }));
    {
        let mut prem_idx = 0usize;
        loop {
            let kctx: Vec<LocalEntry> = ctx.iter().map(|e| e.entry.clone()).collect();
            let cur_w = whnf_with_ctx(env, &kctx, &cur_ty, budget)?;
            if let Term::Pi { role, dom, cod } = cur_w {
                let dom_sort = infer_type_with_ctx(env, &kctx, &dom, budget);
                let mut is_prop_prem = matches!(dom_sort, Ok(Term::Sort(l)) if l == Level::Zero)
                    && matches!(role, RoleSlot::Premise);
                if is_prop_prem && refutation_first {
                    let mut kctx2 = kctx.clone();
                    kctx2.push(LocalEntry {
                        ty: dom.as_ref().clone(),
                        val: None,
                    });
                    let cod_w = whnf_with_ctx(env, &kctx2, &cod, budget)?;
                    is_prop_prem = matches!(cod_w, Term::Pi { .. });
                }
                if is_prop_prem {
                    prem_idx += 1;
                    let cn_num = match prem_idx {
                        1 => "一",
                        2 => "二",
                        3 => "三",
                        4 => "四",
                        5 => "五",
                        _ => "多",
                    };
                    let hyp_name = format!("前设{}", cn_num);
                    ctx.push(NamedEntry {
                        name: hyp_name,
                        role,
                        entry: LocalEntry {
                            ty: dom.as_ref().clone(),
                            val: None,
                        },
                    });
                    introduced_binders.push((role, *dom));
                    cur_ty = *cod;
                    continue;
                }
            }
            break;
        }
    }

    let init_goal = Goal { ctx, target: cur_ty };
    let inner_pf = solve_goal_steps(env, &init_goal, steps, reg, prior_thms, budget, None)?;

    let mut full_pf = inner_pf;
    for (role, dom) in introduced_binders.into_iter().rev() {
        full_pf = Term::lam(role, dom, full_pf);
    }

    // No duplicate kernel pass here: the caller (`Elaborator::elaborate_theorem`) submits
    // `full_pf : goal_ty` straight to `push_checked`, i.e. `Env::add_decl`, which performs the
    // identical `infer` + `is_def_eq` check, followed by two independent `verify_dcert_v2` runs.
    // Checking twice only doubled the kernel cost of large arithmetic certificates.
    let _ = goal_ty;

    let _ = BTreeMap::<String, Term>::new;
    let _ = Box::<Term>::new;
    let _ = succ;
    Ok(full_pf)
}
