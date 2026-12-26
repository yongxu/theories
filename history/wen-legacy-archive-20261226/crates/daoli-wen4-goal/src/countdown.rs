//! Independent reading of a promoted countdown. No proof text, kernel
//! stand-in for the program, or call to the elaborator enters this goal.
use crate::prelude::{and_ty, apps, eq_ty, le_ty, lt_ty, nat, succ, zero, CID_NAT_REC, CID_SUB};
use alloc::{format, string::String, vec};
use daoli_kernel_v2::Term::Var as v;
use daoli_kernel_v2::{Level, RoleSlot, Term};

/// Retain just the rank variable when the entire header and loop match.
/// Every other Track B declaration stays isolated.
pub(super) fn rank(name: &str, header: &str, body: &str) -> Option<String> {
    if name.is_empty()
        || !name
            .chars()
            .all(|ch| ('\u{4e00}'..='\u{9fff}').contains(&ch))
    {
        return None;
    }
    let (n, c) = header
        .strip_prefix('入')?
        .strip_suffix("皆属自然数")?
        .split_once('、')?;
    let (x, rest) = body.trim_start().strip_prefix('令')?.split_once('为')?;
    let (_, rest) = rest.split_once("，令")?;
    let (k, _) = rest.split_once('为')?;
    let vars = [n, c, x, k];
    for (i, var) in vars.iter().enumerate() {
        // A variable must not parse as a literal, operator, or the return marker 缺.
        let ident = *var;
        if matches!(
            ident,
            "缺" | "然" | "通" | "判然" | "全等" | "否" | "判否" | "空字列" | "空序阵" | "取堆顶"
        ) || ident.contains("位与")
            || ident.contains("左移")
            || ident.contains("右移")
            || (ident.contains('余')
                && (i == 3 || !ident.starts_with('余') || ident.chars().skip(1).any(|x| x == '余')))
            || var.is_empty()
            || vars[..i].contains(var)
            || *var == name
            || var.chars().any(|ch| {
                !('\u{4e00}'..='\u{9fff}').contains(&ch)
                    || "零一二两三四五六七八九十百千万亿继损益为不逾或且同异以于之乘除非"
                        .contains(ch)
            })
        {
            return None;
        }
    }
    let mut clauses = body.split('；').map(str::trim);
    if clauses.next()? != format!("令{x}为{n}，令{k}为零")
        || clauses.next()? != format!("循至{x}不逾{c}乃止：易{x}为{x}损{c}，易{k}为继{k}")
        || clauses.next()? != format!("返{k}。")
        || clauses.next().is_some()
    {
        return None;
    }
    Some(String::from(x))
}

fn lam(t: Term) -> Term {
    Term::lam(RoleSlot::Value, nat(), t)
}
fn pi(t: Term) -> Term {
    Term::pi(RoleSlot::Value, nat(), t)
}
fn sub(x: Term, y: Term) -> Term {
    apps(Term::const_simple(CID_SUB), vec![x, y])
}
fn fold(family: Term, zero: Term, step: Term, count: Term) -> Term {
    apps(
        Term::const_with(CID_NAT_REC, vec![Level::one()]),
        vec![lam(family), zero, step, count],
    )
}

/// Read an initial or zero bound. In particular a false zero bound yields
/// a different proposition, never the certificate of the original bound.
pub(super) fn goal(
    name: &str,
    params: &[(String, String)],
    rank: &str,
    clause: &str,
) -> Option<Term> {
    let [(n, _), (c, _)] = params else {
        return None;
    };
    let start =
        format!("凡{n}、{c}属自然数，若{c}逾零，则{name}以{n}与{c}以{rank}为良基秩必停于不逾");
    let bound = match clause
        .strip_prefix(&start)?
        .strip_suffix("之步，合法升格为用")?
    {
        "零" => zero(),
        b if b == n => v(2),
        _ => return None,
    };

    let residual = sub(v(2), v(1));
    let result = result();

    // Re-read the contract backwards from the answer: exactly result
    // positive residuals, followed by zero. There is no fuel in this check.
    // n,c,hc, count, previous, d
    let positive = and_ty(lt_ty(zero(), v(0)), Term::app(v(1), sub(v(0), v(4))));
    let step = lam(Term::lam(RoleSlot::Value, pi(Term::prop()), lam(positive)));
    let stop = lam(eq_ty(Level::one(), nat(), v(0), zero()));
    let trace = fold(pi(Term::prop()), stop, step, result.clone());
    let decreases = Term::pi(
        RoleSlot::Premise,
        lt_ty(v(1), v(2)),
        lt_ty(sub(v(3), v(2)), v(3)),
    );
    let post = and_ty(le_ty(result, bound), Term::app(trace, residual));
    Some(pi(pi(Term::pi(
        RoleSlot::Premise,
        lt_ty(zero(), v(0)),
        and_ty(decreases, post),
    ))))
}

fn result() -> Term {
    // Context n, c, positive. Inline the bounded computation. The DGOAL
    // cannot silently accept a different implementation at the same ID.
    let residual = sub(v(2), v(1));
    // n,c,hc, fuel, previous, d, j, unused
    let advance = succ(Term::app(v(3), sub(succ(v(1)), v(6))));
    let choose = fold(nat(), zero(), lam(lam(advance)), v(0));
    let step = lam(Term::lam(RoleSlot::Value, pi(nat()), lam(choose)));
    let run = fold(pi(nat()), lam(zero()), step, v(2));
    Term::app(run, residual)
}

// A DCERT root only constrains the meaning of the total function. For
// promotion, check the retained program and rank as well. These fields
// are not used by conversion in the generic kernel.
use crate::{compiler::GoalCompiler, NoopModuleResolver, Wen4GoalError};
use alloc::collections::BTreeMap;
use daoli_kernel_v2::{
    dcert::verify_dcert_v2_against_goal_with, is_def_eq_with_ctx, ConstId, DeclKindV2, Env,
    KernelBudget, PrecondHeader, VerifiedCertV2,
};

pub(super) struct Bindings {
    pub(super) source_env: Env,
    pub(super) promotions: BTreeMap<ConstId, ConstId>,
}

fn mismatch(what: &str) -> Wen4GoalError {
    Wen4GoalError::new("E-RANK-PROOF-INVALID", what)
}

/// Re-read the named positive-decrement theorem without reading its proof
/// text. Require the particular guarded program, rank, computation and
/// arithmetic vocabulary as well as the independent, fuel-free postcondition.
/// This is a receiver for standalone modules in this fragment only.
pub fn verify_countdown(
    source: &str,
    name: &str,
    cert: &[u8],
    budget: &mut KernelBudget,
) -> Result<VerifiedCertV2, Wen4GoalError> {
    let (report, bindings) =
        GoalCompiler::new()?.compile_for_replay(source, &NoopModuleResolver)?;
    let mut matches = report.all_goal_frames.iter().filter(|(n, _)| n == name);
    let (_, goal) = matches.next().ok_or_else(|| mismatch("absent theorem"))?;
    if matches.next().is_some() {
        return Err(mismatch("ambiguous theorem name"));
    }
    let &id = bindings
        .promotions
        .get(&goal.root_id)
        .ok_or_else(|| mismatch("not a countdown"))?;
    let verified = verify_dcert_v2_against_goal_with(cert, goal, budget, |env, budget| {
        use crate::prelude::*;
        // Compare constructor/recursor information and bodies too. Matching
        // the numeric identifiers and types of dsub and dlt is insufficient.
        for cid in [
            CID_NAT,
            CID_ZERO,
            CID_SUCC,
            CID_NAT_REC,
            CID_PRED,
            CID_SUB,
            CID_EQ,
            CID_EQ_REFL,
            CID_EQ_REC,
            CID_AND,
            CID_AND_CONJ,
            CID_AND_REC,
            CID_LE,
            CID_LE_REFL,
            CID_LE_STEP,
            CID_LE_REC,
            CID_LT,
        ] {
            if env.get(cid).is_none() || env.get(cid) != bindings.source_env.get(cid) {
                return Err(mismatch(&format!("arithmetic declaration {cid} differs")));
            }
        }
        let f = env
            .get(id)
            .ok_or_else(|| mismatch("missing promoted function"))?;
        let DeclKindV2::PromotedExec {
            exec_body,
            val,
            rank_fn,
            descent_prop,
            ..
        } = &f.kind
        else {
            return Err(mismatch("not a promoted declaration"));
        };
        let pos = lt_ty(zero(), v(0));
        let ty = pi(pi(Term::pi(RoleSlot::Premise, pos.clone(), nat())));
        if f.ty != ty
            || f.level_params != 0
            || !f.level_constraints.is_empty()
            || f.precond != PrecondHeader::top()
            || !f.taint.is_pure_s1()
            || f.uses_host_analysis
        {
            return Err(mismatch("guard or walls differ"));
        }
        let body = fold(
            nat(),
            zero(),
            lam(lam(succ(apps(
                Term::const_simple(id),
                vec![succ(v(1)), v(3), v(2)],
            )))),
            sub(v(2), v(1)),
        );
        if *exec_body != lam(lam(Term::lam(RoleSlot::Premise, pos.clone(), body))) {
            return Err(mismatch("program differs"));
        }
        let down = Term::pi(
            RoleSlot::Premise,
            lt_ty(v(1), v(2)),
            lt_ty(sub(v(3), v(2)), v(3)),
        );
        if *rank_fn != lam(v(0))
            || *descent_prop != pi(pi(Term::pi(RoleSlot::Premise, pos.clone(), down)))
        {
            return Err(mismatch("rank differs"));
        }
        let expected = lam(lam(Term::lam(RoleSlot::Premise, pos, result())));
        if !is_def_eq_with_ctx(env, &[], val, &expected, budget)? {
            return Err(mismatch("total function differs"));
        }
        Ok(())
    })?;
    if !verified.is_pure_badge() {
        return Err(mismatch("impure proof"));
    }
    Ok(verified)
}
