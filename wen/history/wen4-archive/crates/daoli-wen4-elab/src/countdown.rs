//! A restricted, syntax-directed lowering of the positive-decrement loop.
//!
//! d = cur ∸ cost is *zero exactly at the stop test*. On a nonzero d
//! the next current value is d and its residual is d ∸ cost. The partial
//! program recurs on that next current value. Its pure implementation uses
//! fuel; a separate recursion on the returned count specifies a trace with
//! no fuel at all. A bound alone would also certify a constant zero.

use alloc::{format, string::String, vec};
use daoli_kernel_v2::Term::Var as v;
use daoli_kernel_v2::{ConstId, Level, RoleSlot, Term};

use crate::arith_f3::F3LcfReconstructor as Lcf;
use crate::ast::ExecStmt;
use crate::prelude::{
    and_conj, and_ty, apps, eq_refl, eq_ty, le_ty, lt_ty, nat, succ, zero, CID_AND_LEFT,
    CID_AND_RIGHT, CID_LE_SUCC_SUCC, CID_LE_TRANS, CID_LE_ZERO_EQ_ZERO, CID_NAT_REC, CID_PRED,
    CID_PRED_LE_SELF, CID_SUB, CID_SUB_LE_PRED,
};

/// Consume all six instructions, including names, binder order and return.
/// Comparing to the source too prevents a clause skipped by the permissive
/// Track B parser from inheriting the certificate of a shorter program.
pub(super) fn read(
    name: &str,
    params: &[(String, String)],
    stmts: &[ExecStmt],
    header: &str,
    raw: &str,
) -> Option<String> {
    if name.is_empty()
        || !name
            .chars()
            .all(|ch| ('\u{4e00}'..='\u{9fff}').contains(&ch))
    {
        return None;
    }
    use ExecStmt::*;
    let [(initial, a), (cost, b)] = params else {
        return None;
    };
    let [Let {
        var: cur,
        expr: start,
    }, Let {
        var: count,
        expr: base,
    }, LoopUntil { stop_cond, body }, Return { expr: ret }] = stmts
    else {
        return None;
    };
    let [Assign {
        var: x,
        expr: decrease,
    }, Assign {
        var: y,
        expr: increment,
    }] = body.as_slice()
    else {
        return None;
    };
    let ids = [initial, cost, cur, count];
    for (i, id) in ids.iter().enumerate() {
        // A variable must not parse as a literal, operator, or the return marker 缺.
        let ident = id.as_str();
        if matches!(
            ident,
            "缺" | "然" | "通" | "判然" | "全等" | "否" | "判否" | "空字列" | "空序阵" | "取堆顶"
        ) || ident.contains("位与")
            || ident.contains("左移")
            || ident.contains("右移")
            || (ident.contains('余')
                && (i == 3 || !ident.starts_with('余') || ident.chars().skip(1).any(|x| x == '余')))
            || id.is_empty()
            || ids[..i].contains(id)
            || id.as_str() == name
            || id.chars().any(|c| {
                !('\u{4e00}'..='\u{9fff}').contains(&c)
                    || "零一二两三四五六七八九十百千万亿继损益为不逾或且同异以于之乘除非"
                        .contains(c)
            })
        {
            return None;
        }
    }
    if header != format!("入{initial}、{cost}皆属自然数")
        || a != "自然数"
        || b != "自然数"
        || start != initial
        || base != "零"
        || x != cur
        || y != count
        || ret != count
        || *stop_cond != format!("{cur}不逾{cost}")
        || *decrease != format!("{cur}损{cost}")
        || *increment != format!("继{count}")
    {
        return None;
    }
    let mut parts = raw.split('；').map(str::trim);
    if parts.next()? != format!("令{cur}为{initial}，令{count}为零")
        || parts.next()?
            != format!("循至{cur}不逾{cost}乃止：易{cur}为{cur}损{cost}，易{count}为继{count}")
        || parts.next()? != format!("返{count}。")
        || parts.next().is_some()
    {
        return None;
    }
    Some(format!("凡{initial}、{cost}属自然数，若{cost}逾零，则{name}以{initial}与{cost}以{cur}为良基秩必停于不逾{initial}之步，合法升格为用"))
}

fn fun(body: Term) -> Term {
    Term::lam(RoleSlot::Value, nat(), body)
}
fn all(body: Term) -> Term {
    Term::pi(RoleSlot::Value, nat(), body)
}
fn assume(ty: Term, body: Term) -> Term {
    Term::lam(RoleSlot::Premise, ty, body)
}
fn implies(ty: Term, body: Term) -> Term {
    Term::pi(RoleSlot::Premise, ty, body)
}
fn sub(n: Term, c: Term) -> Term {
    apps(Term::const_simple(CID_SUB), vec![n, c])
}
fn rec(level: Level, motive: Term, base: Term, step: Term) -> Term {
    apps(
        Term::const_with(CID_NAT_REC, vec![level]),
        vec![motive, base, step],
    )
}
fn split(d: Term, on_succ: Term) -> Term {
    Term::app(rec(Level::one(), fun(nat()), zero(), fun(fun(on_succ))), d)
}

pub(super) fn program(id: ConstId, guarded: bool) -> Term {
    // match n ∸ c with 0 => 0 | j+1 => succ (self (j+1) c [hc]).
    // split binds j and the unused recursive result of the case analysis.
    let f = Term::const_simple(id);
    if guarded {
        fun(fun(assume(
            lt_ty(zero(), v(0)),
            split(sub(v(2), v(1)), succ(apps(f, vec![succ(v(1)), v(3), v(2)]))),
        )))
    } else {
        fun(fun(split(
            sub(v(1), v(0)),
            succ(apps(f, vec![succ(v(1)), v(2)])),
        )))
    }
}

pub(super) fn ty() -> Term {
    all(all(implies(lt_ty(zero(), v(0)), nat())))
}

// All variables in these two recursors are locally bound. In particular
// neither the evaluator nor its specification imports an oracle or axiom.
fn run(c: Term, fuel: Term, d: Term) -> Term {
    // c, fuel - 1, smaller, d, j, ignored
    let more = succ(Term::app(v(3), sub(succ(v(1)), v(5))));
    let next = fun(Term::lam(
        RoleSlot::Value,
        all(nat()),
        fun(split(v(0), more)),
    ));
    let iterate = fun(rec(Level::one(), fun(all(nat())), fun(zero()), next));
    apps(iterate, vec![c, fuel, d])
}

pub(super) fn total() -> Term {
    fun(fun(assume(
        lt_ty(zero(), v(0)),
        run(v(1), v(2), sub(v(2), v(1))),
    )))
}

fn ended(d: Term) -> Term {
    eq_ty(Level::one(), nat(), d, zero())
}

fn trace(c: Term, count: Term, d: Term) -> Term {
    // Trace 0 d := d = 0
    // Trace (k+1) d := 0 < d ∧ Trace k (d ∸ cost)
    let more = and_ty(lt_ty(zero(), v(0)), Term::app(v(1), sub(v(0), v(3))));
    let step = fun(Term::lam(RoleSlot::Value, all(Term::prop()), fun(more)));
    let check = fun(rec(
        Level::one(),
        fun(all(Term::prop())),
        fun(ended(v(0))),
        step,
    ));
    apps(check, vec![c, count, d])
}

fn post(c: Term, fuel: Term, d: Term, answer: Term) -> Term {
    and_ty(le_ty(answer.clone(), fuel), trace(c, answer, d))
}

fn invariant(c: Term, fuel: Term, d: Term) -> Term {
    post(c.clone(), fuel.clone(), d.clone(), run(c, fuel, d))
}

fn zero_case(fuel: Term, d: Term, done: Term) -> Term {
    and_conj(
        le_ty(zero(), fuel.clone()),
        ended(d),
        Lcf::reconstruct_zero_le(fuel),
        done,
    )
}

// Prove simultaneously the step bound and every step/stop of the trace.
// Fuel alone would give the first conjunct even when the guard was wrong.
fn positive_step() -> Term {
    // c, hc, k, ih, j, ignored, h : succ j ≤ succ k
    let d = succ(v(2));
    let next = sub(d.clone(), v(6));
    let hnext = Lcf::reconstruct_sub_le_pred_bound(d.clone(), v(6), v(4), v(0), v(5));
    let smaller = apps(v(3), vec![next.clone(), hnext]);
    let count = run(v(6), v(4), next.clone());
    let bound = le_ty(count.clone(), v(4));
    let tail = trace(v(6), count.clone(), next);
    let project = |id| {
        apps(
            Term::const_simple(id),
            vec![bound.clone(), tail.clone(), smaller.clone()],
        )
    };
    let step_bound = apps(
        Term::const_simple(CID_LE_SUCC_SUCC),
        vec![count.clone(), v(4), project(CID_AND_LEFT)],
    );
    let positive = apps(
        Term::const_simple(CID_LE_SUCC_SUCC),
        vec![zero(), v(2), Lcf::reconstruct_zero_le(v(2))],
    );
    let suffix = and_conj(
        lt_ty(zero(), d.clone()),
        tail.clone(),
        positive,
        project(CID_AND_RIGHT),
    );
    and_conj(
        le_ty(succ(count), succ(v(4))),
        and_ty(lt_ty(zero(), d), tail),
        step_bound,
        suffix,
    )
}

// Context c, hc, k, ih. Split d into zero and succ j.
// The inner induction hypothesis is never used.
fn by_residual() -> Term {
    let motive = fun(implies(
        le_ty(v(0), succ(v(2))),
        invariant(v(5), succ(v(3)), v(1)),
    ));
    let base = assume(
        le_ty(zero(), succ(v(1))),
        zero_case(succ(v(2)), zero(), eq_refl(Level::one(), nat(), zero())),
    );
    let at_j = implies(le_ty(v(0), succ(v(2))), invariant(v(5), succ(v(3)), v(1)));
    let step = fun(assume(
        at_j,
        assume(le_ty(succ(v(1)), succ(v(3))), positive_step()),
    ));
    rec(Level::Zero, motive, base, step)
}

/// ∀ c > 0, ∀ fuel d, d ≤ fuel → post c fuel d (run c fuel d).
fn induction() -> Term {
    // c, hc, fuel, d, h
    let at_fuel = all(implies(le_ty(v(0), v(1)), invariant(v(4), v(2), v(1))));
    let done = apps(Term::const_simple(CID_LE_ZERO_EQ_ZERO), vec![v(1), v(0)]);
    let base = fun(assume(le_ty(v(0), zero()), zero_case(zero(), v(1), done)));
    let step = fun(assume(at_fuel.clone(), by_residual()));
    fun(assume(
        lt_ty(zero(), v(0)),
        rec(Level::Zero, fun(at_fuel), base, step),
    ))
}

/// ∀ n c (hc : 0 < c), (c < n → n ∸ c < n) ∧
///   let k := promoted n c hc; k ≤ n ∧ Trace c k (n ∸ c)
pub(super) fn theorem(id: ConstId) -> (Term, Term) {
    // n, c, hc
    let rank = implies(lt_ty(v(1), v(2)), lt_ty(sub(v(3), v(2)), v(3)));
    let decrease = assume(
        lt_ty(v(1), v(2)),
        Lcf::reconstruct_rank_descent(v(3), v(2), v(1), v(0)),
    );
    let d = sub(v(2), v(1));
    let k = apps(Term::const_simple(id), vec![v(2), v(1), v(0)]);
    let result = post(v(1), v(2), d.clone(), k);
    let dle = apps(
        Term::const_simple(CID_LE_TRANS),
        vec![
            d.clone(),
            Term::app(Term::const_simple(CID_PRED), v(2)),
            v(2),
            apps(Term::const_simple(CID_SUB_LE_PRED), vec![v(2), v(1), v(0)]),
            Term::app(Term::const_simple(CID_PRED_LE_SELF), v(2)),
        ],
    );
    let safe = apps(induction(), vec![v(1), v(0), v(2), d, dle]);
    let ty = all(all(implies(
        lt_ty(zero(), v(0)),
        and_ty(rank.clone(), result.clone()),
    )));
    let proof = fun(fun(assume(
        lt_ty(zero(), v(0)),
        and_conj(rank, result, decrease, safe),
    )));
    (ty, proof)
}
