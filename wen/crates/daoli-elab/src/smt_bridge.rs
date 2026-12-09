//! `算` (`smt`) bridge: `daoli-smt` as an untrusted oracle, proofs rebuilt in `daoli-elab`'s
//! own unary prelude and re-checked by `daoli-kernel`.
//!
//! Crate attributes: `#![no_std]` and `#![forbid(unsafe_code)]` hold for the whole crate
//! (set in `lib.rs`); this module adds its own `forbid(unsafe_code)`. Zero floats.
//!
//! ## Two preludes, never renumbered
//!
//! | constant      | `daoli-elab` (`install_prelude`)      | `daoli-smt` (`cert.rs`)                    |
//! |---------------|---------------------------------------|--------------------------------------------|
//! | `DBool`       | `1..=4`                               | `1..=4`                                    |
//! | `DNat`        | **unary** `10..=13` (`zero`, `succ`)  | **binary** `15..=18` over `DPos` `10..=14` |
//! | `DEq`         | `20..=22`                             | `20..=22`                                  |
//! | others        | `DFalse 23`, `DTrue 25`, `DAnd 28`, `DOr 31`, `dnot 35`; user `>= 40` | `DAnd 23`, `DFalse 26`, `DTrue 28`, …, `PRELUDE_NEXT_ID = 60` |
//!
//! The two numberings collide on meaning (`10` is unary `DNat` here, binary `DPos` there), so
//! no `daoli-smt` certificate term is ever imported. Instead the bridge translates
//! **semantically**: a ground unary `DNat` term is evaluated to its exact value and sent to
//! `daoli-smt` as an exact `Rat` literal (`QF_LRA` over `Bool` + linear arithmetic). The oracle's
//! verdict only *gates* the attempt. On `UNSAT` of `¬goal`, the proof is rebuilt from scratch
//! in the unary prelude (`DEq.refl` by kernel computation, `DEq.rec` + `DNat.rec`/`DBool.rec`
//! discriminators for disequalities, `DAnd`/`DOr`/`DFalse` eliminators for connectives,
//! `DBool.rec` case splits for `∀ b : DBool`), and `daoli-kernel` re-checks it. Soundness
//! never depends on the oracle.
//!
//! Honest stops (`WALL_UNDECIDABLE_DELEGATE`): goals outside the fragment, counter-models
//! (the goal is not valid), open `DNat` goals (valid per the oracle but needing induction, so
//! no kernel term is reconstructed), and unary values above `MAX_SMT_NAT`.

#![forbid(unsafe_code)]

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::Rat;
use daoli_kernel::{ConstId, DeclKind, Level, RoleSlot};
use daoli_smt::budget::SolverBudget;
use daoli_smt::cdcl::{solve_smt, SmtOutcome};
use daoli_smt::expr::{SmtExpr, Sort};

use crate::ast::ETerm;
use crate::elab::ElabContext;
use crate::error::ElabError;
use crate::unify::{
    eterm_shift, eterm_subst_top, eterm_whnf, eterm_zonk, mk_eterm_apps, unfold_eterm_apps,
    LocalBinder,
};

// ---------- daoli-elab unary prelude ids (see `elab::install_prelude`) ----------
pub const ELAB_DBOOL: ConstId = 1;
pub const ELAB_BFALSE: ConstId = 2;
pub const ELAB_BTRUE: ConstId = 3;
pub const ELAB_DBOOL_REC: ConstId = 4;
pub const ELAB_DNAT: ConstId = 10;
pub const ELAB_ZERO: ConstId = 11;
pub const ELAB_SUCC: ConstId = 12;
pub const ELAB_DNAT_REC: ConstId = 13;
pub const ELAB_DADD: ConstId = 14;
pub const ELAB_BNOT: ConstId = 15;
pub const ELAB_BAND: ConstId = 16;
pub const ELAB_DEQ: ConstId = 20;
pub const ELAB_REFL: ConstId = 21;
pub const ELAB_DEQ_REC: ConstId = 22;
pub const ELAB_DFALSE: ConstId = 23;
pub const ELAB_DFALSE_REC: ConstId = 24;
pub const ELAB_DTRUE: ConstId = 25;
pub const ELAB_DTRUE_INTRO: ConstId = 26;
pub const ELAB_DAND: ConstId = 28;
pub const ELAB_CONJ: ConstId = 29;
pub const ELAB_DAND_REC: ConstId = 30;
pub const ELAB_DOR: ConstId = 31;
pub const ELAB_INL: ConstId = 32;
pub const ELAB_INR: ConstId = 33;
pub const ELAB_DOR_REC: ConstId = 34;

/// Largest unary `DNat` value `算` will replay in the kernel (unary terms grow linearly).
pub const MAX_SMT_NAT: u64 = 256;
const MAX_BRIDGE_DEPTH: u32 = 256;

fn wall<T>(msg: impl Into<String>) -> Result<T, ElabError> {
    Err(ElabError::UndecidableDelegate(msg.into()))
}

fn c0(id: ConstId) -> ETerm {
    ETerm::Const(id, Box::new([]), Box::new([]))
}

fn is_const(t: &ETerm, id: ConstId) -> bool {
    matches!(t, ETerm::Const(c, _, _) if *c == id)
}

fn check_prelude(ectx: &ElabContext<'_>) -> Result<(), ElabError> {
    for (name, id) in [
        ("DBool", ELAB_DBOOL),
        ("DNat", ELAB_DNAT),
        ("dadd", ELAB_DADD),
        ("bnot", ELAB_BNOT),
        ("band", ELAB_BAND),
        ("DEq", ELAB_DEQ),
        ("DFalse", ELAB_DFALSE),
        ("DTrue", ELAB_DTRUE),
        ("DAnd", ELAB_DAND),
        ("DOr", ELAB_DOR),
    ] {
        if ectx.state.name_to_id.get(name) != Some(&id) {
            return wall(format!(
                "算 requires the daoli-elab prelude (`prelude;` / `序;`): '{}' is not constant #{}",
                name, id
            ));
        }
    }
    Ok(())
}

fn large_elim(ectx: &ElabContext<'_>, ind: ConstId) -> bool {
    matches!(ectx.state.env.get(ind).map(|d| &d.kind),
        Some(DeclKind::Inductive(i)) if i.allows_large_elim)
}

fn has_loose(t: &ETerm, idx: u32) -> bool {
    match t {
        ETerm::Var(i) => *i == idx,
        ETerm::Sort(_) | ETerm::Const(..) => false,
        ETerm::Pi { dom, cod, .. } | ETerm::Lam { dom, body: cod, .. } => {
            has_loose(dom, idx) || has_loose(cod, idx + 1)
        }
        ETerm::App(f, a) => has_loose(f, idx) || has_loose(a, idx),
        ETerm::Let { dom, val, body } => {
            has_loose(dom, idx) || has_loose(val, idx) || has_loose(body, idx + 1)
        }
        ETerm::Meta(_, args) => args.iter().any(|a| has_loose(a, idx)),
    }
}

/// Drop the (unused) proof binder of a non-dependent implication codomain.
fn lower(cod: &ETerm) -> Result<ETerm, ElabError> {
    if has_loose(cod, 0) {
        return wall("dependent implication (codomain mentions its premise) is outside 算");
    }
    Ok(eterm_subst_top(cod, &ETerm::Sort(Level::Zero)))
}

#[derive(Clone, Debug)]
enum VarKind {
    Bool(String),
    Nat(String),
    Other,
}

struct Tr {
    scope: Vec<VarKind>,
    /// Number of `scope` entries that come from the caller's context (not from the goal).
    ctx_len: usize,
    sorts: BTreeMap<String, Sort>,
    nat_vars: Vec<String>,
    open_ctx: bool,
}

impl Tr {
    fn lookup(&mut self, i: u32) -> VarKind {
        let idx = i as usize;
        if idx >= self.scope.len() {
            return VarKind::Other;
        }
        let pos = self.scope.len() - 1 - idx;
        if pos < self.ctx_len {
            self.open_ctx = true;
        }
        let k = self.scope[pos].clone();
        match &k {
            VarKind::Bool(n) => {
                self.sorts.insert(n.clone(), Sort::Bool);
            }
            VarKind::Nat(n) => {
                self.sorts.insert(n.clone(), Sort::Real);
                if !self.nat_vars.contains(n) {
                    self.nat_vars.push(n.clone());
                }
            }
            VarKind::Other => {}
        }
        k
    }
}

fn rat(n: u64) -> SmtExpr {
    SmtExpr::RatLit(Rat::integer(n as i64))
}

fn nat_smt(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    tr: &mut Tr,
    t: &ETerm,
    depth: u32,
) -> Result<(SmtExpr, Option<u64>), ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("DNat term too deep for 算");
    }
    let bound = |v: u64| -> Result<u64, ElabError> {
        if v > MAX_SMT_NAT {
            wall(format!(
                "unary DNat value {} exceeds MAX_SMT_NAT = {} for kernel replay",
                v, MAX_SMT_NAT
            ))
        } else {
            Ok(v)
        }
    };
    let mut succs: u64 = 0;
    let mut cur = eterm_zonk(&ectx.state.metas, t);
    loop {
        let (h, args) = unfold_eterm_apps(&cur);
        if is_const(h, ELAB_SUCC) && args.len() == 1 {
            succs = bound(succs + 1)?;
            cur = args[0].clone();
            continue;
        }
        break;
    }
    if depth.saturating_add(succs as u32) > MAX_BRIDGE_DEPTH {
        return wall("DNat term too deep for 算");
    }
    let wrap_succ = |inner_e: SmtExpr, inner_v: Option<u64>| -> Result<(SmtExpr, Option<u64>), ElabError> {
        if succs == 0 {
            return Ok((inner_e, inner_v));
        }
        let v = match inner_v {
            Some(x) => Some(bound(x + succs)?),
            None => None,
        };
        let e = match v {
            Some(x) => rat(x),
            None => SmtExpr::Add(vec![inner_e, rat(succs)]),
        };
        Ok((e, v))
    };
    let (h, args) = unfold_eterm_apps(&cur);
    if is_const(h, ELAB_ZERO) && args.is_empty() {
        return wrap_succ(rat(0), Some(0));
    }
    if is_const(h, ELAB_DADD) && args.len() == 2 {
        let (a, va) = nat_smt(ectx, ctx, tr, args[0], depth + 1)?;
        let (b, vb) = nat_smt(ectx, ctx, tr, args[1], depth + 1)?;
        let v = match (va, vb) {
            (Some(x), Some(y)) => Some(bound(x + y)?),
            _ => None,
        };
        let e = match v {
            Some(x) => rat(x),
            None => SmtExpr::Add(vec![a, b]),
        };
        return wrap_succ(e, v);
    }
    if let (ETerm::Var(i), true) = (h, args.is_empty()) {
        return match tr.lookup(*i) {
            VarKind::Nat(n) => wrap_succ(SmtExpr::Var(n), None),
            _ => wall("DNat variable of unsupported kind in 算 goal"),
        };
    }
    let w = eterm_whnf(ectx.state, ctx, &cur, 0)?;
    if w != cur {
        let (e, v) = nat_smt(ectx, ctx, tr, &w, depth + 1)?;
        return wrap_succ(e, v);
    }
    wall(format!("DNat term {:?} is outside the 算 fragment", cur))
}

fn bool_smt(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    tr: &mut Tr,
    t: &ETerm,
    depth: u32,
) -> Result<(SmtExpr, Option<bool>), ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("DBool term too deep for 算");
    }
    let t = eterm_zonk(&ectx.state.metas, t);
    let (h, args) = unfold_eterm_apps(&t);
    if args.is_empty() && is_const(h, ELAB_BFALSE) {
        return Ok((SmtExpr::BoolLit(false), Some(false)));
    }
    if args.is_empty() && is_const(h, ELAB_BTRUE) {
        return Ok((SmtExpr::BoolLit(true), Some(true)));
    }
    if is_const(h, ELAB_BNOT) && args.len() == 1 {
        let (a, va) = bool_smt(ectx, ctx, tr, args[0], depth + 1)?;
        return Ok((SmtExpr::Not(Box::new(a)), va.map(|x| !x)));
    }
    if is_const(h, ELAB_BAND) && args.len() == 2 {
        let (a, va) = bool_smt(ectx, ctx, tr, args[0], depth + 1)?;
        let (b, vb) = bool_smt(ectx, ctx, tr, args[1], depth + 1)?;
        let v = match (va, vb) {
            (Some(x), Some(y)) => Some(x && y),
            _ => None,
        };
        return Ok((SmtExpr::And(vec![a, b]), v));
    }
    if let (ETerm::Var(i), true) = (h, args.is_empty()) {
        return match tr.lookup(*i) {
            VarKind::Bool(n) => Ok((SmtExpr::Var(n), None)),
            _ => wall("DBool variable of unsupported kind in 算 goal"),
        };
    }
    let w = eterm_whnf(ectx.state, ctx, &t, 0)?;
    if w != t {
        return bool_smt(ectx, ctx, tr, &w, depth + 1);
    }
    wall(format!("DBool term {:?} is outside the 算 fragment", t))
}

fn carrier_kind(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    a: &ETerm,
) -> Result<Option<bool>, ElabError> {
    // Some(true) = DNat, Some(false) = DBool
    let w = eterm_whnf(ectx.state, ctx, a, 0)?;
    if is_const(&w, ELAB_DNAT) {
        Ok(Some(true))
    } else if is_const(&w, ELAB_DBOOL) {
        Ok(Some(false))
    } else {
        Ok(None)
    }
}

#[allow(clippy::too_many_arguments)]
fn prop_smt(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    tr: &mut Tr,
    t: &ETerm,
    positive: bool,
    depth: u32,
) -> Result<SmtExpr, ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("proposition too deep for 算");
    }
    let w = eterm_whnf(ectx.state, ctx, t, 0)?;
    if let ETerm::Pi {
        role,
        dom_eff,
        dom,
        cod,
        ..
    } = &w
    {
        let dom_w = eterm_whnf(ectx.state, ctx, dom, 0)?;
        let quant = if is_const(&dom_w, ELAB_DBOOL) {
            Some(VarKind::Bool(format!("b{}", tr.scope.len())))
        } else if is_const(&dom_w, ELAB_DNAT) {
            Some(VarKind::Nat(format!("n{}", tr.scope.len())))
        } else {
            None
        };
        if let Some(kind) = quant {
            if !positive {
                return wall("quantifier in negative position is outside 算");
            }
            ctx.push(LocalBinder {
                name: String::from("_q"),
                role: *role,
                ty: dom_w.clone(),
                eff: dom_eff.clone(),
                val: None,
            });
            tr.scope.push(kind);
            let body = prop_smt(ectx, ctx, tr, cod, positive, depth + 1);
            tr.scope.pop();
            ctx.pop();
            return body;
        }
        let p = prop_smt(ectx, ctx, tr, dom, !positive, depth + 1)?;
        let q = prop_smt(ectx, ctx, tr, &lower(cod)?, positive, depth + 1)?;
        return Ok(SmtExpr::Imp(Box::new(p), Box::new(q)));
    }
    let (h, args) = unfold_eterm_apps(&w);
    if is_const(h, ELAB_DEQ) && args.len() == 3 {
        let (a0, a1, a2) = (args[0].clone(), args[1].clone(), args[2].clone());
        return match carrier_kind(ectx, ctx, &a0)? {
            Some(true) => {
                let (l, _) = nat_smt(ectx, ctx, tr, &a1, depth + 1)?;
                let (r, _) = nat_smt(ectx, ctx, tr, &a2, depth + 1)?;
                Ok(SmtExpr::Eq(Box::new(l), Box::new(r)))
            }
            Some(false) => {
                let (l, _) = bool_smt(ectx, ctx, tr, &a1, depth + 1)?;
                let (r, _) = bool_smt(ectx, ctx, tr, &a2, depth + 1)?;
                Ok(SmtExpr::Iff(Box::new(l), Box::new(r)))
            }
            None => wall("equality carrier must be DNat or DBool for 算"),
        };
    }
    if (is_const(h, ELAB_DAND) || is_const(h, ELAB_DOR)) && args.len() == 2 {
        let is_and = is_const(h, ELAB_DAND);
        let (a0, a1) = (args[0].clone(), args[1].clone());
        let p = prop_smt(ectx, ctx, tr, &a0, positive, depth + 1)?;
        let q = prop_smt(ectx, ctx, tr, &a1, positive, depth + 1)?;
        return Ok(if is_and {
            SmtExpr::And(vec![p, q])
        } else {
            SmtExpr::Or(vec![p, q])
        });
    }
    if args.is_empty() && is_const(h, ELAB_DTRUE) {
        return Ok(SmtExpr::BoolLit(true));
    }
    if args.is_empty() && is_const(h, ELAB_DFALSE) {
        return Ok(SmtExpr::BoolLit(false));
    }
    wall(format!("proposition {:?} is outside the 算 fragment", w))
}

// ---------- host evaluation of ground propositions (no oracle trust) ----------

fn nat_val(ectx: &mut ElabContext<'_>, ctx: &[LocalBinder], t: &ETerm) -> Result<u64, ElabError> {
    let mut tr = empty_tr();
    match nat_smt(ectx, ctx, &mut tr, t, 0)? {
        (_, Some(v)) => Ok(v),
        _ => wall("open DNat term in 算 reconstruction"),
    }
}

fn bool_val(ectx: &mut ElabContext<'_>, ctx: &[LocalBinder], t: &ETerm) -> Result<bool, ElabError> {
    let mut tr = empty_tr();
    match bool_smt(ectx, ctx, &mut tr, t, 0)? {
        (_, Some(v)) => Ok(v),
        _ => wall("open DBool term in 算 reconstruction"),
    }
}

fn empty_tr() -> Tr {
    Tr {
        scope: Vec::new(),
        ctx_len: 0,
        sorts: BTreeMap::new(),
        nat_vars: Vec::new(),
        open_ctx: false,
    }
}

fn eval_prop(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    t: &ETerm,
    depth: u32,
) -> Result<bool, ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("proposition too deep for 算");
    }
    let w = eterm_whnf(ectx.state, ctx, t, 0)?;
    if let ETerm::Pi { dom, cod, .. } = &w {
        let dom_w = eterm_whnf(ectx.state, ctx, dom, 0)?;
        if is_const(&dom_w, ELAB_DBOOL) {
            return Ok(eval_prop(ectx, ctx, &eterm_subst_top(cod, &c0(ELAB_BFALSE)), depth + 1)?
                && eval_prop(ectx, ctx, &eterm_subst_top(cod, &c0(ELAB_BTRUE)), depth + 1)?);
        }
        if is_const(&dom_w, ELAB_DNAT) {
            return wall("open ∀ DNat goal in 算 reconstruction");
        }
        let q = lower(cod)?;
        return Ok(!eval_prop(ectx, ctx, dom, depth + 1)? || eval_prop(ectx, ctx, &q, depth + 1)?);
    }
    let (h, args) = unfold_eterm_apps(&w);
    if is_const(h, ELAB_DEQ) && args.len() == 3 {
        let (a0, a1, a2) = (args[0].clone(), args[1].clone(), args[2].clone());
        return match carrier_kind(ectx, ctx, &a0)? {
            Some(true) => Ok(nat_val(ectx, ctx, &a1)? == nat_val(ectx, ctx, &a2)?),
            Some(false) => Ok(bool_val(ectx, ctx, &a1)? == bool_val(ectx, ctx, &a2)?),
            None => wall("equality carrier must be DNat or DBool for 算"),
        };
    }
    if is_const(h, ELAB_DAND) && args.len() == 2 {
        let (a0, a1) = (args[0].clone(), args[1].clone());
        return Ok(eval_prop(ectx, ctx, &a0, depth + 1)? && eval_prop(ectx, ctx, &a1, depth + 1)?);
    }
    if is_const(h, ELAB_DOR) && args.len() == 2 {
        let (a0, a1) = (args[0].clone(), args[1].clone());
        return Ok(eval_prop(ectx, ctx, &a0, depth + 1)? || eval_prop(ectx, ctx, &a1, depth + 1)?);
    }
    if args.is_empty() && is_const(h, ELAB_DTRUE) {
        return Ok(true);
    }
    if args.is_empty() && is_const(h, ELAB_DFALSE) {
        return Ok(false);
    }
    wall(format!("proposition {:?} is outside the 算 fragment", w))
}

// ---------- kernel-checkable proof reconstruction in the unary prelude ----------

/// `D_k(y) : Prop`, `DTrue` iff `y` computes to the unary numeral `k`.
fn nat_disc(k: u64, y: ETerm) -> ETerm {
    let zero_case = c0(if k == 0 { ELAB_DTRUE } else { ELAB_DFALSE });
    let succ_body = if k == 0 {
        c0(ELAB_DFALSE)
    } else {
        nat_disc(k - 1, ETerm::Var(1))
    };
    let succ_minor = ETerm::lam_clean(
        RoleSlot::Value,
        c0(ELAB_DNAT),
        ETerm::lam_clean(RoleSlot::Value, ETerm::prop(), succ_body),
    );
    mk_eterm_apps(
        ETerm::Const(ELAB_DNAT_REC, vec![Level::one()].into_boxed_slice(), Box::new([])),
        vec![
            ETerm::lam_clean(RoleSlot::Value, c0(ELAB_DNAT), ETerm::prop()),
            zero_case,
            succ_minor,
            y,
        ],
    )
}

/// `D_b(y) : Prop`, `DTrue` iff `y` computes to the boolean `b`.
fn bool_disc(b: bool, y: ETerm) -> ETerm {
    let (f_case, t_case) = if b {
        (ELAB_DFALSE, ELAB_DTRUE)
    } else {
        (ELAB_DTRUE, ELAB_DFALSE)
    };
    mk_eterm_apps(
        ETerm::Const(ELAB_DBOOL_REC, vec![Level::one()].into_boxed_slice(), Box::new([])),
        vec![
            ETerm::lam_clean(RoleSlot::Value, c0(ELAB_DBOOL), ETerm::prop()),
            c0(f_case),
            c0(t_case),
            y,
        ],
    )
}

fn rec_lvls_prop(ectx: &ElabContext<'_>, ind: ConstId) -> Box<[Level]> {
    if large_elim(ectx, ind) {
        vec![Level::Zero].into_boxed_slice()
    } else {
        Box::new([])
    }
}

/// Proof of a ground, true proposition `t`.
fn prove(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    t: &ETerm,
    depth: u32,
) -> Result<ETerm, ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("算 reconstruction too deep");
    }
    let w = eterm_whnf(ectx.state, ctx, t, 0)?;
    if let ETerm::Pi { dom, cod, .. } = &w {
        let dom_w = eterm_whnf(ectx.state, ctx, dom, 0)?;
        if is_const(&dom_w, ELAB_DBOOL) {
            let pf = prove(ectx, ctx, &eterm_subst_top(cod, &c0(ELAB_BFALSE)), depth + 1)?;
            let pt = prove(ectx, ctx, &eterm_subst_top(cod, &c0(ELAB_BTRUE)), depth + 1)?;
            let motive = ETerm::lam_clean(RoleSlot::Value, c0(ELAB_DBOOL), eterm_shift(cod, 1, 1));
            let body = mk_eterm_apps(
                ETerm::Const(ELAB_DBOOL_REC, rec_lvls_prop(ectx, ELAB_DBOOL), Box::new([])),
                vec![motive, eterm_shift(&pf, 1, 0), eterm_shift(&pt, 1, 0), ETerm::Var(0)],
            );
            return Ok(ETerm::lam_clean(RoleSlot::Value, c0(ELAB_DBOOL), body));
        }
        if is_const(&dom_w, ELAB_DNAT) {
            return wall("open ∀ DNat goal needs induction; no 算 reconstruction");
        }
        let q = lower(cod)?;
        let q_w = eterm_whnf(ectx.state, ctx, &q, 0)?;
        if is_const(&q_w, ELAB_DFALSE) {
            // `¬P`: the refutation itself is the proof.
            if eval_prop(ectx, ctx, dom, depth + 1)? {
                return wall("daoli-smt oracle disagrees with host evaluation (negation false)");
            }
            return refute(ectx, ctx, dom, depth + 1);
        }
        if eval_prop(ectx, ctx, &q, depth + 1)? {
            let pq = prove(ectx, ctx, &q, depth + 1)?;
            return Ok(ETerm::lam_clean(
                RoleSlot::Premise,
                (**dom).clone(),
                eterm_shift(&pq, 1, 0),
            ));
        }
        if eval_prop(ectx, ctx, dom, depth + 1)? {
            return wall("daoli-smt oracle disagrees with host evaluation (implication false)");
        }
        let not_p = refute(ectx, ctx, dom, depth + 1)?;
        let motive = ETerm::lam_clean(RoleSlot::Value, c0(ELAB_DFALSE), eterm_shift(&q, 2, 0));
        let body = mk_eterm_apps(
            ETerm::Const(ELAB_DFALSE_REC, rec_lvls_prop(ectx, ELAB_DFALSE), Box::new([])),
            vec![motive, ETerm::app(eterm_shift(&not_p, 1, 0), ETerm::Var(0))],
        );
        return Ok(ETerm::lam_clean(RoleSlot::Premise, (**dom).clone(), body));
    }
    let (h, args) = unfold_eterm_apps(&w);
    if let ETerm::Const(cid, lvls, effs) = h {
        if *cid == ELAB_DEQ && args.len() == 3 {
            let (a0, a1, a2) = (args[0].clone(), args[1].clone(), args[2].clone());
            let (lvls, effs) = (lvls.clone(), effs.clone());
            let equal = match carrier_kind(ectx, ctx, &a0)? {
                Some(true) => nat_val(ectx, ctx, &a1)? == nat_val(ectx, ctx, &a2)?,
                Some(false) => bool_val(ectx, ctx, &a1)? == bool_val(ectx, ctx, &a2)?,
                None => return wall("equality carrier must be DNat or DBool for 算"),
            };
            if !equal {
                return wall("daoli-smt oracle disagrees with host evaluation (equality false)");
            }
            return Ok(mk_eterm_apps(ETerm::Const(ELAB_REFL, lvls, effs), vec![a0, a1]));
        }
        if *cid == ELAB_DAND && args.len() == 2 {
            let (p, q) = (args[0].clone(), args[1].clone());
            let hp = prove(ectx, ctx, &p, depth + 1)?;
            let hq = prove(ectx, ctx, &q, depth + 1)?;
            return Ok(mk_eterm_apps(c0(ELAB_CONJ), vec![p, q, hp, hq]));
        }
        if *cid == ELAB_DOR && args.len() == 2 {
            let (p, q) = (args[0].clone(), args[1].clone());
            if eval_prop(ectx, ctx, &p, depth + 1)? {
                let hp = prove(ectx, ctx, &p, depth + 1)?;
                return Ok(mk_eterm_apps(c0(ELAB_INL), vec![p, q, hp]));
            }
            let hq = prove(ectx, ctx, &q, depth + 1)?;
            return Ok(mk_eterm_apps(c0(ELAB_INR), vec![p, q, hq]));
        }
        if *cid == ELAB_DTRUE && args.is_empty() {
            return Ok(c0(ELAB_DTRUE_INTRO));
        }
    }
    wall(format!("cannot reconstruct a 算 proof of {:?}", w))
}

/// Proof of `t → DFalse` for a ground, false proposition `t`.
fn refute(
    ectx: &mut ElabContext<'_>,
    ctx: &[LocalBinder],
    t: &ETerm,
    depth: u32,
) -> Result<ETerm, ElabError> {
    if depth > MAX_BRIDGE_DEPTH {
        return wall("算 reconstruction too deep");
    }
    let w = eterm_whnf(ectx.state, ctx, t, 0)?;
    if let ETerm::Pi { dom, cod, .. } = &w {
        let dom_w = eterm_whnf(ectx.state, ctx, dom, 0)?;
        if is_const(&dom_w, ELAB_DBOOL) {
            for b in [ELAB_BFALSE, ELAB_BTRUE] {
                let inst = eterm_subst_top(cod, &c0(b));
                if !eval_prop(ectx, ctx, &inst, depth + 1)? {
                    let r = refute(ectx, ctx, &inst, depth + 1)?;
                    return Ok(ETerm::lam_clean(
                        RoleSlot::Premise,
                        t.clone(),
                        ETerm::app(eterm_shift(&r, 1, 0), ETerm::app(ETerm::Var(0), c0(b))),
                    ));
                }
            }
            return wall("daoli-smt oracle disagrees with host evaluation (∀ Bool true)");
        }
        if is_const(&dom_w, ELAB_DNAT) {
            return wall("open ∀ DNat goal in 算 refutation");
        }
        let q = lower(cod)?;
        let hp = prove(ectx, ctx, dom, depth + 1)?;
        let rq = refute(ectx, ctx, &q, depth + 1)?;
        return Ok(ETerm::lam_clean(
            RoleSlot::Premise,
            t.clone(),
            ETerm::app(
                eterm_shift(&rq, 1, 0),
                ETerm::app(ETerm::Var(0), eterm_shift(&hp, 1, 0)),
            ),
        ));
    }
    let (h, args) = unfold_eterm_apps(&w);
    if let ETerm::Const(cid, lvls, effs) = h {
        if *cid == ELAB_DEQ && args.len() == 3 {
            let (a0, a1, a2) = (args[0].clone(), args[1].clone(), args[2].clone());
            let (lvls, effs) = (lvls.clone(), effs.clone());
            let (differ, disc_lhs): (bool, alloc::boxed::Box<dyn Fn(ETerm) -> ETerm>) =
                match carrier_kind(ectx, ctx, &a0)? {
                    Some(true) => {
                        let (x, y) = (nat_val(ectx, ctx, &a1)?, nat_val(ectx, ctx, &a2)?);
                        (x != y, Box::new(move |v| nat_disc(x, v)))
                    }
                    Some(false) => {
                        let (x, y) = (bool_val(ectx, ctx, &a1)?, bool_val(ectx, ctx, &a2)?);
                        (x != y, Box::new(move |v| bool_disc(x, v)))
                    }
                    None => return wall("equality carrier must be DNat or DBool for 算"),
                };
            if !differ {
                return wall("daoli-smt oracle disagrees with host evaluation (equality true)");
            }
            let eq_ty = mk_eterm_apps(
                ETerm::Const(ELAB_DEQ, lvls.clone(), effs.clone()),
                vec![a0.clone(), a1.clone(), a2.clone()],
            );
            // Under `fun h`, motive `fun (y : A) (_ : DEq A a y) => D_a(y)`.
            let eq_motive = ETerm::lam_clean(
                RoleSlot::Value,
                eterm_shift(&a0, 1, 0),
                ETerm::lam_clean(
                    RoleSlot::Proof,
                    mk_eterm_apps(
                        ETerm::Const(ELAB_DEQ, lvls.clone(), effs.clone()),
                        vec![eterm_shift(&a0, 2, 0), eterm_shift(&a1, 2, 0), ETerm::Var(0)],
                    ),
                    disc_lhs(ETerm::Var(1)),
                ),
            );
            let mut rec_lvls = lvls.to_vec();
            rec_lvls.push(Level::Zero);
            let body = mk_eterm_apps(
                ETerm::Const(ELAB_DEQ_REC, rec_lvls.into_boxed_slice(), effs),
                vec![
                    eterm_shift(&a0, 1, 0),
                    eterm_shift(&a1, 1, 0),
                    eq_motive,
                    c0(ELAB_DTRUE_INTRO),
                    eterm_shift(&a2, 1, 0),
                    ETerm::Var(0),
                ],
            );
            return Ok(ETerm::lam_clean(RoleSlot::Premise, eq_ty, body));
        }
        if (*cid == ELAB_DAND || *cid == ELAB_DOR) && args.len() == 2 {
            let (p, q) = (args[0].clone(), args[1].clone());
            let is_and = *cid == ELAB_DAND;
            let ty = mk_eterm_apps(c0(*cid), vec![p.clone(), q.clone()]);
            let motive = ETerm::lam_clean(RoleSlot::Value, eterm_shift(&ty, 1, 0), c0(ELAB_DFALSE));
            let rec_id = if is_and { ELAB_DAND_REC } else { ELAB_DOR_REC };
            let lv = rec_lvls_prop(ectx, *cid);
            let mut rec_args = vec![eterm_shift(&p, 1, 0), eterm_shift(&q, 1, 0), motive];
            if is_and {
                let p_false = !eval_prop(ectx, ctx, &p, depth + 1)?;
                let bad = if p_false { p.clone() } else { q.clone() };
                let r = refute(ectx, ctx, &bad, depth + 1)?;
                let pick = ETerm::Var(if p_false { 1 } else { 0 });
                rec_args.push(ETerm::lam_clean(
                    RoleSlot::Proof,
                    eterm_shift(&p, 1, 0),
                    ETerm::lam_clean(
                        RoleSlot::Proof,
                        eterm_shift(&q, 2, 0),
                        ETerm::app(eterm_shift(&r, 3, 0), pick),
                    ),
                ));
            } else {
                let rp = refute(ectx, ctx, &p, depth + 1)?;
                let rq = refute(ectx, ctx, &q, depth + 1)?;
                rec_args.push(ETerm::lam_clean(
                    RoleSlot::Proof,
                    eterm_shift(&p, 1, 0),
                    ETerm::app(eterm_shift(&rp, 2, 0), ETerm::Var(0)),
                ));
                rec_args.push(ETerm::lam_clean(
                    RoleSlot::Proof,
                    eterm_shift(&q, 1, 0),
                    ETerm::app(eterm_shift(&rq, 2, 0), ETerm::Var(0)),
                ));
            }
            rec_args.push(ETerm::Var(0));
            let body = mk_eterm_apps(ETerm::Const(rec_id, lv, Box::new([])), rec_args);
            return Ok(ETerm::lam_clean(RoleSlot::Premise, ty, body));
        }
        if *cid == ELAB_DFALSE && args.is_empty() {
            return Ok(ETerm::lam_clean(RoleSlot::Premise, c0(ELAB_DFALSE), ETerm::Var(0)));
        }
    }
    wall(format!("cannot reconstruct a 算 refutation of {:?}", w))
}

/// `算`: decide `target` with `daoli-smt`, then rebuild a kernel-checkable proof term.
pub fn smt_prove(
    ectx: &mut ElabContext<'_>,
    ctx: &mut Vec<LocalBinder>,
    target: &ETerm,
) -> Result<ETerm, ElabError> {
    check_prelude(ectx)?;
    let mut tr = Tr {
        scope: Vec::with_capacity(ctx.len()),
        ctx_len: ctx.len(),
        sorts: BTreeMap::new(),
        nat_vars: Vec::new(),
        open_ctx: false,
    };
    for i in 0..ctx.len() {
        let ty = eterm_whnf(ectx.state, &ctx[..i], &ctx[i].ty, 0)?;
        tr.scope.push(if is_const(&ty, ELAB_DBOOL) {
            VarKind::Bool(format!("x{}", i))
        } else if is_const(&ty, ELAB_DNAT) {
            VarKind::Nat(format!("x{}", i))
        } else {
            VarKind::Other
        });
    }
    let formula = prop_smt(ectx, ctx, &mut tr, target, true, 0)?;
    let mut conj = vec![SmtExpr::Not(Box::new(formula))];
    for v in &tr.nat_vars {
        conj.push(SmtExpr::Ge(
            Box::new(SmtExpr::Var(v.clone())),
            Box::new(rat(0)),
        ));
    }
    let query = SmtExpr::And(conj);
    let mut budget = SolverBudget::default();
    match solve_smt(&query, &tr.sorts, &mut budget) {
        Err(e) => wall(format!("daoli-smt stopped: {}", e.code())),
        Ok(SmtOutcome::OutsideWall(res)) => wall(format!(
            "outside the decidable QF_LRA + Bool + EUF fragment: {}",
            res.reason
        )),
        Ok(SmtOutcome::Sat(_)) => wall(
            "daoli-smt found a counter-model: the 算 goal is not valid, so it is unprovable",
        ),
        Ok(SmtOutcome::Unsat { .. }) => {
            if !tr.nat_vars.is_empty() || tr.open_ctx {
                return wall(
                    "valid per the daoli-smt oracle, but the goal is open over DNat or context \
                     variables: a kernel proof needs induction / case analysis (delegate)",
                );
            }
            prove(ectx, ctx, target, 0)
        }
    }
}
