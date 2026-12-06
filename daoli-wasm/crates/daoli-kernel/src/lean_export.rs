//! Deterministic Init-only Lean 4 proof export (DESIGN.md §1.5, K-ATK-12).
use alloc::string::String;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::{whnf_with_ctx, LocalEntry};
use crate::env::{DeclKind, Env};
use crate::error::KernelError;
use crate::level::Level;
use crate::taint::Stratum;
use crate::term::{push_pending, ConstId, Term};

pub fn export_env_to_lean4(env: &Env, root_id: ConstId) -> Result<String, KernelError> {
    export_env_to_lean4_with_budget(env, root_id, &mut KernelBudget::default())
}

fn enqueue_const(
    id: ConstId,
    seen: &mut Vec<ConstId>,
    work: &mut Vec<ConstId>,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    match seen.binary_search(&id) {
        Ok(_) => Ok(()),
        Err(pos) => {
            if seen.len() == seen.capacity() {
                let next = seen.capacity().saturating_mul(2).max(16);
                let bytes = next
                    .checked_mul(core::mem::size_of::<ConstId>())
                    .ok_or(KernelError::LimitMemoryBudget)?;
                budget.charge_alloc(bytes as u64)?;
                seen.reserve_exact(next - seen.len());
            }
            seen.insert(pos, id);
            push_pending(work, id, budget)
        }
    }
}

fn collect_term_consts(
    t: &Term,
    seen: &mut Vec<ConstId>,
    work: &mut Vec<ConstId>,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    let mut stack: Vec<(&Term, u32)> = Vec::new();
    push_pending(&mut stack, (t, 0), budget)?;
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(_) | Term::Var(_) => {}
            Term::Const(cid, _, _) => enqueue_const(*cid, seen, work, budget)?,
            Term::Pi { dom, cod, .. } => {
                push_pending(&mut stack, (cod, depth + 1), budget)?;
                push_pending(&mut stack, (dom, depth + 1), budget)?;
            }
            Term::Lam { dom, body, .. } => {
                push_pending(&mut stack, (body, depth + 1), budget)?;
                push_pending(&mut stack, (dom, depth + 1), budget)?;
            }
            Term::App(f, a) => {
                push_pending(&mut stack, (a, depth + 1), budget)?;
                push_pending(&mut stack, (f, depth + 1), budget)?;
            }
            Term::Let { dom, val, body } => {
                push_pending(&mut stack, (body, depth + 1), budget)?;
                push_pending(&mut stack, (val, depth + 1), budget)?;
                push_pending(&mut stack, (dom, depth + 1), budget)?;
            }
        }
    }
    Ok(())
}

fn collect_export_cone(
    env: &Env,
    root_id: ConstId,
    budget: &mut KernelBudget,
) -> Result<Vec<ConstId>, KernelError> {
    let mut seen: Vec<ConstId> = Vec::new();
    let mut work: Vec<ConstId> = Vec::new();
    enqueue_const(root_id, &mut seen, &mut work, budget)?;
    while let Some(id) = work.pop() {
        let decl = env.get(id).ok_or(KernelError::UnknownConst { id })?;
        collect_term_consts(&decl.ty, &mut seen, &mut work, budget)?;
        match &decl.kind {
            DeclKind::Def { val, .. } => collect_term_consts(val, &mut seen, &mut work, budget)?,
            DeclKind::Thm { proof } => collect_term_consts(proof, &mut seen, &mut work, budget)?,
            DeclKind::Inductive(info) => {
                for &c in &info.ctor_ids {
                    enqueue_const(c, &mut seen, &mut work, budget)?;
                }
                enqueue_const(info.rec_id, &mut seen, &mut work, budget)?;
            }
            DeclKind::Ctor(info) => enqueue_const(info.ind_id, &mut seen, &mut work, budget)?,
            DeclKind::Recursor(info) => {
                enqueue_const(info.ind_id, &mut seen, &mut work, budget)?;
                for &c in &info.ctor_ids {
                    enqueue_const(c, &mut seen, &mut work, budget)?;
                }
            }
        }
    }
    let mut cone = Vec::new();
    for &id in env.decl_order() {
        budget.charge_traversal()?;
        if seen.binary_search(&id).is_ok() {
            push_pending(&mut cone, id, budget)?;
        }
    }
    Ok(cone)
}

/// Carry the caller's verification budget through any remaining telescope normalization.
pub fn export_env_to_lean4_with_budget(
    env: &Env,
    root_id: ConstId,
    budget: &mut KernelBudget,
) -> Result<String, KernelError> {
    env.get(root_id)
        .ok_or(KernelError::CertMissingRoot { root_id })?;
    // Gate and export only root_id's transitive dependency cone in decl_order.
    let cone = collect_export_cone(env, root_id, budget)?;
    // FW2 Taint Gate: Lean 4 export is strictly clean-S1 with zero effect parameters.
    for &id in &cone {
        let decl = env.get(id).ok_or(KernelError::UnknownConst { id })?;
        if decl.declared_eff.stratum == Stratum::S3 {
            return Err(KernelError::OfferLeanAnchor);
        }
        if !decl.declared_eff.is_clean_s1() || decl.eff_params > 0 {
            return Err(KernelError::TaintDrop);
        }
    }
    let names = Names::new(env, &cone, budget)?;
    let mut out = String::new();
    push_str_budgeted(
        &mut out,
        concat!(
            "-- Auto-generated by Daoli-μCIC micro-kernel\n",
            "set_option autoImplicit false\nset_option genInjectivity false\n\n",
            "namespace DaoliKernelExport\nnoncomputable section\n\n",
        ),
        budget,
    )?;

    for &id in &cone {
        let decl = env.get(id).ok_or(KernelError::UnknownConst { id })?;
        push_str_budgeted(
            &mut out,
            match decl.kind {
                DeclKind::Inductive(_) => "inductive ",
                DeclKind::Def { .. } => "def ",
                DeclKind::Thm { .. } => "theorem ",
                DeclKind::Ctor(_) | DeclKind::Recursor(_) => continue,
            },
            budget,
        )?;
        push_str_budgeted(&mut out, names.get(id)?, budget)?;
        if decl.level_params > 0 {
            push_str_budgeted(&mut out, ".{", budget)?;
            for i in 0..decl.level_params {
                if i > 0 {
                    push_str_budgeted(&mut out, ", ", budget)?;
                }
                numbered(&mut out, "u", i, budget)?;
            }
            push_str_budgeted(&mut out, "}", budget)?;
        }
        if let DeclKind::Inductive(info) = &decl.kind {
            inductive_type(&mut out, env, &names, &decl.ty, info.num_params, None, budget)?;
            push_str_budgeted(&mut out, " where\n", budget)?;
            for &ctor_id in &info.ctor_ids {
                let ctor = env.get(ctor_id).ok_or(KernelError::UnknownConst { id: ctor_id })?;
                push_str_budgeted(&mut out, "  | ", budget)?;
                push_str_budgeted(&mut out, leaf(names.get(ctor_id)?), budget)?;
                inductive_type(&mut out, env, &names, &ctor.ty, info.num_params, Some(id), budget)?;
                push_str_budgeted(&mut out, "\n", budget)?;
            }
        } else {
            let body = match &decl.kind {
                DeclKind::Def { val, .. } => val,
                DeclKind::Thm { proof } => proof,
                _ => unreachable!(),
            };
            push_str_budgeted(&mut out, " : ", budget)?;
            term(&mut out, env, &names, &decl.ty, 0, None, 0, budget)?;
            push_str_budgeted(&mut out, " :=\n  ", budget)?;
            term(&mut out, env, &names, body, 0, None, 0, budget)?;
            push_str_budgeted(&mut out, "\n", budget)?;
        }
        push_str_budgeted(&mut out, "\n", budget)?;
    }
    push_str_budgeted(&mut out, "#print axioms ", budget)?;
    push_str_budgeted(&mut out, names.get(root_id)?, budget)?;
    push_str_budgeted(&mut out, "\n\nend\nend DaoliKernelExport\n", budget)?;
    Ok(out)
}

fn reserve_budgeted(
    out: &mut String,
    additional: usize,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    let needed = out
        .len()
        .checked_add(additional)
        .ok_or(KernelError::LimitMemoryBudget)?;
    if needed > out.capacity() {
        let doubled = needed.max(out.capacity().saturating_mul(2)).max(64);
        let next = doubled.checked_next_power_of_two().unwrap_or(doubled);
        budget.charge_alloc(next as u64)?;
        out.reserve_exact(next - out.len());
    }
    Ok(())
}

fn push_str_budgeted(
    out: &mut String,
    s: &str,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    reserve_budgeted(out, s.len(), budget)?;
    out.push_str(s);
    Ok(())
}

fn push_char_budgeted(
    out: &mut String,
    ch: char,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    reserve_budgeted(out, ch.len_utf8(), budget)?;
    out.push(ch);
    Ok(())
}

// Lean binds uniform parameters on the family. Constructors reuse that scope.
// As in Env::add_inductive, a transparent alias or let can expose the next Pi.
fn inductive_type(
    out: &mut String,
    env: &Env,
    names: &Names,
    ty: &Term,
    params: u32,
    ctor_family: Option<ConstId>,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    let mut cursor = ty;
    let mut normalized;
    let mut ctx = Vec::new();
    for depth in 0..params {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        if !matches!(cursor, Term::Pi { .. }) {
            normalized = whnf_with_ctx(env, &ctx, cursor, budget)?;
            cursor = &normalized;
        }
        let Term::Pi { dom_eff, dom, cod, .. } = cursor else {
            return Err(KernelError::InvalidUniformParam);
        };
        if ctor_family.is_none() {
            push_str_budgeted(out, " (", budget)?;
            numbered(out, "_x", depth, budget)?;
            push_str_budgeted(out, " : ", budget)?;
            term(out, env, names, dom, depth, None, depth, budget)?;
            push_char_budgeted(out, ')', budget)?;
        }
        push_pending(
            &mut ctx,
            LocalEntry {
                ty: dom.clone_budgeted(budget)?,
                eff: dom_eff.clone(),
                val: None,
            },
            budget,
        )?;
        cursor = cod;
    }
    push_str_budgeted(out, " : ", budget)?;
    term(out, env, names, cursor, params, ctor_family, params, budget)
}

struct ExportName {
    id: ConstId,
    name: String,
    family: bool,
}

struct Names(Vec<ExportName>);

// Reserving a family reserves these immediate children under its final spelling.
fn auxiliary_of(name: &str, family: &str) -> bool {
    name.strip_prefix(family).is_some_and(|suffix| matches!(suffix,
        ".rec" | ".casesOn" | ".recOn" | ".below" | ".brecOn" | ".ibelow" |
        ".binductionOn" | ".noConfusion" | ".noConfusionType"))
}

impl Names {
    fn get(&self, id: ConstId) -> Result<&str, KernelError> {
        self.0.iter().find(|entry| entry.id == id).map(|entry| entry.name.as_str())
            .ok_or(KernelError::UnknownConst { id })
    }

    fn new(env: &Env, cone: &[ConstId], budget: &mut KernelBudget) -> Result<Self, KernelError> {
        let mut names = Self(Vec::new());
        for families_first in [true, false] {
            for &id in cone {
                let decl = env.get(id).ok_or(KernelError::UnknownConst { id })?;
                if matches!(decl.kind, DeclKind::Recursor(_)) { continue; }
                let family = matches!(decl.kind, DeclKind::Inductive(_));
                if (family || matches!(decl.kind, DeclKind::Ctor(_))) != families_first { continue; }
                let mut name = String::new();
                let local = if let DeclKind::Ctor(c) = &decl.kind {
                    push_str_budgeted(&mut name, names.get(c.ind_id)?, budget)?;
                    push_char_budgeted(&mut name, '.', budget)?;
                    leaf(&decl.name)
                } else { &decl.name };
                ident(&mut name, local, budget)?;
                loop {
                    let mut collision = false;
                    for used in &names.0 {
                        budget.charge_traversal()?;
                        if used.name == name || (used.family && auxiliary_of(&name, &used.name))
                            || (family && auxiliary_of(&used.name, &name)) {
                            collision = true;
                            break;
                        }
                    }
                    if !collision { break; }
                    numbered(&mut name, "_c", id, budget)?;
                }
                if let DeclKind::Inductive(info) = &decl.kind {
                    let mut rec_name = String::new();
                    push_str_budgeted(&mut rec_name, &name, budget)?;
                    push_str_budgeted(&mut rec_name, ".rec", budget)?;
                    push_pending(
                        &mut names.0,
                        ExportName { id: info.rec_id, name: rec_name, family: false },
                        budget,
                    )?;
                }
                push_pending(&mut names.0, ExportName { id, name, family }, budget)?;
            }
        }
        Ok(names)
    }
}

fn leaf(name: &str) -> &str {
    let start = name.bytes().rposition(|b| b == b'.').map_or(0, |i| i + 1);
    name.get(start..).unwrap_or(name)
}

fn ident(out: &mut String, s: &str, budget: &mut KernelBudget) -> Result<(), KernelError> {
    if s.is_empty() {
        return push_str_budgeted(out, "d_anon", budget);
    }
    if !s.bytes().any(|b| b.is_ascii_alphanumeric()) || s.as_bytes()[0].is_ascii_digit() {
        push_char_budgeted(out, 'd', budget)?;
    }
    for ch in s.chars() {
        push_char_budgeted(
            out,
            if ch.is_ascii_alphanumeric() || ch == '.' { ch } else { '_' },
            budget,
        )?;
    }
    Ok(())
}

fn numbered(
    out: &mut String,
    prefix: &str,
    mut n: u32,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    push_str_budgeted(out, prefix, budget)?;
    let mut buf = [0u8; 16];
    let mut idx = buf.len();
    loop {
        idx -= 1;
        buf[idx] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    let digits = core::str::from_utf8(&buf[idx..]).unwrap_or("0");
    push_str_budgeted(out, digits, budget)
}

// Traversal frames borrow the AST: even unwinding a budget error has constant
// native stack usage. Syntax depth is independent of the binder-name depth.
fn level(out: &mut String, lvl: &Level, nesting: u32, budget: &mut KernelBudget) -> Result<(), KernelError> {
    enum Frame<'a> {
        Visit(&'a Level, u32),
        Text(&'static str),
    }
    let mut stack = Vec::new();
    push_pending(&mut stack, Frame::Visit(lvl, nesting), budget)?;
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => push_str_budgeted(out, s, budget)?,
            Frame::Visit(lvl, depth) => {
                budget.check_depth(depth)?;
                budget.charge_traversal()?;
                match lvl {
                    Level::Zero => push_char_budgeted(out, '0', budget)?,
                    Level::Param(p) => numbered(out, "u", *p, budget)?,
                    Level::Succ(l) => {
                        push_char_budgeted(out, '(', budget)?;
                        push_pending(&mut stack, Frame::Text(" + 1)"), budget)?;
                        push_pending(&mut stack, Frame::Visit(l, depth + 1), budget)?;
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        push_str_budgeted(
                            out,
                            if matches!(lvl, Level::Max(..)) { "(max " } else { "(imax " },
                            budget,
                        )?;
                        push_pending(&mut stack, Frame::Text(")"), budget)?;
                        push_pending(&mut stack, Frame::Visit(b, depth + 1), budget)?;
                        push_pending(&mut stack, Frame::Text(" "), budget)?;
                        push_pending(&mut stack, Frame::Visit(a, depth + 1), budget)?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn term(
    out: &mut String,
    env: &Env,
    names: &Names,
    t: &Term,
    depth: u32,
    inductive: Option<ConstId>,
    nesting: u32,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    enum Frame<'a> {
        Visit(&'a Term, u32, u32),
        Text(&'static str),
    }
    let mut stack = Vec::new();
    push_pending(&mut stack, Frame::Visit(t, depth, nesting), budget)?;
    while let Some(frame) = stack.pop() {
        let (t, depth, syntax_depth) = match frame {
            Frame::Text(s) => { push_str_budgeted(out, s, budget)?; continue; }
            Frame::Visit(t, depth, syntax_depth) => (t, depth, syntax_depth),
        };
        budget.check_depth(syntax_depth)?;
        budget.charge_traversal()?;
        match t {
            Term::Sort(Level::Zero) => push_str_budgeted(out, "Prop", budget)?,
            Term::Sort(Level::Succ(l)) if matches!(**l, Level::Zero) => push_str_budgeted(out, "Type", budget)?,
            Term::Sort(l) => {
                push_str_budgeted(out, "(Sort ", budget)?;
                level(out, l, syntax_depth + 1, budget)?;
                push_char_budgeted(out, ')', budget)?;
            }
            Term::Var(i) => {
                if *i >= depth {
                    return Err(KernelError::UnboundVar { index: *i, ctx_len: depth as usize });
                }
                numbered(out, "_x", depth - 1 - i, budget)?;
            }
            Term::Const(id, lvls, _) => {
                let decl = env.get(*id).ok_or(KernelError::UnknownConst { id: *id })?;
                push_char_budgeted(out, '@', budget)?;
                let mut params = &lvls[..];
                let mut motive = None;
                if let DeclKind::Recursor(r) = &decl.kind {
                    if r.allows_large_elim {
                        if let Some((last, rest)) = params.split_last() {
                            motive = Some(last);
                            params = rest;
                        }
                    }
                }
                push_str_budgeted(out, names.get(*id)?, budget)?;
                // The inductive under construction is a local constant in Lean.
                if !lvls.is_empty() && Some(*id) != inductive {
                    push_str_budgeted(out, ".{", budget)?;
                    for (i, l) in motive.into_iter().chain(params).enumerate() {
                        if i > 0 { push_str_budgeted(out, ", ", budget)?; }
                        level(out, l, syntax_depth + 1, budget)?;
                    }
                    push_char_budgeted(out, '}', budget)?;
                }
            }
            Term::Pi { dom, cod, .. } | Term::Lam { dom, body: cod, .. } => {
                let lambda = matches!(t, Term::Lam { .. });
                push_str_budgeted(out, if lambda { "(fun (" } else { "((" }, budget)?;
                numbered(out, "_x", depth, budget)?;
                push_str_budgeted(out, " : ", budget)?;
                push_pending(&mut stack, Frame::Text(")"), budget)?;
                push_pending(&mut stack, Frame::Visit(cod, depth + 1, syntax_depth + 1), budget)?;
                push_pending(&mut stack, Frame::Text(if lambda { ") => " } else { ") → " }), budget)?;
                push_pending(&mut stack, Frame::Visit(dom, depth, syntax_depth + 1), budget)?;
            }
            Term::App(..) => {
                // Keep all explicit arguments under one @ application. Charge
                // every left-spine node and retain each argument's actual depth.
                let mut args = Vec::new();
                let mut head = t;
                let mut head_depth = syntax_depth;
                while let Term::App(f, a) = head {
                    if head_depth != syntax_depth {
                        budget.check_depth(head_depth)?;
                        budget.charge_traversal()?;
                    }
                    push_pending(&mut args, (a.as_ref(), head_depth + 1), budget)?;
                    head = f;
                    head_depth += 1;
                }
                push_char_budgeted(out, '(', budget)?;
                push_pending(&mut stack, Frame::Text(")"), budget)?;
                for (arg, arg_depth) in args {
                    push_pending(&mut stack, Frame::Visit(arg, depth, arg_depth), budget)?;
                    push_pending(&mut stack, Frame::Text(" "), budget)?;
                }
                push_pending(&mut stack, Frame::Visit(head, depth, head_depth), budget)?;
            }
            Term::Let { dom, val, body } => {
                push_str_budgeted(out, "(let ", budget)?;
                numbered(out, "_x", depth, budget)?;
                push_str_budgeted(out, " : ", budget)?;
                push_pending(&mut stack, Frame::Text(")"), budget)?;
                push_pending(&mut stack, Frame::Visit(body, depth + 1, syntax_depth + 1), budget)?;
                push_pending(&mut stack, Frame::Text("; "), budget)?;
                push_pending(&mut stack, Frame::Visit(val, depth, syntax_depth + 1), budget)?;
                push_pending(&mut stack, Frame::Text(" := "), budget)?;
                push_pending(&mut stack, Frame::Visit(dom, depth, syntax_depth + 1), budget)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use alloc::boxed::Box;

    #[test]
    fn deep_term_and_level_export_are_budgeted_on_a_small_native_stack() {
        std::thread::Builder::new().stack_size(64 * 1024).spawn(|| {
            let env = Env::new();
            // Exercise both the flattened left application spine and the
            // general right-child continuation path without typechecker work.
            for left in [false, true] {
                let mut t = Term::prop();
                for _ in 0..5_000 {
                    t = if left { Term::app(t, Term::prop()) }
                        else { Term::app(Term::prop(), t) };
                }
                let mut out = String::new();
                assert_eq!(term(&mut out, &env, &Names(Vec::new()), &t, 0, None, 0, &mut KernelBudget::default()),
                    Err(KernelError::LimitDepth));
                let mut budget = KernelBudget { max_depth: 6_000, ..KernelBudget::default() };
                out.clear();
                term(&mut out, &env, &Names(Vec::new()), &t, 0, None, 0, &mut budget).unwrap();
                assert_eq!(budget.traversals, 10_001);
                let mut budget = KernelBudget { max_depth: 6_000, max_traversals: 10,
                    ..KernelBudget::default() };
                assert_eq!(term(&mut String::new(), &env, &Names(Vec::new()), &t, 0, None, 0, &mut budget),
                    Err(KernelError::LimitTraversal));
                // The public AST's derived Drop is recursive; dismantle this
                // adversarial fixture iteratively so only export is under test.
                while let Term::App(f, a) = t {
                    t = if left { *f } else { *a };
                }
            }
            let mut l = Level::Zero;
            for _ in 0..5_000 { l = Level::Succ(Box::new(l)); }
            assert_eq!(level(&mut String::new(), &l, 0, &mut KernelBudget::default()),
                Err(KernelError::LimitDepth));
            let mut budget = KernelBudget { max_depth: 6_000, ..KernelBudget::default() };
            level(&mut String::new(), &l, 0, &mut budget).unwrap();
            assert_eq!(budget.traversals, 5_001);
            let mut budget = KernelBudget { max_depth: 6_000, max_traversals: 10,
                ..KernelBudget::default() };
            assert_eq!(level(&mut String::new(), &l, 0, &mut budget),
                Err(KernelError::LimitTraversal));
            while let Level::Succ(inner) = l { l = *inner; }
        }).unwrap().join().unwrap();
    }
}
