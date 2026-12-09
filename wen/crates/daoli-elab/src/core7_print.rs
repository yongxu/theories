//! 7-Glyph (`{体, 此, 典, 凡, 函, 施, 令}`) Layer-2 Kernel Assembly Printer.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats, zero recursion:
//! decodes verified `DCERT\x01` bundles via frozen `daoli_kernel::decode_dcert`
//! and renders every term using the 7 μCIC glyphs (`sort`→`体`, `var`→`此`,
//! `const`→`典`, `pi`→`凡`, `lam`→`函`, `app`→`施`, `letIn`→`令`) under an
//! explicit iterative stack and byte budget.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::dcert::decode_dcert;
use daoli_kernel::env::{DeclInput, Totality};
use daoli_kernel::level::Level;
use daoli_kernel::taint::{Stratum, TaintEffect};
use daoli_kernel::term::{ConstId, RoleSlot, Term};
use daoli_kernel::KernelBudget;

pub const CORE7_GLYPHS: [&str; 7] = ["体", "此", "典", "凡", "函", "施", "令"];

const MAX_RENDER_DEPTH: usize = 2_048;
const MAX_RENDER_STEPS: usize = 200_000;
const TRUNC_SUFFIX: &str = "\n…(截断)";

fn push_capped(out: &mut String, s: &str, max_bytes: usize) -> bool {
    if out.len() >= max_bytes {
        return false;
    }
    if out.len().saturating_add(s.len()) <= max_bytes {
        out.push_str(s);
        return true;
    }
    // Truncate on a valid UTF-8 boundary with budget reserved for TRUNC_SUFFIX.
    let keep = max_bytes.saturating_sub(TRUNC_SUFFIX.len());
    if keep > out.len() {
        let mut take = keep - out.len();
        while take > 0 && !s.is_char_boundary(take) {
            take -= 1;
        }
        out.push_str(&s[..take]);
    }
    if out.len().saturating_add(TRUNC_SUFFIX.len()) <= max_bytes {
        out.push_str(TRUNC_SUFFIX);
    }
    false
}

fn push_u32(out: &mut String, mut n: u32, max_bytes: usize) -> bool {
    if n == 0 {
        return push_capped(out, "0", max_bytes);
    }
    let mut buf = [0u8; 10];
    let mut idx = buf.len();
    while n > 0 {
        idx -= 1;
        buf[idx] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    let s = core::str::from_utf8(&buf[idx..]).unwrap_or("0");
    push_capped(out, s, max_bytes)
}

fn role_label(role: RoleSlot) -> &'static str {
    match role {
        RoleSlot::Any => "通",
        RoleSlot::Premise => "因",
        RoleSlot::Witness => "证",
        RoleSlot::Domain => "域",
        RoleSlot::Value => "值",
        RoleSlot::Proof => "凭",
        RoleSlot::Motive => "趣",
        RoleSlot::Elim => "归",
    }
}

fn stratum_label(s: Stratum) -> &'static str {
    match s {
        Stratum::S1 => "理S1",
        Stratum::S2 => "验S2",
        Stratum::S3 => "愿S3",
        Stratum::U => "读U",
    }
}

fn format_taint(out: &mut String, eff: &TaintEffect, max_bytes: usize) -> bool {
    if !push_capped(out, stratum_label(eff.stratum), max_bytes) {
        return false;
    }
    if !eff.offers.is_empty() {
        if !push_capped(out, "{", max_bytes) {
            return false;
        }
        for (idx, &o) in eff.offers.iter().enumerate() {
            if idx > 0 && !push_capped(out, ",", max_bytes) {
                return false;
            }
            if !push_capped(out, "o", max_bytes) || !push_u32(out, o, max_bytes) {
                return false;
            }
        }
        if !push_capped(out, "}", max_bytes) {
            return false;
        }
    }
    if !eff.eff_vars.is_empty() {
        if !push_capped(out, "<", max_bytes) {
            return false;
        }
        for (idx, &e) in eff.eff_vars.iter().enumerate() {
            if idx > 0 && !push_capped(out, ",", max_bytes) {
                return false;
            }
            if !push_capped(out, "e", max_bytes) || !push_u32(out, e, max_bytes) {
                return false;
            }
        }
        if !push_capped(out, ">", max_bytes) {
            return false;
        }
    }
    true
}

fn render_level_into(out: &mut String, root: &Level, max_bytes: usize) -> Result<bool, &'static str> {
    // Fast path for constant Succ^k(Zero) without allocating.
    let mut cur = root;
    let mut succs: u32 = 0;
    while let Level::Succ(inner) = cur {
        succs = succs.saturating_add(1);
        if (succs as usize) > MAX_RENDER_DEPTH {
            return Err("E-CORE7:LEVEL-DEPTH");
        }
        cur = inner;
    }
    if matches!(cur, Level::Zero) {
        if !push_u32(out, succs, max_bytes) {
            return Ok(false);
        }
        if succs == 0 && !push_capped(out, "(命)", max_bytes) {
            return Ok(false);
        }
        return Ok(true);
    }

    enum LFrame<'a> {
        Visit(&'a Level, usize),
        Emit(&'static str),
        EmitSucc(u32),
    }

    let mut stack: Vec<LFrame<'_>> = vec![LFrame::Visit(root, 0)];
    let mut steps: usize = 0;
    while let Some(frame) = stack.pop() {
        steps += 1;
        if steps > MAX_RENDER_STEPS {
            return Err("E-CORE7:LEVEL-STEPS");
        }
        match frame {
            LFrame::Emit(tok) => {
                if !push_capped(out, tok, max_bytes) {
                    return Ok(false);
                }
            }
            LFrame::EmitSucc(k) => {
                if !push_capped(out, "+", max_bytes) || !push_u32(out, k, max_bytes) {
                    return Ok(false);
                }
            }
            LFrame::Visit(lvl, depth) => {
                if depth > MAX_RENDER_DEPTH {
                    return Err("E-CORE7:LEVEL-DEPTH");
                }
                let mut node = lvl;
                let mut k: u32 = 0;
                while let Level::Succ(inner) = node {
                    k = k.saturating_add(1);
                    if depth + (k as usize) > MAX_RENDER_DEPTH {
                        return Err("E-CORE7:LEVEL-DEPTH");
                    }
                    node = inner;
                }
                match node {
                    Level::Zero => {
                        if !push_u32(out, k, max_bytes) {
                            return Ok(false);
                        }
                    }
                    Level::Param(p) => {
                        if k > 0 && !push_capped(out, "(", max_bytes) {
                            return Ok(false);
                        }
                        if !push_capped(out, "u", max_bytes) || !push_u32(out, *p, max_bytes) {
                            return Ok(false);
                        }
                        if k > 0 {
                            if !push_capped(out, "+", max_bytes)
                                || !push_u32(out, k, max_bytes)
                                || !push_capped(out, ")", max_bytes)
                            {
                                return Ok(false);
                            }
                        }
                    }
                    Level::Max(a, b) | Level::IMax(a, b) => {
                        let nd = depth + 1;
                        let op_tok = if matches!(node, Level::Max(_, _)) {
                            "max("
                        } else {
                            "imax("
                        };
                        if k > 0 {
                            if !push_capped(out, "(", max_bytes) {
                                return Ok(false);
                            }
                            stack.push(LFrame::Emit(")"));
                            stack.push(LFrame::EmitSucc(k));
                        }
                        stack.push(LFrame::Emit(")"));
                        stack.push(LFrame::Visit(b, nd));
                        stack.push(LFrame::Emit(", "));
                        stack.push(LFrame::Visit(a, nd));
                        if !push_capped(out, op_tok, max_bytes) {
                            return Ok(false);
                        }
                    }
                    Level::Succ(_) => {}
                }
            }
        }
    }
    Ok(true)
}

fn push_binder_meta(
    out: &mut String,
    role: RoleSlot,
    eff_a: &TaintEffect,
    eff_b: &TaintEffect,
    max_bytes: usize,
) -> bool {
    let clean_a = eff_a.stratum == Stratum::S1 && eff_a.offers.is_empty() && eff_a.eff_vars.is_empty();
    let clean_b = eff_b.stratum == Stratum::S1 && eff_b.offers.is_empty() && eff_b.eff_vars.is_empty();
    if role == RoleSlot::Any && clean_a && clean_b {
        return true;
    }
    if !push_capped(out, "[", max_bytes) {
        return false;
    }
    if !push_capped(out, role_label(role), max_bytes) {
        return false;
    }
    if !clean_a || !clean_b {
        if !push_capped(out, ":", max_bytes) || !format_taint(out, eff_a, max_bytes) {
            return false;
        }
        if !clean_b {
            if !push_capped(out, "→", max_bytes) || !format_taint(out, eff_b, max_bytes) {
                return false;
            }
        }
    }
    push_capped(out, "]", max_bytes)
}

/// Render a `Term` iteratively using the 7 μCIC glyphs `{体, 此, 典, 凡, 函, 施, 令}`.
pub fn render_term_core7(
    term: &Term,
    names: Option<&BTreeMap<ConstId, String>>,
    max_bytes: usize,
) -> Result<String, &'static str> {
    if max_bytes == 0 {
        return Ok(String::new());
    }
    enum TFrame<'a> {
        Visit(&'a Term, usize),
        Emit(&'static str),
    }

    let mut out = String::new();
    let mut stack: Vec<TFrame<'_>> = vec![TFrame::Visit(term, 0)];
    let mut steps: usize = 0;

    while let Some(frame) = stack.pop() {
        steps += 1;
        if steps > MAX_RENDER_STEPS {
            return Err("E-CORE7:TERM-STEPS");
        }
        match frame {
            TFrame::Emit(tok) => {
                if !push_capped(&mut out, tok, max_bytes) {
                    break;
                }
            }
            TFrame::Visit(node, depth) => {
                if depth > MAX_RENDER_DEPTH {
                    return Err("E-CORE7:TERM-DEPTH");
                }
                match node {
                    Term::Sort(lvl) => {
                        if !push_capped(&mut out, "体_", max_bytes) {
                            break;
                        }
                        if !render_level_into(&mut out, lvl, max_bytes)? {
                            break;
                        }
                    }
                    Term::Var(i) => {
                        if !push_capped(&mut out, "此_", max_bytes)
                            || !push_u32(&mut out, *i, max_bytes)
                        {
                            break;
                        }
                    }
                    Term::Const(cid, lvls, effs) => {
                        if !push_capped(&mut out, "典[", max_bytes) {
                            break;
                        }
                        if let Some(name) = names.and_then(|m| m.get(cid)) {
                            if !push_capped(&mut out, name, max_bytes) {
                                break;
                            }
                        } else if !push_capped(&mut out, "#", max_bytes)
                            || !push_u32(&mut out, *cid, max_bytes)
                        {
                            break;
                        }
                        if !push_capped(&mut out, "]", max_bytes) {
                            break;
                        }
                        if !lvls.is_empty() {
                            if !push_capped(&mut out, ".{", max_bytes) {
                                break;
                            }
                            let mut truncated = false;
                            for (idx, l) in lvls.iter().enumerate() {
                                if idx > 0 && !push_capped(&mut out, ",", max_bytes) {
                                    truncated = true;
                                    break;
                                }
                                if !render_level_into(&mut out, l, max_bytes)? {
                                    truncated = true;
                                    break;
                                }
                            }
                            if truncated || !push_capped(&mut out, "}", max_bytes) {
                                break;
                            }
                        }
                        if !effs.is_empty() {
                            if !push_capped(&mut out, "@[", max_bytes) {
                                break;
                            }
                            let mut truncated = false;
                            for (idx, e) in effs.iter().enumerate() {
                                if idx > 0 && !push_capped(&mut out, ",", max_bytes) {
                                    truncated = true;
                                    break;
                                }
                                if !format_taint(&mut out, e, max_bytes) {
                                    truncated = true;
                                    break;
                                }
                            }
                            if truncated || !push_capped(&mut out, "]", max_bytes) {
                                break;
                            }
                        }
                    }
                    Term::Pi {
                        role,
                        dom_eff,
                        latent_eff,
                        dom,
                        cod,
                    } => {
                        if !push_capped(&mut out, "凡", max_bytes)
                            || !push_binder_meta(&mut out, *role, dom_eff, latent_eff, max_bytes)
                            || !push_capped(&mut out, "(", max_bytes)
                        {
                            break;
                        }
                        let nd = depth + 1;
                        stack.push(TFrame::Visit(cod, nd));
                        stack.push(TFrame::Emit(") "));
                        stack.push(TFrame::Visit(dom, nd));
                    }
                    Term::Lam {
                        role,
                        dom_eff,
                        capture_eff,
                        dom,
                        body,
                    } => {
                        if !push_capped(&mut out, "函", max_bytes)
                            || !push_binder_meta(&mut out, *role, dom_eff, capture_eff, max_bytes)
                            || !push_capped(&mut out, "(", max_bytes)
                        {
                            break;
                        }
                        let nd = depth + 1;
                        stack.push(TFrame::Visit(body, nd));
                        stack.push(TFrame::Emit(") "));
                        stack.push(TFrame::Visit(dom, nd));
                    }
                    Term::App(f, a) => {
                        if !push_capped(&mut out, "施(", max_bytes) {
                            break;
                        }
                        let nd = depth + 1;
                        stack.push(TFrame::Emit(")"));
                        stack.push(TFrame::Visit(a, nd));
                        stack.push(TFrame::Emit(", "));
                        stack.push(TFrame::Visit(f, nd));
                    }
                    Term::Let { dom, val, body } => {
                        if !push_capped(&mut out, "令(: ", max_bytes) {
                            break;
                        }
                        let nd = depth + 1;
                        stack.push(TFrame::Visit(body, nd));
                        stack.push(TFrame::Emit(") "));
                        stack.push(TFrame::Visit(val, nd));
                        stack.push(TFrame::Emit(" := "));
                        stack.push(TFrame::Visit(dom, nd));
                    }
                }
            }
        }
    }

    Ok(out)
}

fn collect_decl_names(decls: &[DeclInput]) -> BTreeMap<ConstId, String> {
    let mut names = BTreeMap::new();
    for d in decls {
        match d {
            DeclInput::Def { id, name, .. } | DeclInput::Thm { id, name, .. } => {
                names.insert(*id, name.clone());
            }
            DeclInput::Inductive(ind) => {
                names.insert(ind.id, ind.name.clone());
                names.insert(ind.rec_id, ind.rec_name.clone());
                for c in &ind.ctors {
                    names.insert(c.id, c.name.clone());
                }
            }
            DeclInput::Offer { .. } | DeclInput::Reading { .. } => {}
        }
    }
    names
}

/// Decode a `DCERT\x01` bundle via frozen `daoli_kernel::decode_dcert` and
/// render every declaration in Layer-2 7-glyph `{体, 此, 典, 凡, 函, 施, 令}` assembly.
pub fn render_dcert_core7(dcert: &[u8], max_bytes: usize) -> Result<String, &'static str> {
    let mut budget = KernelBudget::default();
    let (bundle, _) = decode_dcert(dcert, &mut budget).map_err(|e| e.code())?;
    let names = collect_decl_names(&bundle.decls);

    let mut out = String::new();
    let header = format!(
        "※ 核语七子底账 {{体,此,典,凡,函,施,令}} | 根典=#{}\n",
        bundle.root_id
    );
    if !push_capped(&mut out, &header, max_bytes) {
        return Ok(out);
    }

    for decl in &bundle.decls {
        if out.len() >= max_bytes {
            break;
        }
        match decl {
            DeclInput::Def {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                val,
                transparent,
                ..
            } => {
                let root_mark = if *id == bundle.root_id { "★" } else { "" };
                let tot = match totality {
                    Totality::Total => "全",
                    Totality::Partial => "偏",
                };
                let tr = if *transparent { "透" } else { "隐" };
                let head = format!(
                    "{root_mark}定 典[{name}](#{id})[u={level_params},e={eff_params},{tot},{tr},"
                );
                if !push_capped(&mut out, &head, max_bytes)
                    || !format_taint(&mut out, declared_eff, max_bytes)
                    || !push_capped(&mut out, "]\n  型: ", max_bytes)
                {
                    break;
                }
                let ty_s = render_term_core7(ty, Some(&names), max_bytes.saturating_sub(out.len()))?;
                if !push_capped(&mut out, &ty_s, max_bytes)
                    || !push_capped(&mut out, "\n  体: ", max_bytes)
                {
                    break;
                }
                let val_s = render_term_core7(val, Some(&names), max_bytes.saturating_sub(out.len()))?;
                if !push_capped(&mut out, &val_s, max_bytes) || !push_capped(&mut out, "\n", max_bytes) {
                    break;
                }
            }
            DeclInput::Thm {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                proof,
                ..
            } => {
                let root_mark = if *id == bundle.root_id { "★" } else { "" };
                let tot = match totality {
                    Totality::Total => "全",
                    Totality::Partial => "偏",
                };
                let head = format!(
                    "{root_mark}律 典[{name}](#{id})[u={level_params},e={eff_params},{tot},"
                );
                if !push_capped(&mut out, &head, max_bytes)
                    || !format_taint(&mut out, declared_eff, max_bytes)
                    || !push_capped(&mut out, "]\n  型: ", max_bytes)
                {
                    break;
                }
                let ty_s = render_term_core7(ty, Some(&names), max_bytes.saturating_sub(out.len()))?;
                if !push_capped(&mut out, &ty_s, max_bytes)
                    || !push_capped(&mut out, "\n  证: ", max_bytes)
                {
                    break;
                }
                let pf_s = render_term_core7(proof, Some(&names), max_bytes.saturating_sub(out.len()))?;
                if !push_capped(&mut out, &pf_s, max_bytes) || !push_capped(&mut out, "\n", max_bytes) {
                    break;
                }
            }
            DeclInput::Inductive(ind) => {
                let head = format!(
                    "归 典[{}](#{})[u={},e={},",
                    ind.name, ind.id, ind.level_params, ind.eff_params
                );
                if !push_capped(&mut out, &head, max_bytes)
                    || !format_taint(&mut out, &ind.declared_eff, max_bytes)
                    || !push_capped(&mut out, "]\n  型: ", max_bytes)
                {
                    break;
                }
                let ty_s = render_term_core7(&ind.ty, Some(&names), max_bytes.saturating_sub(out.len()))?;
                if !push_capped(&mut out, &ty_s, max_bytes) || !push_capped(&mut out, "\n", max_bytes) {
                    break;
                }
                for c in &ind.ctors {
                    let ch = format!("  构 典[{}](#{}): ", c.name, c.id);
                    if !push_capped(&mut out, &ch, max_bytes) {
                        break;
                    }
                    let cs = render_term_core7(&c.ty, Some(&names), max_bytes.saturating_sub(out.len()))?;
                    if !push_capped(&mut out, &cs, max_bytes) || !push_capped(&mut out, "\n", max_bytes) {
                        break;
                    }
                }
                let rh = format!("  归则 典[{}](#{})\n", ind.rec_name, ind.rec_id);
                if !push_capped(&mut out, &rh, max_bytes) {
                    break;
                }
            }
            DeclInput::Offer { id, name, has_lean_anchors, .. } => {
                let line = format!(
                    "愿 #{} [{}] (lean_anchors={})\n",
                    id, name, has_lean_anchors
                );
                if !push_capped(&mut out, &line, max_bytes) {
                    break;
                }
            }
            DeclInput::Reading { id, name, .. } => {
                let line = format!("读 #{} [{}]\n", id, name);
                if !push_capped(&mut out, &line, max_bytes) {
                    break;
                }
            }
        }
    }

    Ok(out)
}
