//! Readable general-surface printer for admitted Wen units (`#![no_std]`).
//!
//! Renders an admitted [`VerifiedChapter`] or [`UnitAst`] back into clean,
//! human-readable general Wen (`篇`/`立型`/`定义`/`律曰`, `∀`/`∃`/`→`/`↦`, `=`/`∧`/`¬`/`↔`,
//! Peano numerals, and active author infix/prefix/postfix notations) instead of
//! raw S-expression `.wenz`.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::Role;

use crate::ast::{BodyKind, DeclAst, LevelAst, Term, UnitAst, WallTag};
use crate::keywords::Skin;
use crate::parser::parse_wenz;

use super::bundle::VerifiedChapter;
use super::elab_bridge::GeneralError;
use super::notation::{GenTerm, NotationTable};
use super::precedence::PrecTable;

/// Render an admitted [`VerifiedChapter`] into readable general Wen text using
/// its saved active notations and precedence rules.
pub fn render_chapter_readable(
    chapter: &VerifiedChapter,
    notations: &NotationTable,
    prec: &PrecTable,
) -> Result<String, GeneralError> {
    let units = parse_wenz(&chapter.canonical_zh_wenz, Skin::Zh)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("解析单元回印失败: {e}")))?;
    let mut out = Vec::with_capacity(units.len());
    for u in &units {
        out.push(render_unit_readable(u, notations, prec));
    }
    Ok(out.join("\n\n"))
}

/// Render a [`UnitAst`] into readable general Wen text.
pub fn render_unit_readable(
    unit: &UnitAst,
    notations: &NotationTable,
    prec: &PrecTable,
) -> String {
    let mut lines = Vec::new();
    let mut hdr = format!("篇 {} 「{}」 「{}」", unit.id, unit.zh_label, unit.en_label);
    if let Some(s) = unit.stratum {
        hdr.push_str(&format!(" 格 {s}"));
    }
    hdr.push('。');
    lines.push(hdr);

    for d in &unit.decls {
        lines.push(String::new());
        lines.push(render_decl_readable(d, notations, prec));
    }
    lines.join("\n")
}

/// Render a single [`DeclAst`] into readable general Wen syntax.
pub fn render_decl_readable(d: &DeclAst, notations: &NotationTable, prec: &PrecTable) -> String {
    let mut out = String::new();
    if d.body == BodyKind::Hidden && d.role != Role::Lv {
        out.push_str("藏 ");
    }
    let kw = match (d.role, d.body) {
        (Role::Ti, _) => "立型",
        (_, BodyKind::Posited) => "立据",
        (Role::Lv, _) => "律曰",
        (Role::Yong, _) => "定义",
    };
    out.push_str(kw);
    out.push(' ');
    out.push_str(&d.name.zh);
    if d.name.en != d.name.zh {
        out.push('|');
        out.push_str(&d.name.en);
    }
    if let Some(rec) = &d.rec_name {
        out.push_str(" 归 ");
        out.push_str(&rec.zh);
        if rec.en != rec.zh {
            out.push('|');
            out.push_str(&rec.en);
        }
    }
    if !d.univs.is_empty() {
        out.push_str(" 设阶 ");
        out.push_str(&d.univs.join(" "));
    }
    if !d.walls.is_empty() && !(d.walls.len() == 1 && d.walls[0] == WallTag::Li) {
        let ws: Vec<&str> = d
            .walls
            .iter()
            .map(|w| match w {
                WallTag::Li => "理",
                WallTag::Yan => "验",
                WallTag::Yuan => "愿",
                WallTag::Wen => "闻",
                WallTag::Yun => "运",
            })
            .collect();
        out.push_str(&format!(" 壁 ({})", ws.join(" ")));
    }
    for b in &d.params {
        out.push_str(&format!(
            " ({} : {})",
            b.name,
            render_term_readable(&b.ty, notations, prec)
        ));
    }
    out.push_str(" : ");
    out.push_str(&render_term_readable(&d.ty, notations, prec));

    if d.role == Role::Ti {
        for c in &d.ctors {
            out.push_str("\n  | 构 ");
            out.push_str(&c.name.zh);
            if c.name.en != c.name.zh {
                out.push('|');
                out.push_str(&c.name.en);
            }
            for f in &c.fields {
                out.push_str(&format!(
                    " ({} : {})",
                    f.name,
                    render_term_readable(&f.ty, notations, prec)
                ));
            }
            out.push_str(" : ");
            out.push_str(&render_term_readable(&c.ret, notations, prec));
        }
        out.push('。');
        return out;
    }

    if let Some(val) = &d.value {
        if d.role == Role::Lv {
            out.push_str("\n  证 := ");
        } else {
            out.push_str(" :=\n  ");
        }
        out.push_str(&render_term_readable(val, notations, prec));
    }
    out.push('。');
    out
}

/// Render a [`Term`] into readable general Wen syntax, matching active simple
/// author-defined infix/prefix/postfix notations when unambiguous.
pub fn render_term_readable(t: &Term, notations: &NotationTable, prec: &PrecTable) -> String {
    render_term_prec(t, notations, prec, 0)
}

fn render_level(l: &LevelAst) -> String {
    match l {
        LevelAst::Zero => String::from("0"),
        LevelAst::Lit(n) => format!("{n}"),
        LevelAst::Param(p) => p.clone(),
        LevelAst::Succ(a) => match &**a {
            LevelAst::Zero => String::from("1"),
            LevelAst::Lit(n) => format!("{}", n + 1),
            other => format!("(升 {})", render_level(other)),
        },
        LevelAst::Max(a, b) => format!("(大 {} {})", render_level(a), render_level(b)),
        LevelAst::IMax(a, b) => format!("(极大 {} {})", render_level(a), render_level(b)),
    }
}

fn try_peano_nat(t: &Term) -> Option<u32> {
    let mut n = 0u32;
    let mut cur = t;
    loop {
        match cur {
            Term::Ident(s) if s == "数零" || s == "Nat.zero" => return Some(n),
            Term::App { head, args } if args.len() == 1 => match &**head {
                Term::Ident(s) if s == "数继" || s == "Nat.succ" => {
                    n = n.checked_add(1)?;
                    cur = &args[0];
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn match_author_infix<'a>(
    notations: &'a NotationTable,
    hname: &str,
) -> Option<&'a str> {
    for op in notations.infix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Ident(body_h) = &**head {
                if body_h == hname && args.len() == 2 {
                    if let (GenTerm::Slot(s0), GenTerm::Slot(s1)) = (&args[0], &args[1]) {
                        if s0 == &op.slots[0] && s1 == &op.slots[1] {
                            return Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    None
}

fn match_author_prefix<'a>(notations: &'a NotationTable, hname: &str) -> Option<&'a str> {
    for op in notations.prefix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Ident(body_h) = &**head {
                if body_h == hname && args.len() == 1 {
                    if let GenTerm::Slot(s0) = &args[0] {
                        if s0 == &op.slots[0] {
                            return Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    None
}

fn match_author_postfix<'a>(notations: &'a NotationTable, hname: &str) -> Option<&'a str> {
    for op in notations.postfix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Ident(body_h) = &**head {
                if body_h == hname && args.len() == 1 {
                    if let GenTerm::Slot(s0) = &args[0] {
                        if s0 == &op.slots[0] {
                            return Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    None
}

fn render_term_prec(t: &Term, notations: &NotationTable, prec: &PrecTable, parent_bp: u8) -> String {
    if let Some(n) = try_peano_nat(t) {
        return format!("{n}");
    }
    match t {
        Term::Prop => String::from("理境"),
        Term::Type(l) => format!("Type {}", render_level(l)),
        Term::Sort(l) => format!("界 {}", render_level(l)),
        Term::Ident(s) => s.clone(),
        Term::Inst { name, levels } => {
            if levels.is_empty() {
                name.clone()
            } else {
                let ls: Vec<String> = levels.iter().map(render_level).collect();
                format!("(@ {} {})", name, ls.join(" "))
            }
        }
        Term::Arrow { doms, cod } => {
            let mut parts: Vec<String> = doms
                .iter()
                .map(|d| render_term_prec(d, notations, prec, 25))
                .collect();
            parts.push(render_term_prec(cod, notations, prec, 15));
            let s = parts.join(" → ");
            if parent_bp > 20 { format!("({s})") } else { s }
        }
        Term::Forall { binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| format!("({} : {})", b.name, render_term_prec(&b.ty, notations, prec, 0)))
                .collect();
            let s = format!(
                "∀ {}, {}",
                bs.join(" "),
                render_term_prec(body, notations, prec, 0)
            );
            if parent_bp > 10 { format!("({s})") } else { s }
        }
        Term::Fun { binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| format!("({} : {})", b.name, render_term_prec(&b.ty, notations, prec, 0)))
                .collect();
            let s = format!(
                "{} ↦ {}",
                bs.join(" "),
                render_term_prec(body, notations, prec, 0)
            );
            if parent_bp > 10 { format!("({s})") } else { s }
        }
        Term::Let { name, ty, val, body } => {
            let s = format!(
                "置 {} : {} := {} ; {}",
                name,
                render_term_prec(ty, notations, prec, 0),
                render_term_prec(val, notations, prec, 0),
                render_term_prec(body, notations, prec, 0)
            );
            if parent_bp > 10 { format!("({s})") } else { s }
        }
        Term::Fix { name, ty, body } => {
            let s = format!(
                "驻 ({} : {}) => {}",
                name,
                render_term_prec(ty, notations, prec, 0),
                render_term_prec(body, notations, prec, 0)
            );
            if parent_bp > 10 { format!("({s})") } else { s }
        }
        Term::Match { scrutinee, motive, arms } => {
            let as_: Vec<String> = arms
                .iter()
                .map(|a| {
                    format!(
                        "| {} ({}) => {}",
                        a.ctor,
                        a.binders.join(" "),
                        render_term_prec(&a.body, notations, prec, 0)
                    )
                })
                .collect();
            let s = format!(
                "析 {} 归 ({}) {{ {} }}",
                render_term_prec(scrutinee, notations, prec, 0),
                render_term_prec(motive, notations, prec, 0),
                as_.join(" ")
            );
            if parent_bp > 80 { format!("({s})") } else { s }
        }
        Term::App { head, args } => {
            if args.len() == 2 {
                if let Some(hname) = head_name(head) {
                    // Recognize existential `(@ 有 _) T (λ (x : T) => body)` -> `∃ (x : T), body`.
                    if hname == "有" || hname == "Exists" {
                        if let Term::Fun { binders, body } = &args[1] {
                            if binders.len() == 1 {
                                let b = &binders[0];
                                let s = format!(
                                    "∃ ({} : {}), {}",
                                    b.name,
                                    render_term_prec(&b.ty, notations, prec, 0),
                                    render_term_prec(body, notations, prec, 0)
                                );
                                return if parent_bp > 10 { format!("({s})") } else { s };
                            }
                        }
                    }
                    // Recognize logical `合 P Q` -> `P ∧ Q`, and iff `合 (P → Q) (Q → P)` -> `P ↔ Q`.
                    if hname == "合" || hname == "And" {
                        if let (
                            Term::Arrow { doms: d1, cod: c1 },
                            Term::Arrow { doms: d2, cod: c2 },
                        ) = (&args[0], &args[1])
                        {
                            if d1.len() == 1 && d2.len() == 1 && d1[0] == **c2 && d2[0] == **c1 {
                                let s = format!(
                                    "{} ↔ {}",
                                    render_term_prec(&d1[0], notations, prec, 28),
                                    render_term_prec(c1, notations, prec, 28)
                                );
                                return if parent_bp > 25 { format!("({s})") } else { s };
                            }
                        }
                        let s = format!(
                            "{} ∧ {}",
                            render_term_prec(&args[0], notations, prec, 35),
                            render_term_prec(&args[1], notations, prec, 30)
                        );
                        return if parent_bp > 30 { format!("({s})") } else { s };
                    }
                    // Recognize arithmetic `数加 a b` -> `a + b`, `数乘 a b` -> `a × b`.
                    if hname == "数加" || hname == "Nat.add" {
                        let s = format!(
                            "{} + {}",
                            render_term_prec(&args[0], notations, prec, 50),
                            render_term_prec(&args[1], notations, prec, 51)
                        );
                        return if parent_bp > 50 { format!("({s})") } else { s };
                    }
                    if hname == "数乘" || hname == "Nat.mul" {
                        let s = format!(
                            "{} × {}",
                            render_term_prec(&args[0], notations, prec, 60),
                            render_term_prec(&args[1], notations, prec, 61)
                        );
                        return if parent_bp > 60 { format!("({s})") } else { s };
                    }
                    // Match author-defined simple binary infix notation (`〔a〕 op 〔b〕 := f 〔a〕 〔b〕`).
                    if let Some(sym) = match_author_infix(notations, hname) {
                        let bp = if prec.assoc_of(sym).is_some() { 55 } else { 52 };
                        let s = format!(
                            "{} {} {}",
                            render_term_prec(&args[0], notations, prec, bp),
                            sym,
                            render_term_prec(&args[1], notations, prec, bp)
                        );
                        return if parent_bp > 45 { format!("({s})") } else { s };
                    }
                }
            }
            // Recognize equality `(@ 同 _) T a b` -> `a = b` (3 args).
            if args.len() == 3 {
                if let Some(hname) = head_name(head) {
                    if hname == "同" || hname == "Eq" {
                        let s = format!(
                            "{} = {}",
                            render_term_prec(&args[1], notations, prec, 41),
                            render_term_prec(&args[2], notations, prec, 41)
                        );
                        return if parent_bp > 40 { format!("({s})") } else { s };
                    }
                }
            }
            // Recognize negation `非 P` -> `¬P` and simple author prefix/postfix notations.
            if args.len() == 1 {
                if let Some(hname) = head_name(head) {
                    if hname == "非" || hname == "Not" {
                        let s = format!("¬{}", render_term_prec(&args[0], notations, prec, 75));
                        return if parent_bp > 70 { format!("({s})") } else { s };
                    }
                    if let Some(sym) = match_author_prefix(notations, hname) {
                        let s = format!("{} {}", sym, render_term_prec(&args[0], notations, prec, 75));
                        return if parent_bp > 70 { format!("({s})") } else { s };
                    }
                    if let Some(sym) = match_author_postfix(notations, hname) {
                        let s = format!("{} {}", render_term_prec(&args[0], notations, prec, 82), sym);
                        return if parent_bp > 80 { format!("({s})") } else { s };
                    }
                }
            }
            // General application.
            let mut parts = Vec::with_capacity(1 + args.len());
            parts.push(render_term_prec(head, notations, prec, 85));
            for a in args {
                parts.push(render_term_prec(a, notations, prec, 90));
            }
            let s = parts.join(" ");
            if parent_bp > 85 { format!("({s})") } else { s }
        }
    }
}

fn head_name(t: &Term) -> Option<&str> {
    match t {
        Term::Ident(s) => Some(s.as_str()),
        Term::Inst { name, .. } => Some(name.as_str()),
        _ => None,
    }
}
