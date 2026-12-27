//! Readable general-surface printer for admitted Wen units (`#![no_std]`).
//!
//! Renders an admitted [`VerifiedChapter`] or [`UnitAst`] back into clean,
//! human-readable general Wen (`篇`/`立型`/`定义`/`律曰`, `∀`/`∃`/`→`/`↦`, `=`/`∧`/`¬`/`↔`,
//! `拆 ... 得`, Peano numerals, and active author infix/prefix/postfix/mixfix notations)
//! instead of raw S-expression `.wenz`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::{Reach, Role};

use crate::ast::{said, Arm, Binder, BodyKind, DeclAst, LevelAst, Term, UnitAst, WallTag, MAX_LEVEL_LIT};
use crate::keywords::Skin;
use crate::parser::parse_wenz;

use super::bundle::{CarryNote, VerifiedChapter};
use super::elab_bridge::GeneralError;
use super::notation::{each_part, GenTerm, MixfixPart, MixfixTemplate, NotationTable};
use super::precedence::{Assoc, PrecTable};

/// Render an admitted [`VerifiedChapter`] into readable general Wen text using
/// its saved active notations, precedence rules, and implicit parameter masks.
///
/// The text is for reading. Where the signs in it are in force (`=` `∧` `↔` `+` are printed
/// even if the chapter took up no notation for them), compiling it again gives the same
/// sentence, except where an omitted `{x : T}` cannot be found again from what is left
/// (`(@ 尽) 数 = (@ 尽) 数` prints `尽 = 尽`, which is refused), and in a 立型 that omits its own
/// parameters: there the 构 and their uses are not printed as they must be written. A type
/// written under another name (`(@ 同 1) 别 b b`) is read back under the one it stands for.
pub fn render_chapter_readable(
    chapter: &VerifiedChapter,
    notations: &NotationTable,
    prec: &PrecTable,
) -> Result<String, GeneralError> {
    let units = parse_wenz(&chapter.canonical_zh_wenz, Skin::Zh)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("解析单元回印失败: {e}")))?;
    let mut out = Vec::with_capacity(units.len());
    for u in &units {
        if !chapter.implicits_after.is_empty() {
            out.push(render_unit_readable_with_implicits(
                u,
                notations,
                prec,
                &chapter.implicits_after,
            ));
        } else {
            out.push(render_unit_readable(u, notations, prec));
        }
    }
    Ok(out.join("\n\n"))
}

/// Render a [`UnitAst`] into readable general Wen text.
pub fn render_unit_readable(
    unit: &UnitAst,
    notations: &NotationTable,
    prec: &PrecTable,
) -> String {
    render_unit_readable_inner(unit, notations, prec, None)
}

/// Render a [`UnitAst`] into readable general Wen text, using `implicits` both
/// to format declaration headers with `{x : T}` and to hide implicit call-site
/// arguments in declaration types, constructor fields, and bodies.
pub fn render_unit_readable_with_implicits(
    unit: &UnitAst,
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: &BTreeMap<String, Vec<bool>>,
) -> String {
    render_unit_readable_inner(unit, notations, prec, Some(implicits))
}

fn render_unit_readable_inner(
    unit: &UnitAst,
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: Option<&BTreeMap<String, Vec<bool>>>,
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
        let mask = implicits
            .and_then(|m| m.get(&d.name.zh).or_else(|| m.get(&d.name.en)))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        lines.push(render_decl_readable_inner(d, mask, &[], notations, prec, implicits));
    }
    lines.join("\n")
}

/// Render a single [`DeclAst`] into readable general Wen syntax.
pub fn render_decl_readable(d: &DeclAst, notations: &NotationTable, prec: &PrecTable) -> String {
    render_decl_readable_with_implicits(d, &[], notations, prec)
}

/// Render a single [`DeclAst`] into readable general Wen syntax, formatting
/// binders with `implicit_mask[i] == true` as `{name : ty}` and
/// `instance_mask[i] == true` as `{{name : ty}}`.
pub fn render_decl_readable_with_instances(
    d: &DeclAst,
    implicit_mask: &[bool],
    instance_mask: &[bool],
    notations: &NotationTable,
    prec: &PrecTable,
) -> String {
    render_decl_readable_inner(d, implicit_mask, instance_mask, notations, prec, None)
}

/// Render a single [`DeclAst`] into readable general Wen syntax, formatting
/// binders with `implicit_mask[i] == true` as `{name : ty}`.
pub fn render_decl_readable_with_implicits(
    d: &DeclAst,
    implicit_mask: &[bool],
    notations: &NotationTable,
    prec: &PrecTable,
) -> String {
    render_decl_readable_inner(d, implicit_mask, &[], notations, prec, None)
}

/// What a chapter states (`设`), and what each of its statements took from it, with nothing
/// left out. Empty if it states nothing.
pub fn render_carried(ch: &VerifiedChapter) -> String {
    let mut out = String::new();
    if ch.stated.is_empty() {
        return out;
    }
    let find_stated = |name: &str| ch.stated.iter().find(|s| s.name == name);
    let list = |names: &[String]| -> String {
        let one = |n: &String| match find_stated(n).map(|s| (s.source.as_deref(), s.origin_chapter.as_deref())) {
            Some((Some(source), Some(orig))) => format!("{n}（{source}，承自 {orig}）"),
            Some((Some(source), None)) => format!("{n}（{source}）"),
            Some((None, Some(orig))) => format!("{n}（承自 {orig}）"),
            _ => n.clone(),
        };
        names.iter().map(one).collect::<Vec<_>>().join("、")
    };
    match &ch.carried_from {
        Some(from) => out.push_str(&format!("所设（承自 {from}）：\n")),
        None => out.push_str("所设：\n"),
    }
    for s in &ch.stated {
        let what = if s.premise { "前提" } else { "所论" };
        let source = match (s.source.as_deref(), s.origin_chapter.as_deref()) {
            (Some(t), Some(orig)) => format!("　出处：{t}（承自 {orig}）"),
            (Some(t), None) => format!("　出处：{t}"),
            (None, Some(orig)) => format!("　出处：承自 {orig}"),
            (None, None) => String::new(),
        };
        out.push_str(&format!("  {what} {} : {}{source}\n", s.name, s.says));
        for remark in &s.remarks {
            out.push_str(&format!("    留意：{remark}\n"));
        }
    }
    let unproved = |n: &CarryNote| match n.posited.is_empty() {
        true => None,
        false => Some(format!("依赖没有证明的公设「{}」", n.posited.join("」「"))),
    };
    let untouched = |n: &&CarryNote| n.takes.is_empty() && !n.put_in;
    for n in ch.carried.iter().filter(|n| !untouched(n)) {
        let what = match (n.takes.is_empty(), n.kind == "例") {
            (true, _) => String::from("所说到的都已改指别处"),
            (_, true) => format!("合于：{}", list(&n.takes)),
            _ => format!("承：{}", list(&n.takes)),
        };
        out.push_str(&format!("{} {}\n  {what}\n  全文：{}\n", n.kind, n.name, n.whole));
        for remark in &n.remarks {
            out.push_str(&format!("  留意：{remark}\n"));
        }
        if let Some(premise) = &n.restates {
            out.push_str(&format!("  结论就是所设的「{premise}」\n"));
        }
        if let Some(unproved) = unproved(n) {
            out.push_str(&format!("  {unproved}\n"));
        }
        if !n.unused.is_empty() {
            out.push_str(&format!("  证明没有用到：{}\n", list(&n.unused)));
        }
        if n.kind == "律" && n.takes.iter().any(|t| ch.stated.iter().any(|s| s.granted && s.name == *t)) {
            match &n.shown_by {
                Some(example) => out.push_str(&format!("  所承的这些可以同时成立，见例 {example}\n")),
                None => out.push_str("  本篇没有例子说明所承的这些可以同时成立\n"),
            }
        }
    }
    let rest = ch.carried.iter().filter(untouched).map(|n| match unproved(n) {
        Some(unproved) => format!("{}（{unproved}）", n.name),
        None => n.name.clone(),
    });
    let rest: Vec<String> = rest.collect();
    if !rest.is_empty() {
        out.push_str(&format!("没有承什么，照原文读：{}\n", rest.join("、")));
    }
    out
}

/// Variables under the names their author gave them: `年@3` is `年`, or `年_2` where `年`
/// still means something else.
#[derive(Default)]
pub(super) struct Plain {
    scope: Vec<(String, String)>,
    /// Words that are printed as signs, or numbers, or without all that they ask for: a
    /// variable called so would be, too.
    signs: BTreeSet<String>,
}

impl Plain {
    /// Variables that are around the term, each with what it is to be called.
    pub(super) fn called(scope: impl Iterator<Item = (String, String)>) -> Self {
        Self { scope: scope.collect(), signs: BTreeSet::new() }
    }

    /// For a text that `notations` and `implicits` will print.
    pub(super) fn to_print(notations: &NotationTable, implicits: &BTreeMap<String, Vec<bool>>) -> Self {
        let own = ["合", "And", "有", "Exists", "同", "Eq", "非", "Not", "数加", "Nat.add", "数零", "Nat.zero", "数继", "Nat.succ"];
        let mut signs: BTreeSet<String> = own.into_iter().map(String::from).collect();
        signs.extend(implicits.keys().cloned());
        signs.extend(notations.bodies().filter_map(|(_, body)| match body {
            GenTerm::App { head, .. } => match &**head {
                GenTerm::Word(word) => Some(word.clone()),
                _ => None,
            },
            _ => None,
        }));
        Self { scope: Vec::new(), signs }
    }

    /// `rest` is where the new variable can be spoken of.
    fn bind(&mut self, var: &str, rest: &[&Term]) -> String {
        // A name with a `#` was given to keep two variables apart (see `carry::Writer::bind`).
        let name = String::from(said(var).split('#').next().unwrap_or_default());
        let mut now = name.clone();
        let mut k = 2u32;
        while name != "_"
            && (self.signs.contains(&now)
                || rest.iter().any(|t| {
                    (now != var && term_has_free_var(t, &now))
                        || self.scope.iter().any(|(v, n)| *n == now && term_has_free_var(t, v))
                }))
        {
            now = format!("{name}_{k}");
            k += 1;
        }
        self.scope.push((String::from(var), now.clone()));
        now
    }

    fn binders(&mut self, binders: &[Binder], after: &[&Term]) -> Vec<Binder> {
        let mut out = Vec::with_capacity(binders.len());
        for (i, b) in binders.iter().enumerate() {
            let ty = self.term(&b.ty);
            let rest: Vec<&Term> = binders[i + 1..].iter().map(|b| &b.ty).chain(after.iter().copied()).collect();
            out.push(Binder { name: self.bind(&b.name, &rest), ty });
        }
        out
    }

    fn boxed(&mut self, t: &Term) -> Box<Term> {
        Box::new(self.term(t))
    }

    fn all(&mut self, ts: &[Term]) -> Vec<Term> {
        ts.iter().map(|t| self.term(t)).collect()
    }

    pub(super) fn term(&mut self, t: &Term) -> Term {
        let outer = self.scope.len();
        let done = match t {
            Term::Prop | Term::Type(_) | Term::Sort(_) | Term::Inst { .. } => t.clone(),
            Term::Ident(v) => match self.scope.iter().rev().find(|(var, _)| var == v) {
                Some((_, now)) => Term::Ident(now.clone()),
                None => Term::Ident(said(v)),
            },
            Term::Arrow { doms, cod } => Term::Arrow { doms: self.all(doms), cod: self.boxed(cod) },
            Term::Forall { binders, body } => {
                Term::Forall { binders: self.binders(binders, &[body]), body: self.boxed(body) }
            }
            Term::Fun { binders, body } => {
                Term::Fun { binders: self.binders(binders, &[body]), body: self.boxed(body) }
            }
            Term::App { head, args } => Term::App { head: self.boxed(head), args: self.all(args) },
            Term::Let { name, ty, val, body } => {
                let (ty, val) = (self.boxed(ty), self.boxed(val));
                Term::Let { ty, val, name: self.bind(name, &[body]), body: self.boxed(body) }
            }
            Term::Fix { name, ty, body } => {
                let ty = self.boxed(ty);
                Term::Fix { ty, name: self.bind(name, &[body]), body: self.boxed(body) }
            }
            Term::Match { scrutinee, motive, arms } => {
                let (scrutinee, motive) = (self.boxed(scrutinee), self.boxed(motive));
                let mut out = Vec::with_capacity(arms.len());
                for a in arms {
                    let binders = a.binders.iter().map(|b| self.bind(b, &[&a.body])).collect();
                    out.push(Arm { ctor: a.ctor.clone(), binders, body: self.term(&a.body) });
                    self.scope.truncate(outer);
                }
                Term::Match { scrutinee, motive, arms: out }
            }
        };
        self.scope.truncate(outer);
        done
    }
}

/// The statement of a declaration, without what kind it is and without its proof.
pub(super) fn render_decl_statement(
    d: &DeclAst,
    implicit_mask: &[bool],
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: &BTreeMap<String, Vec<bool>>,
) -> String {
    let mut plain = Plain::to_print(notations, implicits);
    let after: Vec<&Term> = core::iter::once(&d.ty).chain(&d.value).collect();
    let params = plain.binders(&d.params, &after);
    let value = d.value.as_ref().map(|v| plain.term(v));
    let d = DeclAst { params, ty: plain.term(&d.ty), value, ..d.clone() };
    render_from_name(&d, implicit_mask, &[], notations, prec, Some(implicits))
}

fn render_decl_readable_inner(
    d: &DeclAst,
    implicit_mask: &[bool],
    instance_mask: &[bool],
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: Option<&BTreeMap<String, Vec<bool>>>,
) -> String {
    let mut out = String::new();
    if d.reach == Reach::In {
        out.push_str("内 ");
    }
    match (d.role, d.body) {
        (Role::Lv, BodyKind::Shown) => out.push_str("透 "),
        (Role::Ti | Role::Yong, BodyKind::Hidden) => out.push_str("藏 "),
        _ => {}
    }
    let kw = match (d.role, d.body) {
        (Role::Ti, _) => "立型",
        (_, BodyKind::Posited) => "立据",
        (Role::Lv, _) => "律曰",
        (Role::Yong, _) => "定义",
    };
    out.push_str(kw);
    out.push(' ');
    out.push_str(&render_from_name(d, implicit_mask, instance_mask, notations, prec, implicits));
    out
}

/// A declaration from its name on, without what kind it is.
fn render_from_name(
    d: &DeclAst,
    implicit_mask: &[bool],
    instance_mask: &[bool],
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: Option<&BTreeMap<String, Vec<bool>>>,
) -> String {
    let prec = &ranks(notations, prec);
    let mut out = d.name.zh.clone();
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
    for (i, b) in d.params.iter().enumerate() {
        let is_inst = instance_mask.get(i).copied().unwrap_or(false);
        let is_imp = implicit_mask.get(i).copied().unwrap_or(false);
        let ty_s = render_term_prec(&b.ty, notations, prec, ParentCtx::Bp(0), implicits);
        if is_inst {
            out.push_str(&format!(" {{{{{} : {}}}}}", b.name, ty_s));
        } else if is_imp {
            out.push_str(&format!(" {{{} : {}}}", b.name, ty_s));
        } else {
            out.push_str(&format!(" ({} : {})", b.name, ty_s));
        }
    }
    out.push_str(" : ");
    out.push_str(&render_term_prec(&d.ty, notations, prec, ParentCtx::Bp(0), implicits));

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
                    render_term_prec(&f.ty, notations, prec, ParentCtx::Bp(0), implicits)
                ));
            }
            out.push_str(" : ");
            out.push_str(&render_term_prec(&c.ret, notations, prec, ParentCtx::Bp(0), implicits));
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
        out.push_str(&render_term_prec(val, notations, prec, ParentCtx::Bp(0), implicits));
    }
    out.push('。');
    out
}

/// Render a [`Term`] into readable general Wen syntax, matching active simple
/// author-defined infix/prefix/postfix/mixfix notations when unambiguous.
///
/// It is not told which parameters are omitted, and takes every argument for one a reader
/// writes. Where `{x : T}` may occur, use [`render_term_readable_with_implicits`].
pub fn render_term_readable(t: &Term, notations: &NotationTable, prec: &PrecTable) -> String {
    render_term_prec(t, notations, &ranks(notations, prec), ParentCtx::Bp(0), None)
}

/// Render a [`Term`] into readable general Wen syntax, hiding implicit
/// call-site arguments according to `implicits`.
pub fn render_term_readable_with_implicits(
    t: &Term,
    notations: &NotationTable,
    prec: &PrecTable,
    implicits: &BTreeMap<String, Vec<bool>>,
) -> String {
    render_term_prec(t, notations, &ranks(notations, prec), ParentCtx::Bp(0), Some(implicits))
}

/// Where a term stands: how tightly a term without a sign of its own must hold together
/// there (`Bp`), or which infix sign it is an operand of.
#[derive(Clone, Copy)]
enum ParentCtx<'a> {
    Bp(u8),
    Operand { of: &'a str, is_left: bool },
}

/// The rank of every infix sentence. Between two signs only 定读 decides, not rank.
const INFIX: u8 = 45;
/// The rank of an arrow. Whatever is looser (∀, ∃, 置, 拆, a phrase) runs on to the end.
const ARROW: u8 = 20;
/// The rank of a phrase: its last blank takes in everything up to the end.
const PHRASE: u8 = 0;

/// The ranks to print by. `=` `∧` `↔` `+` are printed as signs even where the chapter has not
/// taken them up; such a sign ranks as in 通用记法. What the author ranked is not overruled:
/// a line that clashes with it is refused.
fn ranks(notations: &NotationTable, prec: &PrecTable) -> PrecTable {
    let mut out = prec.clone();
    let taken_up = |s: &str| notations.has_infix(s);
    for (tighter, looser) in [("+", "="), ("=", "∧"), ("∧", "↔")] {
        if !(taken_up(tighter) && taken_up(looser)) {
            let _ = out.declare_tighter(tighter, looser);
        }
    }
    for (sign, side) in [("+", Assoc::Left), ("∧", Assoc::Right)] {
        if !taken_up(sign) {
            let _ = out.declare_assoc(sign, side);
        }
    }
    out
}

fn needs_parens_in_infix(prec: &PrecTable, child_op: &str, parent_op: &str, is_left: bool) -> bool {
    if child_op == parent_op {
        let expected = if is_left { Assoc::Left } else { Assoc::Right };
        prec.assoc_of(parent_op) != Some(expected)
    } else {
        !prec.is_tighter(child_op, parent_op)
    }
}

fn wrap_for_ctx(s: String, ctx: ParentCtx<'_>, prec: &PrecTable, op_sym: Option<&str>, self_bp: u8) -> String {
    let need = match (ctx, op_sym) {
        (ParentCtx::Bp(parent_bp), _) => parent_bp > self_bp,
        (ParentCtx::Operand { of, is_left }, Some(sym)) => needs_parens_in_infix(prec, sym, of, is_left),
        (ParentCtx::Operand { .. }, None) => self_bp <= INFIX,
    };
    if need {
        format!("({s})")
    } else {
        s
    }
}

fn render_level(l: &LevelAst) -> String {
    match l {
        LevelAst::Zero => String::from("0"),
        LevelAst::Lit(n) => format!("{n}"),
        LevelAst::Param(p) => p.clone(),
        LevelAst::Succ(a) => match &**a {
            LevelAst::Zero => String::from("1"),
            LevelAst::Lit(n) if *n < MAX_LEVEL_LIT => format!("{}", n + 1),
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

/// May `sign` be printed for `word`, or does it mean something else in this chapter?
fn sign_is_free(notations: &NotationTable, sign: &str, word: &str) -> bool {
    let mut ops = notations.infix_ops().chain(notations.prefix_ops()).chain(notations.postfix_ops());
    let Some(op) = ops.find(|o| o.symbol == sign) else { return true };
    let names = [["合", "And"], ["数加", "Nat.add"], ["同", "Eq"], ["非", "Not"]];
    let same = |h: &str| names.iter().any(|n| n.contains(&h) && n.contains(&word));
    let mut order: Vec<&str> = Vec::new();
    each_part(&op.body, &mut |t| {
        if let GenTerm::Slot(s) = t {
            if let Some(s) = op.slots.iter().find(|o| *o == s).filter(|s| !order.contains(&s.as_str())) {
                order.push(s);
            }
        }
    });
    let head = match &op.body {
        GenTerm::App { head, .. } => match &**head {
            GenTerm::Word(h) | GenTerm::Inst { name: h, .. } => h.as_str(),
            _ => "",
        },
        _ => "",
    };
    same(head) && order.iter().eq(op.slots.iter())
}

fn match_author_infix<'a>(notations: &'a NotationTable, hname: &str) -> Option<&'a str> {
    let mut found: Option<&'a str> = None;
    for op in notations.infix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Word(body_h) = &**head {
                if body_h == hname && args.len() == 2 {
                    if let (GenTerm::Slot(s0), GenTerm::Slot(s1)) = (&args[0], &args[1]) {
                        if s0 == &op.slots[0] && s1 == &op.slots[1] {
                            if found.is_some() {
                                return None;
                            }
                            found = Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    found
}

fn match_author_prefix<'a>(notations: &'a NotationTable, hname: &str) -> Option<&'a str> {
    let mut found: Option<&'a str> = None;
    for op in notations.prefix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Word(body_h) = &**head {
                if body_h == hname && args.len() == 1 {
                    if let GenTerm::Slot(s0) = &args[0] {
                        if s0 == &op.slots[0] {
                            if found.is_some() {
                                return None;
                            }
                            found = Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    found
}

fn match_author_postfix<'a>(notations: &'a NotationTable, hname: &str) -> Option<&'a str> {
    let mut found: Option<&'a str> = None;
    for op in notations.postfix_ops() {
        if let GenTerm::App { head, args } = &op.body {
            if let GenTerm::Word(body_h) = &**head {
                if body_h == hname && args.len() == 1 {
                    if let GenTerm::Slot(s0) = &args[0] {
                        if s0 == &op.slots[0] {
                            if found.is_some() {
                                return None;
                            }
                            found = Some(op.symbol.as_str());
                        }
                    }
                }
            }
        }
    }
    found
}

fn match_author_mixfix<'a>(
    notations: &'a NotationTable,
    hname: &str,
    term_args: &[&Term],
) -> Option<(&'a MixfixTemplate, BTreeMap<&'a str, usize>)> {
    let mut found: Option<(&'a MixfixTemplate, BTreeMap<&'a str, usize>)> = None;
    for tmpl in notations.mixfix_templates() {
        if tmpl.has_binder_slots() {
            continue;
        }
        let GenTerm::App { head, args: body_args } = &tmpl.body else {
            continue;
        };
        let GenTerm::Word(body_h) = &**head else {
            continue;
        };
        if body_h != hname || body_args.len() != term_args.len() {
            continue;
        }
        let mut slot_map: BTreeMap<&'a str, usize> = BTreeMap::new();
        let mut ok = true;
        for (i, ba) in body_args.iter().enumerate() {
            let GenTerm::Slot(slot_name) = ba else {
                ok = false;
                break;
            };
            if let Some(&prev_idx) = slot_map.get(slot_name.as_str()) {
                if term_args[prev_idx] != term_args[i] {
                    ok = false;
                    break;
                }
            } else {
                slot_map.insert(slot_name.as_str(), i);
            }
        }
        if !ok || !tmpl.slots.iter().all(|s| slot_map.contains_key(s.as_str())) {
            continue;
        }
        if found.is_some() {
            return None;
        }
        found = Some((tmpl, slot_map));
    }
    found
}

fn term_has_free_var(t: &Term, var: &str) -> bool {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) => false,
        // `(@ f u)` is no variable, but one called `f` could not be told from it.
        Term::Ident(s) | Term::Inst { name: s, .. } => s == var,
        Term::Arrow { doms, cod } => {
            doms.iter().any(|d| term_has_free_var(d, var)) || term_has_free_var(cod, var)
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            for b in binders {
                if term_has_free_var(&b.ty, var) {
                    return true;
                }
                if b.name == var {
                    return false;
                }
            }
            term_has_free_var(body, var)
        }
        Term::App { head, args } => {
            term_has_free_var(head, var) || args.iter().any(|a| term_has_free_var(a, var))
        }
        Term::Let { name, ty, val, body } => {
            term_has_free_var(ty, var)
                || term_has_free_var(val, var)
                || (name != var && term_has_free_var(body, var))
        }
        Term::Fix { name, ty, body } => {
            term_has_free_var(ty, var) || (name != var && term_has_free_var(body, var))
        }
        Term::Match { scrutinee, motive, arms } => {
            term_has_free_var(scrutinee, var)
                || term_has_free_var(motive, var)
                || arms.iter().any(|a| {
                    !a.binders.iter().any(|b| b == var) && term_has_free_var(&a.body, var)
                })
        }
    }
}

fn extract_two_binders(t: &Term) -> Option<(&str, &str, &Term)> {
    let Term::Fun { binders, body } = t else {
        return None;
    };
    if binders.len() == 2 {
        return Some((binders[0].name.as_str(), binders[1].name.as_str(), body));
    }
    if binders.len() == 1 {
        if let Term::Fun { binders: inner, body: inner_body } = &**body {
            if inner.len() == 1 {
                return Some((binders[0].name.as_str(), inner[0].name.as_str(), inner_body));
            }
        }
    }
    None
}

fn try_render_unpack(
    head: &Term,
    args: &[Term],
    notations: &NotationTable,
    prec: &PrecTable,
    ctx: ParentCtx<'_>,
    implicits: Option<&BTreeMap<String, Vec<bool>>>,
) -> Option<String> {
    if args.len() != 5 {
        return None;
    }
    let hname = head_name(head)?;
    if !matches!(hname, "有归" | "Exists.rec" | "合归" | "And.rec") {
        return None;
    }
    let Term::Fun { binders: m_binders, body: m_body } = &args[2] else {
        return None;
    };
    if m_binders.len() != 1 || term_has_free_var(m_body, &m_binders[0].name) {
        return None;
    }
    let (b0, b1, body) = extract_two_binders(&args[3])?;
    if b0.is_empty() || b1.is_empty() {
        return None;
    }
    let s = format!(
        "拆 {} 得 ({}, {}); {}",
        render_term_prec(&args[4], notations, prec, ParentCtx::Bp(ARROW + 1), implicits),
        b0,
        b1,
        render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
    );
    Some(wrap_for_ctx(s, ctx, prec, None, 10))
}

fn render_term_prec(
    t: &Term,
    notations: &NotationTable,
    prec: &PrecTable,
    ctx: ParentCtx<'_>,
    implicits: Option<&BTreeMap<String, Vec<bool>>>,
) -> String {
    if let Some(n) = try_peano_nat(t) {
        return format!("{n}");
    }
    match t {
        Term::Prop => String::from("理境"),
        Term::Type(l) => format!("Type {}", render_level(l)),
        Term::Sort(l) => format!("界 {}", render_level(l)),
        // A bare word whose first parameter is omitted would be read with that
        // parameter filled in, so it has to say `(@ f)`.
        Term::Ident(_) | Term::Inst { .. } if omitted_after(t, 0, implicits) => explicit_head(t),
        Term::Ident(s) => s.clone(),
        Term::Inst { name, levels } if levels.is_empty() => name.clone(),
        Term::Inst { .. } => explicit_head(t),
        Term::Arrow { doms, cod } => {
            let mut parts: Vec<String> = doms
                .iter()
                .map(|d| render_term_prec(d, notations, prec, ParentCtx::Bp(ARROW + 1), implicits))
                .collect();
            parts.push(render_term_prec(cod, notations, prec, ParentCtx::Bp(15), implicits));
            wrap_for_ctx(parts.join(" → "), ctx, prec, None, ARROW)
        }
        Term::Forall { binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| {
                    format!(
                        "({} : {})",
                        b.name,
                        render_term_prec(&b.ty, notations, prec, ParentCtx::Bp(0), implicits)
                    )
                })
                .collect();
            let s = format!(
                "∀ {}, {}",
                bs.join(" "),
                render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
            );
            wrap_for_ctx(s, ctx, prec, None, 10)
        }
        Term::Fun { binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| {
                    format!(
                        "({} : {})",
                        b.name,
                        render_term_prec(&b.ty, notations, prec, ParentCtx::Bp(0), implicits)
                    )
                })
                .collect();
            let s = format!(
                "{} ↦ {}",
                bs.join(" "),
                render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
            );
            wrap_for_ctx(s, ctx, prec, None, 10)
        }
        Term::Let { name, ty, val, body } => {
            let s = format!(
                "置 {} : {} := {} ; {}",
                name,
                render_term_prec(ty, notations, prec, ParentCtx::Bp(0), implicits),
                render_term_prec(val, notations, prec, ParentCtx::Bp(0), implicits),
                render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
            );
            wrap_for_ctx(s, ctx, prec, None, 10)
        }
        Term::Fix { name, ty, body } => {
            let s = format!(
                "驻 ({} : {}) => {}",
                name,
                render_term_prec(ty, notations, prec, ParentCtx::Bp(0), implicits),
                render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
            );
            wrap_for_ctx(s, ctx, prec, None, 10)
        }
        Term::Match { scrutinee, motive, arms } => {
            let as_: Vec<String> = arms
                .iter()
                .map(|a| {
                    format!(
                        "| {} ({}) => {}",
                        a.ctor,
                        a.binders.join(" "),
                        render_term_prec(&a.body, notations, prec, ParentCtx::Bp(0), implicits)
                    )
                })
                .collect();
            let s = format!(
                "析 {} 归 ({}) {{ {} }}",
                render_term_prec(scrutinee, notations, prec, ParentCtx::Bp(ARROW + 1), implicits),
                render_term_prec(motive, notations, prec, ParentCtx::Bp(0), implicits),
                as_.join(" ")
            );
            wrap_for_ctx(s, ctx, prec, None, 80)
        }
        Term::App { head, args } => {
            // Arguments that stop just before an omitted one can only come from `(@ f)`:
            // `f a` would be read as going on past it.
            if omitted_after(head, args.len(), implicits) {
                let mut parts = alloc::vec![explicit_head(head)];
                parts.extend(args.iter().map(|a| render_term_prec(a, notations, prec, ParentCtx::Bp(90), implicits)));
                return wrap_for_ctx(parts.join(" "), ctx, prec, None, 85);
            }
            // Recognize non-dependent `有归`/`合归` eliminations back into `拆 s 得 (a, b); body`.
            if let Some(unpacked) = try_render_unpack(head, args, notations, prec, ctx, implicits) {
                return unpacked;
            }
            if args.len() == 2 {
                if let Some(hname) = head_name(head) {
                    let free = |sign: &str| sign_is_free(notations, sign, hname);
                    // Recognize existential `(@ 有 _) T (λ (x : T) => body)` -> `∃ (x : T), body`.
                    if hname == "有" || hname == "Exists" {
                        if let Term::Fun { binders, body } = &args[1] {
                            if binders.len() == 1 {
                                let b = &binders[0];
                                let s = format!(
                                    "∃ ({} : {}), {}",
                                    b.name,
                                    render_term_prec(&b.ty, notations, prec, ParentCtx::Bp(0), implicits),
                                    render_term_prec(body, notations, prec, ParentCtx::Bp(0), implicits)
                                );
                                return wrap_for_ctx(s, ctx, prec, None, 10);
                            }
                        }
                    }
                    // Recognize logical `合 P Q` -> `P ∧ Q`, and iff `合 (P → Q) (Q → P)` -> `P ↔ Q`.
                    if (hname == "合" || hname == "And") && free("∧") {
                        if let (
                            Term::Arrow { doms: d1, cod: c1 },
                            Term::Arrow { doms: d2, cod: c2 },
                        ) = (&args[0], &args[1])
                        {
                            if free("↔") && d1.len() == 1 && d2.len() == 1 && d1[0] == **c2 && d2[0] == **c1 {
                                let s = format!(
                                    "{} ↔ {}",
                                    render_term_prec(&d1[0], notations, prec, ParentCtx::Operand { of: "↔", is_left: true }, implicits),
                                    render_term_prec(c1, notations, prec, ParentCtx::Operand { of: "↔", is_left: false }, implicits)
                                );
                                return wrap_for_ctx(s, ctx, prec, Some("↔"), INFIX);
                            }
                        }
                        let s = format!(
                            "{} ∧ {}",
                            render_term_prec(&args[0], notations, prec, ParentCtx::Operand { of: "∧", is_left: true }, implicits),
                            render_term_prec(&args[1], notations, prec, ParentCtx::Operand { of: "∧", is_left: false }, implicits)
                        );
                        return wrap_for_ctx(s, ctx, prec, Some("∧"), INFIX);
                    }
                    // Recognize arithmetic `数加 a b` -> `a + b`. (`×` is read only where a chapter
                    // declares it, and is then printed as the author's notation below.)
                    if (hname == "数加" || hname == "Nat.add") && free("+") {
                        let s = format!(
                            "{} + {}",
                            render_term_prec(&args[0], notations, prec, ParentCtx::Operand { of: "+", is_left: true }, implicits),
                            render_term_prec(&args[1], notations, prec, ParentCtx::Operand { of: "+", is_left: false }, implicits)
                        );
                        return wrap_for_ctx(s, ctx, prec, Some("+"), INFIX);
                    }
                }
            }
            // Recognize equality `(@ 同 _) T a b` -> `a = b` (3 args).
            if args.len() == 3 {
                if let Some(hname) = head_name(head) {
                    if (hname == "同" || hname == "Eq") && sign_is_free(notations, "=", hname) {
                        let s = format!(
                            "{} = {}",
                            render_term_prec(&args[1], notations, prec, ParentCtx::Operand { of: "=", is_left: true }, implicits),
                            render_term_prec(&args[2], notations, prec, ParentCtx::Operand { of: "=", is_left: false }, implicits)
                        );
                        return wrap_for_ctx(s, ctx, prec, Some("="), INFIX);
                    }
                }
            }
            // Recognize negation `非 P` -> `¬P`.
            if args.len() == 1 {
                if let Some(hname) = head_name(head) {
                    if (hname == "非" || hname == "Not") && sign_is_free(notations, "¬", hname) {
                        let s = format!(
                            "¬{}",
                            render_term_prec(&args[0], notations, prec, ParentCtx::Bp(75), implicits)
                        );
                        return wrap_for_ctx(s, ctx, prec, None, 70);
                    }
                }
            }
            // The author's notations. `〔a〕 op 〔b〕 := f 〔a〕 〔b〕` names the arguments a
            // reader writes, so it is matched against those, not against omitted ones.
            // Explicit universe levels are kept where nothing is omitted: such a head has no notation.
            let imp_mask = implicits.and_then(|m| head_name(head).and_then(|n| m.get(n)));
            let shown: Vec<&Term> = args
                .iter()
                .enumerate()
                .filter(|(i, _)| imp_mask.and_then(|m| m.get(*i)) != Some(&true))
                .map(|(_, a)| a)
                .collect();
            let author_head = if imp_mask.is_some() { head_name(head) } else { ident_head_name(head) };
            if let Some(hname) = author_head {
                if let [a, b] = shown[..] {
                    if let Some(sym) = match_author_infix(notations, hname) {
                        let left = ParentCtx::Operand { of: sym, is_left: true };
                        let right = ParentCtx::Operand { of: sym, is_left: false };
                        let s = format!(
                            "{} {} {}",
                            render_term_prec(a, notations, prec, left, implicits),
                            sym,
                            render_term_prec(b, notations, prec, right, implicits)
                        );
                        return wrap_for_ctx(s, ctx, prec, Some(sym), INFIX);
                    }
                }
                if let [a] = shown[..] {
                    if let Some(sym) = match_author_prefix(notations, hname) {
                        let s = format!("{} {}", sym, render_term_prec(a, notations, prec, ParentCtx::Bp(75), implicits));
                        return wrap_for_ctx(s, ctx, prec, None, 70);
                    }
                    if let Some(sym) = match_author_postfix(notations, hname) {
                        // It takes only the one word before it: `f x ♭` is `f (x ♭)`.
                        let s = format!("{} {}", render_term_prec(a, notations, prec, ParentCtx::Bp(90), implicits), sym);
                        return wrap_for_ctx(s, ctx, prec, None, 80);
                    }
                }
                // Unambiguous simple `句曰` templates (`body = f slot...`).
                if let Some((tmpl, slot_map)) = match_author_mixfix(notations, hname, &shown) {
                    // A blank between two words of the phrase ends where the next word is found,
                    // so nothing in it may run on past that word or hold the same sign. A blank at
                    // either end takes a word with its arguments: beside a sign, even a postfix,
                    // the sentence would have two readings.
                    let has_sign = tmpl.parts.iter().any(|p| match p {
                        MixfixPart::Lit(l) => {
                            l == "→"
                                || notations.get_infix(l).is_some()
                                || notations.get_prefix(l).is_some()
                                || notations.get_postfix(l).is_some()
                        }
                        MixfixPart::Hole(_) | MixfixPart::Binder { .. } => false,
                    });
                    let mut parts = Vec::with_capacity(tmpl.parts.len());
                    for (idx, part) in tmpl.parts.iter().enumerate() {
                        match part {
                            MixfixPart::Lit(lit) => parts.push(lit.clone()),
                            MixfixPart::Hole(slot_name) => {
                                let arg = shown[slot_map[slot_name.as_str()]];
                                let inside = idx > 0 && idx + 1 < tmpl.parts.len();
                                let inner_bp = if has_sign { 90 } else if inside { ARROW + 1 } else { 81 };
                                parts.push(render_term_prec(arg, notations, prec, ParentCtx::Bp(inner_bp), implicits));
                            }
                            MixfixPart::Binder { .. } => {}
                        }
                    }
                    return wrap_for_ctx(parts.join(" "), ctx, prec, None, PHRASE);
                }
            }
            // General application (suppress explicit `(@ name u...)` and omit implicit args).
            let mut parts = Vec::with_capacity(1 + args.len());
            if let (Some(_), Some(hname)) = (imp_mask, head_name(head)) {
                parts.push(String::from(hname));
            } else {
                parts.push(render_term_prec(head, notations, prec, ParentCtx::Bp(85), implicits));
            }
            for a in shown {
                parts.push(render_term_prec(a, notations, prec, ParentCtx::Bp(90), implicits));
            }
            if imp_mask.is_some() && parts.len() == 1 {
                parts.pop().unwrap_or_default()
            } else {
                wrap_for_ctx(parts.join(" "), ctx, prec, None, 85)
            }
        }
    }
}

/// Would a reader fill in an omitted parameter right after the first `n` arguments of `head`?
fn omitted_after(head: &Term, n: usize, implicits: Option<&BTreeMap<String, Vec<bool>>>) -> bool {
    implicits.and_then(|m| m.get(head_name(head)?)).and_then(|mask| mask.get(n)) == Some(&true)
}

/// The word with every parameter said outright: `(@ f)`, or `(@ f u …)` with its levels.
fn explicit_head(t: &Term) -> String {
    match t {
        Term::Inst { name, levels } if !levels.is_empty() => {
            let ls: Vec<String> = levels.iter().map(render_level).collect();
            format!("(@ {name} {})", ls.join(" "))
        }
        _ => format!("(@ {})", head_name(t).unwrap_or_default()),
    }
}

fn head_name(t: &Term) -> Option<&str> {
    match t {
        Term::Ident(s) => Some(s.as_str()),
        Term::Inst { name, .. } => Some(name.as_str()),
        _ => None,
    }
}

fn ident_head_name(t: &Term) -> Option<&str> {
    match t {
        Term::Ident(s) => Some(s.as_str()),
        Term::Inst { name, levels } if levels.is_empty() => Some(name.as_str()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::string::String;
    use alloc::vec;

    use daoli_wen_ti::{Reach, Role};

    use crate::ast::{Binder, BodyKind, DeclAst, DualName, LevelAst, Term, WallTag};
    use crate::classical::general::notation::{
        Fixity, GenTerm, MixfixPart, MixfixTemplate, NotationTable, OpNotation,
    };
    use crate::classical::general::precedence::{Assoc, PrecTable};

    use super::{render_decl_readable, render_term_readable};

    fn id(s: &str) -> Term {
        Term::Ident(String::from(s))
    }

    fn app(head: &str, args: alloc::vec::Vec<Term>) -> Term {
        Term::App { head: Box::new(id(head)), args }
    }

    fn app_t(head: Term, args: alloc::vec::Vec<Term>) -> Term {
        Term::App { head: Box::new(head), args }
    }

    fn binder(name: &str, ty: Term) -> Binder {
        Binder { name: String::from(name), ty }
    }

    fn base_decl(reach: Reach, role: Role, body: BodyKind, name: &str) -> DeclAst {
        DeclAst {
            reach,
            role,
            body,
            name: DualName::new(name, name),
            rec_name: None,
            univs: vec![],
            walls: vec![WallTag::Li],
            params: vec![],
            ty: Term::Prop,
            ctors: vec![],
            value: Some(id("真立")),
        }
    }

    #[test]
    fn reach_in_and_shown_lv_and_hidden_def_preserved() {
        let nt = NotationTable::new();
        let pt = PrecTable::new();

        let d_in_def = base_decl(Reach::In, Role::Yong, BodyKind::Shown, "秘定");
        assert!(render_decl_readable(&d_in_def, &nt, &pt).starts_with("内 定义 秘定"));

        let d_shown_lv = base_decl(Reach::Out, Role::Lv, BodyKind::Shown, "透律");
        assert!(render_decl_readable(&d_shown_lv, &nt, &pt).starts_with("透 律曰 透律"));

        let d_in_shown_lv = base_decl(Reach::In, Role::Lv, BodyKind::Shown, "内透律");
        assert!(render_decl_readable(&d_in_shown_lv, &nt, &pt).starts_with("内 透 律曰 内透律"));

        let d_hidden_def = base_decl(Reach::Out, Role::Yong, BodyKind::Hidden, "藏定");
        assert!(render_decl_readable(&d_hidden_def, &nt, &pt).starts_with("藏 定义 藏定"));

        let d_default_lv = base_decl(Reach::Out, Role::Lv, BodyKind::Hidden, "常律");
        assert!(render_decl_readable(&d_default_lv, &nt, &pt).starts_with("律曰 常律"));

        let d_in_posited = DeclAst {
            value: None,
            ..base_decl(Reach::In, Role::Yong, BodyKind::Posited, "内据")
        };
        assert!(render_decl_readable(&d_in_posited, &nt, &pt).starts_with("内 立据 内据"));
    }

    #[test]
    fn imax_and_level_rendering() {
        let nt = NotationTable::new();
        let pt = PrecTable::new();
        let l = LevelAst::IMax(
            Box::new(LevelAst::Param(String::from("u"))),
            Box::new(LevelAst::Max(
                Box::new(LevelAst::Succ(Box::new(LevelAst::Zero))),
                Box::new(LevelAst::Param(String::from("v"))),
            )),
        );
        assert_eq!(render_term_readable(&Term::Sort(l), &nt, &pt), "界 (极大 u (大 1 v))");
    }

    #[test]
    fn prec_table_guides_infix_parenthesization() {
        let mut nt = NotationTable::new();
        nt.add_op(OpNotation {
            fixity: Fixity::Infix,
            symbol: String::from("⊕"),
            slots: vec![String::from("a"), String::from("b")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("add_op"))),
                args: vec![GenTerm::Slot(String::from("a")), GenTerm::Slot(String::from("b"))],
            },
        })
        .unwrap();
        nt.add_op(OpNotation {
            fixity: Fixity::Infix,
            symbol: String::from("⊗"),
            slots: vec![String::from("a"), String::from("b")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("mul_op"))),
                args: vec![GenTerm::Slot(String::from("a")), GenTerm::Slot(String::from("b"))],
            },
        })
        .unwrap();

        let add = |x: Term, y: Term| app("add_op", vec![x, y]);
        let mul = |x: Term, y: Term| app("mul_op", vec![x, y]);

        // Without precedence rules: unordered and unassociated ops MUST keep parens.
        let empty_prec = PrecTable::new();
        assert_eq!(
            render_term_readable(&add(mul(id("a"), id("b")), id("c")), &nt, &empty_prec),
            "(a ⊗ b) ⊕ c"
        );
        assert_eq!(
            render_term_readable(&add(add(id("a"), id("b")), id("c")), &nt, &empty_prec),
            "(a ⊕ b) ⊕ c"
        );

        // Declare `⊗ 先于 ⊕`, `⊕` left-assoc, `⊗` right-assoc.
        let mut pt = PrecTable::new();
        pt.declare_tighter("⊗", "⊕").unwrap();
        pt.declare_assoc("⊕", Assoc::Left).unwrap();
        pt.declare_assoc("⊗", Assoc::Right).unwrap();

        // Tighter inside looser -> no parens; looser inside tighter -> parens.
        assert_eq!(
            render_term_readable(&add(mul(id("a"), id("b")), id("c")), &nt, &pt),
            "a ⊗ b ⊕ c"
        );
        assert_eq!(
            render_term_readable(&mul(add(id("a"), id("b")), id("c")), &nt, &pt),
            "(a ⊕ b) ⊗ c"
        );
        // Left-assoc: left chain flat, right chain parenthesized.
        assert_eq!(
            render_term_readable(&add(add(id("a"), id("b")), id("c")), &nt, &pt),
            "a ⊕ b ⊕ c"
        );
        assert_eq!(
            render_term_readable(&add(id("a"), add(id("b"), id("c"))), &nt, &pt),
            "a ⊕ (b ⊕ c)"
        );
        // Right-assoc: right chain flat, left chain parenthesized.
        assert_eq!(
            render_term_readable(&mul(id("a"), mul(id("b"), id("c"))), &nt, &pt),
            "a ⊗ b ⊗ c"
        );
        assert_eq!(
            render_term_readable(&mul(mul(id("a"), id("b")), id("c")), &nt, &pt),
            "(a ⊗ b) ⊗ c"
        );
        // Explicit universe instantiation must NOT lose levels via author infix sugar.
        let inst_mul = app_t(
            Term::Inst {
                name: String::from("mul_op"),
                levels: vec![LevelAst::Param(String::from("u"))],
            },
            vec![id("a"), id("b")],
        );
        assert_eq!(render_term_readable(&inst_mul, &nt, &pt), "(@ mul_op u) a b");

        // NonAssoc: always parenthesized on both sides.
        let mut na = PrecTable::new();
        na.declare_assoc("⊕", Assoc::NonAssoc).unwrap();
        assert_eq!(
            render_term_readable(&add(add(id("a"), id("b")), id("c")), &nt, &na),
            "(a ⊕ b) ⊕ c"
        );
        assert_eq!(
            render_term_readable(&add(id("a"), add(id("b"), id("c"))), &nt, &na),
            "a ⊕ (b ⊕ c)"
        );
    }

    #[test]
    fn mixfix_reverse_match_simple_reordered_repeated_and_ambiguous() {
        let mut nt = NotationTable::new();
        let pt = PrecTable::new();

        // Ternary mixfix: `若 〔c〕 则 〔t〕 否 〔e〕 := ite 〔c〕 〔t〕 〔e〕`.
        nt.add_mixfix(MixfixTemplate {
            raw_pattern: String::from("若 〔c〕 则 〔t〕 否 〔e〕"),
            parts: vec![
                MixfixPart::Lit(String::from("若")),
                MixfixPart::Hole(String::from("c")),
                MixfixPart::Lit(String::from("则")),
                MixfixPart::Hole(String::from("t")),
                MixfixPart::Lit(String::from("否")),
                MixfixPart::Hole(String::from("e")),
            ],
            slots: vec![String::from("c"), String::from("t"), String::from("e")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("ite"))),
                args: vec![
                    GenTerm::Slot(String::from("c")),
                    GenTerm::Slot(String::from("t")),
                    GenTerm::Slot(String::from("e")),
                ],
            },
        })
        .unwrap();

        // Reordered mixfix: `以 〔x〕 映 〔f〕 := map 〔f〕 〔x〕`.
        nt.add_mixfix(MixfixTemplate {
            raw_pattern: String::from("以 〔x〕 映 〔f〕"),
            parts: vec![
                MixfixPart::Lit(String::from("以")),
                MixfixPart::Hole(String::from("x")),
                MixfixPart::Lit(String::from("映")),
                MixfixPart::Hole(String::from("f")),
            ],
            slots: vec![String::from("x"), String::from("f")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("map"))),
                args: vec![GenTerm::Slot(String::from("f")), GenTerm::Slot(String::from("x"))],
            },
        })
        .unwrap();

        // Repeated slot mixfix: `自 〔x〕 := pair 〔x〕 〔x〕`.
        nt.add_mixfix(MixfixTemplate {
            raw_pattern: String::from("自 〔x〕"),
            parts: vec![MixfixPart::Lit(String::from("自")), MixfixPart::Hole(String::from("x"))],
            slots: vec![String::from("x")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("pair"))),
                args: vec![GenTerm::Slot(String::from("x")), GenTerm::Slot(String::from("x"))],
            },
        })
        .unwrap();

        assert_eq!(
            render_term_readable(&app("ite", vec![id("c"), id("x"), id("y")]), &nt, &pt),
            "若 c 则 x 否 y"
        );
        assert_eq!(
            render_term_readable(&app("g", vec![app("ite", vec![id("c"), id("x"), id("y")])]), &nt, &pt),
            "g (若 c 则 x 否 y)"
        );
        assert_eq!(
            render_term_readable(&app("map", vec![id("f"), id("x")]), &nt, &pt),
            "以 x 映 f"
        );
        assert_eq!(
            render_term_readable(&app("pair", vec![id("a"), id("a")]), &nt, &pt),
            "自 a"
        );
        assert_eq!(
            render_term_readable(&app("pair", vec![id("a"), id("b")]), &nt, &pt),
            "pair a b"
        );
        // Universe-instantiated call must NOT be swallowed by non-level template.
        let inst_ite = app_t(
            Term::Inst { name: String::from("ite"), levels: vec![LevelAst::Lit(1)] },
            vec![id("c"), id("x"), id("y")],
        );
        assert_eq!(render_term_readable(&inst_ite, &nt, &pt), "(@ ite 1) c x y");

        // Ambiguous reverse match: two distinct templates expand to `ambig 〔a〕 〔b〕`.
        nt.add_mixfix(MixfixTemplate {
            raw_pattern: String::from("甲 〔a〕 乙 〔b〕"),
            parts: vec![
                MixfixPart::Lit(String::from("甲")),
                MixfixPart::Hole(String::from("a")),
                MixfixPart::Lit(String::from("乙")),
                MixfixPart::Hole(String::from("b")),
            ],
            slots: vec![String::from("a"), String::from("b")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("ambig"))),
                args: vec![GenTerm::Slot(String::from("a")), GenTerm::Slot(String::from("b"))],
            },
        })
        .unwrap();
        nt.add_mixfix(MixfixTemplate {
            raw_pattern: String::from("丙 〔a〕 丁 〔b〕"),
            parts: vec![
                MixfixPart::Lit(String::from("丙")),
                MixfixPart::Hole(String::from("a")),
                MixfixPart::Lit(String::from("丁")),
                MixfixPart::Hole(String::from("b")),
            ],
            slots: vec![String::from("a"), String::from("b")],
            body: GenTerm::App {
                head: Box::new(GenTerm::Ident(String::from("ambig"))),
                args: vec![GenTerm::Slot(String::from("a")), GenTerm::Slot(String::from("b"))],
            },
        })
        .unwrap();
        assert_eq!(
            render_term_readable(&app("ambig", vec![id("p"), id("q")]), &nt, &pt),
            "ambig p q"
        );
    }

    #[test]
    fn non_dependent_unpack_vs_dependent_elimination() {
        let nt = NotationTable::new();
        let pt = PrecTable::new();

        // Non-dependent `有归` -> `拆 h 得 (w, pf); pf`.
        let non_dep_exists = app_t(
            Term::Inst { name: String::from("有归"), levels: vec![LevelAst::Lit(1)] },
            vec![
                id("A"),
                id("P"),
                Term::Fun { binders: vec![binder("x", id("Ex"))], body: Box::new(id("R")) },
                Term::Fun {
                    binders: vec![binder("w", id("A")), binder("pf", app("P", vec![id("w")]))],
                    body: Box::new(id("pf")),
                },
                id("h"),
            ],
        );
        assert_eq!(render_term_readable(&non_dep_exists, &nt, &pt), "拆 h 得 (w, pf); pf");

        // Non-dependent `合归` with curried minor `λ a => λ b => a` -> `拆 p 得 (a, b); a`.
        let curried_and = app(
            "合归",
            vec![
                id("P"),
                id("Q"),
                Term::Fun { binders: vec![binder("s", id("PQ"))], body: Box::new(id("P")) },
                Term::Fun {
                    binders: vec![binder("a", id("P"))],
                    body: Box::new(Term::Fun {
                        binders: vec![binder("b", id("Q"))],
                        body: Box::new(id("a")),
                    }),
                },
                id("p"),
            ],
        );
        assert_eq!(render_term_readable(&curried_and, &nt, &pt), "拆 p 得 (a, b); a");

        // Shadowed motive binder inside `∀ (x : T), x` is genuinely non-dependent.
        let shadowed_motive = app(
            "合归",
            vec![
                id("P"),
                id("Q"),
                Term::Fun {
                    binders: vec![binder("x", id("PQ"))],
                    body: Box::new(Term::Forall {
                        binders: vec![binder("x", id("T"))],
                        body: Box::new(id("x")),
                    }),
                },
                Term::Fun {
                    binders: vec![binder("a", id("P")), binder("b", id("Q"))],
                    body: Box::new(id("k")),
                },
                id("p"),
            ],
        );
        assert_eq!(render_term_readable(&shadowed_motive, &nt, &pt), "拆 p 得 (a, b); k");

        // Dependent motive `λ (x : Ex) => M x` MUST NOT be printed as `拆`!
        let dep_exists = app_t(
            Term::Inst { name: String::from("有归"), levels: vec![LevelAst::Lit(1)] },
            vec![
                id("A"),
                id("P"),
                Term::Fun {
                    binders: vec![binder("x", id("Ex"))],
                    body: Box::new(app("M", vec![id("x")])),
                },
                Term::Fun {
                    binders: vec![binder("w", id("A")), binder("pf", app("P", vec![id("w")]))],
                    body: Box::new(id("body")),
                },
                id("h"),
            ],
        );
        let dep_out = render_term_readable(&dep_exists, &nt, &pt);
        assert!(!dep_out.contains("拆 "), "dependent motive must NOT print as 拆: {dep_out}");
        assert!(dep_out.contains("有归"));

        // Opaque (non-lambda) motive `M` might depend on scrutinee -> MUST NOT print as `拆`!
        let opaque_motive = app(
            "合归",
            vec![
                id("P"),
                id("Q"),
                id("M"),
                Term::Fun {
                    binders: vec![binder("a", id("P")), binder("b", id("Q"))],
                    body: Box::new(id("body")),
                },
                id("p"),
            ],
        );
        let opaque_out = render_term_readable(&opaque_motive, &nt, &pt);
        assert!(!opaque_out.contains("拆 "), "opaque motive must NOT print as 拆: {opaque_out}");
        assert!(opaque_out.contains("合归"));
    }
}
