//! The trunk -> native port: `wen/wen-core/*.wenc` -> `wen/wen-native/*.wenz`.
//!
//! Test-support code (`daoli-wen-core` is a dev-dependency only, so the skin's
//! library never depends on it). It works on the parsed `.wenc` form:
//!
//! 1. Each `.wenc` file is parsed with `daoli_wen_core::parse_module`; its
//!    tokens (same lexer) give each top-level form's byte span and head keyword.
//! 2. Every declaration is mapped to the native surface tree (`DeclAst`):
//!    立型 -> 出 体 透, 立定 -> 出 用 透, 立律 -> 出 律 藏, 立封 -> 出 用 藏, walls
//!    unchanged. A stratum, a precondition or a Quote has no native form: such
//!    an item must have an entry in `overrides::ITEM_OVERRIDES`, else the port fails.
//!    An override must keep the item's names, walls, universe parameters, role
//!    and reach; only how it is said may differ.
//! 3. The native text of an item is the trunk's text with only the head keyword
//!    replaced (or the override's text). `check_port` re-parses every generated
//!    file with the skin's parser and compares each declaration with the mapped
//!    tree, so "every term, proof and name unchanged" is checked, not assumed.
//! 4. Units: one 凝 contract = one 子 unit (id and labels from the 凝 form;
//!    `wen/spec/compression_tree_v1.json` must agree, else the port fails). An item in
//!    no contract joins the contract unit of the earliest item of its file that
//!    cites it (directly or through other such items); if no contract item of its
//!    file cites it, it goes into a section unit `F<file>-S<section>` (the `; --- N.`
//!    heading it stands under). `overrides::UNIT_OVERRIDES` moves named items into
//!    a unit of their own.
//! 5. Units are ordered by their citations (Kahn's order, ties by first item in
//!    the trunk); items keep the trunk's order inside a unit.
//!
//! Output is a pure function of the five sources, the compression tree and the
//! override tables: no clock, no hash-map order.

#![allow(dead_code)]

pub mod overrides;
pub mod second_key;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use daoli_wen_core::ast as wc;
use daoli_wen_core::lexer::{tokenize as wc_tokenize, TokenKind as WcTok};
use daoli_wen_core::{parse_module, Skin as WcSkin};
use daoli_wen_skin::{
    parse_wenz, Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Skin, Term, WallTag,
};
use daoli_wen_ti::{Reach, Role};

use overrides::{EXCLUDED_UNITS, HAND_PORT_DIFFERENCES, ITEM_OVERRIDES, UNIT_OVERRIDES};
use second_key::{RECORDED_LEAN, RECORDED_REFEREE, SECOND_KEY};

/// The five trunk files: (stem, text).
pub const SOURCES: &[(&str, &str)] = &[
    ("00_c0_bootstrap", include_str!("../../../../wen-core/00_c0_bootstrap.wenc")),
    ("01_c1_four_laws", include_str!("../../../../wen-core/01_c1_four_laws.wenc")),
    ("02_c2_emergence_and_genesis", include_str!("../../../../wen-core/02_c2_emergence_and_genesis.wenc")),
    ("03_c3_compression_and_iso", include_str!("../../../../wen-core/03_c3_compression_and_iso.wenc")),
    ("04_c4_complete_tree", include_str!("../../../../wen-core/04_c4_complete_tree.wenc")),
];

pub const TREE_JSON: &str = include_str!("../../../../spec/compression_tree_v1.json");

pub const GENERATOR: &str = "wen/crates/daoli-wen-skin/tests/native_port/mod.rs";
pub const OVERRIDES_PATH: &str = "wen/crates/daoli-wen-skin/tests/native_port/overrides.rs";
pub const CHECK_CMD: &str = "cargo test -p daoli-wen-skin --test native_port_gates";
pub const SECOND_KEY_PATH: &str = "wen/crates/daoli-wen-skin/tests/native_port/second_key.rs";
pub const SECOND_KEY_CHECK: &str = "cargo test -p daoli-wen-referee --test native_corpus_e2e";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ind,
    Def,
    Opaque,
    Thm,
}

impl Kind {
    fn trunk_kw(self) -> &'static str {
        match self {
            Kind::Ind => "立型",
            Kind::Def => "立定",
            Kind::Opaque => "立封",
            Kind::Thm => "立律",
        }
    }
    fn native_head(self) -> &'static str {
        match self {
            Kind::Ind => "出 体 透",
            Kind::Def => "出 用 透",
            Kind::Opaque => "出 用 藏",
            Kind::Thm => "出 律 藏",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitKind {
    Contract,
    Walled,
    Section,
}

impl UnitKind {
    fn name(self) -> &'static str {
        match self {
            UnitKind::Contract => "contract",
            UnitKind::Walled => "walled-specimens",
            UnitKind::Section => "section",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Item {
    pub file: usize,
    pub idx: usize,
    pub name: DualName,
    pub kind: Kind,
    /// The native declaration (mapped from the trunk, or parsed from the override).
    pub decl: DeclAst,
    /// The native text of the form.
    pub text: String,
    /// Comment block above the form (lines, verbatim).
    pub leading: Vec<String>,
    /// A comment on the same line after the form's closing paren.
    pub trailing: String,
    pub section: String,
    pub override_why: Option<&'static str>,
    pub cites: BTreeSet<usize>,
    pub unit: Option<usize>,
    /// How the item came into its unit (contract membership, absorbed, section, override).
    pub placed: &'static str,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub id: String,
    pub zh: String,
    pub en: String,
    pub file: usize,
    pub kind: UnitKind,
    pub items: Vec<usize>,
    /// Comment lines that stood above the 凝 form.
    pub preface: Vec<String>,
    pub deps: BTreeSet<usize>,
    /// `Some(reason)` when the unit is left out of the generated corpus.
    pub excluded: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Contract {
    pub id: String,
    pub zh: String,
    pub en: String,
    pub file: usize,
    pub owns: Vec<String>,
    pub laws: Vec<String>,
}

#[derive(Debug)]
pub struct Port {
    pub items: Vec<Item>,
    pub units: Vec<Unit>,
    /// Admission order (indices into `units`), excluded units left out.
    pub order: Vec<usize>,
    /// Admission order of every unit, excluded ones included.
    pub full_order: Vec<usize>,
    pub contracts: Vec<Contract>,
    /// What of the 凝 forms has no native form (one line each).
    pub ning_notes: Vec<String>,
    /// Generated files: (relative file name, text).
    pub files: Vec<(String, String)>,
    /// Source banners (first comment block of each file).
    pub banners: Vec<Vec<String>>,
    /// Trailing comment lines at the end of each file.
    pub tails: Vec<Vec<String>>,
}

// ---------------------------------------------------------------- mapping

fn map_level(l: &wc::LevelExpr) -> LevelAst {
    match l {
        wc::LevelExpr::Zero => LevelAst::Zero,
        wc::LevelExpr::Lit(0) => LevelAst::Zero,
        wc::LevelExpr::Lit(n) => LevelAst::Lit(*n),
        wc::LevelExpr::Succ(a) => LevelAst::Succ(Box::new(map_level(a))),
        wc::LevelExpr::Max(a, b) => LevelAst::Max(Box::new(map_level(a)), Box::new(map_level(b))),
        wc::LevelExpr::IMax(a, b) => LevelAst::IMax(Box::new(map_level(a)), Box::new(map_level(b))),
        wc::LevelExpr::Param(p) => LevelAst::Param(p.clone()),
    }
}

fn map_binders(bs: &[wc::Binder]) -> Result<Vec<Binder>, String> {
    bs.iter().map(|b| Ok(Binder { name: b.name.clone(), ty: map_term(&b.ty)? })).collect()
}

fn map_terms(ts: &[wc::TermExpr]) -> Result<Vec<Term>, String> {
    ts.iter().map(map_term).collect()
}

fn map_term(t: &wc::TermExpr) -> Result<Term, String> {
    Ok(match t {
        wc::TermExpr::Prop => Term::Prop,
        wc::TermExpr::Type(l) => Term::Type(map_level(l)),
        wc::TermExpr::Sort(l) => Term::Sort(map_level(l)),
        wc::TermExpr::Ident(s) => Term::Ident(s.clone()),
        wc::TermExpr::ConstInst { name, levels } => {
            Term::Inst { name: name.clone(), levels: levels.iter().map(map_level).collect() }
        }
        wc::TermExpr::Arrow { doms, cod } => Term::Arrow { doms: map_terms(doms)?, cod: Box::new(map_term(cod)?) },
        wc::TermExpr::Forall { binders, body } => {
            Term::Forall { binders: map_binders(binders)?, body: Box::new(map_term(body)?) }
        }
        wc::TermExpr::Fun { binders, body } => Term::Fun { binders: map_binders(binders)?, body: Box::new(map_term(body)?) },
        wc::TermExpr::App { head, args } => Term::App { head: Box::new(map_term(head)?), args: map_terms(args)? },
        wc::TermExpr::Let { name, ty, val, body } => Term::Let {
            name: name.clone(),
            ty: Box::new(map_term(ty)?),
            val: Box::new(map_term(val)?),
            body: Box::new(map_term(body)?),
        },
        wc::TermExpr::Match { scrutinee, motive, arms } => Term::Match {
            scrutinee: Box::new(map_term(scrutinee)?),
            motive: Box::new(map_term(motive)?),
            arms: arms
                .iter()
                .map(|a| Ok(Arm { ctor: a.ctor.clone(), binders: a.binders.clone(), body: map_term(&a.body)? }))
                .collect::<Result<_, String>>()?,
        },
        wc::TermExpr::Quote { meta_stratum, target_stratum, .. } => {
            return Err(format!("Quote (述 {} {}) has no native form", meta_stratum, target_stratum))
        }
    })
}

fn map_walls(ws: &[wc::WallTag]) -> Vec<WallTag> {
    ws.iter()
        .map(|w| match w {
            wc::WallTag::S1 => WallTag::Li,
            wc::WallTag::S2 => WallTag::Yan,
            wc::WallTag::S3 => WallTag::Yuan,
            wc::WallTag::U => WallTag::Wen,
            wc::WallTag::Eff => WallTag::Yun,
        })
        .collect()
}

fn dual(d: &wc::DualName) -> DualName {
    DualName::new(d.zh.clone(), d.en.clone())
}

fn no_attrs(stratum: &Option<u32>, pre: &wc::PrecondAst) -> Result<(), String> {
    if let Some(s) = stratum {
        return Err(format!("stratum (格 {}) has no per-item native form", s));
    }
    if *pre != wc::PrecondAst::default() {
        return Err(String::from("precondition (前 …) has no native form"));
    }
    Ok(())
}

/// Map one trunk declaration to the native tree. `Err` means the native stack
/// cannot say it as written (an override is required).
pub fn map_decl(d: &wc::Decl) -> Result<(Kind, DeclAst), String> {
    match d {
        wc::Decl::Inductive { name, rec_name, level_params, walls, stratum, precond, params, ty, ctors } => {
            no_attrs(stratum, precond)?;
            Ok((
                Kind::Ind,
                DeclAst {
                    reach: Reach::Out,
                    role: Role::Ti,
                    body: BodyKind::Shown,
                    name: dual(name),
                    rec_name: Some(dual(rec_name)),
                    univs: level_params.clone(),
                    walls: map_walls(walls),
                    params: map_binders(params)?,
                    ty: map_term(ty)?,
                    ctors: ctors
                        .iter()
                        .map(|c| {
                            Ok(CtorAst { name: dual(&c.name), fields: map_binders(&c.fields)?, ret: map_term(&c.ret_ty)? })
                        })
                        .collect::<Result<_, String>>()?,
                    value: None,
                },
            ))
        }
        wc::Decl::Def { name, level_params, walls, stratum, precond, transparent, binders, ty, val } => {
            no_attrs(stratum, precond)?;
            Ok((
                if *transparent { Kind::Def } else { Kind::Opaque },
                DeclAst {
                    reach: Reach::Out,
                    role: Role::Yong,
                    body: if *transparent { BodyKind::Shown } else { BodyKind::Hidden },
                    name: dual(name),
                    rec_name: None,
                    univs: level_params.clone(),
                    walls: map_walls(walls),
                    params: map_binders(binders)?,
                    ty: map_term(ty)?,
                    ctors: Vec::new(),
                    value: Some(map_term(val)?),
                },
            ))
        }
        wc::Decl::Thm { name, level_params, walls, stratum, precond, binders, ty, proof } => {
            no_attrs(stratum, precond)?;
            Ok((
                Kind::Thm,
                DeclAst {
                    reach: Reach::Out,
                    role: Role::Lv,
                    body: BodyKind::Hidden,
                    name: dual(name),
                    rec_name: None,
                    univs: level_params.clone(),
                    walls: map_walls(walls),
                    params: map_binders(binders)?,
                    ty: map_term(ty)?,
                    ctors: Vec::new(),
                    value: Some(map_term(proof)?),
                },
            ))
        }
        wc::Decl::Coalesce(_) => Err(String::from("a 凝 form is not an item")),
    }
}

/// The trunk item's walls and universe parameters, read without mapping its
/// terms (an overridden item may hold a form the native stack cannot say).
fn trunk_walls_and_univs(d: &wc::Decl) -> Option<(Vec<WallTag>, Vec<String>)> {
    match d {
        wc::Decl::Inductive { walls, level_params, .. }
        | wc::Decl::Def { walls, level_params, .. }
        | wc::Decl::Thm { walls, level_params, .. } => Some((map_walls(walls), level_params.clone())),
        wc::Decl::Coalesce(_) => None,
    }
}

/// The native role an item of this trunk kind has.
fn kind_role(k: Kind) -> Role {
    match k {
        Kind::Ind => Role::Ti,
        Kind::Def | Kind::Opaque => Role::Yong,
        Kind::Thm => Role::Lv,
    }
}

fn trunk_name_and_kind(d: &wc::Decl) -> Option<(DualName, Kind)> {
    match d {
        wc::Decl::Inductive { name, .. } => Some((dual(name), Kind::Ind)),
        wc::Decl::Def { name, transparent, .. } => Some((dual(name), if *transparent { Kind::Def } else { Kind::Opaque })),
        wc::Decl::Thm { name, .. } => Some((dual(name), Kind::Thm)),
        wc::Decl::Coalesce(_) => None,
    }
}

// ---------------------------------------------------------------- citations

struct Cites<'a> {
    names: &'a BTreeMap<String, usize>,
    bound: Vec<String>,
    out: BTreeSet<usize>,
}

impl Cites<'_> {
    fn name(&mut self, n: &str) {
        if self.bound.iter().any(|b| b == n) {
            return;
        }
        if let Some(i) = self.names.get(n) {
            self.out.insert(*i);
        }
    }
    fn binders(&mut self, bs: &[Binder]) -> usize {
        for b in bs {
            self.term(&b.ty);
            self.bound.push(b.name.clone());
        }
        bs.len()
    }
    fn pop(&mut self, n: usize) {
        let k = self.bound.len() - n;
        self.bound.truncate(k);
    }
    fn term(&mut self, t: &Term) {
        match t {
            Term::Prop | Term::Type(_) | Term::Sort(_) => {}
            Term::Ident(n) => self.name(n),
            Term::Inst { name, .. } => {
                if let Some(i) = self.names.get(name) {
                    self.out.insert(*i);
                }
            }
            Term::Arrow { doms, cod } => {
                for d in doms {
                    self.term(d);
                }
                self.term(cod);
            }
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                let n = self.binders(binders);
                self.term(body);
                self.pop(n);
            }
            Term::App { head, args } => {
                self.term(head);
                for a in args {
                    self.term(a);
                }
            }
            Term::Let { name, ty, val, body } => {
                self.term(ty);
                self.term(val);
                self.bound.push(name.clone());
                self.term(body);
                self.pop(1);
            }
            Term::Match { scrutinee, motive, arms } => {
                self.term(scrutinee);
                self.term(motive);
                for a in arms {
                    if let Some(i) = self.names.get(&a.ctor) {
                        self.out.insert(*i);
                    }
                    self.bound.extend(a.binders.iter().cloned());
                    self.term(&a.body);
                    self.pop(a.binders.len());
                }
            }
            Term::Fix { name, ty, body } => {
                self.term(ty);
                self.bound.push(name.clone());
                self.term(body);
                self.pop(1);
            }
        }
    }
}

fn decl_cites(d: &DeclAst, names: &BTreeMap<String, usize>, me: usize) -> BTreeSet<usize> {
    let mut c = Cites { names, bound: Vec::new(), out: BTreeSet::new() };
    let n = c.binders(&d.params);
    c.term(&d.ty);
    for k in &d.ctors {
        let m = c.binders(&k.fields);
        c.term(&k.ret);
        c.pop(m);
    }
    if let Some(v) = &d.value {
        c.term(v);
    }
    c.pop(n);
    c.out.remove(&me);
    c.out
}

// ---------------------------------------------------------------- source text

struct Form {
    start: usize,
    end: usize,
    head_pos: usize,
    head_len: usize,
}

fn top_forms(text: &str) -> Result<Vec<Form>, String> {
    let toks = wc_tokenize(text).map_err(|e| format!("{:?}", e))?;
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut cur: Option<(usize, usize, usize)> = None;
    for (k, t) in toks.iter().enumerate() {
        match &t.kind {
            WcTok::LParen => {
                if depth == 0 {
                    let (hp, hl) = match toks.get(k + 1).map(|x| (&x.kind, x.pos)) {
                        Some((WcTok::Atom(s), p)) => (p, s.len()),
                        _ => return Err(format!("top-level form at byte {} has no head keyword", t.pos)),
                    };
                    cur = Some((t.pos, hp, hl));
                }
                depth += 1;
            }
            WcTok::RParen => {
                depth = depth.checked_sub(1).ok_or_else(|| format!("unbalanced `)` at byte {}", t.pos))?;
                if depth == 0 {
                    let (start, head_pos, head_len) = cur.take().unwrap();
                    out.push(Form { start, end: t.pos + 1, head_pos, head_len });
                }
            }
            _ => {
                if depth == 0 {
                    return Err(format!("token outside any form at byte {}", t.pos));
                }
            }
        }
    }
    Ok(out)
}

/// Split the gap after a form into (same-line trailing text, following lines).
fn split_gap(gap: &str) -> (String, &str) {
    match gap.find('\n') {
        Some(i) => (gap[..i].trim_end().to_string(), &gap[i + 1..]),
        None => (gap.trim_end().to_string(), ""),
    }
}

fn comment_lines(s: &str) -> Vec<String> {
    let mut v: Vec<String> = s.lines().map(|l| l.trim_end().to_string()).collect();
    while v.first().is_some_and(|l| l.is_empty()) {
        v.remove(0);
    }
    while v.last().is_some_and(|l| l.is_empty()) {
        v.pop();
    }
    v
}

/// The file's banner: the leading `; ===…` block, through its closing `; ===…` line.
fn split_banner(lines: Vec<String>) -> (Vec<String>, Vec<String>) {
    if !lines.first().is_some_and(|l| l.starts_with("; ====")) {
        return (Vec::new(), lines);
    }
    match lines.iter().skip(1).position(|l| l.starts_with("; ====")) {
        Some(p) => {
            let (a, b) = lines.split_at(p + 2);
            (a.to_vec(), comment_lines(&b.join("\n")))
        }
        None => (Vec::new(), lines),
    }
}

/// `; `-prefixed lines of at most about `width` characters (split at spaces).
fn wrap_comment(text: &str, width: usize) -> Vec<String> {
    let mut out = Vec::new();
    let mut line = String::from(";");
    for w in text.split_whitespace() {
        if line.chars().count() + 1 + w.chars().count() > width && line != ";" {
            out.push(std::mem::replace(&mut line, String::from(";")));
        }
        line.push(' ');
        line.push_str(w);
    }
    if line != ";" {
        out.push(line);
    }
    out
}

/// `; --- 5b. Title ---` ->`Some(("5b", "Title"))`.
fn section_heading(line: &str) -> Option<(String, String)> {
    let rest = line.strip_prefix("; --- ")?;
    let dot = rest.find(". ")?;
    let label = &rest[..dot];
    if label.is_empty() || !label.starts_with(|c: char| c.is_ascii_digit()) || label.contains(' ') {
        return None;
    }
    let title = rest[dot + 2..].trim_end().trim_end_matches("---").trim_end().to_string();
    Some((label.to_string(), title))
}

// ---------------------------------------------------------------- tree

/// `(zh_handle, en_handle)` of node `id` in the compression tree.
pub fn tree_handles(id: &str) -> Option<(String, String)> {
    let key = format!("\"id\": \"{}\"", id);
    let at = TREE_JSON.find(&key)?;
    let rest = &TREE_JSON[at..];
    let end = rest[1..].find("\"id\": \"").map(|e| e + 1).unwrap_or(rest.len());
    let node = &rest[..end];
    let field = |f: &str| -> Option<String> {
        let k = format!("\"{}\": \"", f);
        let s = node.find(&k)? + k.len();
        let e = node[s..].find('"')?;
        Some(node[s..s + e].to_string())
    };
    Some((field("zh_handle")?, field("en_handle")?))
}

// ---------------------------------------------------------------- the port

pub fn port() -> Result<Port, String> {
    let mut items: Vec<Item> = Vec::new();
    let mut contracts: Vec<Contract> = Vec::new();
    let mut ning_notes: Vec<String> = Vec::new();
    let mut banners = Vec::new();
    let mut tails = Vec::new();
    // Comment lines that stood above each 凝 form, by contract id.
    let mut ning_prefaces: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut section_titles: BTreeMap<(usize, String), String> = BTreeMap::new();
    let mut used_overrides: BTreeSet<&str> = BTreeSet::new();

    for (fi, (stem, text)) in SOURCES.iter().enumerate() {
        let module = parse_module(text, WcSkin::Zh).map_err(|e| format!("{}.wenc: {:?}", stem, e))?;
        let forms = top_forms(text)?;
        if forms.len() != module.decls.len() {
            return Err(format!("{}.wenc: {} forms but {} declarations", stem, forms.len(), module.decls.len()));
        }
        let mut gap_start = 0usize;
        let mut section = String::from("0");
        section_titles.insert((fi, section.clone()), String::from("preamble"));
        for (k, (form, decl)) in forms.iter().zip(&module.decls).enumerate() {
            let gap = &text[gap_start..form.start];
            let lead_src = if k == 0 {
                gap.to_string()
            } else {
                let (trail, rest) = split_gap(gap);
                if !trail.is_empty() {
                    if let Some(prev) = items.last_mut().filter(|it| it.file == fi) {
                        prev.trailing = trail;
                    } else {
                        return Err(format!("{}.wenc: trailing comment after a 凝 form: {}", stem, trail));
                    }
                }
                rest.to_string()
            };
            let mut leading = comment_lines(&lead_src);
            if k == 0 {
                let (banner, rest) = split_banner(leading);
                banners.push(banner);
                leading = rest;
            }
            for l in &leading {
                if let Some((label, title)) = section_heading(l) {
                    section = label.clone();
                    section_titles.insert((fi, label), title);
                }
            }
            gap_start = form.end;
            let src = &text[form.start..form.end];
            let head = &text[form.head_pos..form.head_pos + form.head_len];
            if let wc::Decl::Coalesce(c) = decl {
                if head != "凝" {
                    return Err(format!("{}.wenc: coalesce form with head `{}`", stem, head));
                }
                ning_prefaces.insert(c.node_id.clone(), leading);
                contracts.push(Contract {
                    id: c.node_id.clone(),
                    zh: c.zh_handle.clone(),
                    en: c.en_handle.clone(),
                    file: fi,
                    owns: c.owns.clone(),
                    laws: c.laws.clone(),
                });
                continue;
            }
            let (name, kind) = trunk_name_and_kind(decl).unwrap();
            if head != kind.trunk_kw() {
                return Err(format!("{}: head `{}` but parsed as {:?}", name.zh, head, kind));
            }
            let ov = ITEM_OVERRIDES.iter().find(|o| o.item == name.zh);
            let (decl_ast, native_text, leading, why) = match ov {
                Some(o) => {
                    used_overrides.insert(o.item);
                    let wrapped = format!("(子 OVERRIDE\n{}\n)", o.text);
                    let units = parse_wenz(&wrapped, Skin::Zh).map_err(|e| format!("override {}: {:?}", o.item, e))?;
                    let d = units
                        .into_iter()
                        .next()
                        .and_then(|u| u.decls.into_iter().next())
                        .ok_or_else(|| format!("override {}: no declaration", o.item))?;
                    if d.name.zh != name.zh || d.name.en != name.en {
                        return Err(format!("override {} renames the item", o.item));
                    }
                    // An override may change how an item is said, never how it
                    // stands: walls, universe parameters, role and reach stay the trunk's.
                    let (walls, univs) = trunk_walls_and_univs(decl).unwrap();
                    if d.walls != walls {
                        return Err(format!("override {} changes the walls {:?} -> {:?}", o.item, walls, d.walls));
                    }
                    if d.univs != univs {
                        return Err(format!("override {} changes the universe parameters", o.item));
                    }
                    if d.role != kind_role(kind) || d.reach != Reach::Out {
                        return Err(format!("override {} changes the role or reach", o.item));
                    }
                    let note: Vec<String> = o.note.iter().map(|l| format!("; {}", l)).collect();
                    // Keep section headings of the trunk's comment, replace the rest.
                    let mut lead: Vec<String> = leading.iter().filter(|l| section_heading(l).is_some()).cloned().collect();
                    if !lead.is_empty() {
                        lead.push(String::new());
                    }
                    lead.extend(note);
                    (d, o.text.to_string(), lead, Some(o.why))
                }
                None => {
                    let (_, d) = map_decl(decl).map_err(|e| {
                        format!("{} ({}.wenc): {} — needs an entry in overrides::ITEM_OVERRIDES", name.zh, stem, e)
                    })?;
                    let rel = form.head_pos - form.start;
                    let t = format!("{}{}{}", &src[..rel], kind.native_head(), &src[rel + form.head_len..]);
                    (d, t, leading, None)
                }
            };
            let idx = items.len();
            items.push(Item {
                file: fi,
                idx,
                name,
                kind,
                decl: decl_ast,
                text: native_text,
                leading,
                trailing: String::new(),
                section: section.clone(),
                override_why: why,
                cites: BTreeSet::new(),
                unit: None,
                placed: "",
            });
        }
        let (trail, rest) = split_gap(&text[gap_start..]);
        if !trail.is_empty() {
            match items.last_mut().filter(|it| it.file == fi) {
                Some(prev) => prev.trailing = trail,
                None => return Err(format!("{}.wenc: trailing comment after its last 凝 form", stem)),
            }
        }
        tails.push(comment_lines(rest));
    }
    for o in ITEM_OVERRIDES {
        if !used_overrides.contains(o.item) {
            return Err(format!("override for `{}` names no trunk item", o.item));
        }
    }

    // Global names -> item.
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    for it in &items {
        let mut add = |n: &str| -> Result<(), String> {
            if names.insert(n.to_string(), it.idx).is_some_and(|p| p != it.idx) {
                return Err(format!("global name `{}` declared twice", n));
            }
            Ok(())
        };
        add(&it.decl.name.zh)?;
        add(&it.decl.name.en)?;
        if let Some(r) = &it.decl.rec_name {
            add(&r.zh)?;
            add(&r.en)?;
        }
        for c in &it.decl.ctors {
            add(&c.name.zh)?;
            add(&c.name.en)?;
        }
    }
    for k in 0..items.len() {
        let c = decl_cites(&items[k].decl, &names, k);
        if let Some(bad) = c.iter().find(|j| **j > k) {
            return Err(format!("{} cites the later item {}", items[k].name.zh, items[*bad].name.zh));
        }
        items[k].cites = c;
    }
    let item_by_zh: BTreeMap<String, usize> = items.iter().map(|it| (it.name.zh.clone(), it.idx)).collect();

    // ---- units: contracts.
    let mut units: Vec<Unit> = Vec::new();
    for c in &contracts {
        let (zh, en) = match tree_handles(&c.id) {
            Some(h) => h,
            None => return Err(format!("contract {} is not a node of compression_tree_v1.json", c.id)),
        };
        // The labels are the 凝 form's; the tree must agree (it is a cross-check,
        // not a third source).
        if zh != c.zh || en != c.en {
            return Err(format!(
                "{}: the 凝 handles \"{}\" | \"{}\" differ from compression_tree_v1.json's \"{}\" | \"{}\"",
                c.id, c.zh, c.en, zh, en
            ));
        }
        let (zh, en) = (c.zh.clone(), c.en.clone());
        let u = units.len();
        units.push(Unit {
            id: c.id.clone(),
            zh,
            en,
            file: c.file,
            kind: UnitKind::Contract,
            items: Vec::new(),
            preface: ning_prefaces.remove(&c.id).unwrap_or_default(),
            deps: BTreeSet::new(),
            excluded: None,
        });
        for (list, is_law) in [(&c.owns, false), (&c.laws, true)] {
            for n in list.iter() {
                match item_by_zh.get(n) {
                    Some(&i) => {
                        if let Some(prev) = items[i].unit {
                            return Err(format!("{} is in both {} and {}", n, units[prev].id, c.id));
                        }
                        if items[i].file != c.file {
                            return Err(format!("{} of {} lives in another file", n, c.id));
                        }
                        items[i].unit = Some(u);
                        items[i].placed = "contract";
                        let lv = items[i].decl.role == Role::Lv;
                        if lv != is_law {
                            ning_notes.push(format!(
                                "{}: {} is listed under {} but is {}",
                                c.id,
                                n,
                                if is_law { "律" } else { "辖" },
                                if lv { "a law" } else { "not a law" }
                            ));
                        }
                    }
                    None => match names.get(n) {
                        Some(&i) => ning_notes.push(format!(
                            "{}: 辖/律 lists `{}`, a constructor or recursor of {}; native membership is by item, so it \
                             comes with its inductive",
                            c.id, n, items[i].name.zh
                        )),
                        None => return Err(format!("{} lists the unknown name {}", c.id, n)),
                    },
                }
            }
        }
    }

    // ---- unit overrides.
    for o in UNIT_OVERRIDES {
        let mut from: Option<usize> = None;
        let u = units.len();
        let mut file = None;
        for n in o.items {
            let &i = item_by_zh.get(*n).ok_or_else(|| format!("unit override {} names unknown {}", o.id, n))?;
            from = from.or(items[i].unit);
            file = file.or(Some(items[i].file));
            items[i].unit = Some(u);
            items[i].placed = "unit-override";
        }
        let mut preface = vec![String::from("; Unit override (tests/native_port/overrides.rs):")];
        preface.extend(wrap_comment(o.why, 96));
        preface.push(format!("; These items leave {}.", from.map(|f| units[f].id.as_str()).unwrap_or("no contract")));
        units.push(Unit {
            id: o.id.to_string(),
            zh: o.zh.to_string(),
            en: o.en.to_string(),
            file: file.unwrap_or(0),
            kind: UnitKind::Walled,
            items: Vec::new(),
            preface,
            deps: BTreeSet::new(),
            excluded: None,
        });
    }

    // ---- items in no contract: absorbed by the earliest contract citer of the same file, else a section unit.
    let mut citers: Vec<Vec<usize>> = vec![Vec::new(); items.len()];
    for it in &items {
        for &c in &it.cites {
            citers[c].push(it.idx);
        }
    }
    let mut section_units: BTreeMap<(usize, String), usize> = BTreeMap::new();
    for k in (0..items.len()).rev() {
        if items[k].unit.is_some() {
            continue;
        }
        let host = citers[k]
            .iter()
            .filter(|&&c| items[c].file == items[k].file)
            .filter(|&&c| items[c].unit.is_some_and(|u| units[u].kind != UnitKind::Section))
            .min()
            .copied();
        match host {
            Some(c) => {
                items[k].unit = items[c].unit;
                items[k].placed = "absorbed";
            }
            None => {
                let key = (items[k].file, items[k].section.clone());
                let u = match section_units.get(&key) {
                    Some(u) => *u,
                    None => {
                        let title = section_titles.get(&key).cloned().unwrap_or_default();
                        let u = units.len();
                        units.push(Unit {
                            id: format!("F{}-S{}", &SOURCES[key.0].0[..2], key.1.replace('\'', "p")),
                            zh: format!("{}节{}", &SOURCES[key.0].0[..2], key.1),
                            en: title,
                            file: key.0,
                            kind: UnitKind::Section,
                            items: Vec::new(),
                            preface: vec![format!(
                                "; Section unit: the items of section {} of {}.wenc that no contract lists or uses.",
                                key.1, SOURCES[key.0].0
                            )],
                            deps: BTreeSet::new(),
                            excluded: None,
                        });
                        section_units.insert(key, u);
                        u
                    }
                };
                items[k].unit = Some(u);
                items[k].placed = "section";
            }
        }
    }
    for it in &items {
        units[it.unit.unwrap()].items.push(it.idx);
    }
    for u in 0..units.len() {
        let mut deps = BTreeSet::new();
        for &i in &units[u].items {
            for &c in &items[i].cites {
                let cu = items[c].unit.unwrap();
                if cu != u {
                    deps.insert(cu);
                }
            }
        }
        for &d in &deps {
            if units[d].file > units[u].file {
                return Err(format!("{} cites the later file's unit {}", units[u].id, units[d].id));
            }
        }
        units[u].deps = deps;
    }

    // ---- exclusions (and everything that depends on them).
    for e in EXCLUDED_UNITS {
        let u = units.iter().position(|x| x.id == e.unit).ok_or_else(|| format!("excluded unit {} unknown", e.unit))?;
        units[u].excluded = Some(format!("refused at {}: {}", e.item, e.reason));
    }
    loop {
        let mut changed = false;
        for u in 0..units.len() {
            if units[u].excluded.is_some() {
                continue;
            }
            if let Some(&d) = units[u].deps.iter().find(|&&d| units[d].excluded.is_some()) {
                units[u].excluded = Some(format!("depends on the excluded unit {}", units[d].id));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // ---- order: files in order; inside a file Kahn's order, ties by first item.
    let mut order = Vec::new();
    for fi in 0..SOURCES.len() {
        let mut todo: Vec<usize> = (0..units.len()).filter(|&u| units[u].file == fi).collect();
        while !todo.is_empty() {
            let ready = todo
                .iter()
                .copied()
                .filter(|&u| units[u].deps.iter().all(|d| units[*d].file < fi || order.contains(d)))
                .min_by_key(|&u| units[u].items.first().copied().unwrap_or(usize::MAX));
            match ready {
                Some(u) => {
                    order.push(u);
                    todo.retain(|&x| x != u);
                }
                None => {
                    let ids: Vec<&str> = todo.iter().map(|&u| units[u].id.as_str()).collect();
                    return Err(format!("citation cycle among units {:?}", ids));
                }
            }
        }
    }

    ning_notes.push(String::from(
        "MDL leverage accounting of every 凝 (c_def, uses, inline vs coalesced cost, leverage ratio; \
         daoli_wen_core::verify_coalescence) has no native form: a 子 unit carries membership only",
    ));
    ning_notes.push(String::from(
        "the 辖/律 split itself is not kept as a list: a native item's role (体/用 vs 律) says it",
    ));

    let full_order = order.clone();
    order.retain(|&u| units[u].excluded.is_none());
    let mut port = Port { items, units, order, full_order, contracts, ning_notes, files: Vec::new(), banners, tails };
    port.files = render(&port);
    Ok(port)
}

// ---------------------------------------------------------------- printing

fn render(p: &Port) -> Vec<(String, String)> {
    let mut files = Vec::new();
    for (fi, (stem, _)) in SOURCES.iter().enumerate() {
        let units: Vec<usize> = p.order.iter().copied().filter(|&u| p.units[u].file == fi).collect();
        let mut s = String::new();
        let rule = "; ============================================================================";
        let _ = writeln!(s, "{}", rule);
        let _ = writeln!(s, "; GENERATED FILE. Do not edit: edit the trunk and regenerate.");
        let _ = writeln!(s, "; Source:    wen/wen-core/{}.wenc (the trunk, the only source).", stem);
        let _ = writeln!(s, "; Generator: {}", GENERATOR);
        let _ = writeln!(s, ";            hand-written overrides: {}", OVERRIDES_PATH);
        let _ = writeln!(s, "; Check:     {} (regenerates and compares", CHECK_CMD);
        let _ = writeln!(s, ";            byte for byte; WEN_NATIVE_BLESS=1 rewrites the files).");
        let _ = writeln!(s, "; Mapping:   立型 -> 出 体 透, 立定 -> 出 用 透, 立律 -> 出 律 藏, 立封 -> 出 用 藏; every");
        let _ = writeln!(s, ";            term, proof and name unchanged except in the overridden items below;");
        let _ = writeln!(s, ";            walls, universes and roles unchanged everywhere (checked).");
        let _ = writeln!(s, ";            One 凝 contract = one 子 unit (id and labels from the 凝 form, which");
        let _ = writeln!(s, ";            compression_tree_v1.json must match);");
        let _ = writeln!(s, ";            an item in no contract joins the contract unit that first cites it, else");
        let _ = writeln!(s, ";            the section unit F<file>-S<section>. Units are in citation order.");
        let _ = writeln!(s, "; Units:     {}", units.iter().map(|&u| p.units[u].id.as_str()).collect::<Vec<_>>().join(" "));
        let ov: Vec<&str> = p
            .items
            .iter()
            .filter(|it| it.file == fi && it.override_why.is_some())
            .map(|it| it.name.zh.as_str())
            .collect();
        if !ov.is_empty() {
            let _ = writeln!(s, "; Overridden: {}", ov.join(" "));
        }
        let ex: Vec<&str> = p
            .units
            .iter()
            .filter(|u| u.file == fi && u.excluded.is_some())
            .map(|u| u.id.as_str())
            .collect();
        if !ex.is_empty() {
            let _ = writeln!(s, "; Left out (refused, see wen/spec/native_port_ledger.json): {}", ex.join(" "));
        }
        let _ = writeln!(s, "{}", rule);
        if !p.banners[fi].is_empty() {
            let _ = writeln!(s, ";");
            let _ = writeln!(s, "; The trunk file's own banner:");
            for l in &p.banners[fi] {
                let _ = writeln!(s, "{}", l);
            }
        }
        for &u in &units {
            render_unit(p, u, &mut s);
        }
        if !p.tails[fi].is_empty() {
            let _ = writeln!(s);
            for l in &p.tails[fi] {
                let _ = writeln!(s, "{}", l);
            }
        }
        files.push((format!("{}.wenz", stem), s));
    }
    files
}

/// One unit's text: a blank line, then `(子 …` through `) ; end 子 …`.
pub fn render_unit(p: &Port, u: usize, s: &mut String) {
    let unit = &p.units[u];
    let _ = writeln!(s);
    let _ = writeln!(s, "(子 {}|\"{}\"|\"{}\"", unit.id, unit.zh, unit.en);
    if !unit.preface.is_empty() {
        let _ = writeln!(s);
        for l in &unit.preface {
            let _ = writeln!(s, "{}", l);
        }
    }
    for &i in &unit.items {
        let it = &p.items[i];
        let _ = writeln!(s);
        for l in &it.leading {
            let _ = writeln!(s, "{}", l);
        }
        if it.trailing.is_empty() {
            let _ = writeln!(s, "{}", it.text);
        } else {
            let _ = writeln!(s, "{} {}", it.text, it.trailing);
        }
    }
    let _ = writeln!(s);
    let _ = writeln!(s, ") ; end 子 {}", unit.id);
}

/// Re-parse every generated file with the skin's parser and check that each
/// unit holds exactly its items, each declaration equal to the mapped tree.
pub fn check_port(p: &Port) -> Result<(), String> {
    let mut seen = 0usize;
    for (fi, (name, text)) in p.files.iter().enumerate() {
        let parsed = parse_wenz(text, Skin::Zh).map_err(|e| format!("{}: {:?}", name, e))?;
        let expect: Vec<usize> = p.order.iter().copied().filter(|&u| p.units[u].file == fi).collect();
        if parsed.len() != expect.len() {
            return Err(format!("{}: {} units parsed, {} expected", name, parsed.len(), expect.len()));
        }
        for (ua, &u) in parsed.iter().zip(&expect) {
            let unit = &p.units[u];
            if ua.id != unit.id || ua.zh_label != unit.zh || ua.en_label != unit.en || ua.stratum.is_some() {
                return Err(format!("{}: unit header of {} differs", name, unit.id));
            }
            if ua.decls.len() != unit.items.len() {
                return Err(format!("{}: unit {} has {} declarations", name, unit.id, ua.decls.len()));
            }
            for (d, &i) in ua.decls.iter().zip(&unit.items) {
                if *d != p.items[i].decl {
                    return Err(format!("{}: {} re-parses differently from the trunk", name, p.items[i].name.zh));
                }
                seen += 1;
            }
        }
    }
    let kept: usize = p.order.iter().map(|&u| p.units[u].items.len()).sum();
    if seen != kept {
        return Err(format!("{} declarations checked, {} kept", seen, kept));
    }
    Ok(())
}

// ---------------------------------------------------------------- ledger

fn js(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn is_pure(d: &DeclAst) -> bool {
    d.walls.iter().all(|w| *w == WallTag::Li)
}

fn wall_str(d: &DeclAst) -> String {
    d.walls
        .iter()
        .map(|w| match w {
            WallTag::Li => "理",
            WallTag::Yan => "验",
            WallTag::Yuan => "愿",
            WallTag::Wen => "闻",
            WallTag::Yun => "运",
            WallTag::Gui => "归",
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[derive(Default, Clone, Copy)]
pub struct Counts {
    pub items: usize,
    pub inductives: usize,
    pub definitions: usize,
    pub hidden_definitions: usize,
    pub posits: usize,
    pub laws: usize,
    pub pure_laws: usize,
}

pub fn counts(p: &Port, items: &[usize]) -> Counts {
    let mut c = Counts::default();
    for &i in items {
        let d = &p.items[i].decl;
        c.items += 1;
        match (d.role, d.body) {
            (Role::Ti, _) => c.inductives += 1,
            (Role::Lv, _) => {
                c.laws += 1;
                if is_pure(d) {
                    c.pure_laws += 1;
                }
            }
            (_, BodyKind::Posited) => c.posits += 1,
            (_, BodyKind::Hidden) => c.hidden_definitions += 1,
            (_, BodyKind::Shown) => c.definitions += 1,
        }
    }
    c
}

/// The trunk's own figures, by its head keywords (立型, 立定, 立封, 立律) and its
/// walls; the trunk has no posit form.
pub fn trunk_counts_json(p: &Port) -> String {
    let n = |k: Kind| p.items.iter().filter(|it| it.kind == k).count();
    let pure_laws = p.items.iter().filter(|it| it.kind == Kind::Thm && is_pure(&it.decl)).count();
    format!(
        "\"items\": {}, \"inductives\": {}, \"definitions\": {}, \"sealed_definitions\": {}, \"laws\": {}, \"pure_laws\": {}",
        p.items.len(),
        n(Kind::Ind),
        n(Kind::Def),
        n(Kind::Opaque),
        n(Kind::Thm),
        pure_laws
    )
}

fn counts_json(c: &Counts) -> String {
    format!(
        "\"items\": {}, \"inductives\": {}, \"definitions\": {}, \"hidden_definitions\": {}, \"posits\": {}, \"laws\": {}, \"pure_laws\": {}",
        c.items, c.inductives, c.definitions, c.hidden_definitions, c.posits, c.laws, c.pure_laws
    )
}

/// The measured admission time, recorded by hand from the full admission test
/// (`native_port_full_admission_wenli`), since a clock reading cannot be part of
/// a byte-for-byte regenerated file.
pub const RECORDED_ADMISSION: &str = "all 31 units (1097 items, 541 laws) committed by WenLiLaw in 3.1 s wall clock, debug build \
     (native_port_full_admission_wenli, 2026-12-11, load average about 11 on a shared 12-core Mac)";

pub fn ledger_json(p: &Port) -> String {
    let mut s = String::new();
    s.push_str("{\n");
    let _ = writeln!(s, "  \"schema\": \"wen-native-port-ledger-v1\",");
    let _ = writeln!(s, "  \"generated_by\": {},", js(GENERATOR));
    let _ = writeln!(s, "  \"overrides_table\": {},", js(OVERRIDES_PATH));
    let _ = writeln!(s, "  \"check\": {},", js(CHECK_CMD));
    let _ = writeln!(
        s,
        "  \"meaning\": {},",
        js("How much of the trunk (wen/wen-core) is behind each key. First key: each unit is generated from the \
            trunk and admitted by daoli-wen-li (WenLiLaw) through the skin; `admitted: true` means the unit is in \
            wen/wen-native and the admission test commits it. Second key: `second_key` says whether kernel-v2, \
            through daoli-wen-referee, verifies every Out item of the unit; `own_cones` and `covered_by_primary` \
            say how the unit's pure laws are placed in the Lean export (wen/bridges/export/NativeCorpus.lean, \
            compiled by Lean in wen/bridges/verify_bridges.py). The second-key fields are recorded in \
            `second_key_source` and checked against what the referee observes by `second_key_check`. A pure law \
            is a law under the wall 理 alone.")
    );
    let _ = writeln!(s, "  \"admission_time\": {},", js(RECORDED_ADMISSION));
    let _ = writeln!(s, "  \"second_key_source\": {},", js(SECOND_KEY_PATH));
    let _ = writeln!(s, "  \"second_key_check\": {},", js(SECOND_KEY_CHECK));
    let _ = writeln!(s, "  \"referee_time\": {},", js(RECORDED_REFEREE));
    let _ = writeln!(s, "  \"lean_time\": {},", js(RECORDED_LEAN));
    let kept: Vec<usize> = p.order.iter().flat_map(|&u| p.units[u].items.iter().copied()).collect();
    let _ = writeln!(
        s,
        "  \"totals\": {{\"files\": {}, \"units\": {}, \"units_admitted\": {}, \"trunk\": {{{}}}, \"admitted\": {{{}}}}},",
        p.files.len(),
        p.units.len(),
        p.order.len(),
        trunk_counts_json(p),
        counts_json(&counts(p, &kept))
    );
    s.push_str("  \"units\": [\n");
    let mut listed: Vec<usize> = p.order.clone();
    for u in 0..p.units.len() {
        if !listed.contains(&u) {
            listed.push(u);
        }
    }
    for (k, &u) in listed.iter().enumerate() {
        let unit = &p.units[u];
        let c = counts(p, &unit.items);
        let absorbed: Vec<String> = unit
            .items
            .iter()
            .filter(|&&i| p.items[i].placed == "absorbed")
            .map(|&i| js(&p.items[i].name.zh))
            .collect();
        let walled: Vec<String> = unit
            .items
            .iter()
            .filter(|&&i| !is_pure(&p.items[i].decl))
            .map(|&i| js(&format!("{} ({})", p.items[i].name.zh, wall_str(&p.items[i].decl))))
            .collect();
        let deps: Vec<String> = unit.deps.iter().map(|&d| js(&p.units[d].id)).collect();
        let _ = write!(
            s,
            "    {{\"unit\": {}, \"zh\": {}, \"en\": {}, \"kind\": {}, \"file\": {}, {}, \"admitted\": {}, \
             \"absorbed_items\": [{}], \"walled_items\": [{}], \"depends_on\": [{}]",
            js(&unit.id),
            js(&unit.zh),
            js(&unit.en),
            js(unit.kind.name()),
            js(&format!("wen/wen-native/{}.wenz", SOURCES[unit.file].0)),
            counts_json(&c),
            unit.excluded.is_none(),
            absorbed.join(", "),
            walled.join(", "),
            deps.join(", ")
        );
        if let Some(r) = &unit.excluded {
            let _ = write!(s, ", \"left_out\": {}", js(r));
        }
        match SECOND_KEY.iter().find(|k| k.unit == unit.id) {
            Some(k) => {
                let _ = write!(
                    s,
                    ", \"second_key\": {}, \"own_cones\": {}, \"covered_by_primary\": {}",
                    js(k.second_key),
                    k.own_cones,
                    k.covered_by_primary
                );
            }
            None => {
                let _ = write!(s, ", \"second_key\": \"not run\", \"own_cones\": 0, \"covered_by_primary\": 0");
            }
        }
        s.push('}');
        s.push_str(if k + 1 < listed.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ],\n");
    s.push_str("  \"overrides\": [\n");
    let ovs: Vec<&Item> = p.items.iter().filter(|it| it.override_why.is_some()).collect();
    for (k, it) in ovs.iter().enumerate() {
        let _ = write!(
            s,
            "    {{\"item\": {}, \"unit\": {}, \"native_text\": {}, \"why\": {}}}",
            js(&it.name.zh),
            js(&p.units[it.unit.unwrap()].id),
            js(&it.text),
            js(it.override_why.unwrap())
        );
        s.push_str(if k + 1 < ovs.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ],\n");
    s.push_str("  \"unit_overrides\": [\n");
    for (k, o) in UNIT_OVERRIDES.iter().enumerate() {
        let its: Vec<String> = o.items.iter().map(|i| js(i)).collect();
        let _ = write!(s, "    {{\"unit\": {}, \"items\": [{}], \"why\": {}}}", js(o.id), its.join(", "), js(o.why));
        s.push_str(if k + 1 < UNIT_OVERRIDES.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ],\n");
    s.push_str("  \"refusals\": [\n");
    for (k, e) in EXCLUDED_UNITS.iter().enumerate() {
        let _ = write!(
            s,
            "    {{\"unit\": {}, \"item\": {}, \"error\": {}, \"reason\": {}}}",
            js(e.unit),
            js(e.item),
            js(e.error),
            js(e.reason)
        );
        s.push_str(if k + 1 < EXCLUDED_UNITS.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ],\n");
    s.push_str("  \"relative_to_hand_port\": [\n");
    for (k, n) in HAND_PORT_DIFFERENCES.iter().enumerate() {
        let _ = write!(s, "    {}", js(n));
        s.push_str(if k + 1 < HAND_PORT_DIFFERENCES.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ],\n");
    s.push_str("  \"ning_without_native_form\": [\n");
    for (k, n) in p.ning_notes.iter().enumerate() {
        let _ = write!(s, "    {}", js(n));
        s.push_str(if k + 1 < p.ning_notes.len() { ",\n" } else { "\n" });
    }
    s.push_str("  ]\n}\n");
    s
}
