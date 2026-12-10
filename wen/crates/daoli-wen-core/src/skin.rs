//! Bijective Dual Projection Skins (`zh` 单字《文》 ↔ Core AST ↔ `en` 极简英文).
//!
//! Enforces strict 1-to-1 bijection for:
//! 1. All surface keywords (`decl`, `term`, `level`, `wall`, `precond`, `coalesce`);
//! 2. All declaration dual symbols (`zh` ↔ `en`);
//! 3. All registered coalescence node handles (`zh_handle` ↔ `en_handle`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use daoli_kernel_v2::PrecondExpr;

use crate::ast::{
    Binder, CoalesceDecl, Decl, DualName, LevelExpr, Module, PrecondAst, Skin, TermExpr, WallTag,
};
use crate::error::WenCoreError;

/// Strict bijective keyword entry (`zh` ↔ `en`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KeywordPair {
    pub zh: &'static str,
    pub en: &'static str,
}

/// Exhaustive bijective keyword table. Every `zh` and `en` token is strictly unique.
pub const KEYWORD_PAIRS: &[KeywordPair] = &[
    // Declarations
    KeywordPair { zh: "立型", en: "ind" },
    KeywordPair { zh: "构", en: "ctor" },
    KeywordPair { zh: "立定", en: "def" },
    KeywordPair { zh: "立封", en: "opaque" },
    KeywordPair { zh: "立律", en: "thm" },
    KeywordPair { zh: "凝", en: "coalesce" },
    KeywordPair { zh: "辖", en: "owns" },
    KeywordPair { zh: "律", en: "laws" },
    // Attributes
    KeywordPair { zh: "格", en: "stratum" },
    KeywordPair { zh: "前", en: "pre" },
    KeywordPair { zh: "细化", en: "refines" },
    // Walls
    KeywordPair { zh: "理", en: "S1" },
    KeywordPair { zh: "验", en: "S2" },
    KeywordPair { zh: "愿", en: "S3" },
    KeywordPair { zh: "闻", en: "U" },
    KeywordPair { zh: "运", en: "Eff" },
    // PrecondExpr constructors
    KeywordPair { zh: "无碍", en: "top" },
    KeywordPair { zh: "域含", en: "dom_sub" },
    KeywordPair { zh: "闭蕴", en: "horizon_closed" },
    KeywordPair { zh: "量逾", en: "scale_leq" },
    KeywordPair { zh: "施隔", en: "surgical_iso" },
    KeywordPair { zh: "覆贯", en: "cover_glued" },
    KeywordPair { zh: "愿许", en: "yuan_permitted" },
    KeywordPair { zh: "合件", en: "p_and" },
    KeywordPair { zh: "分件", en: "p_or" },
    KeywordPair { zh: "喻账", en: "yu_ledger" },
    // Universe levels
    KeywordPair { zh: "零", en: "L0" },
    KeywordPair { zh: "升", en: "LS" },
    KeywordPair { zh: "大", en: "LMax" },
    KeywordPair { zh: "极", en: "LIMax" },
    // Terms
    KeywordPair { zh: "理境", en: "Prop" },
    KeywordPair { zh: "型", en: "Type" },
    KeywordPair { zh: "界", en: "Sort" },
    KeywordPair { zh: "全", en: "forall" },
    KeywordPair { zh: "函", en: "fun" },
    KeywordPair { zh: "箭", en: "->" },
    KeywordPair { zh: "若", en: "let" },
    KeywordPair { zh: "析", en: "match" },
    KeywordPair { zh: "述", en: "quote" },
];

/// Validate at runtime that `KEYWORD_PAIRS` is a strict bijection (zero duplicates on either side).
pub fn verify_keyword_bijection() -> Result<(), WenCoreError> {
    let mut zhs = BTreeSet::new();
    let mut ens = BTreeSet::new();
    for kp in KEYWORD_PAIRS {
        if !zhs.insert(kp.zh) {
            return Err(WenCoreError::SkinCollision {
                kind: "keyword-zh",
                handle: String::from(kp.zh),
            });
        }
        if !ens.insert(kp.en) {
            return Err(WenCoreError::SkinCollision {
                kind: "keyword-en",
                handle: String::from(kp.en),
            });
        }
    }
    Ok(())
}

pub fn kw(en_key: &str, skin: Skin) -> &'static str {
    for kp in KEYWORD_PAIRS {
        if kp.en == en_key {
            return match skin {
                Skin::Zh => kp.zh,
                Skin::En => kp.en,
            };
        }
    }
    ""
}

pub fn wall_kw(tag: WallTag, skin: Skin) -> &'static str {
    let en = match tag {
        WallTag::S1 => "S1",
        WallTag::S2 => "S2",
        WallTag::S3 => "S3",
        WallTag::U => "U",
        WallTag::Eff => "Eff",
    };
    kw(en, skin)
}

/// Bijective registry mapping between `zh` and `en` symbol names and coalescence handles.
#[derive(Clone, Debug, Default)]
pub struct SkinRegistry {
    zh_to_en: BTreeMap<String, String>,
    en_to_zh: BTreeMap<String, String>,
    coal_zh_to_id: BTreeMap<String, String>,
    coal_en_to_id: BTreeMap<String, String>,
    coal_id_to_handles: BTreeMap<String, (String, String)>,
}

impl SkinRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a declaration dual name (`zh` ↔ `en`), rejecting any non-bijective collision.
    pub fn register_symbol(&mut self, name: &DualName) -> Result<(), WenCoreError> {
        if let Some(existing_en) = self.zh_to_en.get(&name.zh) {
            if existing_en != &name.en {
                return Err(WenCoreError::SkinCollision {
                    kind: "symbol-zh",
                    handle: name.zh.clone(),
                });
            }
        }
        if let Some(existing_zh) = self.en_to_zh.get(&name.en) {
            if existing_zh != &name.zh {
                return Err(WenCoreError::SkinCollision {
                    kind: "symbol-en",
                    handle: name.en.clone(),
                });
            }
        }
        self.zh_to_en.insert(name.zh.clone(), name.en.clone());
        self.en_to_zh.insert(name.en.clone(), name.zh.clone());
        Ok(())
    }

    /// Register a coalescence node handle pair (`zh_handle` ↔ `en_handle`), rejecting duplicates.
    pub fn register_coalesce(&mut self, c: &CoalesceDecl) -> Result<(), WenCoreError> {
        if self.coal_zh_to_id.contains_key(&c.zh_handle) {
            return Err(WenCoreError::SkinCollision {
                kind: "coalesce-zh",
                handle: c.zh_handle.clone(),
            });
        }
        if self.coal_en_to_id.contains_key(&c.en_handle) {
            return Err(WenCoreError::SkinCollision {
                kind: "coalesce-en",
                handle: c.en_handle.clone(),
            });
        }
        self.coal_zh_to_id
            .insert(c.zh_handle.clone(), c.node_id.clone());
        self.coal_en_to_id
            .insert(c.en_handle.clone(), c.node_id.clone());
        self.coal_id_to_handles
            .insert(c.node_id.clone(), (c.zh_handle.clone(), c.en_handle.clone()));
        Ok(())
    }

    /// All registered `(zh, en)` symbol pairs, ordered by `zh`.
    pub fn symbol_pairs(&self) -> impl Iterator<Item = (&str, &str)> {
        self.zh_to_en.iter().map(|(z, e)| (z.as_str(), e.as_str()))
    }

    /// All registered coalescence handles as `(node_id, zh_handle, en_handle)`, ordered by `node_id`.
    pub fn coalesce_handles(&self) -> impl Iterator<Item = (&str, &str, &str)> {
        self.coal_id_to_handles
            .iter()
            .map(|(id, (z, e))| (id.as_str(), z.as_str(), e.as_str()))
    }

    /// Register all symbols and coalescence handles from a slice of modules.
    pub fn register_modules(&mut self, modules: &[&Module]) -> Result<(), WenCoreError> {
        verify_keyword_bijection()?;
        for m in modules {
            self.register_module(m)?;
        }
        Ok(())
    }

    pub fn register_module(&mut self, m: &Module) -> Result<(), WenCoreError> {
        for d in &m.decls {
            match d {
                Decl::Inductive {
                    name,
                    rec_name,
                    ctors,
                    ..
                } => {
                    self.register_symbol(name)?;
                    self.register_symbol(rec_name)?;
                    for c in ctors {
                        self.register_symbol(&c.name)?;
                    }
                }
                Decl::Def { name, .. } | Decl::Thm { name, .. } => {
                    self.register_symbol(name)?;
                }
                Decl::Coalesce(c) => {
                    self.register_coalesce(c)?;
                }
            }
        }
        Ok(())
    }

    /// Translate any global symbol name to the target skin; local variable names pass through untouched.
    pub fn project_ident<'a>(&'a self, ident: &'a str, target_skin: Skin) -> &'a str {
        match target_skin {
            Skin::En => self
                .zh_to_en
                .get(ident)
                .map(String::as_str)
                .unwrap_or(ident),
            Skin::Zh => self
                .en_to_zh
                .get(ident)
                .map(String::as_str)
                .unwrap_or(ident),
        }
    }

    /// Canonical `en` name for a symbol (used as `DeclInputV2.name`).
    pub fn canonical_en<'a>(&'a self, ident: &'a str) -> &'a str {
        self.zh_to_en
            .get(ident)
            .map(String::as_str)
            .unwrap_or(ident)
    }
}

/// Project a `Module` deterministically into `zh` or `en` surface syntax.
///
/// Requires `registry` to have registered all preceding dependency modules + `module`.
pub fn project_module(module: &Module, registry: &SkinRegistry, skin: Skin) -> String {
    project_with_mode(module, registry, skin, false)
}

/// Project a `Module` into a *pure* single-language skin (no inline `zh|en` dual names, no
/// dual coalescence handles). Declaration names, recursor/constructor names and coalescence
/// handles are emitted in `skin` only; the other side is recovered on parse through an external
/// bijective [`SkinMap`] (see [`crate::parser::parse_module_with_skin_map`]).
///
/// Requires `registry` to have registered all preceding dependency modules + `module`.
pub fn project_module_pure(module: &Module, registry: &SkinRegistry, skin: Skin) -> String {
    project_with_mode(module, registry, skin, true)
}

fn project_with_mode(module: &Module, registry: &SkinRegistry, skin: Skin, pure: bool) -> String {
    let mut out = String::new();
    for (idx, decl) in module.decls.iter().enumerate() {
        if idx > 0 {
            out.push_str("\n\n");
        }
        emit_decl(&mut out, decl, registry, skin, pure);
    }
    out.push('\n');
    out
}

fn emit_dual_name(out: &mut String, name: &DualName, skin: Skin, pure: bool) {
    if pure {
        out.push_str(name.for_skin(skin));
    } else if name.zh == name.en {
        out.push_str(&name.en);
    } else {
        match skin {
            Skin::Zh => {
                out.push_str(&name.zh);
                out.push('|');
                out.push_str(&name.en);
            }
            Skin::En => {
                out.push_str(&name.en);
                out.push('|');
                out.push_str(&name.zh);
            }
        }
    }
}

fn emit_walls(out: &mut String, walls: &[WallTag], skin: Skin) {
    out.push('(');
    if walls.is_empty() {
        out.push_str(kw("S1", skin));
    } else {
        for (i, w) in walls.iter().enumerate() {
            if i > 0 {
                out.push(' ');
            }
            out.push_str(wall_kw(*w, skin));
        }
    }
    out.push(')');
}

fn emit_stratum(out: &mut String, stratum: Option<u32>, skin: Skin) {
    if let Some(s) = stratum {
        out.push_str(" (");
        out.push_str(kw("stratum", skin));
        out.push(' ');
        out.push_str(&format!("{}", s));
        out.push(')');
    }
}

fn emit_precond(
    out: &mut String,
    pre: &PrecondAst,
    registry: &SkinRegistry,
    skin: Skin,
) {
    if pre.refines.is_none() && pre.expr == PrecondExpr::Top {
        return;
    }
    out.push_str(" (");
    out.push_str(kw("pre", skin));
    if let Some(ref parent) = pre.refines {
        out.push_str(" [");
        out.push_str(kw("refines", skin));
        out.push(' ');
        out.push_str(registry.project_ident(parent, skin));
        out.push(']');
    }
    out.push(' ');
    emit_precond_expr(out, &pre.expr, skin);
    out.push(')');
}

fn emit_quoted_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            _ => out.push(ch),
        }
    }
    out.push('"');
}

fn emit_precond_expr(out: &mut String, expr: &PrecondExpr, skin: Skin) {
    match expr {
        PrecondExpr::Top => out.push_str(kw("top", skin)),
        PrecondExpr::DomainSub { sub, sup } => {
            out.push('(');
            out.push_str(kw("dom_sub", skin));
            out.push(' ');
            emit_quoted_str(out, sub);
            out.push(' ');
            emit_quoted_str(out, sup);
            out.push(')');
        }
        PrecondExpr::HorizonClosed { window, claim } => {
            out.push('(');
            out.push_str(kw("horizon_closed", skin));
            out.push(' ');
            emit_quoted_str(out, window);
            out.push(' ');
            emit_quoted_str(out, claim);
            out.push(')');
        }
        PrecondExpr::ScaleLeq { lhs, rhs } => {
            out.push('(');
            out.push_str(kw("scale_leq", skin));
            out.push(' ');
            emit_quoted_str(out, lhs);
            out.push(' ');
            emit_quoted_str(out, rhs);
            out.push(')');
        }
        PrecondExpr::SurgicalIso { channel, scope } => {
            out.push('(');
            out.push_str(kw("surgical_iso", skin));
            out.push(' ');
            emit_quoted_str(out, channel);
            out.push(' ');
            emit_quoted_str(out, scope);
            out.push(')');
        }
        PrecondExpr::CoverGlued { atlas } => {
            out.push('(');
            out.push_str(kw("cover_glued", skin));
            out.push(' ');
            emit_quoted_str(out, atlas);
            out.push(')');
        }
        PrecondExpr::YuanPermitted { stance } => {
            out.push('(');
            out.push_str(kw("yuan_permitted", skin));
            out.push(' ');
            emit_quoted_str(out, stance);
            out.push(')');
        }
        PrecondExpr::And(items) => {
            out.push('(');
            out.push_str(kw("p_and", skin));
            for item in items {
                out.push(' ');
                emit_precond_expr(out, item, skin);
            }
            out.push(')');
        }
        PrecondExpr::Or(items) => {
            out.push('(');
            out.push_str(kw("p_or", skin));
            for item in items {
                out.push(' ');
                emit_precond_expr(out, item, skin);
            }
            out.push(')');
        }
        PrecondExpr::Refines { base, extra } => {
            out.push('(');
            out.push_str(kw("refines", skin));
            out.push(' ');
            emit_precond_expr(out, base, skin);
            out.push(' ');
            emit_precond_expr(out, extra, skin);
            out.push(')');
        }
        PrecondExpr::YuDualLedger {
            yu_name,
            preserved,
            discarded,
        } => {
            out.push('(');
            out.push_str(kw("yu_ledger", skin));
            out.push(' ');
            emit_quoted_str(out, yu_name);
            out.push_str(" [");
            for (i, p) in preserved.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                emit_quoted_str(out, p);
            }
            out.push_str("] [");
            for (i, d) in discarded.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                emit_quoted_str(out, d);
            }
            out.push_str("])");
        }
    }
}

fn emit_level_params(out: &mut String, lp: &[String]) {
    if lp.is_empty() {
        return;
    }
    out.push_str(" [");
    for (i, p) in lp.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(p);
    }
    out.push(']');
}

fn emit_level(out: &mut String, lvl: &LevelExpr, skin: Skin) {
    match lvl {
        LevelExpr::Zero => out.push_str(kw("L0", skin)),
        LevelExpr::Lit(n) => out.push_str(&format!("{}", n)),
        LevelExpr::Param(p) => out.push_str(p),
        LevelExpr::Succ(inner) => {
            out.push('(');
            out.push_str(kw("LS", skin));
            out.push(' ');
            emit_level(out, inner, skin);
            out.push(')');
        }
        LevelExpr::Max(a, b) => {
            out.push('(');
            out.push_str(kw("LMax", skin));
            out.push(' ');
            emit_level(out, a, skin);
            out.push(' ');
            emit_level(out, b, skin);
            out.push(')');
        }
        LevelExpr::IMax(a, b) => {
            out.push('(');
            out.push_str(kw("LIMax", skin));
            out.push(' ');
            emit_level(out, a, skin);
            out.push(' ');
            emit_level(out, b, skin);
            out.push(')');
        }
    }
}

fn emit_binders(
    out: &mut String,
    binders: &[Binder],
    registry: &SkinRegistry,
    skin: Skin,
    locals: &mut Vec<String>,
) {
    out.push('(');
    for (i, b) in binders.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        out.push('[');
        out.push_str(&b.name);
        out.push_str(" : ");
        emit_term(out, &b.ty, registry, skin, locals);
        out.push(']');
        locals.push(b.name.clone());
    }
    out.push(')');
}

fn emit_term(
    out: &mut String,
    term: &TermExpr,
    registry: &SkinRegistry,
    skin: Skin,
    locals: &mut Vec<String>,
) {
    match term {
        TermExpr::Prop => out.push_str(kw("Prop", skin)),
        TermExpr::Type(l) => {
            out.push('(');
            out.push_str(kw("Type", skin));
            out.push(' ');
            emit_level(out, l, skin);
            out.push(')');
        }
        TermExpr::Sort(l) => {
            out.push('(');
            out.push_str(kw("Sort", skin));
            out.push(' ');
            emit_level(out, l, skin);
            out.push(')');
        }
        TermExpr::Ident(s) => {
            if locals.iter().any(|l| l == s) {
                out.push_str(s);
            } else {
                out.push_str(registry.project_ident(s, skin));
            }
        }
        TermExpr::ConstInst { name, levels } => {
            out.push_str("(@ ");
            out.push_str(registry.project_ident(name, skin));
            for l in levels {
                out.push(' ');
                emit_level(out, l, skin);
            }
            out.push(')');
        }
        TermExpr::Arrow { doms, cod } => {
            out.push('(');
            out.push_str(kw("->", skin));
            for d in doms {
                out.push(' ');
                emit_term(out, d, registry, skin, locals);
            }
            out.push(' ');
            emit_term(out, cod, registry, skin, locals);
            out.push(')');
        }
        TermExpr::Forall { binders, body } => {
            out.push('(');
            out.push_str(kw("forall", skin));
            out.push(' ');
            let saved = locals.len();
            emit_binders(out, binders, registry, skin, locals);
            out.push(' ');
            emit_term(out, body, registry, skin, locals);
            locals.truncate(saved);
            out.push(')');
        }
        TermExpr::Fun { binders, body } => {
            out.push('(');
            out.push_str(kw("fun", skin));
            out.push(' ');
            let saved = locals.len();
            emit_binders(out, binders, registry, skin, locals);
            out.push(' ');
            emit_term(out, body, registry, skin, locals);
            locals.truncate(saved);
            out.push(')');
        }
        TermExpr::App { head, args } => {
            out.push('(');
            emit_term(out, head, registry, skin, locals);
            for a in args {
                out.push(' ');
                emit_term(out, a, registry, skin, locals);
            }
            out.push(')');
        }
        TermExpr::Let {
            name,
            ty,
            val,
            body,
        } => {
            out.push('(');
            out.push_str(kw("let", skin));
            out.push_str(" [");
            out.push_str(name);
            out.push_str(" : ");
            emit_term(out, ty, registry, skin, locals);
            out.push_str(" := ");
            emit_term(out, val, registry, skin, locals);
            out.push_str("] ");
            locals.push(name.clone());
            emit_term(out, body, registry, skin, locals);
            locals.pop();
            out.push(')');
        }
        TermExpr::Match {
            scrutinee,
            motive,
            arms,
        } => {
            out.push('(');
            out.push_str(kw("match", skin));
            out.push(' ');
            emit_term(out, scrutinee, registry, skin, locals);
            out.push_str(" : ");
            emit_term(out, motive, registry, skin, locals);
            for arm in arms {
                out.push_str(" [");
                out.push_str(registry.project_ident(&arm.ctor, skin));
                out.push_str(" (");
                let saved = locals.len();
                for (i, b) in arm.binders.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    out.push_str(b);
                    locals.push(b.clone());
                }
                out.push_str(") => ");
                emit_term(out, &arm.body, registry, skin, locals);
                locals.truncate(saved);
                out.push(']');
            }
            out.push(')');
        }
        TermExpr::Quote {
            meta_stratum,
            target_stratum,
            inner,
        } => {
            out.push('(');
            out.push_str(kw("quote", skin));
            out.push_str(&format!(" {} {} ", meta_stratum, target_stratum));
            emit_term(out, inner, registry, skin, locals);
            out.push(')');
        }
    }
}

fn emit_decl(out: &mut String, decl: &Decl, registry: &SkinRegistry, skin: Skin, pure: bool) {
    let mut locals = Vec::new();
    match decl {
        Decl::Inductive {
            name,
            rec_name,
            level_params,
            walls,
            stratum,
            precond,
            params,
            ty,
            ctors,
        } => {
            out.push('(');
            out.push_str(kw("ind", skin));
            out.push(' ');
            emit_dual_name(out, name, skin, pure);
            out.push(' ');
            emit_dual_name(out, rec_name, skin, pure);
            emit_level_params(out, level_params);
            out.push(' ');
            emit_walls(out, walls, skin);
            emit_stratum(out, *stratum, skin);
            emit_precond(out, precond, registry, skin);
            out.push(' ');
            emit_binders(out, params, registry, skin, &mut locals);
            out.push_str(" : ");
            emit_term(out, ty, registry, skin, &mut locals);
            for c in ctors {
                let saved = locals.len();
                out.push_str("\n  (");
                out.push_str(kw("ctor", skin));
                out.push(' ');
                emit_dual_name(out, &c.name, skin, pure);
                out.push(' ');
                emit_binders(out, &c.fields, registry, skin, &mut locals);
                out.push_str(" : ");
                emit_term(out, &c.ret_ty, registry, skin, &mut locals);
                out.push(')');
                locals.truncate(saved);
            }
            out.push(')');
        }
        Decl::Def {
            name,
            level_params,
            walls,
            stratum,
            precond,
            transparent,
            binders,
            ty,
            val,
        } => {
            out.push('(');
            out.push_str(if *transparent {
                kw("def", skin)
            } else {
                kw("opaque", skin)
            });
            out.push(' ');
            emit_dual_name(out, name, skin, pure);
            emit_level_params(out, level_params);
            out.push(' ');
            emit_walls(out, walls, skin);
            emit_stratum(out, *stratum, skin);
            emit_precond(out, precond, registry, skin);
            out.push(' ');
            emit_binders(out, binders, registry, skin, &mut locals);
            out.push_str(" : ");
            emit_term(out, ty, registry, skin, &mut locals);
            out.push_str(" :=\n  ");
            emit_term(out, val, registry, skin, &mut locals);
            out.push(')');
        }
        Decl::Thm {
            name,
            level_params,
            walls,
            stratum,
            precond,
            binders,
            ty,
            proof,
        } => {
            out.push('(');
            out.push_str(kw("thm", skin));
            out.push(' ');
            emit_dual_name(out, name, skin, pure);
            emit_level_params(out, level_params);
            out.push(' ');
            emit_walls(out, walls, skin);
            emit_stratum(out, *stratum, skin);
            emit_precond(out, precond, registry, skin);
            out.push(' ');
            emit_binders(out, binders, registry, skin, &mut locals);
            out.push_str(" : ");
            emit_term(out, ty, registry, skin, &mut locals);
            out.push_str(" :=\n  ");
            emit_term(out, proof, registry, skin, &mut locals);
            out.push(')');
        }
        Decl::Coalesce(c) => {
            out.push('(');
            out.push_str(kw("coalesce", skin));
            out.push_str(" [");
            if pure {
                emit_quoted_str(
                    out,
                    match skin {
                        Skin::Zh => &c.zh_handle,
                        Skin::En => &c.en_handle,
                    },
                );
            } else {
                out.push_str(&c.node_id);
                out.push_str(" : ");
                match skin {
                    Skin::Zh => {
                        emit_quoted_str(out, &c.zh_handle);
                        out.push_str(" | ");
                        emit_quoted_str(out, &c.en_handle);
                    }
                    Skin::En => {
                        emit_quoted_str(out, &c.en_handle);
                        out.push_str(" | ");
                        emit_quoted_str(out, &c.zh_handle);
                    }
                }
            }
            out.push(']');
            out.push_str("\n  (");
            out.push_str(kw("owns", skin));
            for o in &c.owns {
                out.push(' ');
                out.push_str(registry.project_ident(o, skin));
            }
            out.push_str(")\n  (");
            out.push_str(kw("laws", skin));
            for l in &c.laws {
                out.push(' ');
                out.push_str(registry.project_ident(l, skin));
            }
            out.push_str("))");
        }
    }
}

// ============================================================================
// External bijective skin map (`SkinMap`): the only bridge between pure skins.
// ============================================================================

/// Schema tag of the serialized external skin map (`wen/wen-core/skin_map.json`).
pub const SKIN_MAP_SCHEMA: &str = "wen-core-skin-map-v1";

/// Bijective coalescence handle triple `node_id ↔ zh_handle ↔ en_handle`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoalesceHandles {
    pub node_id: String,
    pub zh: String,
    pub en: String,
}

/// External, serializable, strictly bijective map between the pure `zh` skin and the pure `en`
/// skin. Pure-skin sources carry a single name per declaration and a single handle per
/// coalescence contract; the other side is recovered only through this map, so neither pure
/// projection needs to leak the other language.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SkinMap {
    zh_to_en: BTreeMap<String, String>,
    en_to_zh: BTreeMap<String, String>,
    coal_by_id: BTreeMap<String, CoalesceHandles>,
    coal_zh: BTreeMap<String, String>,
    coal_en: BTreeMap<String, String>,
}

impl SkinMap {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a symbol pair, rejecting any non-bijective collision (identical re-insert is a no-op).
    pub fn insert_symbol(&mut self, zh: &str, en: &str) -> Result<(), WenCoreError> {
        if let Some(existing) = self.zh_to_en.get(zh) {
            if existing != en {
                return Err(WenCoreError::SkinCollision {
                    kind: "skin-map-symbol-zh",
                    handle: String::from(zh),
                });
            }
        }
        if let Some(existing) = self.en_to_zh.get(en) {
            if existing != zh {
                return Err(WenCoreError::SkinCollision {
                    kind: "skin-map-symbol-en",
                    handle: String::from(en),
                });
            }
        }
        self.zh_to_en.insert(String::from(zh), String::from(en));
        self.en_to_zh.insert(String::from(en), String::from(zh));
        Ok(())
    }

    /// Insert a coalescence handle triple, rejecting duplicate node IDs or handles.
    pub fn insert_coalesce(&mut self, node_id: &str, zh: &str, en: &str) -> Result<(), WenCoreError> {
        if self.coal_by_id.contains_key(node_id) {
            return Err(WenCoreError::SkinCollision {
                kind: "skin-map-coalesce-id",
                handle: String::from(node_id),
            });
        }
        if self.coal_zh.contains_key(zh) {
            return Err(WenCoreError::SkinCollision {
                kind: "skin-map-coalesce-zh",
                handle: String::from(zh),
            });
        }
        if self.coal_en.contains_key(en) {
            return Err(WenCoreError::SkinCollision {
                kind: "skin-map-coalesce-en",
                handle: String::from(en),
            });
        }
        self.coal_by_id.insert(
            String::from(node_id),
            CoalesceHandles {
                node_id: String::from(node_id),
                zh: String::from(zh),
                en: String::from(en),
            },
        );
        self.coal_zh.insert(String::from(zh), String::from(node_id));
        self.coal_en.insert(String::from(en), String::from(node_id));
        Ok(())
    }

    /// Build the external map from an elaborated `SkinRegistry`.
    pub fn from_registry(reg: &SkinRegistry) -> Result<Self, WenCoreError> {
        let mut map = Self::new();
        for (zh, en) in reg.symbol_pairs() {
            map.insert_symbol(zh, en)?;
        }
        for (id, zh, en) in reg.coalesce_handles() {
            map.insert_coalesce(id, zh, en)?;
        }
        Ok(map)
    }

    /// Check that every symbol and coalescence handle registered in `reg` agrees with this map.
    pub fn verify_registry(&self, reg: &SkinRegistry) -> Result<(), WenCoreError> {
        for (zh, en) in reg.symbol_pairs() {
            if self.zh_to_en.get(zh).map(String::as_str) != Some(en) {
                return Err(WenCoreError::SkinCollision {
                    kind: "skin-map-mismatch-symbol",
                    handle: format!("{}|{}", zh, en),
                });
            }
        }
        for (id, zh, en) in reg.coalesce_handles() {
            match self.coal_by_id.get(id) {
                Some(h) if h.zh == zh && h.en == en => {}
                _ => {
                    return Err(WenCoreError::SkinCollision {
                        kind: "skin-map-mismatch-coalesce",
                        handle: String::from(id),
                    })
                }
            }
        }
        Ok(())
    }

    pub fn symbol_count(&self) -> usize {
        self.zh_to_en.len()
    }

    pub fn coalesce_count(&self) -> usize {
        self.coal_by_id.len()
    }

    /// All `(zh, en)` symbol pairs, ordered by `en`.
    pub fn symbols(&self) -> impl Iterator<Item = (&str, &str)> {
        self.en_to_zh.iter().map(|(e, z)| (z.as_str(), e.as_str()))
    }

    /// All coalescence handle triples, ordered by `node_id`.
    pub fn coalesces(&self) -> impl Iterator<Item = &CoalesceHandles> {
        self.coal_by_id.values()
    }

    /// Resolve a single pure-skin declaration name into its `DualName`.
    pub fn dual_name(&self, name: &str, skin: Skin) -> Option<DualName> {
        match skin {
            Skin::Zh => self
                .zh_to_en
                .get(name)
                .map(|en| DualName::new(name, en.as_str())),
            Skin::En => self
                .en_to_zh
                .get(name)
                .map(|zh| DualName::new(zh.as_str(), name)),
        }
    }

    /// Resolve a single pure-skin coalescence handle into its handle triple.
    pub fn coalesce_by_handle(&self, handle: &str, skin: Skin) -> Option<&CoalesceHandles> {
        let id = match skin {
            Skin::Zh => self.coal_zh.get(handle)?,
            Skin::En => self.coal_en.get(handle)?,
        };
        self.coal_by_id.get(id)
    }

    /// Deterministic JSON serialization (symbols ordered by `en`, contracts by `node_id`).
    pub fn to_json(&self) -> String {
        let mut out = String::from("{\n  \"schema\": ");
        json_quote(&mut out, SKIN_MAP_SCHEMA);
        out.push_str(",\n  \"symbols\": [\n");
        let n = self.en_to_zh.len();
        for (i, (en, zh)) in self.en_to_zh.iter().enumerate() {
            out.push_str("    {\"zh\": ");
            json_quote(&mut out, zh);
            out.push_str(", \"en\": ");
            json_quote(&mut out, en);
            out.push('}');
            if i + 1 < n {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("  ],\n  \"coalesce\": [\n");
        let m = self.coal_by_id.len();
        for (i, h) in self.coal_by_id.values().enumerate() {
            out.push_str("    {\"node_id\": ");
            json_quote(&mut out, &h.node_id);
            out.push_str(", \"zh\": ");
            json_quote(&mut out, &h.zh);
            out.push_str(", \"en\": ");
            json_quote(&mut out, &h.en);
            out.push('}');
            if i + 1 < m {
                out.push(',');
            }
            out.push('\n');
        }
        out.push_str("  ]\n}\n");
        out
    }

    /// Parse the JSON produced by [`SkinMap::to_json`], re-checking strict bijectivity.
    pub fn from_json(input: &str) -> Result<Self, WenCoreError> {
        let mut p = JsonParser {
            chars: input.char_indices().collect(),
            pos: 0,
        };
        let root = p.parse_value()?;
        p.skip_ws();
        if p.pos != p.chars.len() {
            return Err(p.err("trailing characters after JSON value"));
        }
        let JsonValue::Obj(fields) = root else {
            return Err(json_err(0, "skin map root must be an object"));
        };
        let schema = json_get_str(&fields, "schema")?;
        if schema != SKIN_MAP_SCHEMA {
            return Err(json_err(0, &format!("unexpected skin map schema `{}`", schema)));
        }
        let mut map = Self::new();
        for item in json_get_arr(&fields, "symbols")? {
            let JsonValue::Obj(f) = item else {
                return Err(json_err(0, "symbol entry must be an object"));
            };
            map.insert_symbol(json_get_str(f, "zh")?, json_get_str(f, "en")?)?;
        }
        for item in json_get_arr(&fields, "coalesce")? {
            let JsonValue::Obj(f) = item else {
                return Err(json_err(0, "coalesce entry must be an object"));
            };
            map.insert_coalesce(
                json_get_str(f, "node_id")?,
                json_get_str(f, "zh")?,
                json_get_str(f, "en")?,
            )?;
        }
        Ok(map)
    }
}

fn json_quote(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

enum JsonValue {
    Str(String),
    Arr(Vec<JsonValue>),
    Obj(Vec<(String, JsonValue)>),
}

fn json_err(pos: usize, msg: &str) -> WenCoreError {
    WenCoreError::Parse {
        pos,
        msg: format!("skin map JSON: {}", msg),
    }
}

fn json_get<'a>(fields: &'a [(String, JsonValue)], key: &str) -> Result<&'a JsonValue, WenCoreError> {
    fields
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| json_err(0, &format!("missing key `{}`", key)))
}

fn json_get_str<'a>(fields: &'a [(String, JsonValue)], key: &str) -> Result<&'a str, WenCoreError> {
    match json_get(fields, key)? {
        JsonValue::Str(s) => Ok(s),
        _ => Err(json_err(0, &format!("key `{}` must be a string", key))),
    }
}

fn json_get_arr<'a>(fields: &'a [(String, JsonValue)], key: &str) -> Result<&'a [JsonValue], WenCoreError> {
    match json_get(fields, key)? {
        JsonValue::Arr(a) => Ok(a),
        _ => Err(json_err(0, &format!("key `{}` must be an array", key))),
    }
}

/// Minimal zero-dependency JSON reader for the skin map (objects, arrays, strings only).
struct JsonParser {
    chars: Vec<(usize, char)>,
    pos: usize,
}

impl JsonParser {
    fn byte_pos(&self) -> usize {
        self.chars.get(self.pos).map(|(b, _)| *b).unwrap_or(0)
    }

    fn err(&self, msg: &str) -> WenCoreError {
        json_err(self.byte_pos(), msg)
    }

    fn skip_ws(&mut self) {
        while let Some((_, c)) = self.chars.get(self.pos) {
            if c.is_whitespace() {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).map(|(_, c)| *c)
    }

    fn expect(&mut self, want: char) -> Result<(), WenCoreError> {
        self.skip_ws();
        if self.peek() == Some(want) {
            self.pos += 1;
            Ok(())
        } else {
            Err(self.err(&format!("expected `{}`", want)))
        }
    }

    fn parse_value(&mut self) -> Result<JsonValue, WenCoreError> {
        self.skip_ws();
        match self.peek() {
            Some('"') => Ok(JsonValue::Str(self.parse_string()?)),
            Some('[') => {
                self.pos += 1;
                let mut items = Vec::new();
                self.skip_ws();
                if self.peek() == Some(']') {
                    self.pos += 1;
                    return Ok(JsonValue::Arr(items));
                }
                loop {
                    items.push(self.parse_value()?);
                    self.skip_ws();
                    match self.peek() {
                        Some(',') => self.pos += 1,
                        Some(']') => {
                            self.pos += 1;
                            return Ok(JsonValue::Arr(items));
                        }
                        _ => return Err(self.err("expected `,` or `]`")),
                    }
                }
            }
            Some('{') => {
                self.pos += 1;
                let mut fields = Vec::new();
                self.skip_ws();
                if self.peek() == Some('}') {
                    self.pos += 1;
                    return Ok(JsonValue::Obj(fields));
                }
                loop {
                    self.skip_ws();
                    let key = self.parse_string()?;
                    if fields.iter().any(|(k, _)| k == &key) {
                        return Err(self.err(&format!("duplicate key `{}`", key)));
                    }
                    self.expect(':')?;
                    let val = self.parse_value()?;
                    fields.push((key, val));
                    self.skip_ws();
                    match self.peek() {
                        Some(',') => self.pos += 1,
                        Some('}') => {
                            self.pos += 1;
                            return Ok(JsonValue::Obj(fields));
                        }
                        _ => return Err(self.err("expected `,` or `}`")),
                    }
                }
            }
            _ => Err(self.err("expected string, array or object")),
        }
    }

    fn parse_string(&mut self) -> Result<String, WenCoreError> {
        if self.peek() != Some('"') {
            return Err(self.err("expected string"));
        }
        self.pos += 1;
        let mut s = String::new();
        loop {
            let Some(c) = self.peek() else {
                return Err(self.err("unterminated string"));
            };
            self.pos += 1;
            match c {
                '"' => return Ok(s),
                '\\' => {
                    let Some(e) = self.peek() else {
                        return Err(self.err("unterminated escape"));
                    };
                    self.pos += 1;
                    match e {
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        '/' => s.push('/'),
                        'n' => s.push('\n'),
                        'r' => s.push('\r'),
                        't' => s.push('\t'),
                        'u' => {
                            let mut code = 0u32;
                            for _ in 0..4 {
                                let d = self
                                    .peek()
                                    .and_then(|h| h.to_digit(16))
                                    .ok_or_else(|| self.err("bad \\u escape"))?;
                                code = code * 16 + d;
                                self.pos += 1;
                            }
                            let ch = char::from_u32(code).ok_or_else(|| self.err("bad \\u code point"))?;
                            s.push(ch);
                        }
                        _ => return Err(self.err("unknown escape")),
                    }
                }
                c if (c as u32) < 0x20 => return Err(self.err("raw control character in string")),
                c => s.push(c),
            }
        }
    }
}
