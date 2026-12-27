//! Bidirectional `#![no_std]` Classical Chinese (`文言文`) skin over
//! `daoli-wen-skin::sexpr`'s shared pre-expansion `OpAst` (`OpEnv` + `SpannedSexpr`).
//!
//! Architectural invariants:
//! - `#![no_std]` (`alloc`-only), `#![forbid(unsafe_code)]`, zero floats,
//!   deterministic `BTreeMap`/`BTreeSet` only, bounded depth (`MAX_PARSE_DEPTH`).
//! - **Zero second elaborator (`#one-library`)**: [`compile_wen_zh`] parses the
//!   Classical Chinese surface back into canonical pre-expansion S-expressions
//!   via [`parse_wen_zh`] and delegates 100% to [`super::lower::compile_sexpr`]
//!   (`GeneralSession` -> `Store<Xing, WenLiLaw>`), yielding bitwise-identical
//!   `FaceId` and `RootId`.
//! - **Bijective `:文式` templates & Rule A1 ambiguity refusal**:
//!   - Every declared slot in `(算 ...)` must appear in `:文式` (`E-WEN-SLOT-MISSING`).
//!   - Every `〔槽名〕` placeholder in `:文式` must be declared (`E-WEN-SLOT-UNKNOWN`).
//!   - Overlapping/ambiguous `:文式` templates are refused both at registration
//!     and at parse time when `> 1` templates match (`E-WEN-AMBIGUOUS`).
//! - **Anti-bleaching**:
//!   - Non-`理` walls (`运`/`验`/`愿`/`闻`) are NEVER omitted when printing.
//!   - `据` (`BodyKind::Posited`) ALWAYS prints as `立据 壁 (...)`, NEVER `律曰`,
//!     and `立据 壁 理` fails closed (`E-OP-POSIT-UNDER-LI`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::MAX_PARSE_DEPTH;

use super::ast::{render_sexpr, Sexpr, SexprError, Span, SpannedSexpr, OpDef, OpSlot, OpSlotKind};
use super::expand::{split_slot_key_var, OpEnv, AUDIT_HEADS};
use super::lexer::read_sexprs;
use super::lower::{
    compile_sexpr, compile_sexpr_with_options, init_op_env, prescan_op_names, SexprCompileResult,
    SexprOptions,
};

// =========================================================================
// 1. Bijective `:文式` Template Compiler & Rule A1 Ambiguity Refusal
// =========================================================================

/// One segment of a compiled `:文式` template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WenTemplatePart {
    Literal(String),
    Slot {
        /// Canonical call-site slot key (e.g. `"点"`, `"ts"`, `"A"`).
        slot_key: String,
        /// Index into `OpDef::slots`.
        slot_index: usize,
        /// Slot kind (positional, keyword, variadic, binder).
        kind: OpSlotKind,
        /// Non-empty infix separator for variadic templates written `〔ts…→〕`.
        separator: Option<String>,
    },
}

/// Compiled, validated `:文式` template for an `(算 ...)` operator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WenTemplate {
    pub op_name: String,
    pub raw: String,
    pub parts: Vec<WenTemplatePart>,
    pub def_span: Span,
}

impl WenTemplate {
    /// If this template is a pure variadic infix join like `"〔ts…→〕"`, returns its separator.
    pub fn variadic_infix_sep(&self) -> Option<&str> {
        if self.parts.len() == 1 {
            if let WenTemplatePart::Slot {
                kind: OpSlotKind::Variadic,
                separator: Some(sep),
                ..
            } = &self.parts[0]
            {
                return Some(sep.as_str());
            }
        }
        None
    }

    pub fn is_open_leading(&self) -> bool {
        matches!(self.parts.first(), Some(WenTemplatePart::Slot { .. }))
    }

    pub fn leading_literal(&self) -> Option<&str> {
        match self.parts.first() {
            Some(WenTemplatePart::Literal(s)) if !s.is_empty() => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn non_empty_literals(&self) -> Vec<&str> {
        let mut out = Vec::new();
        for p in &self.parts {
            match p {
                WenTemplatePart::Literal(s) if !s.is_empty() => out.push(s.as_str()),
                WenTemplatePart::Slot { separator: Some(sep), .. } if !sep.is_empty() => {
                    out.push(sep.as_str());
                }
                _ => {}
            }
        }
        out
    }

    fn structural_skeleton(&self) -> Vec<(bool, &str)> {
        self.parts
            .iter()
            .map(|p| match p {
                WenTemplatePart::Literal(s) => (true, s.as_str()),
                WenTemplatePart::Slot { separator: Some(sep), .. } => (false, sep.as_str()),
                WenTemplatePart::Slot { .. } => (false, ""),
            })
            .collect()
    }
}

/// Compile and strictly validate `:文式 "..."` against an operator's declared slots.
///
/// Enforces:
/// - `E-WEN-SLOT-UNKNOWN`: placeholder names a slot not declared in `(算 (名 槽...))`.
/// - `E-WEN-SLOT-MISSING`: any declared slot is omitted from `:文式`.
/// - `E-WEN-SLOT-DUP`: a declared slot appears more than once in `:文式`.
/// - `E-WEN-AMBIGUOUS`: template has zero literal/separator anchors (matches anything).
pub fn compile_wen_template(
    op_name: &str,
    slots: &[OpSlot],
    raw: &str,
    def_span: Span,
) -> Result<WenTemplate, SexprError> {
    let mut parts: Vec<WenTemplatePart> = Vec::new();
    let mut seen_indices: BTreeSet<usize> = BTreeSet::new();

    let mut rest = raw;
    while !rest.is_empty() {
        if let Some(open_pos) = rest.find('〔') {
            let lit = rest[..open_pos].trim();
            if lit.contains('〕') {
                return Err(SexprError::new(
                    "E-WEN-TEMPLATE-PARSE",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 存在多余的闭合符 `〕`"),
                )
                .with_op(op_name, None));
            }
            if !lit.is_empty() {
                parts.push(WenTemplatePart::Literal(String::from(lit)));
            }
            let after_open = &rest[open_pos + '〔'.len_utf8()..];
            let Some(close_pos) = after_open.find('〕') else {
                return Err(SexprError::new(
                    "E-WEN-TEMPLATE-PARSE",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 存在未闭合的占位符 `〔`"),
                )
                .with_op(op_name, None));
            };
            let inside = after_open[..close_pos].trim();
            if inside.is_empty() || inside.contains('〔') {
                return Err(SexprError::new(
                    "E-WEN-TEMPLATE-PARSE",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 占位符格式无效：`〔{inside}〕`"),
                )
                .with_op(op_name, None));
            }

            let (raw_slot_name, sep_opt) = if let Some((n, s)) = inside.split_once('…') {
                (n.trim(), Some(s.trim()))
            } else if let Some((n, s)) = inside.split_once("...") {
                (n.trim(), Some(s.trim()))
            } else {
                (inside, None)
            };

            let mut matched: Option<(usize, &str, OpSlotKind)> = None;
            for (idx, s) in slots.iter().enumerate() {
                let (key, var) = split_slot_key_var(&s.name);
                if raw_slot_name == key || raw_slot_name == var {
                    matched = Some((idx, key, s.kind.clone()));
                    break;
                }
            }
            let Some((slot_index, slot_key, kind)) = matched else {
                return Err(SexprError::new(
                    "E-WEN-SLOT-UNKNOWN",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 引用了未声明槽位「{raw_slot_name}」"),
                )
                .with_op(op_name, Some(String::from(raw_slot_name))));
            };

            if !seen_indices.insert(slot_index) {
                return Err(SexprError::new(
                    "E-WEN-SLOT-DUP",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 重复引用槽位「{slot_key}」"),
                )
                .with_op(op_name, Some(String::from(slot_key))));
            }

            let separator = match sep_opt {
                Some(sep) => {
                    if kind != OpSlotKind::Variadic {
                        return Err(SexprError::new(
                            "E-WEN-TEMPLATE-PARSE",
                            def_span,
                            format!("算子「{op_name}」非变长槽位「{slot_key}」不可使用变长分隔符"),
                        )
                        .with_op(op_name, Some(String::from(slot_key))));
                    }
                    if sep.is_empty() {
                        return Err(SexprError::new(
                            "E-WEN-TEMPLATE-PARSE",
                            def_span,
                            format!("算子「{op_name}」变长槽位「{slot_key}」分隔符不可为空"),
                        )
                        .with_op(op_name, Some(String::from(slot_key))));
                    }
                    Some(String::from(sep))
                }
                None => None,
            };

            parts.push(WenTemplatePart::Slot {
                slot_key: String::from(slot_key),
                slot_index,
                kind,
                separator,
            });
            rest = &after_open[close_pos + '〕'.len_utf8()..];
        } else {
            let lit = rest.trim();
            if lit.contains('〕') {
                return Err(SexprError::new(
                    "E-WEN-TEMPLATE-PARSE",
                    def_span,
                    format!("算子「{op_name}」的 `:文式` 存在多余的闭合符 `〕`"),
                )
                .with_op(op_name, None));
            }
            if !lit.is_empty() {
                parts.push(WenTemplatePart::Literal(String::from(lit)));
            }
            break;
        }
    }

    // Bijectivity: every declared slot must appear in `:文式`.
    for (idx, s) in slots.iter().enumerate() {
        if !seen_indices.contains(&idx) {
            let (key, _) = split_slot_key_var(&s.name);
            return Err(SexprError::new(
                "E-WEN-SLOT-MISSING",
                def_span,
                format!(
                    "算子「{op_name}」的 `:文式` 遗漏已声明槽位「{key}」（文言皮禁止静默丢槽）"
                ),
            )
            .with_op(op_name, Some(String::from(key))));
        }
    }

    let tpl = WenTemplate {
        op_name: String::from(op_name),
        raw: String::from(raw),
        parts,
        def_span,
    };

    // Anchor check: a template with zero non-empty literals/separators matches every term.
    if tpl.non_empty_literals().is_empty() {
        return Err(SexprError::new(
            "E-WEN-AMBIGUOUS",
            def_span,
            format!("算子「{op_name}」的 `:文式` 缺少字面锚点，违背 Rule A1 唯一解析律"),
        )
        .with_op(op_name, None));
    }

    Ok(tpl)
}

/// Rule A1 registration-time ambiguity check across all active `:文式` templates.
pub fn check_template_ambiguity(
    new_tpl: &WenTemplate,
    existing: &BTreeMap<String, WenTemplate>,
) -> Result<(), SexprError> {
    for old_tpl in existing.values() {
        if old_tpl.op_name == new_tpl.op_name {
            continue;
        }
        if templates_overlap(new_tpl, old_tpl) {
            return Err(SexprError::new(
                "E-WEN-AMBIGUOUS",
                new_tpl.def_span,
                format!(
                    "Rule A1 拒收歧义 `:文式`：算子「{}」(\"{}\") 与已登记算子「{}」(\"{}\") 的文言句式重叠",
                    new_tpl.op_name, new_tpl.raw, old_tpl.op_name, old_tpl.raw
                ),
            )
            .with_op(&new_tpl.op_name, None));
        }
    }
    Ok(())
}

fn templates_overlap(a: &WenTemplate, b: &WenTemplate) -> bool {
    // 1. Identical normalized skeleton.
    if a.structural_skeleton() == b.structural_skeleton() {
        return true;
    }

    let a_lits = a.non_empty_literals();
    let b_lits = b.non_empty_literals();

    // 2. Variadic infix separator collision against any open-leading template using that separator.
    if let Some(sep) = a.variadic_infix_sep() {
        if b.is_open_leading() && b_lits.contains(&sep) {
            return true;
        }
    }
    if let Some(sep) = b.variadic_infix_sep() {
        if a.is_open_leading() && a_lits.contains(&sep) {
            return true;
        }
    }

    // 3. Both open-leading (infix/postfix): sharing first literal or subsequence overlap.
    if a.is_open_leading() && b.is_open_leading() {
        if (!a_lits.is_empty() && !b_lits.is_empty() && a_lits[0] == b_lits[0])
            || is_subsequence(&a_lits, &b_lits)
            || is_subsequence(&b_lits, &a_lits)
        {
            return true;
        }
    }

    // 4. Both prefix-anchored: same or prefix-subsumed leading literal + subsequence of remaining literals.
    if let (Some(la), Some(lb)) = (a.leading_literal(), b.leading_literal()) {
        if la == lb {
            if is_subsequence(&a_lits, &b_lits) || is_subsequence(&b_lits, &a_lits) {
                return true;
            }
        } else if lb.starts_with(la)
            && matches!(a.parts.get(1), Some(WenTemplatePart::Slot { .. }))
            && is_subsequence(&a_lits[1..], &b_lits[1..])
        {
            return true;
        } else if la.starts_with(lb)
            && matches!(b.parts.get(1), Some(WenTemplatePart::Slot { .. }))
            && is_subsequence(&b_lits[1..], &a_lits[1..])
        {
            return true;
        }
    }

    // 5. Prefix-anchored vs open-leading where open-leading literals sit inside prefix literals.
    if a.leading_literal().is_some() && b.is_open_leading() && is_subsequence(&b_lits, &a_lits) {
        return true;
    }
    if b.leading_literal().is_some() && a.is_open_leading() && is_subsequence(&a_lits, &b_lits) {
        return true;
    }

    false
}

fn is_subsequence(small: &[&str], big: &[&str]) -> bool {
    if small.is_empty() {
        return true;
    }
    let mut si = 0usize;
    for b in big {
        if *b == small[si] {
            si += 1;
            if si == small.len() {
                return true;
            }
        }
    }
    false
}

// =========================================================================
// 2. Lossless Classical Chinese Printer (`print_wen_zh`)
// =========================================================================

/// Print pre-expansion S-expression source into lossless fluent Classical Chinese (`文言文`).
///
/// Preserves operator call boundaries (`:文式`), named slots, explicit-vs-implicit
/// binders (`(...)` vs `{...}`), `设` bindings, dual names (`zh|en`), Stratum C
/// directives, and non-elidable `壁`/`态`/`据` metadata.
pub fn print_wen_zh(sexpr_src: &str) -> Result<String, SexprError> {
    print_wen_zh_with_options(sexpr_src, &SexprOptions::default())
}

/// Print pre-expansion S-expression source into Classical Chinese with explicit options.
pub fn print_wen_zh_with_options(
    sexpr_src: &str,
    opts: &SexprOptions,
) -> Result<String, SexprError> {
    let mut env = init_op_env(opts)?;
    let forms = read_sexprs(sexpr_src)?;
    prescan_op_names(&forms, &mut env.known_future_ops);

    let mut blocks: Vec<String> = Vec::new();
    for form in &forms {
        if env.try_register_op(form)? {
            blocks.push(print_op_def(form, &env)?);
            continue;
        }
        blocks.push(print_top_form(form, &env)?);
    }
    Ok(blocks.join("\n\n"))
}

fn print_op_def(sx: &SpannedSexpr, env: &OpEnv) -> Result<String, SexprError> {
    let items = sx.as_list().ok_or_else(|| {
        SexprError::new("E-WEN-PRINT", sx.span, "「算」定义必须是列表")
    })?;
    let sig = items[1].as_list().ok_or_else(|| {
        SexprError::new("E-WEN-PRINT", items[1].span, "「算」签名必须是列表")
    })?;
    let op_name = sig[0].as_atom().unwrap_or("");

    let mut slot_parts = Vec::new();
    let mut i = 1usize;
    while i < sig.len() {
        match &sig[i].node {
            Sexpr::Keyword(kw) => {
                if let Some(next) = sig.get(i + 1).and_then(|x| x.as_atom()) {
                    slot_parts.push(format!(":{kw} {next}"));
                    i += 2;
                } else {
                    slot_parts.push(format!(":{kw}"));
                    i += 1;
                }
            }
            Sexpr::Bracket(inner) => {
                let bn = inner.first().and_then(|x| x.as_atom()).unwrap_or("_");
                slot_parts.push(format!("[{bn}]"));
                i += 1;
            }
            Sexpr::Atom(a) => {
                slot_parts.push(a.clone());
                i += 1;
            }
            _ => {
                slot_parts.push(render_sexpr(&sig[i]));
                i += 1;
            }
        }
    }

    let mut cursor = 2usize;
    let mut wen_tpl_str = String::new();
    while cursor + 1 < items.len() {
        if items[cursor].as_keyword() == Some("文式") {
            if let Some(s) = items[cursor + 1].as_str() {
                wen_tpl_str = format!(" 文式 「{}」", escape_guillemet(s));
            }
            cursor += 2;
        } else {
            break;
        }
    }
    let body = &items[cursor];
    let body_str = print_op_body(body, env)?;
    Ok(format!("算曰 {op_name} ({}){wen_tpl_str} := {body_str}。", slot_parts.join(" ")))
}

fn print_op_body(sx: &SpannedSexpr, env: &OpEnv) -> Result<String, SexprError> {
    if let Some(items) = sx.as_list() {
        if let Some(head) = items.first().and_then(|x| x.as_atom()) {
            if matches!(head, "叠右" | "组") {
                return Ok(format!("${}", render_sexpr(sx)));
            }
            if matches!(head, "型" | "录" | "定" | "律" | "据" | "壁") {
                let d = print_decl(sx, env)?;
                return Ok(String::from(d.trim_end_matches('。')));
            }
            if AUDIT_HEADS.contains(&head) {
                return print_audit_core(head, &items[1..], sx.span, env);
            }
        }
    }
    print_term(sx, env, 0, Prec::Lowest)
}

fn print_top_form(sx: &SpannedSexpr, env: &OpEnv) -> Result<String, SexprError> {
    let Some(items) = sx.as_list() else {
        return Err(SexprError::new("E-WEN-PRINT", sx.span, "顶层表单必须是列表"));
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return Err(SexprError::new("E-WEN-PRINT", sx.span, "顶层表单缺少算子名"));
    };

    if head == "子" {
        return print_unit(items, sx.span, env);
    }
    if AUDIT_HEADS.contains(&head) {
        let body = print_audit_core(head, &items[1..], sx.span, env)?;
        return Ok(format!("{body}。"));
    }
    if let Some(op) = env.ops.get(head) {
        if let Some(tpl) = env.wen_templates.get(head) {
            let rendered = render_op_call_wen(op, tpl, &items[1..], sx.span, env, 0)?;
            return Ok(format!("{rendered}。"));
        }
        return Ok(format!("{}。", print_fallback_op_call(head, &items[1..], env, 0)?));
    }
    if matches!(head, "型" | "录" | "定" | "律" | "据" | "壁") {
        return print_decl(sx, env);
    }
    Err(SexprError::new(
        "E-OP-UNKNOWN-HEAD",
        items[0].span,
        format!("未知顶层算子「{head}」"),
    ))
}

fn print_unit(items: &[SpannedSexpr], span: Span, env: &OpEnv) -> Result<String, SexprError> {
    if items.len() < 2 {
        return Err(SexprError::new("E-OP-ARITY", span, "「子」至少需要单元号 ID"));
    }
    let id = items[1]
        .as_atom()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", items[1].span, "「子」单元号必须是标识符"))?;
    let mut zh = String::from(id);
    let mut en = String::from(id);
    let mut stratum: Option<String> = None;
    let mut imports: Vec<String> = Vec::new();
    let mut i = 2usize;

    while i < items.len() {
        if let Some(kw) = items[i].as_keyword() {
            let val = items.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", items[i].span, format!("「子」选项 `:{kw}` 缺少值"))
            })?;
            match kw {
                "名" => {
                    let raw = val.as_str().or_else(|| val.as_atom()).ok_or_else(|| {
                        SexprError::new("E-OP-PARSE", val.span, "`:名` 必须是字符串或标识符")
                    })?;
                    match raw.split_once('|') {
                        Some((z, e)) if !z.is_empty() && !e.is_empty() => {
                            zh = String::from(z);
                            en = String::from(e);
                        }
                        _ => {
                            zh = String::from(raw);
                            en = String::from(raw);
                        }
                    }
                }
                "格" => {
                    let s = val.as_atom().ok_or_else(|| {
                        SexprError::new("E-OP-PARSE", val.span, "`:格` 后必须是整数")
                    })?;
                    stratum = Some(String::from(s));
                }
                "引" => {
                    let xs = val.as_seq().ok_or_else(|| {
                        SexprError::new("E-OP-PARSE", val.span, "`:引` 后必须是列表")
                    })?;
                    for x in xs {
                        let m = x.as_atom().or_else(|| x.as_str()).ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", x.span, "`:引` 模块名无效")
                        })?;
                        imports.push(String::from(m));
                    }
                }
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        items[i].span,
                        format!("「子」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else {
            break;
        }
    }

    let mut header = format!(
        "篇 {id} 「{}」 「{}」",
        escape_guillemet(&zh),
        escape_guillemet(&en)
    );
    if let Some(g) = stratum {
        header.push_str(&format!(" 格 {g}"));
    }
    if !imports.is_empty() {
        header.push_str(&format!(" 引 {}", imports.join(" ")));
    }
    header.push('。');

    let mut lines = vec![header];
    for decl in &items[i..] {
        lines.push(print_decl(decl, env)?);
    }
    Ok(lines.join("\n"))
}

fn print_decl(sx: &SpannedSexpr, env: &OpEnv) -> Result<String, SexprError> {
    print_decl_with_walls(sx, env, None)
}

fn print_decl_with_walls(
    sx: &SpannedSexpr,
    env: &OpEnv,
    inherited_walls: Option<&str>,
) -> Result<String, SexprError> {
    let Some(items) = sx.as_list() else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "声明必须是列表"));
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return Err(SexprError::new("E-OP-PARSE", sx.span, "声明缺少关键词"));
    };

    // Pre-expansion operator call in declaration position (e.g. `气隔切`, `负动`).
    if let Some(op) = env.ops.get(head) {
        if let Some(tpl) = env.wen_templates.get(head) {
            let rendered = render_op_call_wen(op, tpl, &items[1..], sx.span, env, 0)?;
            return Ok(format!("{rendered}。"));
        }
        return Ok(format!("{}。", print_fallback_op_call(head, &items[1..], env, 0)?));
    }

    match head {
        "壁" => {
            if items.len() < 3 {
                return Err(SexprError::new("E-OP-ARITY", sx.span, "「壁」需要壁名与至少一条声明"));
            }
            let walls = format_wall_list(&items[1])?;
            let mut inner = Vec::new();
            for d in &items[2..] {
                inner.push(format!("  {}", print_decl_with_walls(d, env, Some(&walls))?));
            }
            Ok(format!("壁 ({walls}) {{\n{}\n}}", inner.join("\n")))
        }
        "定" | "律" | "据" => print_def_law_posit(head, &items[1..], sx.span, env, inherited_walls),
        "型" => print_ind(&items[1..], sx.span, env),
        "录" => print_record(&items[1..], sx.span, env),
        other => Err(SexprError::new(
            "E-OP-UNKNOWN-HEAD",
            items[0].span,
            format!("未知声明算子「{other}」"),
        )),
    }
}

fn print_def_law_posit(
    head: &str,
    args: &[SpannedSexpr],
    span: Span,
    env: &OpEnv,
    inherited_walls: Option<&str>,
) -> Result<String, SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, format!("「{head}」缺少名称")));
    }
    let name = args[0]
        .as_atom()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", args[0].span, "声明名必须是标识符"))?;

    let mut reach: Option<&str> = None;
    let mut body_kind: Option<&str> = None;
    let mut walls: Option<String> = None;
    let mut univs: Option<Vec<String>> = None;
    let mut params: Option<String> = None;
    let mut ret_ty: Option<String> = None;

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, format!("选项 `:{kw}` 缺少值"))
            })?;
            match kw {
                "域" => reach = val.as_atom(),
                "态" => body_kind = val.as_atom(),
                "壁" => walls = Some(format_wall_list(val)?),
                "阶" => univs = Some(extract_univ_list(val)?),
                "返" => ret_ty = Some(print_term(val, env, 0, Prec::Lowest)?),
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        args[i].span,
                        format!("「{head}」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else if args[i].as_atom() == Some(":") {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, "`:` 后缺少返回类型")
            })?;
            ret_ty = Some(print_term(val, env, 0, Prec::Lowest)?);
            i += 2;
        } else if ret_ty.is_none() && matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            params = Some(print_binder_list(&args[i], env, 0)?);
            i += 1;
        } else {
            break;
        }
    }

    let ty_s = ret_ty.ok_or_else(|| {
        SexprError::new("E-OP-ARITY", span, format!("「{head} {name}」缺少返回类型"))
    })?;

    // Anti-bleaching: `据` ALWAYS prints as `立据 壁 (...)`, NEVER `律曰`!
    // When nested inside `(壁 ...)`, inherit the enclosing block's walls instead
    // of falling back to `理`; standalone wall-less `据` stays `理` (fail-closed).
    if head == "据" {
        let w_s = walls
            .or_else(|| inherited_walls.map(String::from))
            .unwrap_or_else(|| String::from("理"));
        let mut out = format!("立据 壁 ({w_s}) {name}");
        if reach == Some("内") {
            out.push_str(" 域 内");
        }
        if let Some(us) = univs {
            out.push_str(&format!(" 设阶 {}", us.join(" ")));
        }
        if let Some(ps) = params {
            if !ps.is_empty() {
                out.push(' ');
                out.push_str(&ps);
            }
        }
        out.push_str(&format!(" : {ty_s}。"));
        return Ok(out);
    }

    let body_sx = args.get(i).ok_or_else(|| {
        SexprError::new("E-OP-ARITY", span, format!("「{head} {name}」缺少体表达式"))
    })?;
    let body_s = print_term(body_sx, env, 0, Prec::Lowest)?;

    let kw_head = if head == "律" { "律曰" } else { "定义" };
    let mut out = format!("{kw_head} {name}");
    if reach == Some("内") {
        out.push_str(" 域 内");
    }
    // Preserve non-default `态` metadata.
    let default_state = if head == "律" { "藏" } else { "透" };
    if let Some(st) = body_kind {
        if st != default_state {
            out.push_str(&format!(" 态 {st}"));
        }
    }
    // Anti-bleaching: NEVER omit non-`理` walls!
    if let Some(w_s) = walls {
        if w_s != "理" {
            out.push_str(&format!(" 壁 ({w_s})"));
        }
    }
    if let Some(us) = univs {
        out.push_str(&format!(" 设阶 {}", us.join(" ")));
    }
    if let Some(ps) = params {
        if !ps.is_empty() {
            out.push(' ');
            out.push_str(&ps);
        }
    }
    if head == "律" {
        out.push_str(&format!(" : {ty_s} 证 := {body_s}。"));
    } else {
        out.push_str(&format!(" : {ty_s} := {body_s}。"));
    }
    Ok(out)
}

fn print_ind(args: &[SpannedSexpr], span: Span, env: &OpEnv) -> Result<String, SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, "「型」缺少名称"));
    }
    let name = args[0]
        .as_atom()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", args[0].span, "「型」名必须是标识符"))?;

    let mut reach: Option<&str> = None;
    let mut body_kind: Option<&str> = None;
    let mut rec_name: Option<&str> = None;
    let mut walls: Option<String> = None;
    let mut univs: Option<Vec<String>> = None;
    let mut params: Option<String> = None;
    let mut arity: Option<String> = None;

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, format!("选项 `:{kw}` 缺少值"))
            })?;
            match kw {
                "域" => reach = val.as_atom(),
                "态" => body_kind = val.as_atom(),
                "归" => rec_name = val.as_atom(),
                "壁" => walls = Some(format_wall_list(val)?),
                "阶" => univs = Some(extract_univ_list(val)?),
                "返" => arity = Some(print_term(val, env, 0, Prec::Lowest)?),
                _ => {
                    return Err(SexprError::new(
                        "E-OP-EXTRA-CLAUSE",
                        args[i].span,
                        format!("「型」不认识的选项 `:{kw}`"),
                    ));
                }
            }
            i += 2;
        } else if args[i].as_atom() == Some(":") {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, "`:` 后缺少类型阶")
            })?;
            arity = Some(print_term(val, env, 0, Prec::Lowest)?);
            i += 2;
        } else if arity.is_none() && matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            params = Some(print_binder_list(&args[i], env, 0)?);
            i += 1;
        } else {
            break;
        }
    }

    let mut out = format!("立型 {name}");
    if reach == Some("内") {
        out.push_str(" 域 内");
    }
    if let Some(st) = body_kind {
        if st != "透" {
            out.push_str(&format!(" 态 {st}"));
        }
    }
    if let Some(rn) = rec_name {
        out.push_str(&format!(" 归 {rn}"));
    }
    if let Some(w_s) = walls {
        if w_s != "理" {
            out.push_str(&format!(" 壁 ({w_s})"));
        }
    }
    if let Some(us) = univs {
        out.push_str(&format!(" 设阶 {}", us.join(" ")));
    }
    if let Some(ps) = params {
        if !ps.is_empty() {
            out.push(' ');
            out.push_str(&ps);
        }
    }
    if let Some(ar) = arity {
        out.push_str(&format!(" : {ar}"));
    }

    for c_sx in &args[i..] {
        let citems = c_sx.as_list().ok_or_else(|| {
            SexprError::new("E-OP-PARSE", c_sx.span, "构造子必须是列表")
        })?;
        let cname = citems[0]
            .as_atom()
            .ok_or_else(|| SexprError::new("E-OP-PARSE", citems[0].span, "构造子名无效"))?;
        let mut cline = format!("\n  构 {cname}");
        let mut ci = 1usize;
        while ci < citems.len() {
            if citems[ci].as_atom() == Some(":") || citems[ci].as_keyword() == Some("返") {
                let rv = citems.get(ci + 1).ok_or_else(|| {
                    SexprError::new("E-OP-ARITY", citems[ci].span, "构造子返回型缺失")
                })?;
                let rs = print_term(rv, env, 0, Prec::Lowest)?;
                cline.push_str(&format!(" : {rs}"));
                ci += 2;
            } else if matches!(citems[ci].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
                let fs = print_binder_list(&citems[ci], env, 0)?;
                if !fs.is_empty() {
                    cline.push(' ');
                    cline.push_str(&fs);
                }
                ci += 1;
            } else {
                return Err(SexprError::new("E-OP-EXTRA-CLAUSE", citems[ci].span, "构造子含多余项"));
            }
        }
        out.push_str(&cline);
    }
    out.push('。');
    Ok(out)
}

fn print_record(args: &[SpannedSexpr], span: Span, env: &OpEnv) -> Result<String, SexprError> {
    if args.is_empty() {
        return Err(SexprError::new("E-OP-ARITY", span, "「录」缺少名称"));
    }
    let name = args[0]
        .as_atom()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", args[0].span, "「录」名必须是标识符"))?;

    let mut walls: Option<String> = None;
    let mut univs: Option<Vec<String>> = None;
    let mut params: Option<String> = None;
    let mut sort: Option<String> = None;
    let mut fields: Vec<(String, String)> = Vec::new();

    let mut i = 1usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, format!("「录」选项 `:{kw}` 缺少值"))
            })?;
            match kw {
                "壁" => walls = Some(format_wall_list(val)?),
                "阶" => univs = Some(extract_univ_list(val)?),
                "返" => sort = Some(print_term(val, env, 0, Prec::Lowest)?),
                other => {
                    fields.push((String::from(other), print_term(val, env, 0, Prec::Lowest)?));
                }
            }
            i += 2;
        } else if matches!(args[i].node, Sexpr::List(_) | Sexpr::Bracket(_)) {
            let xs = args[i].as_seq().unwrap();
            if let Some(kw) = xs.first().and_then(|x| x.as_keyword()) {
                let ty_sx = if xs.len() == 2 {
                    &xs[1]
                } else if xs.len() == 3 && xs[1].as_atom() == Some(":") {
                    &xs[2]
                } else {
                    return Err(SexprError::new("E-OP-PARSE", args[i].span, "「录」字段格式无效"));
                };
                fields.push((String::from(kw), print_term(ty_sx, env, 0, Prec::Lowest)?));
            } else {
                params = Some(print_binder_list(&args[i], env, 0)?);
            }
            i += 1;
        } else {
            return Err(SexprError::new("E-OP-EXTRA-CLAUSE", args[i].span, "「录」含多余项"));
        }
    }

    let mut out = format!("录曰 {name}");
    if let Some(w_s) = walls {
        if w_s != "理" {
            out.push_str(&format!(" 壁 ({w_s})"));
        }
    }
    if let Some(us) = univs {
        out.push_str(&format!(" 设阶 {}", us.join(" ")));
    }
    if let Some(ps) = params {
        if !ps.is_empty() {
            out.push(' ');
            out.push_str(&ps);
        }
    }
    if let Some(s) = sort {
        out.push_str(&format!(" : {s}"));
    }
    for (fnm, fty) in fields {
        out.push_str(&format!("\n  项 {fnm} : {fty}"));
    }
    out.push('。');
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Lowest = 0, // Binders / control (`凡`/`函`/`设`/`拆`/`换`/`驻`/`析`/`步证`)
    Arrow = 1,  // `→` (`箭`)
    And = 2,    // `∧` (`且`)
    Mixfix = 3, // Other `:文式` templates
    App = 4,    // Function application
    Atom = 5,   // Primary atom / parenthesized
}

fn print_term(sx: &SpannedSexpr, env: &OpEnv, depth: u32, min_prec: Prec) -> Result<String, SexprError> {
    if depth >= MAX_PARSE_DEPTH {
        return Err(SexprError::new("E-OP-DEPTH", sx.span, "打印嵌套超过上限"));
    }
    let (my_prec, text) = print_term_raw(sx, env, depth)?;
    if my_prec < min_prec {
        Ok(format!("({text})"))
    } else {
        Ok(text)
    }
}

fn print_term_raw(sx: &SpannedSexpr, env: &OpEnv, depth: u32) -> Result<(Prec, String), SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => Ok((Prec::Atom, a.clone())),
        Sexpr::Keyword(kw) => Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            format!("关键字 `:{kw}` 不能直接作为项打印"),
        )),
        Sexpr::Str(s) => Ok((Prec::Atom, format_quoted_str(s))),
        Sexpr::Bracket(xs) => {
            let parts = xs
                .iter()
                .map(|x| print_term(x, env, depth + 1, Prec::Lowest))
                .collect::<Result<Vec<_>, _>>()?;
            Ok((Prec::Atom, format!("成({})", parts.join(", "))))
        }
        Sexpr::Brace(_) => Err(SexprError::new(
            "E-OP-PARSE",
            sx.span,
            "隐式绑定 `{...}` 只能出现在参数表中",
        )),
        Sexpr::List(xs) => {
            if xs.is_empty() {
                return Err(SexprError::new("E-OP-PARSE", sx.span, "空列表不能作为项"));
            }
            if let Some(head) = xs[0].as_atom() {
                // Registered `:文式` operator call!
                if let Some(op) = env.ops.get(head) {
                    if let Some(tpl) = env.wen_templates.get(head) {
                        let rendered = render_op_call_wen(op, tpl, &xs[1..], sx.span, env, depth + 1)?;
                        let prec = match tpl.variadic_infix_sep() {
                            Some("→") => Prec::Arrow,
                            Some("∧") => Prec::And,
                            _ => Prec::Mixfix,
                        };
                        return Ok((prec, rendered));
                    }
                    // Fallback for operators without `:文式` (e.g. `箭二` if called directly).
                    let has_kw = xs[1..].iter().any(|a| a.as_keyword().is_some());
                    if has_kw {
                        return Ok((Prec::Atom, print_fallback_op_call(head, &xs[1..], env, depth + 1)?));
                    }
                }

                match head {
                    "型" | "界" if xs.len() == 2 => {
                        let lv = print_level(&xs[1])?;
                        return Ok((Prec::App, format!("{head} {lv}")));
                    }
                    "@" => {
                        let rest = xs[1..]
                            .iter()
                            .map(|x| match x.as_atom() {
                                Some(a) => Ok(String::from(a)),
                                None => print_level(x),
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        return Ok((Prec::Atom, format!("(@ {})", rest.join(" "))));
                    }
                    "凡" if xs.len() == 3 => {
                        let bs = print_binder_list(&xs[1], env, depth + 1)?;
                        let body = print_term(&xs[2], env, depth + 1, Prec::Lowest)?;
                        return Ok((Prec::Lowest, format!("凡 {bs}, {body}")));
                    }
                    "函" if xs.len() == 3 => {
                        let bs = print_binder_list(&xs[1], env, depth + 1)?;
                        let body = print_term(&xs[2], env, depth + 1, Prec::Lowest)?;
                        return Ok((Prec::Lowest, format!("函 {bs} => {body}")));
                    }
                    "设" if xs.len() == 3 => {
                        let binds = xs[1].as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", xs[1].span, "`设` 绑定列表无效")
                        })?;
                        let mut bstrs = Vec::with_capacity(binds.len());
                        for b in binds {
                            let parts = b.as_seq().ok_or_else(|| {
                                SexprError::new("E-OP-PARSE", b.span, "`设` 单项无效")
                            })?;
                            if parts.len() == 4 && parts[1].as_atom() == Some(":") {
                                let bn = parts[0].as_atom().unwrap_or("_");
                                let bty = print_term(&parts[2], env, depth + 1, Prec::Arrow)?;
                                let bval = print_term(&parts[3], env, depth + 1, Prec::Arrow)?;
                                bstrs.push(format!("{bn} : {bty} := {bval}"));
                            } else if parts.len() == 2 {
                                let bn = parts[0].as_atom().unwrap_or("_");
                                let bval = print_term(&parts[1], env, depth + 1, Prec::Arrow)?;
                                bstrs.push(format!("{bn} := {bval}"));
                            } else {
                                return Err(SexprError::new("E-OP-ARITY", b.span, "`设` 绑定格式无效"));
                            }
                        }
                        let body = print_term(&xs[2], env, depth + 1, Prec::Lowest)?;
                        return Ok((Prec::Lowest, format!("设 {}；{body}", bstrs.join("，"))));
                    }
                    "拆" if xs.len() == 4 => {
                        let scr = print_term(&xs[1], env, depth + 1, Prec::App)?;
                        let bxs = xs[2].as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", xs[2].span, "`拆` 绑名列表无效")
                        })?;
                        let names: Vec<&str> = bxs.iter().filter_map(|b| b.as_atom()).collect();
                        let body = print_term(&xs[3], env, depth + 1, Prec::Lowest)?;
                        return Ok((
                            Prec::Lowest,
                            format!("拆 {scr} 得 ({})；{body}", names.join(", ")),
                        ));
                    }
                    "换" if xs.len() >= 3 => {
                        let eq = print_term(&xs[1], env, depth + 1, Prec::App)?;
                        let mut rev = false;
                        let mut ctx: Option<String> = None;
                        let mut i = 2usize;
                        while i + 1 < xs.len() {
                            if let Some(kw) = xs[i].as_keyword() {
                                match kw {
                                    "向" => rev = xs[i + 1].as_atom() == Some("逆"),
                                    "于" => {
                                        ctx = Some(print_term(&xs[i + 1], env, depth + 1, Prec::App)?);
                                    }
                                    _ => {}
                                }
                                i += 2;
                            } else {
                                break;
                            }
                        }
                        let body = print_term(&xs[i], env, depth + 1, Prec::Lowest)?;
                        let mut out = format!("换 {eq}");
                        if rev {
                            out.push_str(" 逆");
                        }
                        if let Some(c) = ctx {
                            out.push_str(&format!(" 于 {c}"));
                        }
                        out.push_str(&format!(" 得 {body}"));
                        return Ok((Prec::Lowest, out));
                    }
                    "驻" if xs.len() == 3 => {
                        let bparts = xs[1].as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", xs[1].span, "`驻` 绑定格式无效")
                        })?;
                        let bn = bparts[0].as_atom().unwrap_or("_");
                        let bty = print_term(&bparts[2], env, depth + 1, Prec::Lowest)?;
                        let body = print_term(&xs[2], env, depth + 1, Prec::Lowest)?;
                        return Ok((Prec::Lowest, format!("驻 ({bn} : {bty}) => {body}")));
                    }
                    "析" if xs.len() >= 2 => {
                        let scr = print_term(&xs[1], env, depth + 1, Prec::App)?;
                        let mut out = format!("析 {scr}");
                        let mut i = 2usize;
                        if xs.get(i).and_then(|x| x.as_keyword()) == Some("归") {
                            let mot = print_term(&xs[i + 1], env, depth + 1, Prec::App)?;
                            out.push_str(&format!(" 归 {mot}"));
                            i += 2;
                        }
                        for arm in &xs[i..] {
                            let aitems = arm.as_seq().ok_or_else(|| {
                                SexprError::new("E-OP-PARSE", arm.span, "`析` 分支格式无效")
                            })?;
                            let ctor = aitems[0].as_atom().unwrap_or("_");
                            let binders: Vec<&str> = aitems[1]
                                .as_seq()
                                .map(|b| b.iter().filter_map(|x| x.as_atom()).collect())
                                .unwrap_or_default();
                            let body_idx = if aitems.len() == 4 && aitems[2].as_atom() == Some("=>") {
                                3
                            } else {
                                2
                            };
                            let abody = print_term(&aitems[body_idx], env, depth + 1, Prec::Lowest)?;
                            out.push_str(&format!(" | {ctor} ({}) => {abody}", binders.join(" ")));
                        }
                        out.push_str(" 止");
                        return Ok((Prec::Lowest, out));
                    }
                    "步证" if xs.len() >= 3 => {
                        let start = print_term(&xs[1], env, depth + 1, Prec::App)?;
                        let mut out = format!("步证 {start}");
                        for st in &xs[2..] {
                            let sxs = st.as_list().ok_or_else(|| {
                                SexprError::new("E-OP-PARSE", st.span, "`步证` 步骤格式无效")
                            })?;
                            let rhs = print_term(&sxs[1], env, depth + 1, Prec::App)?;
                            out.push_str(&format!(" = {rhs}"));
                            if sxs.len() == 4 && sxs[2].as_keyword() == Some("由") {
                                let pf = print_term(&sxs[3], env, depth + 1, Prec::App)?;
                                out.push_str(&format!(" 由 {pf}"));
                            }
                        }
                        out.push_str(" 止");
                        return Ok((Prec::Lowest, out));
                    }
                    "成" => {
                        let parts = xs[1..]
                            .iter()
                            .map(|x| print_term(x, env, depth + 1, Prec::Lowest))
                            .collect::<Result<Vec<_>, _>>()?;
                        return Ok((Prec::Atom, format!("成({})", parts.join(", "))));
                    }
                    "省型" | "省境" if xs.len() == 2 => {
                        let inner = print_term(&xs[1], env, depth + 1, Prec::Lowest)?;
                        return Ok((Prec::Atom, format!("{head}({inner})")));
                    }
                    _ => {}
                }
            }

            // Ordinary function application `(head arg1 arg2 ...)`
            let head_s = print_term(&xs[0], env, depth + 1, Prec::Atom)?;
            if xs.len() == 1 {
                return Ok((Prec::Atom, head_s));
            }
            let mut parts = vec![head_s];
            for arg in &xs[1..] {
                parts.push(print_term(arg, env, depth + 1, Prec::Atom)?);
            }
            Ok((Prec::App, parts.join(" ")))
        }
    }
}

fn print_level(sx: &SpannedSexpr) -> Result<String, SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => Ok(a.clone()),
        Sexpr::List(xs) if xs.len() == 2 && xs[0].as_atom() == Some("升") => {
            Ok(format!("(升 {})", print_level(&xs[1])?))
        }
        Sexpr::List(xs) if xs.len() == 3 && xs[0].as_atom() == Some("大") => {
            Ok(format!("(大 {} {})", print_level(&xs[1])?, print_level(&xs[2])?))
        }
        _ => Err(SexprError::new("E-OP-PARSE", sx.span, "宇宙阶表达式无效")),
    }
}

fn print_binder_list(sx: &SpannedSexpr, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let items = sx
        .as_seq()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", sx.span, "参数表必须是列表"))?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let (is_imp, inner) = match &item.node {
            Sexpr::Bracket(p) | Sexpr::List(p) => (false, p.as_slice()),
            Sexpr::Brace(p) => (true, p.as_slice()),
            _ => {
                return Err(SexprError::new("E-OP-PARSE", item.span, "参数项格式无效"));
            }
        };
        let colon = inner
            .iter()
            .position(|x| x.as_atom() == Some(":"))
            .ok_or_else(|| SexprError::new("E-OP-PARSE", item.span, "参数项缺少 `:`"))?;
        let names: Vec<&str> = inner[..colon].iter().filter_map(|x| x.as_atom()).collect();
        let ty = print_term(&inner[colon + 1], env, depth + 1, Prec::Lowest)?;
        if is_imp {
            out.push(format!("{{{} : {ty}}}", names.join(" ")));
        } else {
            out.push(format!("({} : {ty})", names.join(" ")));
        }
    }
    Ok(out.join(" "))
}

fn render_op_call_wen(
    op: &OpDef,
    tpl: &WenTemplate,
    args: &[SpannedSexpr],
    call_span: Span,
    env: &OpEnv,
    depth: u32,
) -> Result<String, SexprError> {
    // Bind args to slot indices identically to `expand::bind_call_args`.
    let mut kw_to_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut pos_indices: Vec<usize> = Vec::new();
    let mut var_idx: Option<usize> = None;

    for (idx, s) in op.slots.iter().enumerate() {
        let (key, _) = split_slot_key_var(&s.name);
        match s.kind {
            OpSlotKind::Keyword => {
                kw_to_idx.insert(key, idx);
            }
            OpSlotKind::Positional | OpSlotKind::Binder => pos_indices.push(idx),
            OpSlotKind::Variadic => var_idx = Some(idx),
        }
    }

    let mut single_vals: BTreeMap<usize, &SpannedSexpr> = BTreeMap::new();
    let mut many_vals: Vec<&SpannedSexpr> = Vec::new();
    let mut i = 0usize;
    let mut pos_cursor = 0usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let Some(&slot_idx) = kw_to_idx.get(kw) else {
                return Err(SexprError::new(
                    "E-OP-UNKNOWN-SLOT",
                    args[i].span,
                    format!("算子「{}」没有具名槽位「:{kw}」", op.name),
                )
                .with_op(&op.name, Some(String::from(kw))));
            };
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
                    .with_op(&op.name, Some(String::from(kw)))
            })?;
            single_vals.insert(slot_idx, val);
            i += 2;
        } else if pos_cursor < pos_indices.len() {
            single_vals.insert(pos_indices[pos_cursor], &args[i]);
            pos_cursor += 1;
            i += 1;
        } else if var_idx.is_some() {
            many_vals.push(&args[i]);
            i += 1;
        } else {
            return Err(SexprError::new(
                "E-OP-EXTRA-CLAUSE",
                args[i].span,
                format!("算子「{}」收到多余参数", op.name),
            )
            .with_op(&op.name, None));
        }
    }

    // Pure variadic infix rendering (`箭` / `且` / user variadic infix).
    if let Some(sep) = tpl.variadic_infix_sep() {
        if many_vals.len() < 2 {
            return Err(SexprError::new(
                "E-OP-ARITY",
                call_span,
                format!("变长算子「{}」至少需要 2 个参数", op.name),
            )
            .with_op(&op.name, None));
        }
        let child_min_prec = match sep {
            "→" => Prec::And,
            "∧" => Prec::Mixfix,
            _ => Prec::App,
        };
        let rendered: Vec<String> = many_vals
            .iter()
            .map(|e| print_term(e, env, depth + 1, child_min_prec))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(rendered.join(&format!(" {sep} ")));
    }

    // General alternating literal + slot template rendering.
    let mut out = String::new();
    for (p_idx, part) in tpl.parts.iter().enumerate() {
        let next_is_slot = matches!(tpl.parts.get(p_idx + 1), Some(WenTemplatePart::Slot { .. }));
        match part {
            WenTemplatePart::Literal(lit) => {
                push_with_spacing(&mut out, lit);
            }
            WenTemplatePart::Slot {
                slot_key,
                slot_index,
                kind,
                separator,
            } => {
                if *kind == OpSlotKind::Variadic {
                    let sep = separator.as_deref().unwrap_or(", ");
                    let rendered: Vec<String> = many_vals
                        .iter()
                        .map(|e| {
                            if op.is_audit {
                                print_audit_slot_expr(e, env, depth + 1)
                            } else {
                                print_term(e, env, depth + 1, Prec::App)
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    push_with_spacing(&mut out, &rendered.join(&format!(" {sep} ")));
                } else {
                    let val = single_vals.get(slot_index).ok_or_else(|| {
                        SexprError::new(
                            "E-OP-ARITY",
                            call_span,
                            format!("算子「{}」缺少槽位「{}」", op.name, slot_key),
                        )
                        .with_op(&op.name, Some(slot_key.clone()))
                    })?;
                    let rendered = if op.is_audit || is_audit_expr(val, env) {
                        print_audit_slot_expr(val, env, depth + 1)?
                    } else if next_is_slot {
                        print_term(val, env, depth + 1, Prec::Atom)?
                    } else {
                        print_term(val, env, depth + 1, Prec::App)?
                    };
                    push_with_spacing(&mut out, &rendered);
                }
            }
        }
    }
    Ok(out)
}

fn is_audit_expr(sx: &SpannedSexpr, env: &OpEnv) -> bool {
    let Some(items) = sx.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return false;
    };
    if AUDIT_HEADS.contains(&head) {
        return true;
    }
    if let Some(op) = env.ops.get(head) {
        if op.is_audit {
            return true;
        }
    }
    items[1..].iter().any(|a| is_audit_expr(a, env))
}

fn print_audit_slot_expr(sx: &SpannedSexpr, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    if let Some(items) = sx.as_list() {
        if let Some(head) = items.first().and_then(|x| x.as_atom()) {
            if AUDIT_HEADS.contains(&head) {
                return print_audit_core(head, &items[1..], sx.span, env);
            }
            if let Some(op) = env.ops.get(head) {
                if let Some(tpl) = env.wen_templates.get(head) {
                    return render_op_call_wen(op, tpl, &items[1..], sx.span, env, depth + 1);
                }
            }
        }
    }
    print_term(sx, env, depth + 1, Prec::App)
}

fn print_fallback_op_call(
    head: &str,
    args: &[SpannedSexpr],
    env: &OpEnv,
    depth: u32,
) -> Result<String, SexprError> {
    let mut parts = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        if let Some(kw) = args[i].as_keyword() {
            let val = args.get(i + 1).ok_or_else(|| {
                SexprError::new("E-OP-ARITY", args[i].span, format!("`:{kw}` 缺少值"))
            })?;
            let vs = print_term(val, env, depth + 1, Prec::Lowest)?;
            parts.push(format!(":{kw} {vs}"));
            i += 2;
        } else {
            parts.push(print_term(&args[i], env, depth + 1, Prec::Lowest)?);
            i += 1;
        }
    }
    Ok(format!("{head}({})", parts.join(", ")))
}

fn push_with_spacing(out: &mut String, piece: &str) {
    if piece.is_empty() {
        return;
    }
    if let (Some(prev), Some(next)) = (out.chars().last(), piece.chars().next()) {
        if needs_space_between(prev, next) {
            out.push(' ');
        }
    }
    out.push_str(piece);
}

fn needs_space_between(prev: char, next: char) -> bool {
    (is_word_char(prev) && (is_word_char(next) || matches!(next, '(' | '{' | '[' | '"')))
        || (matches!(prev, ')' | '}' | ']' | '"') && is_word_char(next))
}

fn print_audit_core(
    head: &str,
    args: &[SpannedSexpr],
    span: Span,
    _env: &OpEnv,
) -> Result<String, SexprError> {
    match head {
        "境" => {
            let mut parts = vec![String::from("境曰")];
            let mut i = 0usize;
            while i + 1 < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「境」参数必须为关键字")
                })?;
                let val = &args[i + 1];
                match kw {
                    "律" => parts.push(format!("律 {}", format_atom_or_str(val)?)),
                    "述境" => parts.push(format!("述境 ({})", format_atom_list(val)?)),
                    "述壁" => parts.push(format!("述壁 ({})", format_wall_list(val)?)),
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-UNKNOWN-SLOT",
                            args[i].span,
                            format!("「境」无槽位 `:{kw}`"),
                        ));
                    }
                }
                i += 2;
            }
            Ok(parts.join(" "))
        }
        "移" => {
            let mut parts = vec![String::from("移曰")];
            let mut i = 0usize;
            while i + 1 < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「移」参数必须为关键字")
                })?;
                let val = &args[i + 1];
                match kw {
                    "律" | "删" | "反例" | "展内" => {
                        parts.push(format!("{kw} {}", format_atom_or_str(val)?));
                    }
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-UNKNOWN-SLOT",
                            args[i].span,
                            format!("「移」无槽位 `:{kw}`"),
                        ));
                    }
                }
                i += 2;
            }
            Ok(parts.join(" "))
        }
        "接" => {
            if args.len() != 2 || args[0].as_keyword() != Some("步") {
                return Err(SexprError::new("E-OP-ARITY", span, "「接」需要 `:步 [...]`"));
            }
            let xs = args[1]
                .as_seq()
                .ok_or_else(|| SexprError::new("E-OP-PARSE", args[1].span, "`:步` 必须是列表"))?;
            let mut steps = Vec::new();
            for st in xs {
                let sxs = st
                    .as_list()
                    .ok_or_else(|| SexprError::new("E-OP-PARSE", st.span, "步骤必须是列表"))?;
                let id = format_atom_or_str(&sxs[1])?;
                let mut sp = vec![format!("步 {id}")];
                let mut si = 2usize;
                while si + 1 < sxs.len() {
                    let kw = sxs[si].as_keyword().unwrap_or("");
                    sp.push(format!("{kw} ({})", format_atom_list(&sxs[si + 1])?));
                    si += 2;
                }
                steps.push(sp.join(" "));
            }
            Ok(format!("接曰 {}", steps.join("，")))
        }
        "涡" => {
            let mut parts = vec![String::from("涡曰")];
            let mut i = 0usize;
            while i + 1 < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「涡」参数必须为关键字")
                })?;
                let val = &args[i + 1];
                match kw {
                    "源" => parts.push(format!("源 ({})", format_atom_list(val)?)),
                    "边" => {
                        let xs = val.as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", val.span, "`:边` 必须是列表")
                        })?;
                        let mut edges = Vec::new();
                        for pair in xs {
                            let pxs = pair.as_seq().ok_or_else(|| {
                                SexprError::new("E-OP-PARSE", pair.span, "边项必须是 [u v]")
                            })?;
                            edges.push(format!(
                                "{} -> {}",
                                format_atom_or_str(&pxs[0])?,
                                format_atom_or_str(&pxs[1])?
                            ));
                        }
                        parts.push(format!("边 ({})", edges.join(", ")));
                    }
                    "锚" => parts.push(format!("锚 {}", format_atom_or_str(val)?)),
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-UNKNOWN-SLOT",
                            args[i].span,
                            format!("「涡」无槽位 `:{kw}`"),
                        ));
                    }
                }
                i += 2;
            }
            Ok(parts.join(" "))
        }
        "纤" => {
            let mut parts = vec![String::from("纤曰")];
            let mut i = 0usize;
            while i + 1 < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「纤」参数必须为关键字")
                })?;
                let val = &args[i + 1];
                match kw {
                    "命" | "境长" | "正证" | "反证" => {
                        parts.push(format!("{kw} {}", format_atom_or_str(val)?));
                    }
                    "验表" => {
                        let xs = val.as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", val.span, "`:验表` 必须是列表")
                        })?;
                        let mut ws = Vec::new();
                        for w in xs {
                            ws.push(print_world_wen(w)?);
                        }
                        parts.push(format!("验表 ({})", ws.join("，")));
                    }
                    "期限" => {
                        let xs = val.as_list().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", val.span, "`:期限` 必须是列表")
                        })?;
                        let mut dp = Vec::new();
                        let mut di = 1usize;
                        while di + 1 < xs.len() {
                            let dkw = xs[di].as_keyword().unwrap_or("");
                            dp.push(format!("{dkw} {}", format_atom_or_str(&xs[di + 1])?));
                            di += 2;
                        }
                        parts.push(format!("期限 ({})", dp.join(" ")));
                    }
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-UNKNOWN-SLOT",
                            args[i].span,
                            format!("「纤」无槽位 `:{kw}`"),
                        ));
                    }
                }
                i += 2;
            }
            Ok(parts.join(" "))
        }
        "择" => {
            let mut parts = vec![String::from("择曰")];
            let mut i = 0usize;
            while i + 1 < args.len() {
                let kw = args[i].as_keyword().ok_or_else(|| {
                    SexprError::new("E-OP-PARSE", args[i].span, "「择」参数必须为关键字")
                })?;
                let val = &args[i + 1];
                match kw {
                    "候" => {
                        let xs = val.as_seq().ok_or_else(|| {
                            SexprError::new("E-OP-PARSE", val.span, "`:候` 必须是列表")
                        })?;
                        let mut cs = Vec::new();
                        for c in xs {
                            let cxs = c.as_list().ok_or_else(|| {
                                SexprError::new("E-OP-PARSE", c.span, "候选项必须是列表")
                            })?;
                            let cid = format_atom_or_str(&cxs[1])?;
                            let mut cp = vec![cid];
                            let mut ci = 2usize;
                            while ci + 1 < cxs.len() {
                                let ckw = cxs[ci].as_keyword().unwrap_or("");
                                if ckw == "壁" {
                                    cp.push(format!("壁 {}", format_wall_list(&cxs[ci + 1])?));
                                } else {
                                    cp.push(format!("{ckw} {}", format_atom_or_str(&cxs[ci + 1])?));
                                }
                                ci += 2;
                            }
                            cs.push(cp.join(" "));
                        }
                        parts.push(format!("候 ({})", cs.join("，")));
                    }
                    "愿" => {
                        let sxs = val.as_list().ok_or_else(|| {
                            SexprError::new("E-OP-YUAN-REQUIRED", val.span, "`:愿` 必须是列表")
                        })?;
                        let mut sp = vec![String::from("立据")];
                        let mut si = 1usize;
                        while si + 1 < sxs.len() {
                            let skw = sxs[si].as_keyword().unwrap_or("");
                            if skw == "壁" {
                                sp.push(format!("壁 {}", format_wall_list(&sxs[si + 1])?));
                            } else {
                                sp.push(format!("{skw} {}", format_atom_or_str(&sxs[si + 1])?));
                            }
                            si += 2;
                        }
                        parts.push(format!("愿 ({})", sp.join(" ")));
                    }
                    "悬" => {
                        parts.push(format!("悬 {}", format_atom_or_str(val)?));
                    }
                    _ => {
                        return Err(SexprError::new(
                            "E-OP-UNKNOWN-SLOT",
                            args[i].span,
                            format!("「择」无槽位 `:{kw}`"),
                        ));
                    }
                }
                i += 2;
            }
            Ok(parts.join(" "))
        }
        other => Err(SexprError::new(
            "E-OP-UNKNOWN-HEAD",
            span,
            format!("未知懂审指令「{other}」"),
        )),
    }
}

fn print_world_wen(sx: &SpannedSexpr) -> Result<String, SexprError> {
    let xs = sx
        .as_list()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", sx.span, "世界项必须是列表"))?;
    let id = format_atom_or_str(&xs[1])?;
    let mut parts = vec![format!("世 {id}")];
    let mut i = 2usize;
    while i + 1 < xs.len() {
        let kw = xs[i].as_keyword().unwrap_or("");
        let val = &xs[i + 1];
        match kw {
            "观" => parts.push(format!("观 ({})", format_atom_list(val)?)),
            "征" => {
                if let Sexpr::Brace(fxs) = &val.node {
                    let mut pairs = Vec::new();
                    let mut fi = 0usize;
                    while fi + 1 < fxs.len() {
                        if let Some(fk) = fxs[fi].as_keyword() {
                            pairs.push(format!("{fk}: {}", format_atom_or_str(&fxs[fi + 1])?));
                        }
                        fi += 2;
                    }
                    parts.push(format!("征 {{{}}}", pairs.join(", ")));
                } else {
                    return Err(SexprError::new("E-OP-PARSE", val.span, "`:征` 必须是 {:k v}"));
                }
            }
            "安" => parts.push(format!("安 {}", format_atom_or_str(val)?)),
            _ => {}
        }
        i += 2;
    }
    Ok(parts.join(" "))
}

fn format_wall_list(sx: &SpannedSexpr) -> Result<String, SexprError> {
    if let Some(a) = sx.as_atom() {
        return Ok(String::from(a));
    }
    if let Some(xs) = sx.as_seq() {
        let ws: Vec<&str> = xs.iter().filter_map(|x| x.as_atom()).collect();
        return Ok(ws.join(" "));
    }
    Err(SexprError::new("E-OP-PARSE", sx.span, "壁格式无效"))
}

fn extract_univ_list(sx: &SpannedSexpr) -> Result<Vec<String>, SexprError> {
    if let Some(a) = sx.as_atom() {
        return Ok(vec![String::from(a)]);
    }
    if let Some(xs) = sx.as_seq() {
        return Ok(xs
            .iter()
            .filter_map(|x| x.as_atom().map(String::from))
            .collect());
    }
    Err(SexprError::new("E-OP-PARSE", sx.span, "`:阶` 格式无效"))
}

fn format_atom_or_str(sx: &SpannedSexpr) -> Result<String, SexprError> {
    match &sx.node {
        Sexpr::Atom(a) => Ok(a.clone()),
        Sexpr::Str(s) => Ok(format_quoted_str(s)),
        _ => Err(SexprError::new("E-OP-PARSE", sx.span, "期望标识符或字符串")),
    }
}

fn format_atom_list(sx: &SpannedSexpr) -> Result<String, SexprError> {
    let xs = sx
        .as_seq()
        .ok_or_else(|| SexprError::new("E-OP-PARSE", sx.span, "期望列表"))?;
    let items = xs
        .iter()
        .map(format_atom_or_str)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(items.join(", "))
}

fn format_quoted_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn escape_guillemet(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '」' => out.push_str("\\」"),
            c => out.push(c),
        }
    }
    out
}

// =========================================================================
// 3. Lossless Classical Chinese Parser (`parse_wen_zh` & `compile_wen_zh`)
// =========================================================================

/// Parse Classical Chinese (`文言文`) source into canonical pre-expansion S-expressions.
///
/// Enforces `:文式` bijectivity (`E-WEN-SLOT-MISSING` / `E-WEN-SLOT-UNKNOWN`) and
/// Rule A1 ambiguity refusal (`E-WEN-AMBIGUOUS`).
pub fn parse_wen_zh(wen_src: &str) -> Result<String, SexprError> {
    parse_wen_zh_with_options(wen_src, &SexprOptions::default())
}

/// Parse Classical Chinese source into canonical S-expressions with explicit options.
pub fn parse_wen_zh_with_options(
    wen_src: &str,
    opts: &SexprOptions,
) -> Result<String, SexprError> {
    let mut env = init_op_env(opts)?;
    let sentences = split_top_sentences(wen_src)?;

    struct OpenUnit {
        header: String,
        decls: Vec<String>,
    }

    let mut out_forms: Vec<String> = Vec::new();
    let mut open_unit: Option<OpenUnit> = None;

    let flush_unit = |unit_opt: &mut Option<OpenUnit>, out: &mut Vec<String>| {
        if let Some(u) = unit_opt.take() {
            if u.decls.is_empty() {
                out.push(format!("({})", u.header));
            } else {
                let mut s = format!("({}", u.header);
                for d in u.decls {
                    s.push_str("\n  ");
                    s.push_str(&d);
                }
                s.push(')');
                out.push(s);
            }
        }
    };

    for (span, raw_stmt) in sentences {
        let stmt = raw_stmt.trim();
        if stmt.is_empty() {
            continue;
        }

        // 1. `算曰` operator definition (top-level; registers into `env` immediately).
        if let Some(rest) = strip_leading_kw(stmt, "算曰") {
            flush_unit(&mut open_unit, &mut out_forms);
            let op_sexpr = parse_wen_op_def(rest, span, &env)?;
            // Register into `env` so subsequent forms can use its `:文式` and Rule A1 is enforced!
            let parsed = read_sexprs(&op_sexpr)?;
            if let Some(f) = parsed.first() {
                prescan_op_names(&parsed, &mut env.known_future_ops);
                env.try_register_op(f)?;
            }
            out_forms.push(op_sexpr);
            continue;
        }

        // 2. `篇` unit header.
        if let Some(rest) = strip_leading_kw(stmt, "篇") {
            flush_unit(&mut open_unit, &mut out_forms);
            let header = parse_wen_unit_header(rest, span)?;
            open_unit = Some(OpenUnit { header, decls: Vec::new() });
            continue;
        }

        // 3. Stratum C top-level audit directives (`境曰`/`移曰`/`接曰`/`涡曰`/`纤曰`/`择曰`).
        if let Some(audit_sexpr) = try_parse_wen_audit(stmt, span)? {
            flush_unit(&mut open_unit, &mut out_forms);
            out_forms.push(audit_sexpr);
            continue;
        }

        // 4. Core declarations (`立型`/`录曰`/`定义`/`律曰`/`立据`/`壁 (...) { ... }`).
        if let Some(decl_sexpr) = try_parse_wen_decl(stmt, span, &env)? {
            if let Some(ref mut u) = open_unit {
                u.decls.push(decl_sexpr);
            } else {
                out_forms.push(decl_sexpr);
            }
            continue;
        }

        // 5. Top-level or unit-level `:文式` template call (e.g. `气隔切`, `负动`, `闭环审`).
        if let Some((op_name, call_sexpr, has_audit_arg)) =
            try_match_template_call(stmt, span, &env, 0, MatchMode::TopOrDecl)?
        {
            let is_audit = has_audit_arg || env.ops.get(&op_name).is_some_and(|o| o.is_audit);
            if is_audit {
                flush_unit(&mut open_unit, &mut out_forms);
                out_forms.push(call_sexpr);
            } else if let Some(ref mut u) = open_unit {
                u.decls.push(call_sexpr);
            } else {
                out_forms.push(call_sexpr);
            }
            continue;
        }

        // 6. Fallback operator call `op(:k v, ...)` without `:文式`.
        if let Some((op_name, call_sexpr)) = try_parse_fallback_op_call(stmt, span, &env, 0)? {
            let is_audit = env.ops.get(&op_name).is_some_and(|o| o.is_audit);
            if is_audit {
                flush_unit(&mut open_unit, &mut out_forms);
                out_forms.push(call_sexpr);
            } else if let Some(ref mut u) = open_unit {
                u.decls.push(call_sexpr);
            } else {
                out_forms.push(call_sexpr);
            }
            continue;
        }

        return Err(SexprError::new(
            "E-WEN-PARSE",
            span,
            format!("无法识别的文言顶层语句：{}", preview_snippet(stmt)),
        ));
    }

    flush_unit(&mut open_unit, &mut out_forms);
    Ok(out_forms.join("\n\n"))
}

/// Compile Classical Chinese (`文言文`) source through the SINGLE shared `compile_sexpr`
/// pipeline (`GeneralSession` -> `Store<Xing, WenLiLaw>`, zero second elaborator).
pub fn compile_wen_zh(wen_src: &str) -> Result<SexprCompileResult, SexprError> {
    let canonical_sexpr = parse_wen_zh(wen_src)?;
    compile_sexpr(&canonical_sexpr)
}

/// Compile Classical Chinese source with explicit [`SexprOptions`].
pub fn compile_wen_zh_with_options(
    wen_src: &str,
    opts: &SexprOptions,
) -> Result<SexprCompileResult, SexprError> {
    let canonical_sexpr = parse_wen_zh_with_options(wen_src, opts)?;
    compile_sexpr_with_options(&canonical_sexpr, opts)
}

// -------------------------------------------------------------------------
// Top-level sentence splitter (handles `//`, `;;`, `"..."`, `「...」`, nesting, `壁 (...) { ... }`)
// -------------------------------------------------------------------------

fn split_top_sentences(src: &str) -> Result<Vec<(Span, String)>, SexprError> {
    let mut out: Vec<(Span, String)> = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut cur = String::new();
    let mut stmt_start: Option<usize> = None;
    let mut paren_depth: i32 = 0;
    let mut brace_depth: i32 = 0;
    let mut bracket_depth: i32 = 0;

    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap();
        let ch_len = ch.len_utf8();

        // Line comments `// ...` or `;; ...`
        if (ch == '/' && src[i..].starts_with("//")) || (ch == ';' && src[i..].starts_with(";;")) {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // String literal `"..."`
        if ch == '"' {
            if stmt_start.is_none() {
                stmt_start = Some(i);
            }
            cur.push(ch);
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                cur.push(c);
                i += c.len_utf8();
                if c == '\\' && i < bytes.len() {
                    let e = src[i..].chars().next().unwrap();
                    cur.push(e);
                    i += e.len_utf8();
                    continue;
                }
                if c == '"' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(SexprError::new(
                    "E-WEN-PARSE",
                    Span { start: i, end: bytes.len(), origin: None },
                    "字符串字面量未闭合",
                ));
            }
            continue;
        }

        // Guillemet literal `「...」`
        if ch == '「' {
            if stmt_start.is_none() {
                stmt_start = Some(i);
            }
            cur.push(ch);
            i += ch_len;
            let mut closed = false;
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                cur.push(c);
                i += c.len_utf8();
                if c == '\\' && i < bytes.len() {
                    let e = src[i..].chars().next().unwrap();
                    cur.push(e);
                    i += e.len_utf8();
                    continue;
                }
                if c == '」' {
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(SexprError::new(
                    "E-WEN-PARSE",
                    Span { start: i, end: bytes.len(), origin: None },
                    "引号「...」未闭合",
                ));
            }
            continue;
        }

        match ch {
            '(' => paren_depth += 1,
            ')' => paren_depth -= 1,
            '[' => bracket_depth += 1,
            ']' => bracket_depth -= 1,
            '{' => brace_depth += 1,
            '}' => {
                brace_depth -= 1;
                if paren_depth == 0
                    && bracket_depth == 0
                    && brace_depth == 0
                    && cur.trim_start().starts_with("壁")
                {
                    cur.push(ch);
                    let start = stmt_start.unwrap_or(i);
                    out.push((Span { start, end: i + ch_len, origin: None }, cur.clone()));
                    cur.clear();
                    stmt_start = None;
                    i += ch_len;
                    continue;
                }
            }
            '。' if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => {
                let trimmed = cur.trim();
                if !trimmed.is_empty() {
                    let start = stmt_start.unwrap_or(i);
                    out.push((Span { start, end: i + ch_len, origin: None }, String::from(trimmed)));
                }
                cur.clear();
                stmt_start = None;
                i += ch_len;
                continue;
            }
            _ => {}
        }

        if paren_depth < 0 || bracket_depth < 0 || brace_depth < 0 {
            return Err(SexprError::new(
                "E-WEN-PARSE",
                Span { start: i, end: i + ch_len, origin: None },
                format!("多余的闭合括号 `{ch}`"),
            ));
        }

        if !ch.is_whitespace() && stmt_start.is_none() {
            stmt_start = Some(i);
        }
        if stmt_start.is_some() {
            cur.push(ch);
        }
        i += ch_len;
    }

    if paren_depth != 0 || bracket_depth != 0 || brace_depth != 0 {
        return Err(SexprError::new(
            "E-WEN-PARSE",
            Span { start: stmt_start.unwrap_or(0), end: bytes.len(), origin: None },
            "括号未闭合",
        ));
    }

    let tail = cur.trim();
    if !tail.is_empty() {
        let start = stmt_start.unwrap_or(0);
        out.push((Span { start, end: bytes.len(), origin: None }, String::from(tail)));
    }

    Ok(out)
}

// -------------------------------------------------------------------------
// Operator definition (`算曰`) & Unit header (`篇`) parsers
// -------------------------------------------------------------------------

fn parse_wen_op_def(rest: &str, span: Span, env: &OpEnv) -> Result<String, SexprError> {
    let Some(def_pos) = find_top_level_str(rest, ":=") else {
        return Err(SexprError::new("E-WEN-PARSE", span, "「算曰」缺少 `:=` 展开体"));
    };
    let lhs = rest[..def_pos].trim();
    let rhs = rest[def_pos + 2..].trim();

    let (op_name, after_name) = take_first_word(lhs).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「算曰」缺少算子名")
    })?;
    let after_name = after_name.trim();
    let (slots_raw, after_slots) = take_delimited(after_name, '(', ')').ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「算曰」缺少槽位列表 `(...)`")
    })?;

    let after_slots = after_slots.trim();
    let wen_clause = if let Some(tpl_rest) = strip_leading_kw(after_slots, "文式") {
        let tpl_rest = tpl_rest.trim();
        let (tpl_str, rem) = if tpl_rest.starts_with('「') {
            take_guillemet(tpl_rest, span)?
        } else if tpl_rest.starts_with('"') {
            take_quoted_str(tpl_rest, span)?
        } else {
            return Err(SexprError::new("E-WEN-PARSE", span, "`文式` 后必须是「...」或 \"...\""));
        };
        if !rem.trim().is_empty() {
            return Err(SexprError::new("E-WEN-PARSE", span, "「算曰」文式后存在多余内容"));
        }
        format!(" :文式 {}", format_quoted_str(&tpl_str))
    } else if after_slots.is_empty() {
        String::new()
    } else {
        return Err(SexprError::new("E-WEN-PARSE", span, "「算曰」签名后存在不认识的选项"));
    };

    let body_sexpr = if let Some(raw_sx) = rhs.strip_prefix('$') {
        String::from(raw_sx.trim())
    } else if let Some(d) = try_parse_wen_decl(rhs, span, env)? {
        d
    } else if let Some(a) = try_parse_wen_audit(rhs, span)? {
        a
    } else {
        parse_wen_term(rhs, span, env, 0)?
    };

    Ok(format!("(算 ({op_name} {slots_raw}){wen_clause} {body_sexpr})"))
}

fn parse_wen_unit_header(rest: &str, span: Span) -> Result<String, SexprError> {
    let (id, mut cur) = take_first_word(rest).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「篇」缺少单元号 ID")
    })?;
    cur = cur.trim();
    let (zh, rem1) = take_guillemet(cur, span)?;
    cur = rem1.trim();
    let (en, rem2) = if cur.starts_with('「') {
        take_guillemet(cur, span)?
    } else {
        (zh.clone(), cur)
    };
    cur = rem2.trim();

    let mut out = format!("子 {id} :名 {}", format_quoted_str(&format!("{zh}|{en}")));
    while !cur.is_empty() {
        if let Some(after_g) = strip_leading_kw(cur, "格") {
            let (n, rem) = take_first_word(after_g).ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`格` 后缺少整数")
            })?;
            out.push_str(&format!(" :格 {n}"));
            cur = rem.trim();
        } else if let Some(after_imp) = strip_leading_kw(cur, "引") {
            let mods: Vec<&str> = after_imp
                .split(|c: char| c.is_whitespace() || c == ',' || c == '，')
                .filter(|s| !s.is_empty())
                .collect();
            if mods.is_empty() {
                return Err(SexprError::new("E-WEN-PARSE", span, "`引` 后缺少模块名"));
            }
            out.push_str(&format!(" :引 ({})", mods.join(" ")));
            break;
        } else {
            return Err(SexprError::new(
                "E-WEN-PARSE",
                span,
                format!("「篇」头存在多余内容：{}", preview_snippet(cur)),
            ));
        }
    }
    Ok(out)
}

// -------------------------------------------------------------------------
// Declaration parsers (`立型`, `录曰`, `定义`, `律曰`, `立据`, `壁 (...) { ... }`)
// -------------------------------------------------------------------------

fn try_parse_wen_decl(
    stmt: &str,
    span: Span,
    env: &OpEnv,
) -> Result<Option<String>, SexprError> {
    if let Some(rest) = strip_leading_kw(stmt, "壁") {
        let rest = rest.trim();
        let (walls, after_w) = parse_wall_prefix(rest, span)?;
        let after_w = after_w.trim();
        let (body_block, rem) = take_delimited(after_w, '{', '}').ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "「壁」块缺少 `{ ... }`")
        })?;
        if !rem.trim().is_empty() {
            return Err(SexprError::new("E-WEN-PARSE", span, "「壁」块后存在多余内容"));
        }
        let inner_stmts = split_top_sentences(body_block)?;
        let mut inner_sexprs = Vec::new();
        for (ispan, is) in inner_stmts {
            let trimmed = is.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(d) = try_parse_wen_decl(trimmed, ispan, env)? {
                inner_sexprs.push(d);
            } else if let Some((_, call, _)) =
                try_match_template_call(trimmed, ispan, env, 0, MatchMode::TopOrDecl)?
            {
                inner_sexprs.push(call);
            } else {
                return Err(SexprError::new("E-WEN-PARSE", ispan, "「壁」块内包含无法识别的声明"));
            }
        }
        return Ok(Some(format!("(壁 ({}) {})", walls.join(" "), inner_sexprs.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "定义") {
        return Ok(Some(parse_wen_def_or_law("定", rest, span, env)?));
    }
    if let Some(rest) = strip_leading_kw(stmt, "律曰") {
        return Ok(Some(parse_wen_def_or_law("律", rest, span, env)?));
    }
    if let Some(rest) = strip_leading_kw(stmt, "立据") {
        return Ok(Some(parse_wen_posit(rest, span, env)?));
    }
    if let Some(rest) = strip_leading_kw(stmt, "立型") {
        return Ok(Some(parse_wen_ind(rest, span, env)?));
    }
    if let Some(rest) = strip_leading_kw(stmt, "录曰") {
        return Ok(Some(parse_wen_record(rest, span, env)?));
    }
    Ok(None)
}

fn parse_wen_def_or_law(
    kind: &str,
    rest: &str,
    span: Span,
    env: &OpEnv,
) -> Result<String, SexprError> {
    let Some(def_pos) = find_top_level_str(rest, ":=") else {
        return Err(SexprError::new("E-WEN-PARSE", span, format!("「{kind}」缺少 `:=` 体")));
    };
    let mut header = rest[..def_pos].trim();
    let body_raw = rest[def_pos + 2..].trim();

    if kind == "律" {
        if let Some(stripped) = strip_trailing_kw(header, "证") {
            header = stripped.trim();
        }
    }

    let (name, mut cur) = take_first_word(header).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, format!("「{kind}」缺少声明名"))
    })?;
    cur = cur.trim();

    let (meta_clauses, params, ty_raw) = parse_decl_header_clauses(cur, span, env)?;
    let ty_raw = ty_raw.ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, format!("「{kind} {name}」缺少 `: 返回类型`"))
    })?;
    let ty_sexpr = parse_wen_term(ty_raw, span, env, 0)?;
    let body_sexpr = parse_wen_term(body_raw, span, env, 0)?;

    let mut parts = vec![String::from(kind), String::from(name)];
    parts.extend(meta_clauses);
    if !params.is_empty() {
        parts.push(format!("({})", params.join(" ")));
    }
    parts.push(String::from(":"));
    parts.push(ty_sexpr);
    parts.push(body_sexpr);
    Ok(format!("({})", parts.join(" ")))
}

fn parse_wen_posit(rest: &str, span: Span, env: &OpEnv) -> Result<String, SexprError> {
    let mut cur = rest.trim();
    let mut walls: Option<Vec<String>> = None;
    // Support BOTH `立据 壁 (...) 名 ...` AND `立据 名 壁 (...) ...`.
    if let Some(after_w) = strip_leading_kw(cur, "壁") {
        let (ws, rem) = parse_wall_prefix(after_w.trim(), span)?;
        walls = Some(ws);
        cur = rem.trim();
    }
    let (name, rem) = take_first_word(cur).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「立据」缺少名称")
    })?;
    cur = rem.trim();

    let (mut meta_clauses, params, ty_raw) = parse_decl_header_clauses(cur, span, env)?;
    let ty_raw = ty_raw.ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, format!("「立据 {name}」缺少 `: 返回类型`"))
    })?;
    let ty_sexpr = parse_wen_term(ty_raw, span, env, 0)?;

    if let Some(ws) = walls {
        meta_clauses.insert(0, format!(":壁 ({})", ws.join(" ")));
    }
    // If no `:壁` clause was given at all, emit `:壁 理` so `compile_sexpr` fails closed with `E-OP-POSIT-UNDER-LI`.
    if !meta_clauses.iter().any(|m| m.starts_with(":壁")) {
        meta_clauses.insert(0, String::from(":壁 理"));
    }

    let mut parts = vec![String::from("据"), String::from(name)];
    parts.extend(meta_clauses);
    if !params.is_empty() {
        parts.push(format!("({})", params.join(" ")));
    }
    parts.push(String::from(":"));
    parts.push(ty_sexpr);
    Ok(format!("({})", parts.join(" ")))
}

fn parse_wen_ind(rest: &str, span: Span, env: &OpEnv) -> Result<String, SexprError> {
    // Split constructors by top-level keyword `构`.
    let ctor_splits = split_top_level_kw(rest, "构");
    let header_str = ctor_splits[0].trim();
    let (name, cur) = take_first_word(header_str).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「立型」缺少类型名")
    })?;
    let (meta_clauses, params, arity_raw) = parse_decl_header_clauses(cur.trim(), span, env)?;

    let mut parts = vec![String::from("型"), String::from(name)];
    parts.extend(meta_clauses);
    if !params.is_empty() {
        parts.push(format!("({})", params.join(" ")));
    }
    if let Some(ar) = arity_raw {
        parts.push(String::from(":返"));
        parts.push(parse_wen_term(ar, span, env, 0)?);
    }

    for ctor_part in &ctor_splits[1..] {
        let cstr = ctor_part.trim();
        let (cname, mut ccur) = take_first_word(cstr).ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "「构」缺少构造子名")
        })?;
        ccur = ccur.trim();
        let mut cfields = Vec::new();
        while ccur.starts_with('(') || ccur.starts_with('{') {
            let (binder_sx, rem) = parse_one_wen_binder(ccur, span, env)?;
            cfields.push(binder_sx);
            ccur = rem.trim();
        }
        let mut cparts = vec![String::from(cname)];
        if !cfields.is_empty() {
            cparts.push(format!("({})", cfields.join(" ")));
        }
        if let Some(after_colon) = ccur.strip_prefix(':') {
            cparts.push(String::from(":"));
            cparts.push(parse_wen_term(after_colon.trim(), span, env, 0)?);
        } else if !ccur.is_empty() {
            return Err(SexprError::new(
                "E-WEN-PARSE",
                span,
                format!("构造子「{cname}」含多余内容：{}", preview_snippet(ccur)),
            ));
        }
        parts.push(format!("({})", cparts.join(" ")));
    }

    Ok(format!("({})", parts.join(" ")))
}

fn parse_wen_record(rest: &str, span: Span, env: &OpEnv) -> Result<String, SexprError> {
    let field_splits = split_top_level_kw(rest, "项");
    let header_str = field_splits[0].trim();
    let (name, cur) = take_first_word(header_str).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「录曰」缺少记录名")
    })?;
    let (meta_clauses, params, sort_raw) = parse_decl_header_clauses(cur.trim(), span, env)?;

    let mut parts = vec![String::from("录"), String::from(name)];
    parts.extend(meta_clauses);
    if !params.is_empty() {
        parts.push(format!("({})", params.join(" ")));
    }
    if let Some(sr) = sort_raw {
        parts.push(String::from(":返"));
        parts.push(parse_wen_term(sr, span, env, 0)?);
    }

    for fpart in &field_splits[1..] {
        let fstr = fpart.trim();
        let Some(cpos) = find_top_level_colon(fstr) else {
            return Err(SexprError::new("E-WEN-PARSE", span, "「录曰」字段缺少 `:` 类型"));
        };
        let fname = fstr[..cpos].trim();
        let fty = parse_wen_term(fstr[cpos + 1..].trim(), span, env, 0)?;
        parts.push(format!("[:{fname} {fty}]"));
    }

    Ok(format!("({})", parts.join(" ")))
}

fn parse_decl_header_clauses<'a>(
    mut cur: &'a str,
    span: Span,
    env: &OpEnv,
) -> Result<(Vec<String>, Vec<String>, Option<&'a str>), SexprError> {
    let mut meta = Vec::new();
    let mut params = Vec::new();

    loop {
        cur = cur.trim();
        if cur.is_empty() {
            return Ok((meta, params, None));
        }
        if let Some(after_colon) = cur.strip_prefix(':') {
            return Ok((meta, params, Some(after_colon.trim())));
        }
        if let Some(after_r) = strip_leading_kw(cur, "域") {
            let (v, rem) = take_first_word(after_r).ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`域` 后缺少 出/内")
            })?;
            meta.push(format!(":域 {v}"));
            cur = rem;
            continue;
        }
        if let Some(after_s) = strip_leading_kw(cur, "态") {
            let (v, rem) = take_first_word(after_s).ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`态` 后缺少 透/藏/立")
            })?;
            meta.push(format!(":态 {v}"));
            cur = rem;
            continue;
        }
        if let Some(after_g) = strip_leading_kw(cur, "归") {
            let (v, rem) = take_first_word(after_g).ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`归` 后缺少归子名")
            })?;
            meta.push(format!(":归 {v}"));
            cur = rem;
            continue;
        }
        if let Some(after_w) = strip_leading_kw(cur, "壁") {
            let (ws, rem) = parse_wall_prefix(after_w.trim(), span)?;
            meta.push(format!(":壁 ({})", ws.join(" ")));
            cur = rem;
            continue;
        }
        if let Some(after_u) = strip_leading_kw(cur, "设阶") {
            let mut us = Vec::new();
            let mut rem = after_u.trim();
            while !rem.is_empty()
                && !rem.starts_with('(')
                && !rem.starts_with('{')
                && !rem.starts_with(':')
                && strip_leading_kw(rem, "壁").is_none()
                && strip_leading_kw(rem, "域").is_none()
                && strip_leading_kw(rem, "态").is_none()
                && strip_leading_kw(rem, "归").is_none()
            {
                if let Some((u, next)) = take_first_word(rem) {
                    us.push(String::from(u));
                    rem = next.trim();
                } else {
                    break;
                }
            }
            if us.is_empty() {
                return Err(SexprError::new("E-WEN-PARSE", span, "`设阶` 后缺少阶变量名"));
            }
            meta.push(format!(":阶 [{}]", us.join(" ")));
            cur = rem;
            continue;
        }
        if cur.starts_with('(') || cur.starts_with('{') {
            let (b_sx, rem) = parse_one_wen_binder(cur, span, env)?;
            params.push(b_sx);
            cur = rem;
            continue;
        }
        return Err(SexprError::new(
            "E-WEN-PARSE",
            span,
            format!("声明头中存在无法识别的片段：{}", preview_snippet(cur)),
        ));
    }
}

fn parse_wall_prefix(s: &str, span: Span) -> Result<(Vec<String>, &str), SexprError> {
    if s.starts_with('(') {
        let (inner, rem) = take_delimited(s, '(', ')').ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "`壁 (...)` 括号未闭合")
        })?;
        let ws: Vec<String> = inner
            .split(|c: char| c.is_whitespace() || c == ',' || c == '，')
            .filter(|x| !x.is_empty())
            .map(String::from)
            .collect();
        if ws.is_empty() {
            return Err(SexprError::new("E-WEN-PARSE", span, "`壁 (...)` 不能为空"));
        }
        Ok((ws, rem))
    } else {
        let (w, rem) = take_first_word(s).ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "`壁` 后缺少壁名")
        })?;
        Ok((vec![String::from(w)], rem))
    }
}

fn parse_one_wen_binder<'a>(
    s: &'a str,
    span: Span,
    env: &OpEnv,
) -> Result<(String, &'a str), SexprError> {
    let (is_imp, open, close) = if s.starts_with('{') {
        (true, '{', '}')
    } else {
        (false, '(', ')')
    };
    let (inner, rem) = take_delimited(s, open, close).ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, format!("参数括号 `{open}...{close}` 未闭合"))
    })?;
    let Some(colon) = find_top_level_colon(inner) else {
        return Err(SexprError::new("E-WEN-PARSE", span, "参数绑定缺少 `:` 类型"));
    };
    let names_raw = inner[..colon].trim();
    let ty_raw = inner[colon + 1..].trim();
    let names: Vec<&str> = names_raw.split_whitespace().collect();
    if names.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "参数绑定缺少变量名"));
    }
    let ty_sexpr = parse_wen_term(ty_raw, span, env, 0)?;
    if is_imp {
        Ok((format!("{{{} : {ty_sexpr}}}", names.join(" ")), rem))
    } else {
        Ok((format!("[{} : {ty_sexpr}]", names.join(" ")), rem))
    }
}

// -------------------------------------------------------------------------
// Stratum C Audit Directive Parser (`境曰`/`移曰`/`接曰`/`涡曰`/`纤曰`/`择曰`)
// -------------------------------------------------------------------------

fn try_parse_wen_audit(stmt: &str, span: Span) -> Result<Option<String>, SexprError> {
    if let Some(rest) = strip_leading_kw(stmt, "境曰") {
        let mut out = vec![String::from("境")];
        let mut cur = rest.trim();
        while !cur.is_empty() {
            if let Some(r) = strip_leading_kw(cur, "律") {
                let (v, rem) = take_atom_or_str(r.trim(), span)?;
                out.push(format!(":律 {v}"));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "述境") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`述境` 后需要 `(...)`")
                })?;
                let items = parse_comma_atom_list(inner, span)?;
                out.push(format!(":述境 [{}]", items.join(" ")));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "述壁") {
                let (ws, rem) = parse_wall_prefix(r.trim(), span)?;
                out.push(format!(":述壁 [{}]", ws.join(" ")));
                cur = rem.trim();
            } else {
                return Err(SexprError::new("E-WEN-PARSE", span, format!("「境曰」未知片段：{}", preview_snippet(cur))));
            }
        }
        return Ok(Some(format!("({})", out.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "移曰") {
        let mut out = vec![String::from("移")];
        let mut cur = rest.trim();
        while !cur.is_empty() {
            let mut matched = false;
            for kw in ["律", "删", "反例", "展内"] {
                if let Some(r) = strip_leading_kw(cur, kw) {
                    let (v, rem) = take_atom_or_str(r.trim(), span)?;
                    out.push(format!(":{kw} {v}"));
                    cur = rem.trim();
                    matched = true;
                    break;
                }
            }
            if !matched {
                return Err(SexprError::new("E-WEN-PARSE", span, format!("「移曰」未知片段：{}", preview_snippet(cur))));
            }
        }
        return Ok(Some(format!("({})", out.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "接曰") {
        let step_parts = split_top_level_commas(rest);
        let mut steps = Vec::new();
        for sp in step_parts {
            let s = sp.trim();
            if s.is_empty() {
                continue;
            }
            let r = strip_leading_kw(s, "步").ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "「接曰」每步必须以 `步` 开头")
            })?;
            let (id, mut cur) = take_atom_or_str(r.trim(), span)?;
            cur = cur.trim();
            let mut sparts = vec![String::from("步"), id];
            while !cur.is_empty() {
                if let Some(pr) = strip_leading_kw(cur, "前") {
                    let (inner, rem) = take_delimited(pr.trim(), '(', ')').ok_or_else(|| {
                        SexprError::new("E-WEN-PARSE", span, "`前` 后需要 `(...)`")
                    })?;
                    let xs = parse_comma_atom_list(inner, span)?;
                    sparts.push(format!(":前 [{}]", xs.join(" ")));
                    cur = rem.trim();
                } else if let Some(po) = strip_leading_kw(cur, "后") {
                    let (inner, rem) = take_delimited(po.trim(), '(', ')').ok_or_else(|| {
                        SexprError::new("E-WEN-PARSE", span, "`后` 后需要 `(...)`")
                    })?;
                    let xs = parse_comma_atom_list(inner, span)?;
                    sparts.push(format!(":后 [{}]", xs.join(" ")));
                    cur = rem.trim();
                } else {
                    return Err(SexprError::new("E-WEN-PARSE", span, format!("「步」未知片段：{}", preview_snippet(cur))));
                }
            }
            steps.push(format!("({})", sparts.join(" ")));
        }
        return Ok(Some(format!("(接 :步 [{}])", steps.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "涡曰") {
        let mut out = vec![String::from("涡")];
        let mut cur = rest.trim();
        while !cur.is_empty() {
            if let Some(r) = strip_leading_kw(cur, "源") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`源` 后需要 `(...)`")
                })?;
                let xs = parse_comma_atom_list(inner, span)?;
                out.push(format!(":源 [{}]", xs.join(" ")));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "边") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`边` 后需要 `(...)`")
                })?;
                let mut edges = Vec::new();
                for ep in split_top_level_commas(inner) {
                    let e = ep.trim();
                    if e.is_empty() {
                        continue;
                    }
                    let Some(arr) = find_top_level_str(e, "->") else {
                        return Err(SexprError::new("E-WEN-PARSE", span, "边格式应为 `u -> v`"));
                    };
                    let u = e[..arr].trim();
                    let v = e[arr + 2..].trim();
                    edges.push(format!("[{u} {v}]"));
                }
                out.push(format!(":边 [{}]", edges.join(" ")));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "锚") {
                let (v, rem) = take_atom_or_str(r.trim(), span)?;
                out.push(format!(":锚 {v}"));
                cur = rem.trim();
            } else {
                return Err(SexprError::new("E-WEN-PARSE", span, format!("「涡曰」未知片段：{}", preview_snippet(cur))));
            }
        }
        return Ok(Some(format!("({})", out.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "纤曰") {
        let mut out = vec![String::from("纤")];
        let mut cur = rest.trim();
        while !cur.is_empty() {
            let mut matched = false;
            for kw in ["命", "境长", "正证", "反证"] {
                if let Some(r) = strip_leading_kw(cur, kw) {
                    let (v, rem) = take_atom_or_str(r.trim(), span)?;
                    out.push(format!(":{kw} {v}"));
                    cur = rem.trim();
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }
            if let Some(r) = strip_leading_kw(cur, "验表") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`验表` 后需要 `(...)`")
                })?;
                let mut worlds = Vec::new();
                for wp in split_top_level_commas(inner) {
                    let w = wp.trim();
                    if w.is_empty() {
                        continue;
                    }
                    worlds.push(parse_wen_world(w, span)?);
                }
                out.push(format!(":验表 [{}]", worlds.join(" ")));
                cur = rem.trim();
                continue;
            }
            if let Some(r) = strip_leading_kw(cur, "期限") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`期限` 后需要 `(...)`")
                })?;
                let mut dp = vec![String::from("期")];
                let mut dcur = inner.trim();
                while !dcur.is_empty() {
                    let mut dm = false;
                    for dkw in ["末步", "当前", "动"] {
                        if let Some(dr) = strip_leading_kw(dcur, dkw) {
                            let (dv, drem) = take_atom_or_str(dr.trim(), span)?;
                            dp.push(format!(":{dkw} {dv}"));
                            dcur = drem.trim();
                            dm = true;
                            break;
                        }
                    }
                    if !dm {
                        return Err(SexprError::new("E-WEN-PARSE", span, format!("「期限」未知片段：{}", preview_snippet(dcur))));
                    }
                }
                out.push(format!(":期限 ({})", dp.join(" ")));
                cur = rem.trim();
                continue;
            }
            return Err(SexprError::new("E-WEN-PARSE", span, format!("「纤曰」未知片段：{}", preview_snippet(cur))));
        }
        return Ok(Some(format!("({})", out.join(" "))));
    }

    if let Some(rest) = strip_leading_kw(stmt, "择曰") {
        let mut out = vec![String::from("择")];
        let mut cur = rest.trim();
        while !cur.is_empty() {
            if let Some(r) = strip_leading_kw(cur, "候") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`候` 后需要 `(...)`")
                })?;
                let mut cands = Vec::new();
                for cp in split_top_level_commas(inner) {
                    let c = cp.trim();
                    if c.is_empty() {
                        continue;
                    }
                    let (cid, mut ccur) = take_atom_or_str(c, span)?;
                    ccur = ccur.trim();
                    let mut cparts = vec![String::from("候"), cid];
                    while !ccur.is_empty() {
                        if let Some(wr) = strip_leading_kw(ccur, "壁") {
                            let (ws, wrem) = parse_wall_prefix(wr.trim(), span)?;
                            cparts.push(format!(":壁 {}", ws[0]));
                            ccur = wrem.trim();
                        } else if let Some(gr) = strip_leading_kw(ccur, "缺") {
                            let (v, grem) = take_atom_or_str(gr.trim(), span)?;
                            cparts.push(format!(":缺 {v}"));
                            ccur = grem.trim();
                        } else if let Some(cr) = strip_leading_kw(ccur, "广") {
                            let (v, crem) = take_atom_or_str(cr.trim(), span)?;
                            cparts.push(format!(":广 {v}"));
                            ccur = crem.trim();
                        } else {
                            return Err(SexprError::new("E-WEN-PARSE", span, format!("「候」未知片段：{}", preview_snippet(ccur))));
                        }
                    }
                    cands.push(format!("({})", cparts.join(" ")));
                }
                out.push(format!(":候 [{}]", cands.join(" ")));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "愿") {
                let (inner, rem) = take_delimited(r.trim(), '(', ')').ok_or_else(|| {
                    SexprError::new("E-WEN-PARSE", span, "`愿` 后需要 `(立据 壁 愿 名 ... 偏 ...)`")
                })?;
                let mut scur = inner.trim();
                scur = strip_leading_kw(scur, "立据").unwrap_or(scur).trim();
                let mut sparts = vec![String::from("据")];
                while !scur.is_empty() {
                    if let Some(wr) = strip_leading_kw(scur, "壁") {
                        let (ws, wrem) = parse_wall_prefix(wr.trim(), span)?;
                        sparts.push(format!(":壁 {}", ws[0]));
                        scur = wrem.trim();
                    } else if let Some(nr) = strip_leading_kw(scur, "名") {
                        let (v, nrem) = take_atom_or_str(nr.trim(), span)?;
                        sparts.push(format!(":名 {v}"));
                        scur = nrem.trim();
                    } else if let Some(pr) = strip_leading_kw(scur, "偏") {
                        let (v, prem) = take_atom_or_str(pr.trim(), span)?;
                        sparts.push(format!(":偏 {v}"));
                        scur = prem.trim();
                    } else {
                        return Err(SexprError::new("E-WEN-PARSE", span, format!("「愿」未知片段：{}", preview_snippet(scur))));
                    }
                }
                out.push(format!(":愿 ({})", sparts.join(" ")));
                cur = rem.trim();
            } else if let Some(r) = strip_leading_kw(cur, "悬") {
                let (v, rem) = take_atom_or_str(r.trim(), span)?;
                out.push(format!(":悬 {v}"));
                cur = rem.trim();
            } else {
                return Err(SexprError::new("E-WEN-PARSE", span, format!("「择曰」未知片段：{}", preview_snippet(cur))));
            }
        }
        return Ok(Some(format!("({})", out.join(" "))));
    }

    Ok(None)
}

fn parse_wen_world(w: &str, span: Span) -> Result<String, SexprError> {
    let r = strip_leading_kw(w, "世").ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "验表世界项必须以 `世` 开头")
    })?;
    let (id, mut cur) = take_atom_or_str(r.trim(), span)?;
    cur = cur.trim();
    let mut parts = vec![String::from("世"), id];
    while !cur.is_empty() {
        if let Some(gr) = strip_leading_kw(cur, "观") {
            let (inner, rem) = take_delimited(gr.trim(), '(', ')').ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`观` 后需要 `(...)`")
            })?;
            let xs = parse_comma_atom_list(inner, span)?;
            parts.push(format!(":观 [{}]", xs.join(" ")));
            cur = rem.trim();
        } else if let Some(zr) = strip_leading_kw(cur, "征") {
            let (inner, rem) = take_delimited(zr.trim(), '{', '}').ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "`征` 后需要 `{...}`")
            })?;
            let mut kvs = Vec::new();
            for pair in split_top_level_commas(inner) {
                let p = pair.trim();
                if p.is_empty() {
                    continue;
                }
                let Some(cpos) = find_top_level_colon(p) else {
                    return Err(SexprError::new("E-WEN-PARSE", span, "`征` 项格式应为 `键: \"值\"`"));
                };
                let k = p[..cpos].trim();
                let v = p[cpos + 1..].trim();
                kvs.push(format!(":{k} {v}"));
            }
            parts.push(format!(":征 {{{}}}", kvs.join(" ")));
            cur = rem.trim();
        } else if let Some(ar) = strip_leading_kw(cur, "安") {
            let (v, rem) = take_atom_or_str(ar.trim(), span)?;
            parts.push(format!(":安 {v}"));
            cur = rem.trim();
        } else {
            return Err(SexprError::new("E-WEN-PARSE", span, format!("「世」未知片段：{}", preview_snippet(cur))));
        }
    }
    Ok(format!("({})", parts.join(" ")))
}

// -------------------------------------------------------------------------
// Term Parser (with `:文式` template matching & Rule A1 refusal)
// -------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MatchMode {
    TopOrDecl,
    TermNonInfix,
}

fn parse_wen_term(src: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    if depth >= MAX_PARSE_DEPTH {
        return Err(SexprError::new("E-OP-DEPTH", span, "文言项解析嵌套超过上限"));
    }
    let s = strip_outer_parens(src.trim());
    if s.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "空表达式"));
    }

    // 1. Binder & control forms (lowest precedence).
    if let Some(rest) = strip_leading_kw(s, "凡") {
        return parse_wen_forall(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "函") {
        return parse_wen_fun(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "设") {
        return parse_wen_let(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "拆") {
        return parse_wen_unpack(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "换") {
        return parse_wen_rewrite(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "驻") {
        return parse_wen_fix(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "析") {
        return parse_wen_match(rest.trim(), span, env, depth + 1);
    }
    if let Some(rest) = strip_leading_kw(s, "步证") {
        return parse_wen_eqchain(rest.trim(), span, env, depth + 1);
    }

    // 2. Variadic `→` (`箭`) — lowest infix precedence.
    if let Some(arrow_tpl) = find_variadic_infix_op(env, "→") {
        let segs = split_top_level_delim(s, "→");
        if segs.len() >= 2 {
            // Check Rule A1: if any non-`→` template ALSO matches the exact unsplit slice, fail closed!
            let extra_matches = collect_matching_templates(s, env, MatchMode::TermNonInfix);
            if !extra_matches.is_empty() {
                let mut names = vec![arrow_tpl.op_name.as_str()];
                for (op_name, _) in &extra_matches {
                    names.push(op_name.as_str());
                }
                return Err(SexprError::new(
                    "E-WEN-AMBIGUOUS",
                    span,
                    format!("Rule A1 解析歧义：表达式同时匹配算子 [{}]，请加括号消歧", names.join(", ")),
                ));
            }
            let args = segs
                .iter()
                .map(|seg| parse_wen_term(seg, span, env, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!("({} {})", arrow_tpl.op_name, args.join(" ")));
        }
    }

    // 3. Variadic `∧` (`且`) — higher than `→`, lower than application.
    if let Some(and_tpl) = find_variadic_infix_op(env, "∧") {
        let segs = split_top_level_delim(s, "∧");
        if segs.len() >= 2 {
            let extra_matches = collect_matching_templates(s, env, MatchMode::TermNonInfix);
            if !extra_matches.is_empty() {
                let mut names = vec![and_tpl.op_name.as_str()];
                for (op_name, _) in &extra_matches {
                    names.push(op_name.as_str());
                }
                return Err(SexprError::new(
                    "E-WEN-AMBIGUOUS",
                    span,
                    format!("Rule A1 解析歧义：表达式同时匹配算子 [{}]，请加括号消歧", names.join(", ")),
                ));
            }
            let args = segs
                .iter()
                .map(|seg| parse_wen_term(seg, span, env, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!("({} {})", and_tpl.op_name, args.join(" ")));
        }
    }

    // 4. All other registered `:文式` templates (Rule A1: refuse if >1 matches!).
    if let Some((_, call_sexpr, _)) =
        try_match_template_call(s, span, env, depth + 1, MatchMode::TermNonInfix)?
    {
        return Ok(call_sexpr);
    }

    // 5. Special term heads: `(@ ...)`, `成(...)`, `省型(...)`, `省境(...)`, `型 u`, `界 u`.
    if s.starts_with("@ ") || s == "@" {
        return Ok(format!("({s})"));
    }
    if let Some(after_c) = s.strip_prefix("成(") {
        if let Some(inner) = after_c.strip_suffix(')') {
            if is_balanced(inner) {
                let args = split_top_level_commas(inner)
                    .iter()
                    .filter(|x| !x.trim().is_empty())
                    .map(|x| parse_wen_term(x, span, env, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(format!("[{}]", args.join(" ")));
            }
        }
    }
    for kw in ["省型", "省境"] {
        if let Some(after_k) = s.strip_prefix(kw) {
            if after_k.starts_with('(') && after_k.ends_with(')') {
                let inner = &after_k[1..after_k.len() - 1];
                if is_balanced(inner) {
                    let arg = parse_wen_term(inner, span, env, depth + 1)?;
                    return Ok(format!("({kw} {arg})"));
                }
            }
        }
    }

    // 6. Fallback operator call `op(:k v, ...)`.
    if let Some((_, call_sexpr)) = try_parse_fallback_op_call(s, span, env, depth + 1)? {
        return Ok(call_sexpr);
    }

    // 7. Application / primary tokens: split top-level juxtaposed primaries.
    let atoms = split_top_level_primaries(s, span)?;
    if atoms.len() == 1 {
        let single = atoms[0].trim();
        if single.starts_with('(') && single.ends_with(')') {
            let inner = &single[1..single.len() - 1];
            if is_balanced(inner) {
                if inner.trim_start().starts_with('@') {
                    return Ok(format!("({})", inner.trim()));
                }
                return parse_wen_term(inner, span, env, depth + 1);
            }
        }
        return Ok(String::from(single));
    }

    // Handle `型 u` / `界 u`.
    if atoms.len() == 2 && matches!(atoms[0].trim(), "型" | "界") {
        let lv = parse_wen_level(atoms[1].trim(), span)?;
        return Ok(format!("({} {lv})", atoms[0].trim()));
    }

    let rendered = atoms
        .iter()
        .map(|a| parse_wen_term(a, span, env, depth + 1))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!("({})", rendered.join(" ")))
}

fn parse_wen_level(s: &str, span: Span) -> Result<String, SexprError> {
    let t = strip_outer_parens(s.trim());
    if t.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "空宇宙阶"));
    }
    if let Some(rest) = strip_leading_kw(t, "升") {
        return Ok(format!("(升 {})", parse_wen_level(rest, span)?));
    }
    if let Some(rest) = strip_leading_kw(t, "大") {
        let ps = split_top_level_primaries(rest.trim(), span)?;
        if ps.len() != 2 {
            return Err(SexprError::new("E-WEN-PARSE", span, "`大` 需要 2 个宇宙阶"));
        }
        return Ok(format!(
            "(大 {} {})",
            parse_wen_level(&ps[0], span)?,
            parse_wen_level(&ps[1], span)?
        ));
    }
    Ok(String::from(t))
}

fn parse_wen_forall(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let mut binders = Vec::new();
    let mut cur = rest.trim();
    while cur.starts_with('(') || cur.starts_with('{') {
        let (b, rem) = parse_one_wen_binder(cur, span, env)?;
        binders.push(b);
        cur = rem.trim();
    }
    if binders.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "「凡」缺少参数表"));
    }
    cur = cur
        .strip_prefix(',')
        .or_else(|| cur.strip_prefix('，'))
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「凡」参数表后缺少 `,`"))?
        .trim();
    let body = parse_wen_term(cur, span, env, depth + 1)?;
    Ok(format!("(凡 ({}) {body})", binders.join(" ")))
}

fn parse_wen_fun(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let mut binders = Vec::new();
    let mut cur = rest.trim();
    while cur.starts_with('(') || cur.starts_with('{') {
        let (b, rem) = parse_one_wen_binder(cur, span, env)?;
        binders.push(b);
        cur = rem.trim();
    }
    if binders.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "「函」缺少参数表"));
    }
    cur = cur
        .strip_prefix("=>")
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「函」参数表后缺少 `=>`"))?
        .trim();
    let body = parse_wen_term(cur, span, env, depth + 1)?;
    Ok(format!("(函 ({}) {body})", binders.join(" ")))
}

fn parse_wen_let(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let sep_pos = find_top_level_str(rest, "；")
        .map(|p| (p, '；'.len_utf8()))
        .or_else(|| find_top_level_str(rest, ";").map(|p| (p, 1)))
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「设」缺少 `；` 分隔绑定与体"))?;
    let binds_raw = rest[..sep_pos.0].trim();
    let body_raw = rest[sep_pos.0 + sep_pos.1..].trim();

    let mut binds = Vec::new();
    for b in split_top_level_commas(binds_raw) {
        let bt = b.trim();
        if bt.is_empty() {
            continue;
        }
        let Some(eq_pos) = find_top_level_str(bt, ":=") else {
            return Err(SexprError::new("E-WEN-PARSE", span, "「设」绑定缺少 `:=`"));
        };
        let lhs = bt[..eq_pos].trim();
        let rhs = parse_wen_term(bt[eq_pos + 2..].trim(), span, env, depth + 1)?;
        if let Some(cpos) = find_top_level_colon(lhs) {
            let bn = lhs[..cpos].trim();
            let bty = parse_wen_term(lhs[cpos + 1..].trim(), span, env, depth + 1)?;
            binds.push(format!("[{bn} : {bty} {rhs}]"));
        } else {
            binds.push(format!("[{lhs} {rhs}]"));
        }
    }
    let body = parse_wen_term(body_raw, span, env, depth + 1)?;
    Ok(format!("(设 ({}) {body})", binds.join(" ")))
}

fn parse_wen_unpack(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let Some(de_pos) = find_top_level_kw(rest, "得") else {
        return Err(SexprError::new("E-WEN-PARSE", span, "「拆」缺少 `得`"));
    };
    let scr_raw = rest[..de_pos].trim();
    let after_de = rest[de_pos + "得".len()..].trim();
    let (names_inner, rem) = take_delimited(after_de, '(', ')').ok_or_else(|| {
        SexprError::new("E-WEN-PARSE", span, "「拆 ... 得」后缺少 `(...)` 绑名表")
    })?;
    let rem = rem.trim();
    let body_raw = rem
        .strip_prefix('；')
        .or_else(|| rem.strip_prefix(';'))
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「拆」绑名表后缺少 `；`"))?
        .trim();
    let names: Vec<&str> = names_inner
        .split(|c: char| c.is_whitespace() || c == ',' || c == '，')
        .filter(|x| !x.is_empty())
        .collect();
    let scr = parse_wen_term(scr_raw, span, env, depth + 1)?;
    let body = parse_wen_term(body_raw, span, env, depth + 1)?;
    Ok(format!("(拆 {scr} [{}] {body})", names.join(" ")))
}

fn parse_wen_rewrite(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let Some(de_pos) = find_top_level_kw(rest, "得") else {
        return Err(SexprError::new("E-WEN-PARSE", span, "「换」缺少 `得`"));
    };
    let mut before_de = rest[..de_pos].trim();
    let body_raw = rest[de_pos + "得".len()..].trim();

    let mut ctx_sexpr: Option<String> = None;
    if let Some(yu_pos) = find_top_level_kw(before_de, "于") {
        let ctx_raw = before_de[yu_pos + "于".len()..].trim();
        ctx_sexpr = Some(parse_wen_term(ctx_raw, span, env, depth + 1)?);
        before_de = before_de[..yu_pos].trim();
    }
    let mut reverse = false;
    if let Some(stripped) = strip_trailing_kw(before_de, "逆") {
        reverse = true;
        before_de = stripped.trim();
    }

    let eq = parse_wen_term(before_de, span, env, depth + 1)?;
    let body = parse_wen_term(body_raw, span, env, depth + 1)?;
    let mut parts = vec![String::from("换"), eq];
    if reverse {
        parts.push(String::from(":向 逆"));
    }
    if let Some(c) = ctx_sexpr {
        parts.push(format!(":于 {c}"));
    }
    parts.push(body);
    Ok(format!("({})", parts.join(" ")))
}

fn parse_wen_fix(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let (binder_sx, rem) = parse_one_wen_binder(rest.trim(), span, env)?;
    let rem = rem.trim();
    let body_raw = rem
        .strip_prefix("=>")
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「驻」绑定后缺少 `=>`"))?
        .trim();
    let body = parse_wen_term(body_raw, span, env, depth + 1)?;
    Ok(format!("(驻 {binder_sx} {body})"))
}

fn parse_wen_match(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let inner = strip_trailing_kw(rest.trim(), "止")
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「析」缺少结束符 `止`"))?
        .trim();
    let arm_parts = split_top_level_bar(inner);
    let head_part = arm_parts[0].trim();

    let (scr_raw, mot_raw) = if let Some(gpos) = find_top_level_kw(head_part, "归") {
        (head_part[..gpos].trim(), Some(head_part[gpos + "归".len()..].trim()))
    } else {
        (head_part, None)
    };

    let mut out = vec![String::from("析"), parse_wen_term(scr_raw, span, env, depth + 1)?];
    if let Some(m) = mot_raw {
        out.push(String::from(":归"));
        out.push(parse_wen_term(m, span, env, depth + 1)?);
    }
    for arm in &arm_parts[1..] {
        let a = arm.trim();
        let Some(arr) = find_top_level_str(a, "=>") else {
            return Err(SexprError::new("E-WEN-PARSE", span, "「析」分支缺少 `=>`"));
        };
        let lhs = a[..arr].trim();
        let rhs = parse_wen_term(a[arr + 2..].trim(), span, env, depth + 1)?;
        let (ctor, after_ctor) = take_first_word(lhs).ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "「析」分支缺少构造子名")
        })?;
        let after_ctor = after_ctor.trim();
        let binders = if after_ctor.starts_with('(') {
            let (bi, _) = take_delimited(after_ctor, '(', ')').ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "「析」分支绑名括号未闭合")
            })?;
            bi.split_whitespace().collect::<Vec<_>>().join(" ")
        } else {
            String::new()
        };
        out.push(format!("[{ctor} ({binders}) => {rhs}]"));
    }
    Ok(format!("({})", out.join(" ")))
}

fn parse_wen_eqchain(rest: &str, span: Span, env: &OpEnv, depth: u32) -> Result<String, SexprError> {
    let inner = strip_trailing_kw(rest.trim(), "止")
        .ok_or_else(|| SexprError::new("E-WEN-PARSE", span, "「步证」缺少结束符 `止`"))?
        .trim();
    let segs = split_top_level_eq(inner);
    if segs.len() < 2 {
        return Err(SexprError::new("E-WEN-PARSE", span, "「步证」至少需要起点与一步 `=`"));
    }
    let start = parse_wen_term(segs[0].trim(), span, env, depth + 1)?;
    let mut out = vec![String::from("步证"), start];
    for seg in &segs[1..] {
        let s = seg.trim();
        if let Some(ypos) = find_top_level_kw(s, "由") {
            let rhs = parse_wen_term(s[..ypos].trim(), span, env, depth + 1)?;
            let pf = parse_wen_term(s[ypos + "由".len()..].trim(), span, env, depth + 1)?;
            out.push(format!("(= {rhs} :由 {pf})"));
        } else {
            let rhs = parse_wen_term(s, span, env, depth + 1)?;
            out.push(format!("(= {rhs})"));
        }
    }
    Ok(format!("({})", out.join(" ")))
}

// -------------------------------------------------------------------------
// Template Matcher & Rule A1 Parse-Time Disambiguation Refusal
// -------------------------------------------------------------------------

fn find_variadic_infix_op<'a>(env: &'a OpEnv, sep: &str) -> Option<&'a WenTemplate> {
    env.wen_templates
        .values()
        .find(|t| t.variadic_infix_sep() == Some(sep))
}

fn try_match_template_call(
    src: &str,
    span: Span,
    env: &OpEnv,
    depth: u32,
    mode: MatchMode,
) -> Result<Option<(String, String, bool)>, SexprError> {
    let matches = collect_matching_templates(src, env, mode);
    if matches.is_empty() {
        return Ok(None);
    }
    if matches.len() > 1 {
        let names: Vec<&str> = matches.iter().map(|(n, _)| n.as_str()).collect();
        return Err(SexprError::new(
            "E-WEN-AMBIGUOUS",
            span,
            format!(
                "Rule A1 解析歧义：文言片段同时匹配 {} 个算子模板 [{}]",
                names.len(),
                names.join(", ")
            ),
        ));
    }

    let (op_name, captures) = matches.into_iter().next().unwrap();
    let op = env.ops.get(&op_name).unwrap();
    let tpl = env.wen_templates.get(&op_name).unwrap();
    let allow_audit = op.is_audit || mode == MatchMode::TopOrDecl;
    let mut saw_audit = op.is_audit;

    // Reconstruct canonical S-expression `(op_name ...)` preserving keyword/positional/variadic slots.
    let mut args_out: Vec<String> = Vec::new();
    for (idx, slot) in op.slots.iter().enumerate() {
        let (key, _) = split_slot_key_var(&slot.name);
        let raw_vals = captures.get(&idx).ok_or_else(|| {
            SexprError::new(
                "E-WEN-PARSE",
                span,
                format!("算子「{op_name}」槽位「{key}」捕获失败"),
            )
            .with_op(&op_name, Some(String::from(key)))
        })?;
        match slot.kind {
            OpSlotKind::Keyword => {
                let (v, is_aud) = parse_captured_slot(&raw_vals[0], span, env, depth + 1, allow_audit)?;
                saw_audit |= is_aud;
                args_out.push(format!(":{key} {v}"));
            }
            OpSlotKind::Positional | OpSlotKind::Binder => {
                let (v, is_aud) = parse_captured_slot(&raw_vals[0], span, env, depth + 1, allow_audit)?;
                saw_audit |= is_aud;
                args_out.push(v);
            }
            OpSlotKind::Variadic => {
                for rv in raw_vals {
                    let (v, is_aud) = parse_captured_slot(rv, span, env, depth + 1, allow_audit)?;
                    saw_audit |= is_aud;
                    args_out.push(v);
                }
            }
        }
    }
    let _ = tpl;
    Ok(Some((op_name.clone(), format!("({op_name} {})", args_out.join(" ")), saw_audit)))
}

fn parse_captured_slot(
    raw: &str,
    span: Span,
    env: &OpEnv,
    depth: u32,
    allow_audit: bool,
) -> Result<(String, bool), SexprError> {
    let trimmed = raw.trim();
    if allow_audit {
        if let Some(a) = try_parse_wen_audit(trimmed, span)? {
            return Ok((a, true));
        }
        if let Some((_, call, is_aud)) =
            try_match_template_call(trimmed, span, env, depth + 1, MatchMode::TopOrDecl)?
        {
            return Ok((call, is_aud));
        }
    }
    Ok((parse_wen_term(trimmed, span, env, depth + 1)?, false))
}

fn collect_matching_templates(
    src: &str,
    env: &OpEnv,
    mode: MatchMode,
) -> Vec<(String, BTreeMap<usize, Vec<String>>)> {
    let mut results = Vec::new();
    for name in &env.order {
        let Some(tpl) = env.wen_templates.get(name) else {
            continue;
        };
        if matches!(tpl.variadic_infix_sep(), Some("→") | Some("∧")) {
            continue;
        }
        if mode == MatchMode::TopOrDecl && tpl.variadic_infix_sep().is_some() {
            continue;
        }
        if let Some(caps) = match_single_template(src, tpl) {
            results.push((name.clone(), caps));
        }
    }
    results
}

fn match_single_template(src: &str, tpl: &WenTemplate) -> Option<BTreeMap<usize, Vec<String>>> {
    let s = src.trim();
    if s.is_empty() {
        return None;
    }

    // Pure variadic infix template (e.g. user-defined `〔xs…⊕〕`).
    if let Some(sep) = tpl.variadic_infix_sep() {
        let segs = split_top_level_delim(s, sep);
        if segs.len() >= 2 && segs.iter().all(|x| !x.trim().is_empty()) {
            if let WenTemplatePart::Slot { slot_index, .. } = &tpl.parts[0] {
                let mut m = BTreeMap::new();
                m.insert(
                    *slot_index,
                    segs.into_iter().map(|x| String::from(x.trim())).collect(),
                );
                return Some(m);
            }
        }
        return None;
    }

    // General alternating literal / slot matching via bounded recursive matcher.
    let mut caps = BTreeMap::new();
    if match_parts_rec(s, &tpl.parts, &mut caps) {
        Some(caps)
    } else {
        None
    }
}

fn match_parts_rec(
    s: &str,
    parts: &[WenTemplatePart],
    caps: &mut BTreeMap<usize, Vec<String>>,
) -> bool {
    let s = s.trim();
    if parts.is_empty() {
        return s.is_empty();
    }

    match &parts[0] {
        WenTemplatePart::Literal(lit) => {
            if !starts_with_bounded(s, lit) {
                return false;
            }
            let rem = &s[lit.len()..];
            match_parts_rec(rem, &parts[1..], caps)
        }
        WenTemplatePart::Slot {
            slot_index,
            kind,
            separator,
            ..
        } => {
            // Last part is a slot: consumes the entire remaining slice (must be non-empty).
            if parts.len() == 1 {
                if s.is_empty() {
                    return false;
                }
                let Some(vals) = split_slot_value(s, kind, separator.as_deref()) else {
                    return false;
                };
                caps.insert(*slot_index, vals);
                return true;
            }

            // Next part is a Literal: locate top-level token-bounded occurrences of `next_lit`.
            if let WenTemplatePart::Literal(next_lit) = &parts[1] {
                let occs = find_all_top_level_bounded(s, next_lit);
                for pos in occs {
                    let captured = s[..pos].trim();
                    if captured.is_empty() {
                        continue;
                    }
                    let Some(vals) = split_slot_value(captured, kind, separator.as_deref()) else {
                        continue;
                    };
                    let rem = &s[pos + next_lit.len()..];
                    let mut sub_caps = caps.clone();
                    sub_caps.insert(*slot_index, vals);
                    if match_parts_rec(rem, &parts[2..], &mut sub_caps) {
                        *caps = sub_caps;
                        return true;
                    }
                }
                return false;
            }

            // Adjacent slots (no literal between them): peel off one primary token for the first slot.
            if let Ok(prims) = split_top_level_primaries(s, Span::default()) {
                if prims.len() >= 2 {
                    let first = prims[0].trim();
                    let offset = s.find(first).unwrap_or(0) + first.len();
                    let rem = s[offset..].trim();
                    if let Some(vals) = split_slot_value(first, kind, separator.as_deref()) {
                        let mut sub_caps = caps.clone();
                        sub_caps.insert(*slot_index, vals);
                        if match_parts_rec(rem, &parts[1..], &mut sub_caps) {
                            *caps = sub_caps;
                            return true;
                        }
                    }
                }
            }
            false
        }
    }
}

fn split_slot_value(
    captured: &str,
    kind: &OpSlotKind,
    separator: Option<&str>,
) -> Option<Vec<String>> {
    if *kind == OpSlotKind::Variadic {
        let sep = separator.unwrap_or(",");
        let segs = split_top_level_delim(captured, sep);
        if segs.is_empty() || segs.iter().any(|x| x.trim().is_empty()) {
            return None;
        }
        Some(segs.into_iter().map(|x| String::from(x.trim())).collect())
    } else {
        Some(vec![String::from(captured)])
    }
}

fn try_parse_fallback_op_call(
    s: &str,
    span: Span,
    env: &OpEnv,
    depth: u32,
) -> Result<Option<(String, String)>, SexprError> {
    let Some(lparen) = s.find('(') else {
        return Ok(None);
    };
    if !s.ends_with(')') {
        return Ok(None);
    }
    let head = s[..lparen].trim();
    if head.is_empty() || head.contains(char::is_whitespace) || !env.ops.contains_key(head) {
        return Ok(None);
    }
    let inner = &s[lparen + 1..s.len() - 1];
    if !is_balanced(inner) {
        return Ok(None);
    }
    let mut args = Vec::new();
    for seg in split_top_level_commas(inner) {
        let t = seg.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(rest) = t.strip_prefix(':') {
            let (kw, val_raw) = take_first_word(rest).ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "具名槽位缺少名称")
            })?;
            let val = parse_wen_term(val_raw.trim(), span, env, depth + 1)?;
            args.push(format!(":{kw} {val}"));
        } else {
            args.push(parse_wen_term(t, span, env, depth + 1)?);
        }
    }
    Ok(Some((String::from(head), format!("({head} {})", args.join(" ")))))
}

// =========================================================================
// 4. Deterministic Delimiter / Nesting Scanners (`#![no_std]`)
// =========================================================================

fn is_word_char(ch: char) -> bool {
    !ch.is_whitespace()
        && !matches!(
            ch,
            '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';' | ':' | '"'
                | '，' | '；' | '：' | '。' | '「' | '」' | '〔' | '〕'
                | '→' | '∧' | '='
        )
}

fn starts_with_bounded(s: &str, lit: &str) -> bool {
    if !s.starts_with(lit) {
        return false;
    }
    let ends_word = lit.chars().last().is_some_and(is_word_char);
    if !ends_word {
        return true;
    }
    match s[lit.len()..].chars().next() {
        None => true,
        Some(next) => !is_word_char(next),
    }
}

fn is_bounded_at(s: &str, pos: usize, lit: &str) -> bool {
    let starts_word = lit.chars().next().is_some_and(is_word_char);
    let ends_word = lit.chars().last().is_some_and(is_word_char);
    if starts_word && pos > 0 {
        if let Some(prev) = s[..pos].chars().last() {
            if is_word_char(prev) {
                return false;
            }
        }
    }
    if ends_word {
        if let Some(next) = s[pos + lit.len()..].chars().next() {
            if is_word_char(next) {
                return false;
            }
        }
    }
    true
}

fn strip_leading_kw<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    if starts_with_bounded(s, kw) {
        Some(&s[kw.len()..])
    } else {
        None
    }
}

fn strip_trailing_kw<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let t = s.trim_end();
    if !t.ends_with(kw) {
        return None;
    }
    let start = t.len() - kw.len();
    if start > 0 {
        let prev = t[..start].chars().last()?;
        if is_word_char(prev) {
            return None;
        }
    }
    Some(&t[..start])
}

/// Advance past `"..."` or `「...」` starting at `i` in `s`.
fn skip_quoted(s: &str, i: usize) -> usize {
    let bytes = s.as_bytes();
    let ch = s[i..].chars().next().unwrap();
    let close = if ch == '"' { '"' } else { '」' };
    let mut j = i + ch.len_utf8();
    while j < bytes.len() {
        let c = s[j..].chars().next().unwrap();
        j += c.len_utf8();
        if c == '\\' && j < bytes.len() {
            let e = s[j..].chars().next().unwrap();
            j += e.len_utf8();
            continue;
        }
        if c == close {
            break;
        }
    }
    j
}

/// Walk `s` invoking `on_top(byte_pos)` at every top-level byte offset
/// (outside `(...)`, `[...]`, `{...}`, `"..."`, `「...」`, and `析`/`步证`..`止`).
fn visit_top_level(s: &str, mut on_top: impl FnMut(usize) -> bool) {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut depth: i32 = 0;
    let mut block_depth: i32 = 0;

    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        if ch == '"' || ch == '「' {
            i = skip_quoted(s, i);
            continue;
        }
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                i += 1;
                continue;
            }
            ')' | ']' | '}' => {
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 {
            if s[i..].starts_with("析") && is_bounded_at(s, i, "析") {
                if block_depth == 0 && !on_top(i) {
                    return;
                }
                block_depth += 1;
                i += "析".len();
                continue;
            }
            if s[i..].starts_with("步证") && is_bounded_at(s, i, "步证") {
                if block_depth == 0 && !on_top(i) {
                    return;
                }
                block_depth += 1;
                i += "步证".len();
                continue;
            }
            if s[i..].starts_with("止") && is_bounded_at(s, i, "止") {
                if block_depth > 0 {
                    block_depth -= 1;
                }
                i += "止".len();
                continue;
            }
            if block_depth == 0 && !on_top(i) {
                return;
            }
        }
        i += ch.len_utf8();
    }
}

fn find_top_level_str(s: &str, needle: &str) -> Option<usize> {
    let mut found = None;
    visit_top_level(s, |pos| {
        if s[pos..].starts_with(needle) {
            found = Some(pos);
            false
        } else {
            true
        }
    });
    found
}

fn find_top_level_colon(s: &str) -> Option<usize> {
    let mut found = None;
    visit_top_level(s, |pos| {
        if s.as_bytes()[pos] == b':' {
            let next_is_eq = s.as_bytes().get(pos + 1) == Some(&b'=');
            if !next_is_eq {
                found = Some(pos);
                return false;
            }
        }
        true
    });
    found
}

fn find_top_level_kw(s: &str, kw: &str) -> Option<usize> {
    let mut found = None;
    visit_top_level(s, |pos| {
        if s[pos..].starts_with(kw) && is_bounded_at(s, pos, kw) {
            found = Some(pos);
            false
        } else {
            true
        }
    });
    found
}

fn find_all_top_level_bounded(s: &str, lit: &str) -> Vec<usize> {
    let mut out = Vec::new();
    visit_top_level(s, |pos| {
        if s[pos..].starts_with(lit) && is_bounded_at(s, pos, lit) {
            out.push(pos);
        }
        true
    });
    out
}

fn split_top_level_delim<'a>(s: &'a str, delim: &str) -> Vec<&'a str> {
    let mut cuts = Vec::new();
    let mut last_cut_end = 0usize;
    visit_top_level(s, |pos| {
        if pos >= last_cut_end && s[pos..].starts_with(delim) && is_bounded_at(s, pos, delim) {
            cuts.push(pos);
            last_cut_end = pos + delim.len();
        }
        true
    });
    if cuts.is_empty() {
        return vec![s];
    }
    let mut out = Vec::with_capacity(cuts.len() + 1);
    let mut start = 0usize;
    for pos in cuts {
        out.push(&s[start..pos]);
        start = pos + delim.len();
    }
    out.push(&s[start..]);
    out
}

fn split_top_level_kw<'a>(s: &'a str, kw: &str) -> Vec<&'a str> {
    split_top_level_delim(s, kw)
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut cuts: Vec<(usize, usize)> = Vec::new();
    visit_top_level(s, |pos| {
        if s.as_bytes()[pos] == b',' {
            cuts.push((pos, 1));
        } else if s[pos..].starts_with('，') {
            cuts.push((pos, '，'.len_utf8()));
        }
        true
    });
    let mut out = Vec::with_capacity(cuts.len() + 1);
    let mut start = 0usize;
    for (pos, len) in cuts {
        out.push(&s[start..pos]);
        start = pos + len;
    }
    out.push(&s[start..]);
    out
}

fn split_top_level_bar(s: &str) -> Vec<&str> {
    let mut cuts = Vec::new();
    visit_top_level(s, |pos| {
        if s.as_bytes()[pos] == b'|' {
            let prev_ok = pos == 0 || s[..pos].chars().last().is_some_and(|c| c.is_whitespace());
            let next_ok = s[pos + 1..].chars().next().is_none_or(|c| c.is_whitespace());
            if prev_ok && next_ok {
                cuts.push(pos);
            }
        }
        true
    });
    let mut out = Vec::with_capacity(cuts.len() + 1);
    let mut start = 0usize;
    for pos in cuts {
        out.push(&s[start..pos]);
        start = pos + 1;
    }
    out.push(&s[start..]);
    out
}

fn split_top_level_eq(s: &str) -> Vec<&str> {
    let mut cuts = Vec::new();
    visit_top_level(s, |pos| {
        if s.as_bytes()[pos] == b'=' {
            let prev_is_colon = pos > 0 && s.as_bytes()[pos - 1] == b':';
            let next_is_gt = s.as_bytes().get(pos + 1) == Some(&b'>');
            if !prev_is_colon && !next_is_gt {
                cuts.push(pos);
            }
        }
        true
    });
    let mut out = Vec::with_capacity(cuts.len() + 1);
    let mut start = 0usize;
    for pos in cuts {
        out.push(&s[start..pos]);
        start = pos + 1;
    }
    out.push(&s[start..]);
    out
}

fn split_top_level_primaries(s: &str, span: Span) -> Result<Vec<String>, SexprError> {
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if ch == '(' {
            let (inner, rem) = take_delimited(&s[i..], '(', ')').ok_or_else(|| {
                SexprError::new("E-WEN-PARSE", span, "圆括号 `(...)` 未闭合")
            })?;
            let consumed = s[i..].len() - rem.len();
            let _ = inner;
            out.push(String::from(&s[i..i + consumed]));
            i += consumed;
            continue;
        }
        if ch == '"' {
            let end = skip_quoted(s, i);
            out.push(String::from(&s[i..end]));
            i = end;
            continue;
        }
        // Check `成(...)`, `省型(...)`, `省境(...)` as single primaries!
        let mut matched_call = false;
        for kw in ["成", "省型", "省境"] {
            if s[i..].starts_with(kw) && s[i + kw.len()..].starts_with('(') {
                if let Some((_, rem)) = take_delimited(&s[i + kw.len()..], '(', ')') {
                    let consumed = s[i..].len() - rem.len();
                    out.push(String::from(&s[i..i + consumed]));
                    i += consumed;
                    matched_call = true;
                    break;
                }
            }
        }
        if matched_call {
            continue;
        }

        let start = i;
        while i < bytes.len() {
            let c = s[i..].chars().next().unwrap();
            if c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | '{' | '}' | '"' | '「' | '」') {
                break;
            }
            i += c.len_utf8();
        }
        if i == start {
            return Err(SexprError::new(
                "E-WEN-PARSE",
                span,
                format!("意外字符 `{}`", &s[i..i + ch.len_utf8()]),
            ));
        }
        out.push(String::from(&s[start..i]));
    }
    if out.is_empty() {
        return Err(SexprError::new("E-WEN-PARSE", span, "空项"));
    }
    Ok(out)
}

fn is_balanced(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut p = 0i32;
    let mut b = 0i32;
    let mut c = 0i32;
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        if ch == '"' || ch == '「' {
            i = skip_quoted(s, i);
            continue;
        }
        match ch {
            '(' => p += 1,
            ')' => {
                p -= 1;
                if p < 0 {
                    return false;
                }
            }
            '[' => b += 1,
            ']' => {
                b -= 1;
                if b < 0 {
                    return false;
                }
            }
            '{' => c += 1,
            '}' => {
                c -= 1;
                if c < 0 {
                    return false;
                }
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    p == 0 && b == 0 && c == 0
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.starts_with('(') && t.ends_with(')') {
            let inner = &t[1..t.len() - 1];
            if is_balanced(inner) && !inner.trim_start().starts_with('@') {
                s = inner;
                continue;
            }
        }
        return t;
    }
}

fn take_delimited(s: &str, open: char, close: char) -> Option<(&str, &str)> {
    if !s.starts_with(open) {
        return None;
    }
    let bytes = s.as_bytes();
    let mut i = open.len_utf8();
    let mut depth = 1i32;
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        if ch == '"' || ch == '「' {
            i = skip_quoted(s, i);
            continue;
        }
        if ch == open {
            depth += 1;
        } else if ch == close {
            depth -= 1;
            if depth == 0 {
                return Some((&s[open.len_utf8()..i], &s[i + close.len_utf8()..]));
            }
        }
        i += ch.len_utf8();
    }
    None
}

fn take_guillemet(s: &str, span: Span) -> Result<(String, &str), SexprError> {
    if !s.starts_with('「') {
        return Err(SexprError::new("E-WEN-PARSE", span, "期望 `「...」` 引号内容"));
    }
    let bytes = s.as_bytes();
    let mut i = '「'.len_utf8();
    let mut out = String::new();
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        i += ch.len_utf8();
        if ch == '\\' && i < bytes.len() {
            let esc = s[i..].chars().next().unwrap();
            i += esc.len_utf8();
            out.push(esc);
            continue;
        }
        if ch == '」' {
            return Ok((out, &s[i..]));
        }
        out.push(ch);
    }
    Err(SexprError::new("E-WEN-PARSE", span, "`「...」` 未闭合"))
}

fn take_quoted_str(s: &str, span: Span) -> Result<(String, &str), SexprError> {
    if !s.starts_with('"') {
        return Err(SexprError::new("E-WEN-PARSE", span, "期望字符串 `\"...\"`"));
    }
    let bytes = s.as_bytes();
    let mut i = 1usize;
    let mut out = String::new();
    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap();
        i += ch.len_utf8();
        if ch == '\\' && i < bytes.len() {
            let esc = s[i..].chars().next().unwrap();
            i += esc.len_utf8();
            match esc {
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                other => out.push(other),
            }
            continue;
        }
        if ch == '"' {
            return Ok((out, &s[i..]));
        }
        out.push(ch);
    }
    Err(SexprError::new("E-WEN-PARSE", span, "字符串未闭合"))
}

fn take_first_word(s: &str) -> Option<(&str, &str)> {
    let t = s.trim_start();
    if t.is_empty() {
        return None;
    }
    let mut end = 0usize;
    for (idx, ch) in t.char_indices() {
        if ch.is_whitespace() || matches!(ch, '(' | ')' | '{' | '}' | '[' | ']' | ':' | '：' | ',' | '，' | '。' | '「' | '」') {
            end = idx;
            break;
        }
        end = idx + ch.len_utf8();
    }
    if end == 0 {
        None
    } else {
        Some((&t[..end], &t[end..]))
    }
}

fn take_atom_or_str(s: &str, span: Span) -> Result<(String, &str), SexprError> {
    let t = s.trim_start();
    if t.starts_with('"') {
        let (val, rem) = take_quoted_str(t, span)?;
        Ok((format_quoted_str(&val), rem))
    } else {
        let (w, rem) = take_first_word(t).ok_or_else(|| {
            SexprError::new("E-WEN-PARSE", span, "期望标识符或字符串")
        })?;
        Ok((String::from(w), rem))
    }
}

fn parse_comma_atom_list(inner: &str, span: Span) -> Result<Vec<String>, SexprError> {
    let mut out = Vec::new();
    for item in split_top_level_commas(inner) {
        let t = item.trim();
        if t.is_empty() {
            continue;
        }
        let (v, rem) = take_atom_or_str(t, span)?;
        if !rem.trim().is_empty() {
            return Err(SexprError::new("E-WEN-PARSE", span, format!("列表项存在多余内容：{}", preview_snippet(t))));
        }
        out.push(v);
    }
    Ok(out)
}

fn preview_snippet(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars().take(48) {
        out.push(ch);
    }
    out
}

/// Shared `#![no_std]` hash-pinned round-trip verifier for `wen_zh` output.
///
/// Re-compiles `rendered_wen_zh` via [`compile_wen_zh`] and verifies bitwise
/// identity of chapter count, `operators_sha256`, Stratum C audit count, and
/// every chapter's `id`, `face_hex`, `root_hex`, `wall_bits`, and
/// `dual_edition_verified`.
pub fn verify_wen_zh_roundtrip(
    orig: &SexprCompileResult,
    rendered_wen_zh: &str,
) -> Result<(), String> {
    let rt = compile_wen_zh(rendered_wen_zh)
        .map_err(|e| format!("round-trip re-compile failed: {e}"))?;
    if orig.bundle.chapters.len() != rt.bundle.chapters.len() {
        return Err(format!(
            "round-trip chapter count drift: {} vs {}",
            orig.bundle.chapters.len(),
            rt.bundle.chapters.len()
        ));
    }
    if orig.operators_sha256 != rt.operators_sha256 {
        return Err(format!(
            "round-trip operators_sha256 drift: {} vs {}",
            orig.operators_sha256, rt.operators_sha256
        ));
    }
    if orig.audits.len() != rt.audits.len() {
        return Err(format!(
            "round-trip audit count drift: {} vs {}",
            orig.audits.len(),
            rt.audits.len()
        ));
    }
    for (c0, c1) in orig.bundle.chapters.iter().zip(rt.bundle.chapters.iter()) {
        if c0.id != c1.id
            || c0.face_hex != c1.face_hex
            || c0.root_hex != c1.root_hex
            || c0.wall_bits != c1.wall_bits
            || !c1.dual_edition_verified
        {
            return Err(format!(
                "round-trip hash drift on `{}`: face {} vs {}, root {} vs {}, wall_bits 0x{:02x} vs 0x{:02x}, dual={}",
                c0.id,
                c0.face_hex,
                c1.face_hex,
                c0.root_hex,
                c1.root_hex,
                c0.wall_bits,
                c1.wall_bits,
                c1.dual_edition_verified
            ));
        }
    }
    Ok(())
}
