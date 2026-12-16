//! Deterministic bracketless `wen4_grammar_v1` parser for Track B `立运曰` modules.
//!
//! Handles:
//! - Top-level `立定域曰`, `立型曰`, `立通域曰`, `立映曰`, `立境曰`, `立定曰`, `立律曰…毕。`,
//!   `立运曰…乃止。`, `辞曰「…」`, `闻曰「…」`, `愿曰「…」`, `立纪年曰`
//! - Structured `立运曰` bodies: `令`, `易`, `循至…乃止：`, `分…合归`, `若…则…不然`, `返`
//! - Exact Chinese numerals and 9-level `i64` arithmetic/comparison/bitwise/field/call expressions.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use core::cell::RefCell;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ast::{
    AdtDecl, BinOpKind, BranchArm, ChronicleNote, CtorDecl, ExecExpr, ExecFnDecl, ExecStmt,
    ParsedModule, RecordDecl, TheoremDecl, WallTaint,
};
use crate::error::ExecError;
use crate::hygiene::check_wen4_hygiene;
use crate::wasm_emit::{FallbackKind, FallbackRead};

fn trim_punct(s: &str) -> &str {
    s.trim().trim_end_matches(&['。', '；', '，', '：', '、'][..])
}

fn extract_quoted(s: &str) -> Option<String> {
    let start = s.find('「')?;
    let rest = &s[start + '「'.len_utf8()..];
    let end = rest.find('」')?;
    Some(rest[..end].to_string())
}

/// Parse Chinese numerals (`零`, `一`..`九`, `十`, `一百二十八`, `十二万三千四百五十六`, `负一`, etc.).
pub fn parse_chinese_numeral(s: &str) -> Option<i64> {
    let s = s.trim();
    if s.is_empty() {
        return None;
    }
    if let Ok(n) = s.parse::<i64>() {
        return Some(n);
    }
    let (neg, body) = if let Some(rest) = s.strip_prefix('负') {
        (true, rest)
    } else {
        (false, s)
    };
    if body.is_empty() {
        return None;
    }
    let mut total: i64 = 0;
    let mut section: i64 = 0;
    let mut cur: i64 = 0;
    let mut saw_any = false;
    for ch in body.chars() {
        let d = match ch {
            '零' | '〇' => Some(0),
            '一' => Some(1),
            '二' | '两' => Some(2),
            '三' => Some(3),
            '四' => Some(4),
            '五' => Some(5),
            '六' => Some(6),
            '七' => Some(7),
            '八' => Some(8),
            '九' => Some(9),
            _ => None,
        };
        if let Some(v) = d {
            cur = v;
            saw_any = true;
            continue;
        }
        match ch {
            '十' => {
                let coeff = if cur == 0 { 1 } else { cur };
                section = section.checked_add(coeff.checked_mul(10)?)?;
                cur = 0;
                saw_any = true;
            }
            '百' => {
                let coeff = if cur == 0 { 1 } else { cur };
                section = section.checked_add(coeff.checked_mul(100)?)?;
                cur = 0;
                saw_any = true;
            }
            '千' => {
                let coeff = if cur == 0 { 1 } else { cur };
                section = section.checked_add(coeff.checked_mul(1000)?)?;
                cur = 0;
                saw_any = true;
            }
            '万' => {
                let sec = section.checked_add(cur)?;
                let coeff = if sec == 0 { 1 } else { sec };
                total = total.checked_add(coeff.checked_mul(10_000)?)?;
                section = 0;
                cur = 0;
                saw_any = true;
            }
            '亿' => {
                let sec = section.checked_add(cur)?;
                let coeff = if sec == 0 { 1 } else { sec };
                total = total.checked_add(coeff.checked_mul(100_000_000)?)?;
                section = 0;
                cur = 0;
                saw_any = true;
            }
            _ => return None,
        }
    }
    if !saw_any {
        return None;
    }
    total = total.checked_add(section)?.checked_add(cur)?;
    Some(if neg { -total } else { total })
}

/// Parse parameter list `甲、乙皆属型一、丙属型二` -> `[(甲, 型一), (乙, 型一), (丙, 型二)]`.
fn parse_typed_params(raw: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut pending: Vec<String> = Vec::new();
    for item in raw.split('、') {
        let t = trim_punct(item);
        if t.is_empty() {
            continue;
        }
        if let Some((name, ty)) = t.split_once("皆属") {
            let n = name.trim();
            if !n.is_empty() {
                pending.push(n.to_string());
            }
            let ty_s = trim_punct(ty).to_string();
            for p in pending.drain(..) {
                out.push((p, ty_s.clone()));
            }
        } else if let Some((name, ty)) = t.split_once('属') {
            let n = name.trim();
            let ty_s = trim_punct(ty).to_string();
            if !pending.is_empty() {
                for p in pending.drain(..) {
                    out.push((p, ty_s.clone()));
                }
            }
            if !n.is_empty() {
                out.push((n.to_string(), ty_s));
            }
        } else {
            pending.push(t.to_string());
        }
    }
    for p in pending {
        out.push((p, String::from("自然数")));
    }
    out
}

/// Split top-level declarations across a Wen 4.0 file, respecting `「...」`, `立律曰...毕。`,
/// and `立运曰...乃止。`.
fn split_top_level(source: &str) -> Result<Vec<String>, ExecError> {
    let mut out = Vec::new();
    let bytes = source.as_bytes();
    let mut pos = 0usize;

    while pos < bytes.len() {
        while pos < bytes.len() {
            let ch = source[pos..].chars().next().unwrap();
            if ch.is_whitespace() {
                pos += ch.len_utf8();
            } else {
                break;
            }
        }
        if pos >= bytes.len() {
            break;
        }
        let start = pos;
        let rest = &source[start..];

        // 1. `立运曰...乃止。`
        if rest.starts_with("立运曰") {
            let mut cur = start;
            let mut quote_depth = 0usize;
            let mut found_end = false;
            while cur < bytes.len() {
                let tail = &source[cur..];
                if tail.starts_with('「') {
                    quote_depth += 1;
                    cur += '「'.len_utf8();
                    continue;
                }
                if tail.starts_with('」') {
                    quote_depth = quote_depth.saturating_sub(1);
                    cur += '」'.len_utf8();
                    continue;
                }
                if quote_depth == 0 && tail.starts_with("乃止。") {
                    cur += "乃止。".len();
                    found_end = true;
                    break;
                }
                let ch = tail.chars().next().unwrap();
                cur += ch.len_utf8();
            }
            if !found_end {
                let name = rest["立运曰".len()..]
                    .split(&['，', '：'][..])
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                return Err(ExecError::UnclosedExecDecl { name });
            }
            out.push(source[start..cur].trim().to_string());
            pos = cur;
            continue;
        }

        // 2. `立律曰...毕。`
        if rest.starts_with("立律曰") {
            let mut cur = start;
            let mut quote_depth = 0usize;
            let mut proof_depth = 0usize;
            let mut in_proof = false;
            while cur < bytes.len() {
                let tail = &source[cur..];
                if tail.starts_with('「') {
                    quote_depth += 1;
                    cur += '「'.len_utf8();
                    continue;
                }
                if tail.starts_with('」') {
                    quote_depth = quote_depth.saturating_sub(1);
                    cur += '」'.len_utf8();
                    continue;
                }
                if quote_depth == 0 {
                    if tail.starts_with("证：") {
                        in_proof = true;
                        proof_depth = 1;
                        cur += "证：".len();
                        continue;
                    }
                    if in_proof && tail.starts_with("先证") {
                        proof_depth += 1;
                        cur += "先证".len();
                        continue;
                    }
                    if in_proof && tail.starts_with("小毕") {
                        proof_depth = proof_depth.saturating_sub(1).max(1);
                        cur += "小毕".len();
                        continue;
                    }
                    if in_proof && proof_depth == 1 && tail.starts_with("毕。") {
                        cur += "毕。".len();
                        break;
                    }
                }
                let ch = tail.chars().next().unwrap();
                cur += ch.len_utf8();
            }
            out.push(source[start..cur].trim().to_string());
            pos = cur;
            continue;
        }

        // 3. `辞曰「...」` / `闻曰「...」` / `愿曰「...」` (period may be inside `「...」`)
        if rest.starts_with("辞曰") || rest.starts_with("闻曰") || rest.starts_with("愿曰") {
            let mut cur = start;
            let mut quote_depth = 0usize;
            let mut saw_quote = false;
            while cur < bytes.len() {
                let ch = source[cur..].chars().next().unwrap();
                cur += ch.len_utf8();
                if ch == '「' {
                    quote_depth += 1;
                    saw_quote = true;
                } else if ch == '」' {
                    quote_depth = quote_depth.saturating_sub(1);
                    if saw_quote && quote_depth == 0 {
                        let next_ch = source[cur..].chars().find(|c| !c.is_whitespace());
                        if !matches!(next_ch, Some('，' | '。' | '；')) {
                            break;
                        }
                    }
                } else if quote_depth == 0 && ch == '。' {
                    break;
                }
            }
            out.push(source[start..cur].trim().to_string());
            pos = cur;
            continue;
        }

        // 4. General top-level declaration ending with `。` outside `「...」`
        let mut cur = start;
        let mut quote_depth = 0usize;
        while cur < bytes.len() {
            let ch = source[cur..].chars().next().unwrap();
            cur += ch.len_utf8();
            if ch == '「' {
                quote_depth += 1;
            } else if ch == '」' {
                quote_depth = quote_depth.saturating_sub(1);
            } else if quote_depth == 0 && ch == '。' {
                break;
            }
        }
        let item = source[start..cur].trim();
        if !item.is_empty() {
            out.push(item.to_string());
        }
        pos = cur;
    }

    Ok(out)
}

#[derive(Clone, Debug)]
struct BodyClause {
    indent: usize,
    text: String,
}

struct ParseEnv<'a> {
    known_ctors: &'a BTreeMap<String, i64>,
    ctor_fields: &'a BTreeMap<String, Vec<String>>,
    /// Constructor -> declared field types (parallel to `ctor_fields`).
    ctor_field_types: &'a BTreeMap<String, Vec<String>>,
    /// Constructor -> the `立型曰` ADT that declares it.
    ctor_adt: &'a BTreeMap<String, String>,
    known_records: &'a BTreeMap<String, Vec<String>>,
    known_fns: &'a [String],
    known_fn_arities: &'a BTreeMap<String, usize>,
    /// Variables bound so far in the current routine (params + earlier `令`/`求`/`易` + `败` from `CallStmt`).
    defined_vars: RefCell<BTreeSet<String>>,
    /// Linked work-stack locals bound via `单帧以`/`单对以`/`访帧以`/`初帧标位` in the current routine.
    stack_vars: RefCell<Vec<String>>,
    /// Dynamic `序阵` locals active in the current routine.
    array_vars: RefCell<BTreeSet<String>>,
    /// ADT payload locals unpacked from explicit work-stack frames (`弹出顶帧` / `弹出顶对` / `访帧`).
    adt_vars: RefCell<BTreeSet<String>>,
    /// Scoped constructor field bindings `(base_var, byte_offset)` inside `分<adt_var>造子为枝` arms.
    active_ctor_fields: RefCell<BTreeMap<String, (String, u32)>>,
    /// Nesting depth of `LoopUntil` statements (`resolved_loop_depth` counts loops with resolved `stop_cond`).
    loop_depth: RefCell<usize>,
    resolved_loop_depth: RefCell<usize>,
    /// Clauses of the routine currently being parsed (for local `空序阵` liveness detection).
    routine_clauses: RefCell<Vec<String>>,
    /// Diagnostics side channel: body clauses the structured parser stepped over without
    /// producing any statement (they never reach the AST). Recording here does not change parsing.
    skipped: RefCell<Vec<String>>,
    /// Diagnostics side channel: expression fallbacks the AST no longer shows (record literal
    /// padding/truncation, empty expressions). Recording here does not change parsing.
    expr_fallbacks: RefCell<Vec<FallbackRead>>,
    /// The outermost simple clause being parsed (context text for `EmptyExpr`), or empty.
    cur_clause: RefCell<String>,
}

impl ParseEnv<'_> {
    fn note_fallback(&self, kind: FallbackKind, text: String) {
        self.expr_fallbacks.borrow_mut().push(FallbackRead {
            kind,
            text,
            fresh_slot: false,
        });
    }

    fn top_stack_var(&self) -> Option<String> {
        self.stack_vars.borrow().last().cloned()
    }

    fn unique_ctor_field_offset(&self, field: &str) -> Option<u32> {
        let mut found: Option<usize> = None;
        for fields in self.ctor_fields.values() {
            for (idx, fname) in fields.iter().enumerate() {
                if fname == field {
                    if let Some(prev) = found {
                        if prev != idx {
                            return None;
                        }
                    } else {
                        found = Some(idx);
                    }
                }
            }
        }
        found.map(|idx| ((idx + 1) * 8) as u32)
    }

    fn common_ctor_fields_for_tags(&self, base_var: &str, tags: &[String]) -> BTreeMap<String, (String, u32)> {
        let mut out = BTreeMap::new();
        if tags.is_empty() {
            return out;
        }
        let Some(first_fields) = self.ctor_fields.get(&tags[0]) else {
            return out;
        };
        for (idx, fname) in first_fields.iter().enumerate() {
            if tags[1..].iter().all(|t| {
                self.ctor_fields
                    .get(t)
                    .and_then(|fs| fs.get(idx))
                    .map(|f| f == fname)
                    .unwrap_or(false)
            }) {
                out.insert(
                    fname.clone(),
                    (base_var.to_string(), ((idx + 1) * 8) as u32),
                );
            }
        }
        out
    }

    fn parse_frame_arg(&self, raw: &str) -> ExecExpr {
        let t = trim_punct(raw);
        if t == "深度零" {
            return ExecExpr::IntLit(0);
        }
        if t == "深度继增一" && self.defined_vars.borrow().contains("现深") {
            return ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("现深"))));
        }
        parse_expr_env(t, self)
    }
}

fn routine_uses_live_array(name: &str, clauses: &[String]) -> bool {
    clauses.iter().any(|c| {
        (name == "值栈"
            && (c.contains("入值栈")
                || c.contains("自值栈弹")
                || c.contains("弹顶形")
                || c.contains("弹右左二形")))
            || (c.contains(name)
                && (c.contains("施采右阶极参以")
                    || c.contains("施采阶参集以")
                    || c.contains("弹出顶帧更新")))
    })
}

fn split_multi_ctor_tags(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    for part in raw.split('、') {
        for sub in part.split("或") {
            let t = trim_punct(sub);
            if !t.is_empty() {
                out.push(t.to_string());
            }
        }
    }
    out
}

/// Split a `立运曰` body into `(indent, clause)` entries at `；` / `。` / line-ending `：`,
/// preserving leading indentation for structured `循至…乃止：` loops and `分…合归` branches.
fn split_body_clauses(body: &str) -> Vec<BodyClause> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut cur_indent: Option<usize> = None;
    let mut line_indent = 0usize;
    let mut at_line_start = true;
    let mut quote_depth = 0usize;
    let mut pos = 0usize;

    let flush = |out: &mut Vec<BodyClause>, cur: &mut String, cur_indent: &mut Option<usize>| {
        let t = cur.trim();
        if !t.is_empty() {
            out.push(BodyClause {
                indent: cur_indent.unwrap_or(0),
                text: t.to_string(),
            });
        }
        cur.clear();
        *cur_indent = None;
    };

    while pos < body.len() {
        let tail = &body[pos..];
        let ch = tail.chars().next().unwrap();

        if ch == '\r' {
            pos += 1;
            continue;
        }
        if ch == '\n' {
            if quote_depth == 0 {
                let t = cur.trim();
                if t.ends_with('：') || t.ends_with('，') {
                    flush(&mut out, &mut cur, &mut cur_indent);
                }
            }
            at_line_start = true;
            line_indent = 0;
            pos += 1;
            continue;
        }
        if at_line_start {
            if ch == ' ' {
                line_indent += 1;
                pos += 1;
                continue;
            } else if ch == '\t' {
                line_indent += 2;
                pos += 1;
                continue;
            } else {
                at_line_start = false;
            }
        }

        if ch == '「' {
            if cur_indent.is_none() {
                cur_indent = Some(line_indent);
            }
            quote_depth += 1;
            cur.push(ch);
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' {
            quote_depth = quote_depth.saturating_sub(1);
            cur.push(ch);
            pos += ch.len_utf8();
            if quote_depth == 0 && cur.trim().starts_with("辞曰") {
                flush(&mut out, &mut cur, &mut cur_indent);
            }
            continue;
        }
        if quote_depth == 0 && (ch == '；' || ch == '。') {
            flush(&mut out, &mut cur, &mut cur_indent);
            pos += ch.len_utf8();
            continue;
        }

        if !ch.is_whitespace() && cur_indent.is_none() {
            cur_indent = Some(line_indent);
        }
        cur.push(ch);
        pos += ch.len_utf8();
    }
    flush(&mut out, &mut cur, &mut cur_indent);
    out
}

/// Parse an exact integer/boolean/record/constructor/field/call expression (`i64`, zero float).
pub fn parse_expr(raw: &str, known_ctors: &BTreeMap<String, i64>, known_fns: &[String]) -> ExecExpr {
    let empty_cfields = BTreeMap::new();
    let empty_ctypes = BTreeMap::new();
    let empty_cadt = BTreeMap::new();
    let empty_recs = BTreeMap::new();
    let empty_arities = BTreeMap::new();
    let env = ParseEnv {
        known_ctors,
        ctor_fields: &empty_cfields,
        ctor_field_types: &empty_ctypes,
        ctor_adt: &empty_cadt,
        known_records: &empty_recs,
        known_fns,
        known_fn_arities: &empty_arities,
        defined_vars: RefCell::new(BTreeSet::new()),
        stack_vars: RefCell::new(Vec::new()),
        array_vars: RefCell::new(BTreeSet::new()),
        adt_vars: RefCell::new(BTreeSet::new()),
        active_ctor_fields: RefCell::new(BTreeMap::new()),
        loop_depth: RefCell::new(0),
        resolved_loop_depth: RefCell::new(0),
        routine_clauses: RefCell::new(Vec::new()),
        skipped: RefCell::new(Vec::new()),
        expr_fallbacks: RefCell::new(Vec::new()),
        cur_clause: RefCell::new(String::new()),
    };
    parse_expr_env(raw, &env)
}

fn parse_expr_env(raw: &str, env: &ParseEnv<'_>) -> ExecExpr {
    let s = trim_punct(raw);
    if s.is_empty() {
        let ctx = env.cur_clause.borrow().clone();
        env.note_fallback(FallbackKind::EmptyExpr, ctx);
        return ExecExpr::IntLit(0);
    }

    // 0. Exact atomic constants, single-char codepoint literals `字「X」`, Chinese numerals,
    //    known ADT constructors, and 0-arg functions MUST be recognized BEFORE infix operator splitting!
    match s {
        "然" | "通" | "判然" | "全等" => return ExecExpr::IntLit(1),
        "否" | "判否" | "空字列" | "空序阵" => return ExecExpr::IntLit(0),
        "缺" => return ExecExpr::IntLit(-1),
        "取堆顶" => return ExecExpr::HeapTop,
        _ => {}
    }
    if s == "若全通则判然不然则判否" && env.defined_vars.borrow().contains("全通") {
        return ExecExpr::BinOp {
            op: BinOpKind::Neq,
            lhs: Box::new(ExecExpr::Var(String::from("全通"))),
            rhs: Box::new(ExecExpr::IntLit(0)),
        };
    }
    if s == "右形常偏置" && env.defined_vars.borrow().contains("右形") {
        return ExecExpr::FieldGet {
            base: Box::new(ExecExpr::Var(String::from("右形"))),
            field: String::from("常偏置"),
        };
    }
    if s == "参表为空" && env.defined_vars.borrow().contains("右形") {
        return ExecExpr::BinOp {
            op: BinOpKind::Eq,
            lhs: Box::new(ExecExpr::ArrayLen(Box::new(ExecExpr::FieldGet {
                base: Box::new(ExecExpr::Var(String::from("右形"))),
                field: String::from("参偏置序阵"),
            }))),
            rhs: Box::new(ExecExpr::IntLit(0)),
        };
    }
    if s == "逐参赋参取零" && env.array_vars.borrow().contains("全参") {
        if let Some(&ztag) = env.known_ctors.get("参取零") {
            return ExecExpr::ArrayMapConstVal {
                src: Box::new(ExecExpr::Var(String::from("全参"))),
                val: Box::new(ExecExpr::IntLit(ztag)),
            };
        }
    }
    if let Some(num_s) = s.strip_prefix("初帧标位") {
        if let Some(n) = parse_chinese_numeral(num_s) {
            return ExecExpr::FrameNew {
                prev: Box::new(ExecExpr::IntLit(0)),
                kind: 0,
                a0: Box::new(ExecExpr::IntLit(n)),
                a1: Box::new(ExecExpr::IntLit(0)),
                a2: Box::new(ExecExpr::IntLit(0)),
            };
        }
    }
    for (prefix, kind) in [("单帧以", 0i64), ("单对以", 0i64), ("访帧以", 1i64)] {
        if let Some(rest) = s.strip_prefix(prefix) {
            let args = split_call_args(rest);
            if args.len() == 2 && env.adt_vars.borrow().contains(args[0].trim()) {
                return ExecExpr::FrameNew {
                    prev: Box::new(ExecExpr::IntLit(0)),
                    kind,
                    a0: Box::new(ExecExpr::Var(args[0].trim().to_string())),
                    a1: Box::new(env.parse_frame_arg(&args[1])),
                    a2: Box::new(ExecExpr::IntLit(0)),
                };
            }
        }
    }
    if let Some(after_zi) = s.strip_prefix("字「") {
        if let Some(inner) = after_zi.strip_suffix('」') {
            let mut chars = inner.chars();
            if let (Some(ch), None) = (chars.next(), chars.next()) {
                return ExecExpr::IntLit(ch as u32 as i64);
            }
        }
    }
    if let Some(n) = parse_chinese_numeral(s) {
        return ExecExpr::IntLit(n);
    }
    if let Some(&tag) = env.known_ctors.get(s) {
        if env.ctor_fields.get(s).map_or(false, |f| f.is_empty()) {
            return ExecExpr::CtorApp {
                ctor: s.to_string(),
                args: Vec::new(),
            };
        }
        return ExecExpr::IntLit(tag);
    }
    if env.known_fns.iter().any(|f| f == s) {
        return ExecExpr::Var(s.to_string());
    }

    // 0b. Named record literal: `<RecordName>之<f1>同<v1>、<f2>同<v2>...`
    if let Some((rec_s, init_s)) = s.split_once('之') {
        let rec_name = rec_s.trim();
        if let Some(field_names) = env.known_records.get(rec_name) {
            if init_s.contains('同') {
                let mut field_map: BTreeMap<&str, ExecExpr> = BTreeMap::new();
                for part in init_s.split('、') {
                    if let Some((fn_s, val_s)) = part.trim().split_once('同') {
                        let fname = fn_s.trim();
                        let known = field_names.iter().any(|f| f == fname);
                        let val = parse_expr_env(val_s, env);
                        if !known || field_map.insert(fname, val).is_some() {
                            env.note_fallback(
                                FallbackKind::RecordTruncate,
                                format!("{}之{}", rec_name, fname),
                            );
                        }
                    } else {
                        env.note_fallback(
                            FallbackKind::RecordTruncate,
                            format!("{}之{}", rec_name, part.trim()),
                        );
                    }
                }
                let mut values = Vec::with_capacity(field_names.len());
                for fname in field_names {
                    values.push(field_map.remove(fname.as_str()).unwrap_or_else(|| {
                        env.note_fallback(FallbackKind::RecordPad, format!("{}之{}", rec_name, fname));
                        ExecExpr::IntLit(0)
                    }));
                }
                return ExecExpr::RecordLit {
                    record: rec_name.to_string(),
                    values,
                };
            }
        }
    }

    // 0c. Memory intrinsics, positional record literals, ADT constructor apps, or function calls
    //     when the prefix BEFORE the first `以` is an exact intrinsic / record / ctor / function!
    if let Some((head_s, args_s)) = s.split_once('以') {
        let head = head_s.trim();
        match head {
            "取字节" => {
                return ExecExpr::LoadU8(Box::new(parse_expr_env(args_s, env)));
            }
            "取长整" => {
                return ExecExpr::LoadI64(Box::new(parse_expr_env(args_s, env)));
            }
            "分堆" => {
                return ExecExpr::HeapAlloc(Box::new(parse_expr_env(args_s, env)));
            }
            _ => {}
        }
        if let Some(field_names) = env.known_records.get(head) {
            let mut values: Vec<ExecExpr> = split_call_args(args_s)
                .into_iter()
                .map(|a| parse_expr_env(&a, env))
                .collect();
            if values.len() != field_names.len() {
                let kind = if values.len() < field_names.len() {
                    FallbackKind::RecordPad
                } else {
                    FallbackKind::RecordTruncate
                };
                env.note_fallback(kind, format!("{}:{}/{}", head, values.len(), field_names.len()));
            }
            values.resize(field_names.len(), ExecExpr::IntLit(0));
            return ExecExpr::RecordLit {
                record: head.to_string(),
                values,
            };
        }
        if env.known_ctors.contains_key(head) {
            let args = split_call_args(args_s)
                .into_iter()
                .map(|a| parse_expr_env(&a, env))
                .collect();
            return ExecExpr::CtorApp {
                ctor: head.to_string(),
                args,
            };
        }
        if !head.is_empty() && env.known_fns.iter().any(|f| f == head) {
            let args = split_call_args(args_s)
                .into_iter()
                .map(|a| parse_expr_env(&a, env))
                .collect();
            return ExecExpr::Call {
                callee: head.to_string(),
                args,
            };
        }
    }

    // 0d. Combinator lowering for Track B expressions:
    //     - OVS inversion `唯<arg>是<fn>` -> Call(fn, [arg])
    //     - Preposed instrument `以<inst><fn>[<obj>]` -> Call(fn, [inst, obj?])
    //     - Carrier anchor `<fn>于<arg>` -> Call(fn, [arg])
    if let Some(after_wei) = s.strip_prefix('唯') {
        if let Some((arg_s, fn_s)) = after_wei.split_once('是') {
            let fn_name = fn_s.trim();
            if !arg_s.trim().is_empty() && env.known_fns.iter().any(|f| f == fn_name) {
                return ExecExpr::Call {
                    callee: fn_name.to_string(),
                    args: vec![parse_expr_env(arg_s, env)],
                };
            }
        }
    }
    if let Some(after_yi) = s.strip_prefix('以') {
        let mut best: Option<(usize, &str)> = None;
        for f in env.known_fns {
            if let Some(pos) = after_yi.find(f.as_str()) {
                if pos > 0
                    && best.map_or(true, |(bp, bf)| {
                        pos < bp || (pos == bp && f.len() > bf.len())
                    })
                {
                    best = Some((pos, f.as_str()));
                }
            }
        }
        if let Some((pos, fn_name)) = best {
            let inst_s = after_yi[..pos].trim();
            let obj_s = after_yi[pos + fn_name.len()..].trim();
            let mut args = vec![parse_expr_env(inst_s, env)];
            if !obj_s.is_empty() {
                args.push(parse_expr_env(obj_s, env));
            }
            return ExecExpr::Call {
                callee: fn_name.to_string(),
                args,
            };
        }
    }
    if let Some((head_s, anchor_s)) = s.split_once('于') {
        let head = head_s.trim();
        let anchor = anchor_s.trim();
        if !head.is_empty() && !anchor.is_empty() && env.known_fns.iter().any(|f| f == head) {
            return ExecExpr::Call {
                callee: head.to_string(),
                args: vec![parse_expr_env(anchor, env)],
            };
        }
    }

    // 1. Lowest precedence: logical `或`
    if let Some(rhs) = s.strip_prefix("缺或") {
        if !rhs.trim().is_empty() && env.defined_vars.borrow().contains("查缺") {
            return ExecExpr::BinOp {
                op: BinOpKind::Or,
                lhs: Box::new(ExecExpr::Var(String::from("查缺"))),
                rhs: Box::new(parse_expr_env(rhs, env)),
            };
        }
    }
    if let Some((l, r)) = split_top_op(s, "或") {
        return ExecExpr::BinOp {
            op: BinOpKind::Or,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
    }

    // 2. Logical `且` (plus classical conjunction `<lhs>同然而<rhs>`)
    if let Some((l, r)) = split_top_op(s, "且") {
        return ExecExpr::BinOp {
            op: BinOpKind::And,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
    }
    if let Some((lhs_pre, rhs)) = split_once_unquoted(s, "同然而") {
        if !lhs_pre.trim().is_empty() && !rhs.trim().is_empty() {
            let lhs_full = format!("{}同然", lhs_pre.trim());
            return ExecExpr::BinOp {
                op: BinOpKind::And,
                lhs: Box::new(parse_expr_env(&lhs_full, env)),
                rhs: Box::new(parse_expr_env(rhs, env)),
            };
        }
    }

    // 3. Relational predicates (longer multi-char operators before single-char!)
    //    Evaluated BEFORE prefix `非`? Wait: `非甲同然` vs `非壁之含验`!
    //    Check `非` AFTER `或`/`且`, BEFORE `同` ONLY when `非` does NOT negate a whole comparison;
    //    actually in `非壁之含验且非壁之含愿`, `且` already split it into `非壁之含验` (no `同`).
    //    In `非主宣壁之含闻且靶壁之含闻同然`, `且` already split it into `非主宣壁之含闻` and `靶壁之含闻同然`.
    //    So putting `非` right here (step 3) works cleanly for both!
    if let Some(inner) = s.strip_prefix('非') {
        if !inner.is_empty() {
            return ExecExpr::Not(Box::new(parse_expr_env(inner, env)));
        }
    }

    // 3b. ADT constructor tag predicate `<adt_var>为<Ctor>` (only for active kernel ADT variables)
    if let Some((lhs, rhs)) = s.split_once('为') {
        let lv = lhs.trim();
        let rv = rhs.trim();
        if env.adt_vars.borrow().contains(lv) {
            if let Some(&ctag) = env.known_ctors.get(rv) {
                return ExecExpr::BinOp {
                    op: BinOpKind::Eq,
                    lhs: Box::new(ExecExpr::CtorTagOf(Box::new(ExecExpr::Var(lv.to_string())))),
                    rhs: Box::new(ExecExpr::IntLit(ctag)),
                };
            }
        }
    }

    // 4. Relational predicates
    for (sym, op) in [
        ("严不及", BinOpKind::Lt),
        ("不小于", BinOpKind::Geq),
        ("不逾", BinOpKind::Leq),
        ("异于", BinOpKind::Neq),
        ("同", BinOpKind::Eq),
        ("异", BinOpKind::Neq),
        ("逾", BinOpKind::Gt),
    ] {
        if let Some((l, r)) = split_top_op(s, sym) {
            return ExecExpr::BinOp {
                op,
                lhs: Box::new(parse_expr_env(l, env)),
                rhs: Box::new(parse_expr_env(r, env)),
            };
        }
    }

    // 5. Bitwise operators
    for (sym, op) in [
        ("算术右移", BinOpKind::ShrS),
        ("位异或", BinOpKind::BitXor),
        ("位与", BinOpKind::BitAnd),
        ("位或", BinOpKind::BitOr),
        ("左移", BinOpKind::Shl),
        ("右移", BinOpKind::ShrU),
    ] {
        if let Some((l, r)) = split_top_op(s, sym) {
            return ExecExpr::BinOp {
                op,
                lhs: Box::new(parse_expr_env(l, env)),
                rhs: Box::new(parse_expr_env(r, env)),
            };
        }
    }

    // 6. Additive `益` / `损`
    if let Some((l, r)) = split_top_op_last(s, "益") {
        return ExecExpr::BinOp {
            op: BinOpKind::Add,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
    }
    if let Some((l, r)) = split_top_op_last(s, "损") {
        return ExecExpr::BinOp {
            op: BinOpKind::Sub,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
    }

    // 7. Multiplicative `乘` / `除` / `余`
    for (sym, op) in [
        ("乘", BinOpKind::Mul),
        ("除", BinOpKind::Div),
        ("余", BinOpKind::Rem),
    ] {
        if let Some((l, r)) = split_top_op_last(s, sym) {
            return ExecExpr::BinOp {
                op,
                lhs: Box::new(parse_expr_env(l, env)),
                rhs: Box::new(parse_expr_env(r, env)),
            };
        }
    }

    // 8. Prefix successor `继<expr>`
    if let Some(inner) = s.strip_prefix('继') {
        if !inner.is_empty() {
            return ExecExpr::Succ(Box::new(parse_expr_env(inner, env)));
        }
    }

    // 8b. Work-stack / dynamic `序阵` emptiness (`<stem>为空`) and length (`<stem>长度`)
    if let Some(stem_raw) = s.strip_suffix("为空") {
        let stem = stem_raw.trim();
        if env.stack_vars.borrow().iter().any(|v| v == stem) {
            return ExecExpr::BinOp {
                op: BinOpKind::Eq,
                lhs: Box::new(ExecExpr::Var(stem.to_string())),
                rhs: Box::new(ExecExpr::IntLit(0)),
            };
        }
        if env.array_vars.borrow().contains(stem) {
            return ExecExpr::BinOp {
                op: BinOpKind::Eq,
                lhs: Box::new(ExecExpr::ArrayLen(Box::new(ExecExpr::Var(stem.to_string())))),
                rhs: Box::new(ExecExpr::IntLit(0)),
            };
        }
        if let Some((base_v, byte_offset)) = env.active_ctor_fields.borrow().get(stem).cloned() {
            return ExecExpr::BinOp {
                op: BinOpKind::Eq,
                lhs: Box::new(ExecExpr::ArrayLen(Box::new(ExecExpr::CtorFieldGet {
                    base: Box::new(ExecExpr::Var(base_v)),
                    byte_offset,
                }))),
                rhs: Box::new(ExecExpr::IntLit(0)),
            };
        }
        if stem.ends_with("之参偏置序阵") || stem.ends_with("之子项序阵") {
            return ExecExpr::BinOp {
                op: BinOpKind::Eq,
                lhs: Box::new(ExecExpr::ArrayLen(Box::new(parse_expr_env(stem, env)))),
                rhs: Box::new(ExecExpr::IntLit(0)),
            };
        }
    }
    if let Some(stem_raw) = s.strip_suffix("长度") {
        let stem = stem_raw.trim();
        if env.array_vars.borrow().contains(stem) {
            return ExecExpr::ArrayLen(Box::new(ExecExpr::Var(stem.to_string())));
        }
        if stem.ends_with("之参偏置序阵") || stem.ends_with("之子项序阵") {
            return ExecExpr::ArrayLen(Box::new(parse_expr_env(stem, env)));
        }
    }

    // 9. Field projection `<base>之<field>`
    if let Some((base_s, field_s)) = split_top_op_last(s, "之") {
        if field_s == "该子项"
            && env.adt_vars.borrow().contains(base_s)
            && env.defined_vars.borrow().contains("标位")
        {
            return ExecExpr::ArrayGet {
                arr: Box::new(ExecExpr::CtorFieldGet {
                    base: Box::new(ExecExpr::Var(base_s.to_string())),
                    byte_offset: 8,
                }),
                idx: Box::new(ExecExpr::Var(String::from("标位"))),
            };
        }
        if env.adt_vars.borrow().contains(base_s) {
            if let Some(byte_offset) = env.unique_ctor_field_offset(field_s) {
                return ExecExpr::CtorFieldGet {
                    base: Box::new(ExecExpr::Var(base_s.to_string())),
                    byte_offset,
                };
            }
        }
        return ExecExpr::FieldGet {
            base: Box::new(parse_expr_env(base_s, env)),
            field: field_s.to_string(),
        };
    }

    if !env.defined_vars.borrow().contains(s) {
        if let Some((base_v, byte_offset)) = env.active_ctor_fields.borrow().get(s).cloned() {
            return ExecExpr::CtorFieldGet {
                base: Box::new(ExecExpr::Var(base_v)),
                byte_offset,
            };
        }
    }

    ExecExpr::Var(s.to_string())
}

fn op_boundary_ok(s: &str, idx: usize, op: &str) -> bool {
    let prev = s[..idx].chars().next_back();
    let next = s[idx + op.len()..].chars().next();
    match op {
        // Avoid matching `或` inside `位或` / `位异或`!
        "或" => !matches!(prev, Some('位' | '异')),
        // Avoid matching `异` inside `位异或` or `异于`!
        "异" => prev != Some('位') && next != Some('于'),
        // Avoid matching `逾` inside `不逾`!
        "逾" => prev != Some('不'),
        // Avoid matching `右移` inside `算术右移`!
        "右移" => prev != Some('术'),
        _ => true,
    }
}

fn split_top_op<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut q = 0usize;
    let mut pos = 0usize;
    while pos < s.len() {
        let rest = &s[pos..];
        let ch = rest.chars().next().unwrap();
        if ch == '「' {
            q += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' {
            q = q.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if q == 0 && rest.starts_with(op) && op_boundary_ok(s, pos, op) {
            let lhs = s[..pos].trim();
            let rhs = s[pos + op.len()..].trim();
            if !lhs.is_empty() && !rhs.is_empty() {
                return Some((lhs, rhs));
            }
        }
        pos += ch.len_utf8();
    }
    None
}

fn split_top_op_last<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut q = 0usize;
    let mut pos = 0usize;
    let mut found: Option<(&'a str, &'a str)> = None;
    while pos < s.len() {
        let rest = &s[pos..];
        let ch = rest.chars().next().unwrap();
        if ch == '「' {
            q += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' {
            q = q.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if q == 0 && rest.starts_with(op) && op_boundary_ok(s, pos, op) {
            let lhs = s[..pos].trim();
            let rhs = s[pos + op.len()..].trim();
            if !lhs.is_empty() && !rhs.is_empty() {
                found = Some((lhs, rhs));
            }
        }
        pos += ch.len_utf8();
    }
    found
}

fn split_call_args(args_s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut q = 0usize;
    let chars: Vec<char> = args_s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if ch == '「' {
            q += 1;
            cur.push(ch);
        } else if ch == '」' {
            q = q.saturating_sub(1);
            cur.push(ch);
        } else if q == 0 && ch == '、' {
            let t = trim_punct(&cur);
            if !t.is_empty() {
                out.push(t.to_string());
            }
            cur.clear();
        } else if q == 0 && ch == '与' && (i == 0 || chars[i - 1] != '位') {
            let t = trim_punct(&cur);
            if !t.is_empty() {
                out.push(t.to_string());
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
        i += 1;
    }
    let t = trim_punct(&cur);
    if !t.is_empty() {
        out.push(t.to_string());
    }
    out
}

fn split_once_unquoted<'a>(s: &'a str, pat: &str) -> Option<(&'a str, &'a str)> {
    let mut q = 0usize;
    let mut pos = 0usize;
    while pos < s.len() {
        let rest = &s[pos..];
        let ch = rest.chars().next().unwrap();
        if ch == '「' {
            q += 1;
            pos += ch.len_utf8();
            continue;
        }
        if ch == '」' {
            q = q.saturating_sub(1);
            pos += ch.len_utf8();
            continue;
        }
        if q == 0 && rest.starts_with(pat) {
            return Some((&s[..pos], &s[pos + pat.len()..]));
        }
        pos += ch.len_utf8();
    }
    None
}

fn expr_vars_resolved(expr: &ExecExpr, env: &ParseEnv<'_>) -> bool {
    match expr {
        ExecExpr::IntLit(_) | ExecExpr::HeapTop | ExecExpr::ArrayNew(_) => true,
        ExecExpr::Var(name) => {
            env.defined_vars.borrow().contains(name)
                || env.known_ctors.contains_key(name)
                || env.known_fn_arities.get(name).copied() == Some(0)
        }
        ExecExpr::FieldGet { base, field } => {
            expr_vars_resolved(base, env)
                && env
                    .known_records
                    .values()
                    .any(|fields| fields.iter().any(|f| f == field))
        }
        ExecExpr::Succ(e)
        | ExecExpr::Not(e)
        | ExecExpr::LoadU8(e)
        | ExecExpr::LoadI64(e)
        | ExecExpr::HeapAlloc(e)
        | ExecExpr::CtorTagOf(e)
        | ExecExpr::CtorFieldGet { base: e, .. }
        | ExecExpr::ArrayLen(e)
        | ExecExpr::ArrayPop(e) => expr_vars_resolved(e, env),
        ExecExpr::BinOp { lhs, rhs, .. }
        | ExecExpr::ArrayGet { arr: lhs, idx: rhs }
        | ExecExpr::StrEq { lhs, rhs }
        | ExecExpr::ArrayMapConstVal { src: lhs, val: rhs } => {
            expr_vars_resolved(lhs, env) && expr_vars_resolved(rhs, env)
        }
        ExecExpr::FrameNew { prev, a0, a1, a2, .. } => {
            expr_vars_resolved(prev, env)
                && expr_vars_resolved(a0, env)
                && expr_vars_resolved(a1, env)
                && expr_vars_resolved(a2, env)
        }
        ExecExpr::Call { callee, args } => {
            env.known_fn_arities.get(callee).copied() == Some(args.len())
                && args.iter().all(|a| expr_vars_resolved(a, env))
        }
        ExecExpr::RecordLit { values, .. } | ExecExpr::CtorApp { args: values, .. } => {
            values.iter().all(|v| expr_vars_resolved(v, env))
        }
    }
}

/// Try to parse a statement-level routine call `[施]<known_fn>以<args>` with exact arity and
/// fully resolved in-scope argument expressions (never miscompiling prose-tailed clauses).
fn try_parse_call_stmt(p: &str, env: &ParseEnv<'_>) -> Option<ExecExpr> {
    let s = p.strip_prefix('施').unwrap_or(p).trim();
    let (head_s, args_s) = split_once_unquoted(s, "以")?;
    let head = head_s.trim();
    let &arity = env.known_fn_arities.get(head)?;
    if split_once_unquoted(args_s, "，").is_some() {
        return None;
    }
    let raw_args = split_call_args(args_s);
    if raw_args.len() != arity {
        return None;
    }
    let fb_mark = env.expr_fallbacks.borrow().len();
    let args: Vec<ExecExpr> = raw_args
        .into_iter()
        .map(|a| parse_expr_env(&a, env))
        .collect();
    if env.expr_fallbacks.borrow().len() != fb_mark
        || !args.iter().all(|a| expr_vars_resolved(a, env))
    {
        env.expr_fallbacks.borrow_mut().truncate(fb_mark);
        return None;
    }
    Some(ExecExpr::Call {
        callee: head.to_string(),
        args,
    })
}

/// Parse a sequence of simple comma-separated statements (e.g. `令左器为甲数，令右器为乙数`).
fn parse_simple_stmts(clause: &str, env: &ParseEnv<'_>) -> Vec<ExecStmt> {
    let outermost = env.cur_clause.borrow().is_empty();
    if outermost {
        *env.cur_clause.borrow_mut() = clause.trim().to_string();
    }
    let out = parse_simple_stmts_inner(clause, env);
    if outermost {
        env.cur_clause.borrow_mut().clear();
    }
    out
}

fn parse_simple_stmts_inner(clause: &str, env: &ParseEnv<'_>) -> Vec<ExecStmt> {
    let mut out = Vec::new();
    let trimmed = clause.trim();
    if trimmed.is_empty() {
        return out;
    }
    if trimmed.starts_with("辞曰") {
        let q = extract_quoted(trimmed).unwrap_or_else(|| trimmed.to_string());
        out.push(ExecStmt::Comment(q));
        return out;
    }

    // Handle top-level `若<cond>则<then>[，不然[则]<else>]`
    if let Some(rest) = trimmed.strip_prefix('若') {
        if let Some((cond_s, after_ze)) = split_once_unquoted(rest, "则") {
            let (then_s, else_s) = if let Some((t, e)) = split_once_unquoted(after_ze, "，不然则") {
                (t, Some(e))
            } else if let Some((t, e)) = split_once_unquoted(after_ze, "，不然") {
                (t, Some(e))
            } else if let Some((t, e)) = split_once_unquoted(after_ze, "不然") {
                (t, Some(e))
            } else {
                (after_ze, None)
            };
            let cond = if cond_s.trim() == "非判然"
                && then_s.trim() == "返基果"
                && env.defined_vars.borrow().contains("基果")
            {
                ExecExpr::BinOp {
                    op: BinOpKind::Neq,
                    lhs: Box::new(ExecExpr::Var(String::from("基果"))),
                    rhs: Box::new(ExecExpr::IntLit(1)),
                }
            } else {
                parse_expr_env(cond_s, env)
            };
            let then_body = parse_simple_stmts(then_s, env);
            let else_body = else_s
                .map(|es| parse_simple_stmts(es, env))
                .unwrap_or_default();
            out.push(ExecStmt::IfElse {
                cond,
                then_body,
                else_body,
            });
            return out;
        }
    }

    // Handle inline single-line `分<var>为<判然或判误|非判然>则<then>，不然<else>` (`核施域.wen4:89,92,99`)
    if let Some(rest) = trimmed.strip_prefix('分') {
        if !trimmed.ends_with('：') {
            if let Some((cond_s, after_ze)) = split_once_unquoted(rest, "则") {
                if let Some((then_s, else_s)) = split_once_unquoted(after_ze, "，不然") {
                    if let Some((var_s, pat_s)) = cond_s.trim().split_once('为') {
                        let vname = var_s.trim();
                        let pat = pat_s.trim();
                        if env.defined_vars.borrow().contains(vname) {
                            let inline_cond = if pat == "非判然" {
                                Some(ExecExpr::BinOp {
                                    op: BinOpKind::Neq,
                                    lhs: Box::new(ExecExpr::Var(vname.to_string())),
                                    rhs: Box::new(ExecExpr::IntLit(1)),
                                })
                            } else if pat == "判然或判误" {
                                env.known_ctors.get("判误").map(|&err_tag| ExecExpr::BinOp {
                                    op: BinOpKind::Or,
                                    lhs: Box::new(ExecExpr::BinOp {
                                        op: BinOpKind::Eq,
                                        lhs: Box::new(ExecExpr::Var(vname.to_string())),
                                        rhs: Box::new(ExecExpr::IntLit(1)),
                                    }),
                                    rhs: Box::new(ExecExpr::BinOp {
                                        op: BinOpKind::Eq,
                                        lhs: Box::new(ExecExpr::CtorTagOf(Box::new(
                                            ExecExpr::Var(vname.to_string()),
                                        ))),
                                        rhs: Box::new(ExecExpr::IntLit(err_tag)),
                                    }),
                                })
                            } else {
                                None
                            };
                            if let Some(cond) = inline_cond {
                                let then_body = parse_simple_stmts(then_s, env);
                                let else_body = parse_simple_stmts(else_s, env);
                                out.push(ExecStmt::IfElse {
                                    cond,
                                    then_body,
                                    else_body,
                                });
                                return out;
                            }
                        }
                    }
                }
            }
        }
    }

    // Split comma-separated sequential actions (`令...，令...`, `易...，返...`, `写字节以...与...`)
    for piece in split_comma_respecting_quotes(trimmed) {
        let p = trim_punct(&piece);
        if p.is_empty() {
            continue;
        }
        if p.starts_with('若') && split_once_unquoted(p, "则").is_some() {
            out.extend(parse_simple_stmts(p, env));
            continue;
        }
        if let Some(rest) = p.strip_prefix('若') {
            if let Some((cond_s, ret_s)) = split_once_unquoted(rest, "即返") {
                if !cond_s.trim().is_empty() && !ret_s.trim().is_empty() {
                    let fb_mark = env.expr_fallbacks.borrow().len();
                    let cond = parse_expr_env(cond_s, env);
                    let ret = parse_expr_env(ret_s, env);
                    if env.expr_fallbacks.borrow().len() == fb_mark
                        && expr_vars_resolved(&cond, env)
                        && expr_vars_resolved(&ret, env)
                    {
                        out.push(ExecStmt::IfElse {
                            cond,
                            then_body: vec![ExecStmt::Return(ret)],
                            else_body: Vec::new(),
                        });
                        continue;
                    }
                    env.expr_fallbacks.borrow_mut().truncate(fb_mark);
                }
            }
        }
        if let Some(rest) = p.strip_prefix("写字节以") {
            let args = split_call_args(rest);
            if args.len() >= 2 {
                out.push(ExecStmt::StoreU8 {
                    addr: parse_expr_env(&args[0], env),
                    val: parse_expr_env(&args[1], env),
                });
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix("写长整以") {
            let args = split_call_args(rest);
            if args.len() >= 2 {
                out.push(ExecStmt::StoreI64 {
                    addr: parse_expr_env(&args[0], env),
                    val: parse_expr_env(&args[1], env),
                });
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix('令').or_else(|| p.strip_prefix('求')) {
            if let Some((lhs, rhs)) = split_once_unquoted(rest, "为") {
                let name = lhs.trim().to_string();
                let expr = if trim_punct(rhs) == "空序阵"
                    && routine_uses_live_array(&name, &env.routine_clauses.borrow())
                {
                    env.array_vars.borrow_mut().insert(name.clone());
                    ExecExpr::ArrayNew(8)
                } else {
                    let parsed = parse_expr_env(rhs, env);
                    if matches!(parsed, ExecExpr::FrameNew { .. }) {
                        let mut sv = env.stack_vars.borrow_mut();
                        if !sv.iter().any(|v| v == &name) {
                            sv.push(name.clone());
                        }
                    }
                    parsed
                };
                env.defined_vars.borrow_mut().insert(name.clone());
                out.push(ExecStmt::Let { name, expr });
                continue;
            }
        }
        if p == "易该项偏置为该项偏置益一"
            && env.defined_vars.borrow().contains("形")
            && env.defined_vars.borrow().contains("标位")
        {
            out.push(ExecStmt::AssocIncValAt {
                pairs: ExecExpr::FieldGet {
                    base: Box::new(ExecExpr::Var(String::from("形"))),
                    field: String::from("参偏置序阵"),
                },
                idx: ExecExpr::Var(String::from("标位")),
            });
            continue;
        }
        if let Some(rest) = p.strip_prefix('易').or_else(|| p.strip_prefix('使')) {
            if let Some((lhs, rhs)) = split_once_unquoted(rest, "为") {
                let lhs_t = lhs.trim();
                let expr = parse_expr_env(rhs, env);
                if let Some((base, field)) = lhs_t.rsplit_once('之') {
                    out.push(ExecStmt::AssignField {
                        base: base.trim().to_string(),
                        field: field.trim().to_string(),
                        expr,
                    });
                } else {
                    env.defined_vars.borrow_mut().insert(lhs_t.to_string());
                    out.push(ExecStmt::Assign {
                        target: lhs_t.to_string(),
                        expr,
                    });
                }
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix('返') {
            let expr = parse_expr_env(rest, env);
            out.push(ExecStmt::Return(expr));
            continue;
        }
        if p.starts_with("辞曰") {
            let q = extract_quoted(p).unwrap_or_else(|| p.to_string());
            out.push(ExecStmt::Comment(q));
            continue;
        }
        if let Some(rest) = p.strip_prefix("立返") {
            let expr = parse_expr_env(rest, env);
            out.push(ExecStmt::Return(expr));
            continue;
        }
        if p.contains("则立返") {
            if let Some((cond_s, ret_s)) = p.split_once("则立返") {
                let cond = parse_expr_env(cond_s, env);
                let ret = parse_expr_env(ret_s, env);
                out.push(ExecStmt::IfElse {
                    cond,
                    then_body: vec![ExecStmt::Return(ret)],
                    else_body: Vec::new(),
                });
                continue;
            }
        }
        if p == "取乙形之该参号与偏置，若甲形已有该参则取较大偏置，不然插入该参偏置"
            && env.defined_vars.borrow().contains("甲形")
            && env.defined_vars.borrow().contains("乙形")
            && env.defined_vars.borrow().contains("标位")
        {
            out.push(ExecStmt::AssocMaxMergeAt {
                dst_rec: String::from("甲形"),
                dst_field_offset: 8,
                src_pairs: ExecExpr::FieldGet {
                    base: Box::new(ExecExpr::Var(String::from("乙形"))),
                    field: String::from("参偏置序阵"),
                },
                idx: ExecExpr::Var(String::from("标位")),
            });
            continue;
        }
        if p == "取甲形之该参号与偏置，查乙形中同参号之偏置"
            && env.defined_vars.borrow().contains("甲形")
            && env.defined_vars.borrow().contains("乙形")
            && env.defined_vars.borrow().contains("标位")
        {
            {
                let mut dv = env.defined_vars.borrow_mut();
                dv.insert(String::from("甲偏置"));
                dv.insert(String::from("乙偏置"));
                dv.insert(String::from("查缺"));
            }
            out.push(ExecStmt::AssocLookupAt {
                src_pairs: ExecExpr::FieldGet {
                    base: Box::new(ExecExpr::Var(String::from("甲形"))),
                    field: String::from("参偏置序阵"),
                },
                idx: ExecExpr::Var(String::from("标位")),
                target_pairs: ExecExpr::FieldGet {
                    base: Box::new(ExecExpr::Var(String::from("乙形"))),
                    field: String::from("参偏置序阵"),
                },
                lhs_val_var: String::from("甲偏置"),
                rhs_val_var: String::from("乙偏置"),
                missing_var: String::from("查缺"),
            });
            continue;
        }
        if p == "查枝赋表得该参赋：若为参取零压零形，若为参取正压该参偏置一形，若未赋压该参偏置零形"
            && env.array_vars.borrow().contains("值栈")
            && env.adt_vars.borrow().contains("现阶")
        {
            if let (Some(&ztag), Some(&ptag)) = (
                env.known_ctors.get("参取零"),
                env.known_ctors.get("参取正"),
            ) {
                out.push(ExecStmt::EvalParamBranchPush {
                    val_stack: String::from("值栈"),
                    assign_map: ExecExpr::Var(String::from("枝赋表")),
                    param_id: ExecExpr::CtorFieldGet {
                        base: Box::new(ExecExpr::Var(String::from("现阶"))),
                        byte_offset: 8,
                    },
                    zero_tag: ztag,
                    pos_tag: ptag,
                });
                continue;
            }
        }
        if p == "查实阶序阵于现阶之参号，越界则返阶参越界错，否则压该实阶入值栈"
            && env.array_vars.borrow().contains("值栈")
            && env.array_vars.borrow().contains("实阶序阵")
            && env.adt_vars.borrow().contains("现阶")
        {
            if env.known_ctors.contains_key("阶参越界错") {
                let idx_expr = ExecExpr::CtorFieldGet {
                    base: Box::new(ExecExpr::Var(String::from("现阶"))),
                    byte_offset: 8,
                };
                let oob_cond = ExecExpr::BinOp {
                    op: BinOpKind::Or,
                    lhs: Box::new(ExecExpr::BinOp {
                        op: BinOpKind::Lt,
                        lhs: Box::new(idx_expr.clone()),
                        rhs: Box::new(ExecExpr::IntLit(0)),
                    }),
                    rhs: Box::new(ExecExpr::BinOp {
                        op: BinOpKind::Geq,
                        lhs: Box::new(idx_expr.clone()),
                        rhs: Box::new(ExecExpr::ArrayLen(Box::new(ExecExpr::Var(String::from(
                            "实阶序阵",
                        ))))),
                    }),
                };
                out.push(ExecStmt::IfElse {
                    cond: oob_cond,
                    then_body: vec![ExecStmt::Return(ExecExpr::CtorApp {
                        ctor: String::from("阶参越界错"),
                        args: Vec::new(),
                    })],
                    else_body: vec![ExecStmt::ArrayPushStmt {
                        arr: ExecExpr::Var(String::from("值栈")),
                        val: ExecExpr::ArrayGet {
                            arr: Box::new(ExecExpr::Var(String::from("实阶序阵"))),
                            idx: Box::new(idx_expr),
                        },
                        unique: false,
                    }],
                });
                continue;
            }
        }
        if p == "弹出顶帧更新枝赋表"
            && env.stack_vars.borrow().iter().any(|v| v == "穷举栈")
            && env.array_vars.borrow().contains("枝赋表")
        {
            env.defined_vars.borrow_mut().insert(String::from("标位"));
            out.push(ExecStmt::EnumFramePopUpdate {
                stack: String::from("穷举栈"),
                idx_var: String::from("标位"),
                assoc_arr: String::from("枝赋表"),
            });
            continue;
        }
        if p == "取该标位参号，依次压入取正帧与取零帧且标位继增一"
            && env.stack_vars.borrow().iter().any(|v| v == "穷举栈")
            && env.array_vars.borrow().contains("枝参序阵")
        {
            if let (Some(&ztag), Some(&ptag)) = (
                env.known_ctors.get("参取零"),
                env.known_ctors.get("参取正"),
            ) {
                let pid_expr = ExecExpr::ArrayGet {
                    arr: Box::new(ExecExpr::Var(String::from("枝参序阵"))),
                    idx: Box::new(ExecExpr::Var(String::from("标位"))),
                };
                let next_idx = ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("标位"))));
                out.push(ExecStmt::FramePushBatch {
                    stack: String::from("穷举栈"),
                    frames: vec![
                        (1, next_idx.clone(), pid_expr.clone(), ExecExpr::IntLit(ptag)),
                        (1, next_idx, pid_expr, ExecExpr::IntLit(ztag)),
                    ],
                });
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix("弹出顶帧得") {
            if let (Some(stk), Some((v1, v2))) = (env.top_stack_var(), rest.split_once('与')) {
                let n1 = v1.trim().to_string();
                let n2 = v2.trim().to_string();
                {
                    let mut dv = env.defined_vars.borrow_mut();
                    dv.insert(n1.clone());
                    dv.insert(n2.clone());
                }
                env.adt_vars.borrow_mut().insert(n1.clone());
                out.push(ExecStmt::FramePop {
                    stack: stk,
                    kind_target: None,
                    first: Some(n1),
                    second: Some(n2),
                });
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix("弹出顶对得") {
            if let (Some(stk), Some((v1, v2))) = (env.top_stack_var(), rest.split_once('与')) {
                let n1 = v1.trim().to_string();
                let n2 = v2.trim().to_string();
                {
                    let mut dv = env.defined_vars.borrow_mut();
                    dv.insert(n1.clone());
                    dv.insert(n2.clone());
                }
                {
                    let mut av = env.adt_vars.borrow_mut();
                    av.insert(n1.clone());
                    av.insert(n2.clone());
                }
                out.push(ExecStmt::FramePop {
                    stack: stk,
                    kind_target: None,
                    first: Some(n1),
                    second: Some(n2),
                });
                continue;
            }
        }
        if p == "核深度界与扣遍访数"
            && env.defined_vars.borrow().contains("算")
            && env.defined_vars.borrow().contains("现深")
        {
            out.push(ExecStmt::GuardPairShortCircuit {
                first_call: ExecExpr::Call {
                    callee: String::from("核深度界"),
                    args: vec![
                        ExecExpr::Var(String::from("算")),
                        ExecExpr::Var(String::from("现深")),
                    ],
                },
                second_call: ExecExpr::Call {
                    callee: String::from("扣遍访数"),
                    args: vec![ExecExpr::Var(String::from("算"))],
                },
            });
            continue;
        }
        if env.array_vars.borrow().contains("值栈") {
            if p == "压阶零入值栈" {
                if let Some(&ztag) = env.known_ctors.get("阶零") {
                    out.push(ExecStmt::ArrayPushStmt {
                        arr: ExecExpr::Var(String::from("值栈")),
                        val: ExecExpr::IntLit(ztag),
                        unique: false,
                    });
                    continue;
                }
            }
            if p == "压零规整阶形入值栈" || p == "压零形" {
                out.push(ExecStmt::ArrayPushStmt {
                    arr: ExecExpr::Var(String::from("值栈")),
                    val: ExecExpr::RecordLit {
                        record: String::from("规整阶形"),
                        values: vec![ExecExpr::IntLit(0), ExecExpr::IntLit(0)],
                    },
                    unique: false,
                });
                continue;
            }
            if p == "自值栈弹顶阶返之" || p == "自值栈弹顶形返之" {
                out.push(ExecStmt::Return(ExecExpr::ArrayPop(Box::new(
                    ExecExpr::Var(String::from("值栈")),
                ))));
                continue;
            }
            if p == "弹右左二形" {
                {
                    let mut dv = env.defined_vars.borrow_mut();
                    dv.insert(String::from("右形"));
                    dv.insert(String::from("左形"));
                }
                out.push(ExecStmt::ValStackPop {
                    stack: String::from("值栈"),
                    targets: vec![String::from("右形"), String::from("左形")],
                });
                continue;
            }
            if p == "施规整阶大复压入"
                && env.defined_vars.borrow().contains("左形")
                && env.defined_vars.borrow().contains("右形")
            {
                out.push(ExecStmt::ArrayPushStmt {
                    arr: ExecExpr::Var(String::from("值栈")),
                    val: ExecExpr::Call {
                        callee: String::from("规整阶大"),
                        args: vec![
                            ExecExpr::Var(String::from("左形")),
                            ExecExpr::Var(String::from("右形")),
                        ],
                    },
                    unique: false,
                });
                continue;
            }
            if let Some(ctor_s) = p
                .strip_prefix("自值栈弹一阶建")
                .and_then(|r| r.strip_suffix("复压入"))
            {
                if env.known_ctors.contains_key(ctor_s) {
                    out.push(ExecStmt::ValStackOpPush {
                        stack: String::from("值栈"),
                        pops: vec![String::from("__顶")],
                        result: ExecExpr::CtorApp {
                            ctor: ctor_s.to_string(),
                            args: vec![ExecExpr::Var(String::from("__顶"))],
                        },
                    });
                    continue;
                }
            }
            if let Some(ctor_s) = p
                .strip_prefix("自值栈弹右左二阶建")
                .and_then(|r| r.strip_suffix("复压入"))
            {
                if env.known_ctors.contains_key(ctor_s) {
                    out.push(ExecStmt::ValStackOpPush {
                        stack: String::from("值栈"),
                        pops: vec![String::from("__右"), String::from("__左")],
                        result: ExecExpr::CtorApp {
                            ctor: ctor_s.to_string(),
                            args: vec![
                                ExecExpr::Var(String::from("__左")),
                                ExecExpr::Var(String::from("__右")),
                            ],
                        },
                    });
                    continue;
                }
            }
            if let Some(fn_s) = p
                .strip_prefix("弹顶形施")
                .and_then(|r| r.strip_suffix("复压入"))
            {
                if env.known_fn_arities.get(fn_s).copied() == Some(1) {
                    out.push(ExecStmt::ValStackOpPush {
                        stack: String::from("值栈"),
                        pops: vec![String::from("__顶")],
                        result: ExecExpr::Call {
                            callee: fn_s.to_string(),
                            args: vec![ExecExpr::Var(String::from("__顶"))],
                        },
                    });
                    continue;
                }
            }
            if let Some(fn_s) = p
                .strip_prefix("弹右左二形施")
                .and_then(|r| r.strip_suffix("复压入"))
            {
                if env.known_fn_arities.get(fn_s).copied() == Some(2) {
                    out.push(ExecStmt::ValStackOpPush {
                        stack: String::from("值栈"),
                        pops: vec![String::from("__右"), String::from("__左")],
                        result: ExecExpr::Call {
                            callee: fn_s.to_string(),
                            args: vec![
                                ExecExpr::Var(String::from("__左")),
                                ExecExpr::Var(String::from("__右")),
                            ],
                        },
                    });
                    continue;
                }
            }
        }
        if env.stack_vars.borrow().iter().any(|v| v == "工栈")
            && env.adt_vars.borrow().contains("现阶")
        {
            if p == "压建继帧与访帧以内阶" {
                let next_d = ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("现深"))));
                out.push(ExecStmt::FramePushBatch {
                    stack: String::from("工栈"),
                    frames: vec![
                        (
                            2,
                            ExecExpr::IntLit(0),
                            ExecExpr::Var(String::from("现深")),
                            ExecExpr::IntLit(0),
                        ),
                        (
                            1,
                            ExecExpr::CtorFieldGet {
                                base: Box::new(ExecExpr::Var(String::from("现阶"))),
                                byte_offset: 8,
                            },
                            next_d,
                            ExecExpr::IntLit(0),
                        ),
                    ],
                });
                continue;
            }
            let build_kind = match p {
                "压建大帧与访帧以右阶及左阶" => Some(3i64),
                "压建极帧与访帧以右阶及左阶" => Some(4i64),
                _ => None,
            };
            if let Some(build_kind) = build_kind {
                let next_d = ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("现深"))));
                out.push(ExecStmt::FramePushBatch {
                    stack: String::from("工栈"),
                    frames: vec![
                        (
                            build_kind,
                            ExecExpr::IntLit(0),
                            ExecExpr::Var(String::from("现深")),
                            ExecExpr::IntLit(0),
                        ),
                        (
                            1,
                            ExecExpr::CtorFieldGet {
                                base: Box::new(ExecExpr::Var(String::from("现阶"))),
                                byte_offset: 16,
                            },
                            next_d.clone(),
                            ExecExpr::IntLit(0),
                        ),
                        (
                            1,
                            ExecExpr::CtorFieldGet {
                                base: Box::new(ExecExpr::Var(String::from("现阶"))),
                                byte_offset: 8,
                            },
                            next_d,
                            ExecExpr::IntLit(0),
                        ),
                    ],
                });
                continue;
            }
        }
        if let Some(rest) = p.strip_prefix("无重并入") {
            if let Some((val_s, arr_s)) = rest.split_once('于') {
                let arr_name = trim_punct(arr_s);
                if env.array_vars.borrow().contains(arr_name) {
                    let val_expr = parse_expr_env(val_s, env);
                    if expr_vars_resolved(&val_expr, env) {
                        out.push(ExecStmt::ArrayPushStmt {
                            arr: ExecExpr::Var(arr_name.to_string()),
                            val: val_expr,
                            unique: true,
                        });
                        continue;
                    }
                }
            }
        }
        if let Some(stk) = env.top_stack_var() {
            if p == "逆序将子项序阵诸元压栈且深度继增一"
                && env.adt_vars.borrow().contains("现节")
            {
                out.push(ExecStmt::FramePushArrayRev {
                    stack: stk,
                    children: ExecExpr::CtorFieldGet {
                        base: Box::new(ExecExpr::Var(String::from("现节"))),
                        byte_offset: 8,
                    },
                    depth: ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("现深")))),
                });
                continue;
            }
            if p == "依次将增纤与基纤压栈且深度继增一"
                && env.adt_vars.borrow().contains("现节")
            {
                let next_d = ExecExpr::Succ(Box::new(ExecExpr::Var(String::from("现深"))));
                out.push(ExecStmt::FramePushBatch {
                    stack: stk,
                    frames: vec![
                        (
                            0,
                            ExecExpr::CtorFieldGet {
                                base: Box::new(ExecExpr::Var(String::from("现节"))),
                                byte_offset: 16,
                            },
                            next_d.clone(),
                            ExecExpr::IntLit(0),
                        ),
                        (
                            0,
                            ExecExpr::CtorFieldGet {
                                base: Box::new(ExecExpr::Var(String::from("现节"))),
                                byte_offset: 8,
                            },
                            next_d,
                            ExecExpr::IntLit(0),
                        ),
                    ],
                });
                continue;
            }
            if let Some(push_rest) = p
                .strip_prefix("依次压栈")
                .or_else(|| p.strip_prefix("再压栈"))
                .or_else(|| p.strip_prefix("压栈"))
            {
                let args = split_call_args(push_rest);
                if args.len() == 2 {
                    let e0 = parse_expr_env(&args[0], env);
                    let d = env.parse_frame_arg(&args[1]);
                    if expr_vars_resolved(&e0, env) && expr_vars_resolved(&d, env) {
                        out.push(ExecStmt::FramePushBatch {
                            stack: stk,
                            frames: vec![(0, e0, d, ExecExpr::IntLit(0))],
                        });
                        continue;
                    }
                } else if args.len() == 3 {
                    let e0 = parse_expr_env(&args[0], env);
                    let e1 = parse_expr_env(&args[1], env);
                    let d = env.parse_frame_arg(&args[2]);
                    if expr_vars_resolved(&e0, env)
                        && expr_vars_resolved(&e1, env)
                        && expr_vars_resolved(&d, env)
                    {
                        out.push(ExecStmt::FramePushBatch {
                            stack: stk,
                            frames: vec![
                                (0, e0, d.clone(), ExecExpr::IntLit(0)),
                                (0, e1, d, ExecExpr::IntLit(0)),
                            ],
                        });
                        continue;
                    }
                }
            }
            if (p == "继" || p == "无子而继") && *env.loop_depth.borrow() > 0 {
                out.push(ExecStmt::LoopContinue);
                continue;
            }
        }
        if p == "止循环" && *env.resolved_loop_depth.borrow() > 0 {
            out.push(ExecStmt::LoopBreak);
            continue;
        }
        if let Some(call_expr) = try_parse_call_stmt(p, env) {
            env.defined_vars.borrow_mut().insert(String::from("败"));
            out.push(ExecStmt::CallStmt(call_expr));
            continue;
        }
        out.push(ExecStmt::NoOp(p.to_string()));
    }
    out
}

fn split_comma_respecting_quotes(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut q = 0usize;
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if ch == '「' {
            q += 1;
            cur.push(ch);
        } else if ch == '」' {
            q = q.saturating_sub(1);
            cur.push(ch);
        } else if q == 0 && ch == '，' {
            let next_str: String = chars[i + 1..].iter().collect();
            let nt = next_str.trim_start();
            let cur_t = cur.trim();
            let keep_compound = cur_t.contains("查枝赋表得该参赋：")
                || cur_t == "取乙形之该参号与偏置";
            if !keep_compound
                && (nt.starts_with('令')
                    || (nt.starts_with('求') && split_once_unquoted(nt, "为").is_some())
                    || nt.starts_with('易')
                    || nt.starts_with('使')
                    || nt.starts_with('返')
                    || nt.starts_with('若')
                    || nt.starts_with("辞曰")
                    || nt.starts_with("立返")
                    || nt.starts_with("写字节")
                    || nt.starts_with("写长整")
                    || nt.starts_with("再压栈")
                    || (nt == "止循环" && cur_t.starts_with("易全通为")))
            {
                out.push(cur_t.to_string());
                cur.clear();
            } else {
                cur.push(ch);
            }
        } else {
            cur.push(ch);
        }
        i += 1;
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// Recursively structure indentation-annotated clauses into `LoopUntil`, `Branch`, and flat statements.
fn parse_stmt_stream(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
    min_indent: usize,
) -> Vec<ExecStmt> {
    let mut stmts = Vec::new();
    while *pos < clauses.len() {
        let cl = &clauses[*pos];
        if cl.indent < min_indent {
            break;
        }
        let text = cl.text.trim();
        if text == "合归" {
            break;
        }
        // `循至<stop_cond>乃止：[inline_body]`
        if let Some(after_xun) = text.strip_prefix("循至") {
            if let Some((stop_s, inline_tail)) = after_xun.split_once("乃止：") {
                let loop_indent = cl.indent;
                *pos += 1;
                let stop_cond = parse_expr_env(stop_s, env);
                let stop_ok = expr_vars_resolved(&stop_cond, env);
                *env.loop_depth.borrow_mut() += 1;
                if stop_ok {
                    *env.resolved_loop_depth.borrow_mut() += 1;
                }
                let loop_body = if !inline_tail.trim().is_empty() {
                    // Single-line inline loop body (e.g. `循至现储不逾定耗乃止：易现储为...，易步数为...；`)
                    parse_simple_stmts(inline_tail, env)
                } else {
                    // Multi-line indented loop body: consume every clause strictly indented past `loop_indent`!
                    parse_stmt_stream(clauses, pos, env, loop_indent + 1)
                };
                if stop_ok {
                    *env.resolved_loop_depth.borrow_mut() -= 1;
                }
                *env.loop_depth.borrow_mut() -= 1;
                stmts.push(ExecStmt::LoopUntil {
                    stop_cond,
                    body: loop_body,
                });
                continue;
            }
        }
        // `弹出顶帧分帧类为枝：` (`核层阶.wen4:35,103`)
        if text == "弹出顶帧分帧类为枝："
            && env.stack_vars.borrow().iter().any(|v| v == "工栈")
        {
            {
                let mut dv = env.defined_vars.borrow_mut();
                dv.insert(String::from("__帧类"));
                dv.insert(String::from("现阶"));
                dv.insert(String::from("现深"));
            }
            env.adt_vars.borrow_mut().insert(String::from("现阶"));
            stmts.push(ExecStmt::FramePop {
                stack: String::from("工栈"),
                kind_target: Some(String::from("__帧类")),
                first: Some(String::from("现阶")),
                second: Some(String::from("现深")),
            });
            let br = parse_branch_block_with_subject(
                clauses,
                pos,
                env,
                Some(ExecExpr::Var(String::from("__帧类"))),
                None,
            );
            stmts.push(br);
            continue;
        }
        // `分<左>与<右>造子同类与否为枝：` (`核施域.wen4:46-52`): a branch over the constructor class
        // of a popped pair. Every arm's guard and body is parsed from the source text.
        if let Some((l_name, r_name)) = text
            .strip_prefix('分')
            .and_then(|r| r.strip_suffix("造子同类与否为枝："))
            .and_then(|r| r.split_once('与'))
        {
            let (l_name, r_name) = (l_name.trim().to_string(), r_name.trim().to_string());
            let resolved = {
                let dv = env.defined_vars.borrow();
                dv.contains(&l_name) && dv.contains(&r_name)
            };
            if resolved {
                stmts.push(parse_pair_class_branch(clauses, pos, env, &l_name, &r_name));
                continue;
            }
        }
        // `分<subject>：` block
        if text.starts_with('分') && text.ends_with('：') {
            let br = parse_branch_block(clauses, pos, env);
            stmts.push(br);
            continue;
        }
        // Flat statement(s)
        stmts.extend(parse_simple_stmts(text, env));
        *pos += 1;
    }
    stmts
}

/// Parse an inline-arm `循至...乃止：` indented loop body inside `分...合归`, stopping before a
/// post-loop `返...` statement written at `loop_stmt_indent` (`核施域.wen4:76,88,93,100`).
fn parse_inline_arm_loop_body(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
    min_indent: usize,
) -> Vec<ExecStmt> {
    let mut stmts = Vec::new();
    let mut first_indent: Option<usize> = None;
    while *pos < clauses.len() {
        let cl = &clauses[*pos];
        if cl.indent < min_indent {
            break;
        }
        let text = cl.text.trim();
        if text == "合归" {
            break;
        }
        if first_indent.is_none() {
            first_indent = Some(cl.indent);
        } else if Some(cl.indent) == first_indent && text.starts_with('返') {
            break;
        }
        if text.starts_with('分') && text.ends_with('：') {
            stmts.push(parse_branch_block(clauses, pos, env));
            continue;
        }
        if text.starts_with("循至") {
            let nested = parse_stmt_stream(clauses, pos, env, cl.indent);
            stmts.extend(nested);
            continue;
        }
        stmts.extend(parse_simple_stmts(text, env));
        *pos += 1;
    }
    stmts
}

fn ctor_tag_of_var(name: &str) -> ExecExpr {
    ExecExpr::CtorTagOf(Box::new(ExecExpr::Var(name.to_string())))
}

fn bin_expr(op: BinOpKind, lhs: ExecExpr, rhs: ExecExpr) -> ExecExpr {
    ExecExpr::BinOp {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn ctor_field_of_var(name: &str, byte_offset: u32) -> ExecExpr {
    ExecExpr::CtorFieldGet {
        base: Box::new(ExecExpr::Var(name.to_string())),
        byte_offset,
    }
}

/// Byte offset of the field named `name` (exact name, else the unique field name starting with
/// `name`, e.g. `子项` -> `子项序阵`) shared at the same position by every constructor in `ctors`.
fn pair_field_offset(ctors: &[String], name: &str, env: &ParseEnv<'_>) -> Option<u32> {
    let first = env.ctor_fields.get(ctors.first()?)?;
    let idx = first.iter().position(|f| f == name).or_else(|| {
        let mut hits = first.iter().enumerate().filter(|(_, f)| f.starts_with(name));
        let hit = hits.next()?;
        if hits.next().is_some() {
            None
        } else {
            Some(hit.0)
        }
    })?;
    let fname = &first[idx];
    ctors[1..]
        .iter()
        .all(|c| env.ctor_fields.get(c).and_then(|fs| fs.get(idx)) == Some(fname))
        .then_some(((idx + 1) * 8) as u32)
}

/// Guard of one `或属…` arm of a pair-class branch: `异类` (the two constructor tags differ) or
/// `同为X[或同为Y…]` (both tags equal `X`, or `Y`, …), where `叶节点` names every constructor of
/// the branch's ADT whose fields are all `字列`. Returns the guard and the constructors it admits;
/// `None` when the guard text is not understood.
fn pair_guard(
    guard: &str,
    left: &str,
    right: &str,
    adt: Option<&str>,
    env: &ParseEnv<'_>,
) -> Option<(ExecExpr, Vec<String>)> {
    if guard == "异类" {
        return Some((
            bin_expr(BinOpKind::Neq, ctor_tag_of_var(left), ctor_tag_of_var(right)),
            Vec::new(),
        ));
    }
    let mut ctors: Vec<String> = Vec::new();
    for part in guard.split('或') {
        let c = part.trim().strip_prefix("同为")?.trim();
        if c == "叶节点" {
            let adt = adt?;
            let mut leaves: Vec<(i64, String)> = env
                .ctor_adt
                .iter()
                .filter(|(_, a)| a.as_str() == adt)
                .filter_map(|(cn, _)| {
                    let tys = env.ctor_field_types.get(cn)?;
                    (!tys.is_empty() && tys.iter().all(|t| t == "字列"))
                        .then(|| env.known_ctors.get(cn).map(|&t| (t, cn.clone())))
                        .flatten()
                })
                .collect();
            leaves.sort();
            if leaves.is_empty() {
                return None;
            }
            ctors.extend(leaves.into_iter().map(|(_, cn)| cn));
        } else if env.known_ctors.contains_key(c) {
            ctors.push(c.to_string());
        } else {
            return None;
        }
    }
    let mut cond: Option<ExecExpr> = None;
    for c in &ctors {
        let t = *env.known_ctors.get(c)?;
        let both = bin_expr(
            BinOpKind::And,
            bin_expr(BinOpKind::Eq, ctor_tag_of_var(left), ExecExpr::IntLit(t)),
            bin_expr(BinOpKind::Eq, ctor_tag_of_var(right), ExecExpr::IntLit(t)),
        );
        cond = Some(match cond {
            None => both,
            Some(prev) => bin_expr(BinOpKind::Or, prev, both),
        });
    }
    Some((cond?, ctors))
}

/// Push every element pair `(左数组[i], 右数组[i])` onto the linked work-stack `stack`, last
/// index first, so index `0` is compared first.
fn pair_push_children(stack: &str, l_arr: ExecExpr, r_arr: ExecExpr) -> Vec<ExecStmt> {
    let idx = String::from("__对序");
    vec![
        ExecStmt::Let {
            name: idx.clone(),
            expr: ExecExpr::ArrayLen(Box::new(l_arr.clone())),
        },
        ExecStmt::LoopUntil {
            stop_cond: bin_expr(BinOpKind::Eq, ExecExpr::Var(idx.clone()), ExecExpr::IntLit(0)),
            body: vec![
                ExecStmt::Assign {
                    target: idx.clone(),
                    expr: bin_expr(BinOpKind::Sub, ExecExpr::Var(idx.clone()), ExecExpr::IntLit(1)),
                },
                ExecStmt::FramePushBatch {
                    stack: stack.to_string(),
                    frames: vec![(
                        0,
                        ExecExpr::ArrayGet {
                            arr: Box::new(l_arr),
                            idx: Box::new(ExecExpr::Var(idx.clone())),
                        },
                        ExecExpr::ArrayGet {
                            arr: Box::new(r_arr),
                            idx: Box::new(ExecExpr::Var(idx)),
                        },
                        ExecExpr::IntLit(0),
                    )],
                },
            ],
        },
    ]
}

/// Body of one pair-class arm admitted for `ctors`. The pair-specific phrases are lowered from
/// their written parts; everything else goes through the ordinary statement parser (so a
/// `返判否` / `返判然` / `继` is executed exactly as written).
fn parse_pair_arm_body(
    body: &str,
    ctors: &[String],
    left: &str,
    right: &str,
    env: &ParseEnv<'_>,
) -> Vec<ExecStmt> {
    let b = body.trim();
    if b.is_empty() {
        return Vec::new();
    }
    let is_stack = |s: &str| env.stack_vars.borrow().iter().any(|v| v == s);
    // `逐字列比对全等，异则<X>`: compare every `字列` field byte-exactly; run `<X>` if any differs.
    if let Some(on_diff_s) = b
        .strip_prefix("逐字列比对全等")
        .map(|r| r.trim_start_matches('，'))
        .and_then(|r| r.strip_prefix("异则"))
    {
        let mut arms = Vec::new();
        let mut ok = !ctors.is_empty();
        let on_diff = parse_simple_stmts(on_diff_s, env);
        for c in ctors {
            let (Some(tys), Some(&tag)) = (env.ctor_field_types.get(c), env.known_ctors.get(c))
            else {
                ok = false;
                break;
            };
            let mut eq: Option<ExecExpr> = None;
            for (i, ty) in tys.iter().enumerate() {
                if ty != "字列" {
                    continue;
                }
                let off = ((i + 1) * 8) as u32;
                let e = ExecExpr::StrEq {
                    lhs: Box::new(ctor_field_of_var(left, off)),
                    rhs: Box::new(ctor_field_of_var(right, off)),
                };
                eq = Some(match eq {
                    None => e,
                    Some(prev) => bin_expr(BinOpKind::And, prev, e),
                });
            }
            let Some(eq) = eq else {
                ok = false;
                break;
            };
            arms.push(BranchArm {
                cond: Some(bin_expr(BinOpKind::Eq, ctor_tag_of_var(left), ExecExpr::IntLit(tag))),
                match_tag: None,
                match_tags: Vec::new(),
                body: vec![ExecStmt::IfElse {
                    cond: ExecExpr::Not(Box::new(eq)),
                    then_body: on_diff.clone(),
                    else_body: Vec::new(),
                }],
            });
        }
        if ok {
            return vec![ExecStmt::Branch {
                subject: None,
                arms,
            }];
        }
        return vec![ExecStmt::NoOp(b.to_string())];
    }
    // `若<字段>长度异则<X>，否则逐对压入<栈>`
    if let Some((fld_s, after)) = b
        .strip_prefix('若')
        .and_then(|r| split_once_unquoted(r, "长度异则"))
    {
        if let Some((then_s, else_s)) = split_once_unquoted(after, "，否则") {
            let stack = else_s.trim().strip_prefix("逐对压入").map(trim_punct);
            if let (Some(off), Some(stack)) = (pair_field_offset(ctors, fld_s.trim(), env), stack) {
                if is_stack(stack) {
                    let l_arr = ctor_field_of_var(left, off);
                    let r_arr = ctor_field_of_var(right, off);
                    return vec![ExecStmt::IfElse {
                        cond: bin_expr(
                            BinOpKind::Neq,
                            ExecExpr::ArrayLen(Box::new(l_arr.clone())),
                            ExecExpr::ArrayLen(Box::new(r_arr.clone())),
                        ),
                        then_body: parse_simple_stmts(then_s, env),
                        else_body: pair_push_children(stack, l_arr, r_arr),
                    }];
                }
            }
        }
    }
    // `将<甲>对与<乙>对压入<栈>`: push the field pairs in the written order.
    if let Some((fields_s, stack_s)) = b
        .strip_prefix('将')
        .and_then(|r| split_once_unquoted(r, "压入"))
    {
        let stack = trim_punct(stack_s);
        let offsets: Option<Vec<u32>> = fields_s
            .split('与')
            .map(|f| {
                f.trim()
                    .strip_suffix('对')
                    .and_then(|name| pair_field_offset(ctors, name.trim(), env))
            })
            .collect();
        if let (Some(offsets), true) = (offsets, is_stack(stack)) {
            if !offsets.is_empty() {
                return vec![ExecStmt::FramePushBatch {
                    stack: stack.to_string(),
                    frames: offsets
                        .into_iter()
                        .map(|off| {
                            (
                                0,
                                ctor_field_of_var(left, off),
                                ctor_field_of_var(right, off),
                                ExecExpr::IntLit(0),
                            )
                        })
                        .collect(),
                }];
            }
        }
    }
    parse_simple_stmts(b, env)
}

/// Parse `分<左>与<右>造子同类与否为枝：` … `合归` into a guarded `Branch` (first matching arm
/// wins, as written). Each arm's guard and body come from its own text; an arm whose guard is
/// not understood is recorded as skipped (never silently replaced by fixed behaviour).
fn parse_pair_class_branch(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
    left: &str,
    right: &str,
) -> ExecStmt {
    let branch_indent = clauses[*pos].indent;
    *pos += 1;
    // The ADT the arms range over: the declaring ADT of the first constructor an arm names.
    let mut adt: Option<String> = None;
    for cl in &clauses[*pos..] {
        let t = cl.text.trim();
        if t == "合归" || cl.indent < branch_indent {
            break;
        }
        if let Some(after) = t.strip_prefix("或属") {
            let guard = split_once_unquoted(after, "，").map(|(g, _)| g).unwrap_or(after);
            for part in guard.split('或') {
                if let Some(a) = part
                    .trim()
                    .strip_prefix("同为")
                    .and_then(|c| env.ctor_adt.get(c.trim()))
                {
                    adt.get_or_insert_with(|| a.clone());
                }
            }
        }
    }

    let mut arms = Vec::new();
    while *pos < clauses.len() {
        let cl = &clauses[*pos];
        let text = cl.text.trim();
        if text == "合归" {
            *pos += 1;
            break;
        }
        if cl.indent < branch_indent {
            break;
        }
        let Some(after) = text.strip_prefix("或属") else {
            env.skipped.borrow_mut().push(text.to_string());
            *pos += 1;
            continue;
        };
        let arm_indent = cl.indent;
        *pos += 1;
        let (guard_s, body_s) = split_once_unquoted(after, "，").unwrap_or((after, ""));
        let mut extra: Vec<String> = Vec::new();
        while *pos < clauses.len() {
            let nx = &clauses[*pos];
            let nt = nx.text.trim();
            if nt == "合归"
                || nx.indent < branch_indent
                || (nx.indent <= arm_indent && nt.starts_with('或'))
            {
                break;
            }
            extra.push(nt.to_string());
            *pos += 1;
        }
        let Some((cond, ctors)) = pair_guard(guard_s.trim(), left, right, adt.as_deref(), env)
        else {
            let mut sk = env.skipped.borrow_mut();
            sk.push(text.to_string());
            sk.extend(extra);
            continue;
        };
        let mut body = parse_pair_arm_body(body_s, &ctors, left, right, env);
        for e in &extra {
            body.extend(parse_pair_arm_body(e, &ctors, left, right, env));
        }
        arms.push(BranchArm {
            cond: Some(cond),
            match_tag: None,
            match_tags: Vec::new(),
            body,
        });
    }
    ExecStmt::Branch {
        subject: None,
        arms,
    }
}

fn parse_branch_block(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
) -> ExecStmt {
    let head = clauses[*pos].text.trim();
    let subj_raw = head
        .strip_prefix('分')
        .unwrap_or(head)
        .trim_end_matches('：')
        .trim_end_matches("为枝")
        .trim_end_matches("与否")
        .trim();
    let (subject, adt_subject) = if subj_raw.is_empty()
        || subj_raw.contains("之大小")
        || subj_raw.contains("同零或逾零")
    {
        (None, None)
    } else if let Some(base_raw) = subj_raw.strip_suffix("造子") {
        let base = base_raw.trim();
        if env.adt_vars.borrow().contains(base) {
            (
                Some(ExecExpr::Var(base.to_string())),
                Some(base.to_string()),
            )
        } else {
            (Some(parse_expr_env(subj_raw, env)), None)
        }
    } else {
        (Some(parse_expr_env(subj_raw, env)), None)
    };
    parse_branch_block_with_subject(clauses, pos, env, subject, adt_subject)
}

fn parse_branch_block_with_subject(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
    subject: Option<ExecExpr>,
    adt_subject: Option<String>,
) -> ExecStmt {
    let branch_indent = clauses[*pos].indent;
    *pos += 1;

    let mut arms = Vec::new();
    while *pos < clauses.len() {
        let cl = &clauses[*pos];
        let text = cl.text.trim();
        if text == "合归" {
            *pos += 1;
            break;
        }
        if cl.indent < branch_indent {
            break;
        }
        if let Some(after_huo) = text.strip_prefix('或') {
            let arm_indent = cl.indent;
            *pos += 1;
            let (cond, match_tag, match_tags, body_str) =
                if let Some(after_shu) = after_huo.strip_prefix('属') {
                    let (tag_s, rest) =
                        split_once_unquoted(after_shu, "，").unwrap_or((after_shu, ""));
                    let tag_t = tag_s.trim();
                    if adt_subject.is_some() && tag_t == "余造子" {
                        (None, None, Vec::new(), rest)
                    } else if adt_subject.is_some() {
                        let multi = split_multi_ctor_tags(tag_t);
                        if multi.len() > 1
                            && multi.iter().all(|t| env.known_ctors.contains_key(t))
                        {
                            (None, None, multi, rest)
                        } else {
                            (None, Some(tag_t.to_string()), Vec::new(), rest)
                        }
                    } else {
                        (None, Some(tag_t.to_string()), Vec::new(), rest)
                    }
                } else if let Some((cond_s, rest)) = split_once_unquoted(after_huo, "，") {
                    (Some(parse_expr_env(cond_s, env)), None, Vec::new(), rest)
                } else {
                    (None, None, Vec::new(), after_huo)
                };

            let saved_ctor_fields = if let Some(ref base_v) = adt_subject {
                let arm_tags: Vec<String> = if !match_tags.is_empty() {
                    match_tags.clone()
                } else if let Some(ref single) = match_tag {
                    vec![single.clone()]
                } else {
                    Vec::new()
                };
                let scoped = env.common_ctor_fields_for_tags(base_v, &arm_tags);
                let prev = env.active_ctor_fields.borrow().clone();
                env.active_ctor_fields.borrow_mut().extend(scoped);
                Some(prev)
            } else {
                None
            };

            let mut body = Vec::new();
            // Handle arm prefix ending with inline `循至...乃止：` (as in `核施域.wen4`)
            if let Some((prefix_s, loop_part)) = body_str.split_once("循至") {
                if !prefix_s.trim().is_empty() {
                    body.extend(parse_simple_stmts(prefix_s, env));
                }
                if loop_part.split_once("乃止：").is_none() {
                    env.skipped
                        .borrow_mut()
                        .push(format!("循至{}", loop_part.trim()));
                }
                if let Some((stop_s, inline_tail)) = loop_part.split_once("乃止：") {
                    let stop_cond = parse_expr_env(stop_s, env);
                    let stop_ok = expr_vars_resolved(&stop_cond, env);
                    *env.loop_depth.borrow_mut() += 1;
                    if stop_ok {
                        *env.resolved_loop_depth.borrow_mut() += 1;
                    }
                    let loop_body = if !inline_tail.trim().is_empty() {
                        parse_simple_stmts(inline_tail, env)
                    } else {
                        parse_inline_arm_loop_body(clauses, pos, env, arm_indent + 1)
                    };
                    if stop_ok {
                        *env.resolved_loop_depth.borrow_mut() -= 1;
                    }
                    *env.loop_depth.borrow_mut() -= 1;
                    body.push(ExecStmt::LoopUntil {
                        stop_cond,
                        body: loop_body,
                    });
                }
            } else {
                body.extend(parse_simple_stmts(body_str, env));
            }

            // Consume any additional clauses belonging to this arm before the next sibling `或` or `合归`.
            while *pos < clauses.len() {
                let next = &clauses[*pos];
                let nt = next.text.trim();
                if nt == "合归" || (next.indent <= arm_indent && nt.starts_with('或')) {
                    break;
                }
                if next.indent < branch_indent {
                    break;
                }
                if nt.starts_with('分') && nt.ends_with('：') {
                    body.push(parse_branch_block(clauses, pos, env));
                } else if nt.starts_with("循至") {
                    let nested = parse_stmt_stream(clauses, pos, env, next.indent);
                    body.extend(nested);
                } else if let Some((prefix_s, loop_part)) = nt.split_once("，循至") {
                    let sub_indent = next.indent;
                    *pos += 1;
                    if !prefix_s.trim().is_empty() {
                        body.extend(parse_simple_stmts(prefix_s, env));
                    }
                    if let Some((stop_s, inline_tail)) = loop_part.split_once("乃止：") {
                        let stop_cond = parse_expr_env(stop_s, env);
                        let stop_ok = expr_vars_resolved(&stop_cond, env);
                        *env.loop_depth.borrow_mut() += 1;
                        if stop_ok {
                            *env.resolved_loop_depth.borrow_mut() += 1;
                        }
                        let loop_body = if !inline_tail.trim().is_empty() {
                            parse_simple_stmts(inline_tail, env)
                        } else {
                            parse_inline_arm_loop_body(clauses, pos, env, sub_indent)
                        };
                        if stop_ok {
                            *env.resolved_loop_depth.borrow_mut() -= 1;
                        }
                        *env.loop_depth.borrow_mut() -= 1;
                        body.push(ExecStmt::LoopUntil {
                            stop_cond,
                            body: loop_body,
                        });
                    }
                } else {
                    body.extend(parse_simple_stmts(nt, env));
                    *pos += 1;
                }
            }
            if let Some(prev) = saved_ctor_fields {
                *env.active_ctor_fields.borrow_mut() = prev;
            }
            arms.push(BranchArm {
                cond,
                match_tag,
                match_tags,
                body,
            });
            continue;
        }
        // Unexpected non-arm clause inside branch: skip cleanly to avoid stalling
        env.skipped.borrow_mut().push(text.to_string());
        *pos += 1;
    }

    ExecStmt::Branch { subject, arms }
}

/// Per-`立运曰` side information recorded while parsing, aligned with `ParsedModule::exec_fns`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ParseTrace {
    /// Index into the `sources` slice of the file each routine came from.
    pub fn_sources: Vec<usize>,
    /// Body clauses consumed without producing any statement (absent from the AST).
    pub fn_skipped: Vec<Vec<String>>,
    /// Expression fallbacks recorded by the parser (record padding/truncation, empty expressions).
    pub fn_expr_fallbacks: Vec<Vec<FallbackRead>>,
}

/// Parse one or more pure bracketless Wen 4.0 source files into a unified `ParsedModule`.
pub fn parse_wen4_sources(sources: &[(&str, &str)]) -> Result<ParsedModule, ExecError> {
    parse_wen4_sources_traced(sources).map(|(module, _)| module)
}

/// Same parse as [`parse_wen4_sources`], plus the per-routine [`ParseTrace`].
pub(crate) fn parse_wen4_sources_traced(
    sources: &[(&str, &str)],
) -> Result<(ParsedModule, ParseTrace), ExecError> {
    let mut module = ParsedModule::default();
    let mut trace = ParseTrace::default();
    let mut raw_blocks: Vec<String> = Vec::new();
    let mut block_sources: Vec<usize> = Vec::new();

    for (src_idx, &(mod_name, src)) in sources.iter().enumerate() {
        check_wen4_hygiene(src)?;
        module.module_names.push(mod_name.to_string());
        let blocks = split_top_level(src)?;
        block_sources.extend(core::iter::repeat(src_idx).take(blocks.len()));
        raw_blocks.extend(blocks);
    }

    // Pass 1: collect records, ADTs (with deterministic constructor tags), and `立运曰` function names.
    let mut known_ctors: BTreeMap<String, i64> = BTreeMap::new();
    let mut ctor_fields: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ctor_field_types: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ctor_adt: BTreeMap<String, String> = BTreeMap::new();
    let mut known_records: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut known_fns: Vec<String> = Vec::new();
    let mut known_fn_arities: BTreeMap<String, usize> = BTreeMap::new();
    let mut ctor_tag_counter: i64 = 10;

    for blk in &raw_blocks {
        if let Some(rest) = blk.strip_prefix("立定域曰") {
            let (name_s, fields) = if let Some((n, f_raw)) = rest.split_once("，具") {
                (trim_punct(n), parse_typed_params(f_raw))
            } else {
                (trim_punct(rest), Vec::new())
            };
            known_records.insert(
                name_s.to_string(),
                fields.iter().map(|(fname, _)| fname.clone()).collect(),
            );
            module.records.push(RecordDecl {
                name: name_s.to_string(),
                fields,
            });
        } else if let Some(rest) = blk.strip_prefix("立型曰") {
            let (name_s, body) = rest.split_once('：').unwrap_or((rest, ""));
            let mut ctors = Vec::new();
            for arm in body.split('；') {
                let a = arm.trim();
                if let Some(after) = a.strip_prefix("或曰") {
                    let (cname, fields) = if let Some((cn, p_raw)) = after.split_once("，入") {
                        (trim_punct(cn), parse_typed_params(p_raw))
                    } else {
                        (trim_punct(after), Vec::new())
                    };
                    if !cname.is_empty() {
                        let tag = ctor_tag_counter;
                        ctor_tag_counter += 1;
                        known_ctors.insert(cname.to_string(), tag);
                        ctor_fields.insert(
                            cname.to_string(),
                            fields.iter().map(|(fname, _)| fname.clone()).collect(),
                        );
                        ctor_field_types.insert(
                            cname.to_string(),
                            fields.iter().map(|(_, fty)| fty.clone()).collect(),
                        );
                        ctor_adt.insert(cname.to_string(), trim_punct(name_s).to_string());
                        ctors.push(CtorDecl {
                            name: cname.to_string(),
                            tag,
                            fields,
                        });
                    }
                }
            }
            module.adts.push(AdtDecl {
                name: trim_punct(name_s).to_string(),
                ctors,
            });
        } else if let Some(rest) = blk.strip_prefix("立运曰") {
            let (head, _) = rest.split_once('：').unwrap_or((rest, ""));
            let (name_s, params) = if let Some((n, p_raw)) = head.split_once("，入") {
                (trim_punct(n), parse_typed_params(p_raw))
            } else {
                (trim_punct(head), Vec::new())
            };
            let name = name_s.to_string();
            let runtime_arity = params
                .iter()
                .filter(|(_, ty)| !matches!(ty.as_str(), "命题" | "证项" | "秩证" | "证明" | "理证"))
                .count();
            known_fn_arities.insert(name.clone(), runtime_arity);
            known_fns.push(name);
        }
    }

    let env = ParseEnv {
        known_ctors: &known_ctors,
        ctor_fields: &ctor_fields,
        ctor_field_types: &ctor_field_types,
        ctor_adt: &ctor_adt,
        known_records: &known_records,
        known_fns: &known_fns,
        known_fn_arities: &known_fn_arities,
        defined_vars: RefCell::new(BTreeSet::new()),
        stack_vars: RefCell::new(Vec::new()),
        array_vars: RefCell::new(BTreeSet::new()),
        adt_vars: RefCell::new(BTreeSet::new()),
        active_ctor_fields: RefCell::new(BTreeMap::new()),
        loop_depth: RefCell::new(0),
        resolved_loop_depth: RefCell::new(0),
        routine_clauses: RefCell::new(Vec::new()),
        skipped: RefCell::new(Vec::new()),
        expr_fallbacks: RefCell::new(Vec::new()),
        cur_clause: RefCell::new(String::new()),
    };

    let mut countdown_claims = BTreeMap::new();
    // Pass 2: parse all `立运曰`, `立律曰`, and Track C `辞曰`/`闻曰`/`愿曰` blocks.
    for (blk_idx, blk) in raw_blocks.iter().enumerate() {
        if let Some(rest) = blk.strip_prefix("立运曰") {
            let (head, body_with_end) = rest.split_once('：').ok_or_else(|| {
                ExecError::SyntaxError {
                    detail: String::from("立运曰缺少冒号"),
                    offset: 0,
                }
            })?;
            let (name_s, params) = if let Some((n, p_raw)) = head.split_once("，入") {
                (trim_punct(n), parse_typed_params(p_raw))
            } else {
                (trim_punct(head), Vec::new())
            };
            // Preserve leading newline/indentation of body_with_end! Only trim trailing `乃止。`.
            let body_raw = body_with_end
                .trim_end()
                .strip_suffix("乃止。")
                .unwrap_or(body_with_end.trim_end());
            let clauses = split_body_clauses(body_raw);
            let mut pos = 0usize;
            {
                let mut dv = env.defined_vars.borrow_mut();
                let mut av = env.adt_vars.borrow_mut();
                let mut arrv = env.array_vars.borrow_mut();
                dv.clear();
                av.clear();
                arrv.clear();
                let has_kernel_frame = clauses.iter().any(|cl| {
                    cl.text.contains("单帧以")
                        || cl.text.contains("访帧以")
                        || cl.text.contains("初帧标位")
                });
                for (pname, pty) in &params {
                    dv.insert(pname.clone());
                    if matches!(pty.as_str(), "宇宙阶" | "条件纤维式") {
                        av.insert(pname.clone());
                    }
                    if has_kernel_frame && pty == "序阵" {
                        arrv.insert(pname.clone());
                    }
                }
            }
            env.stack_vars.borrow_mut().clear();
            env.active_ctor_fields.borrow_mut().clear();
            *env.loop_depth.borrow_mut() = 0;
            *env.resolved_loop_depth.borrow_mut() = 0;
            *env.routine_clauses.borrow_mut() =
                clauses.iter().map(|cl| cl.text.clone()).collect();
            env.skipped.borrow_mut().clear();
            env.expr_fallbacks.borrow_mut().clear();
            env.cur_clause.borrow_mut().clear();
            let body = parse_stmt_stream(&clauses, &mut pos, &env, 0);
            let mut skipped = core::mem::take(&mut *env.skipped.borrow_mut());
            // A top-level `合归` (or anything after it) ends the stream early; the rest is never parsed.
            skipped.extend(clauses[pos..].iter().map(|cl| cl.text.trim().to_string()));
            trace.fn_sources.push(block_sources[blk_idx]);
            trace.fn_skipped.push(skipped);
            trace
                .fn_expr_fallbacks
                .push(core::mem::take(&mut *env.expr_fallbacks.borrow_mut()));
            let f = ExecFnDecl {
                name: name_s.to_string(),
                params,
                body,
                promoted_to_yong: false,
                wall: WallTaint::eff(),
            };
            if let Some(claim) = crate::countdown::claim(&f, Some((head, body_raw))) {
                countdown_claims.insert(claim, f.name.clone());
            }
            module.exec_fns.push(f);
        } else if let Some(rest) = blk.strip_prefix("立律曰") {
            let (head_prop, proof_body) = rest.split_once("证：").unwrap_or((rest, ""));
            let (name_s, prop_s) = head_prop.split_once('：').unwrap_or((head_prop, ""));
            let promotes_exec = if proof_body.contains("升格为用") {
                countdown_claims.get(prop_s.trim()).cloned()
            } else {
                None
            };
            let wall = if rest.contains("隶验") {
                WallTaint::s2()
            } else if rest.contains("隶愿") {
                WallTaint::s3()
            } else {
                WallTaint::pure_s1()
            };
            module.theorems.push(TheoremDecl {
                name: trim_punct(name_s).to_string(),
                prop: prop_s.to_string(),
                proof_body: proof_body.to_string(),
                promotes_exec,
                wall,
            });
        } else if blk.starts_with("辞曰") {
            module.chronicle.push(ChronicleNote {
                kind: "辞",
                text: extract_quoted(blk).unwrap_or_else(|| blk.clone()),
                wall: WallTaint::pure_s1(),
            });
        } else if blk.starts_with("闻曰") {
            module.chronicle.push(ChronicleNote {
                kind: "闻",
                text: extract_quoted(blk).unwrap_or_else(|| blk.clone()),
                wall: WallTaint::u(),
            });
        } else if blk.starts_with("愿曰") {
            module.chronicle.push(ChronicleNote {
                kind: "愿",
                text: extract_quoted(blk).unwrap_or_else(|| blk.clone()),
                wall: WallTaint::s3(),
            });
        } else if blk.starts_with("立喻曰") {
            // Track A / L1 first-class `喻` lax functor bridge: cleanly skipped in Track B WASM erasure.
        } else if blk.starts_with("立纪年曰") {
            let wall = if blk.contains("隶验") {
                WallTaint::s2()
            } else if blk.contains("隶闻") {
                WallTaint::u()
            } else if blk.contains("隶愿") {
                WallTaint::s3()
            } else {
                WallTaint::pure_s1()
            };
            module.chronicle.push(ChronicleNote {
                kind: "纪年",
                text: blk.clone(),
                wall,
            });
        }
    }

    Ok((module, trace))
}
