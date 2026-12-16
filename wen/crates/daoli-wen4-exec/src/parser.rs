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
    known_records: &'a BTreeMap<String, Vec<String>>,
    known_fns: &'a [String],
    known_fn_arities: &'a BTreeMap<String, usize>,
    /// Variables bound so far in the current routine (params + earlier `令`/`求`/`易` + `败` from `CallStmt`).
    defined_vars: RefCell<BTreeSet<String>>,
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
    let empty_recs = BTreeMap::new();
    let empty_arities = BTreeMap::new();
    let env = ParseEnv {
        known_ctors,
        known_records: &empty_recs,
        known_fns,
        known_fn_arities: &empty_arities,
        defined_vars: RefCell::new(BTreeSet::new()),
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
    if let Some((l, r)) = split_top_op(s, "或") {
        return ExecExpr::BinOp {
            op: BinOpKind::Or,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
    }

    // 2. Logical `且`
    if let Some((l, r)) = split_top_op(s, "且") {
        return ExecExpr::BinOp {
            op: BinOpKind::And,
            lhs: Box::new(parse_expr_env(l, env)),
            rhs: Box::new(parse_expr_env(r, env)),
        };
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

    // 9. Field projection `<base>之<field>`
    if let Some((base_s, field_s)) = split_top_op_last(s, "之") {
        return ExecExpr::FieldGet {
            base: Box::new(parse_expr_env(base_s, env)),
            field: field_s.to_string(),
        };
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
        ExecExpr::IntLit(_) | ExecExpr::HeapTop => true,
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
        | ExecExpr::HeapAlloc(e) => expr_vars_resolved(e, env),
        ExecExpr::BinOp { lhs, rhs, .. } => {
            expr_vars_resolved(lhs, env) && expr_vars_resolved(rhs, env)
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
            let cond = parse_expr_env(cond_s, env);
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
                let expr = parse_expr_env(rhs, env);
                env.defined_vars.borrow_mut().insert(name.clone());
                out.push(ExecStmt::Let { name, expr });
                continue;
            }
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
            if nt.starts_with('令')
                || (nt.starts_with('求') && split_once_unquoted(nt, "为").is_some())
                || nt.starts_with('易')
                || nt.starts_with('使')
                || nt.starts_with('返')
                || nt.starts_with('若')
                || nt.starts_with("辞曰")
                || nt.starts_with("立返")
                || nt.starts_with("写字节")
                || nt.starts_with("写长整")
            {
                out.push(cur.trim().to_string());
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
                let loop_body = if !inline_tail.trim().is_empty() {
                    // Single-line inline loop body (e.g. `循至现储不逾定耗乃止：易现储为...，易步数为...；`)
                    parse_simple_stmts(inline_tail, env)
                } else {
                    // Multi-line indented loop body: consume every clause strictly indented past `loop_indent`!
                    parse_stmt_stream(clauses, pos, env, loop_indent + 1)
                };
                stmts.push(ExecStmt::LoopUntil {
                    stop_cond,
                    body: loop_body,
                });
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

fn parse_branch_block(
    clauses: &[BodyClause],
    pos: &mut usize,
    env: &ParseEnv<'_>,
) -> ExecStmt {
    let head = clauses[*pos].text.trim();
    let branch_indent = clauses[*pos].indent;
    *pos += 1;
    let subj_raw = head
        .strip_prefix('分')
        .unwrap_or(head)
        .trim_end_matches('：')
        .trim_end_matches("为枝")
        .trim_end_matches("与否")
        .trim();
    let subject = if subj_raw.is_empty()
        || subj_raw.contains("之大小")
        || subj_raw.contains("同零或逾零")
    {
        None
    } else {
        Some(parse_expr_env(subj_raw, env))
    };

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
            let (cond, match_tag, body_str) = if let Some(after_shu) = after_huo.strip_prefix('属')
            {
                let (tag_s, rest) = split_once_unquoted(after_shu, "，").unwrap_or((after_shu, ""));
                (None, Some(tag_s.trim().to_string()), rest)
            } else if let Some((cond_s, rest)) = split_once_unquoted(after_huo, "，") {
                (Some(parse_expr_env(cond_s, env)), None, rest)
            } else {
                (None, None, after_huo)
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
                    let loop_body = if !inline_tail.trim().is_empty() {
                        parse_simple_stmts(inline_tail, env)
                    } else {
                        parse_stmt_stream(clauses, pos, env, arm_indent + 1)
                    };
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
                } else {
                    body.extend(parse_simple_stmts(nt, env));
                    *pos += 1;
                }
            }
            arms.push(BranchArm {
                cond,
                match_tag,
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
        known_records: &known_records,
        known_fns: &known_fns,
        known_fn_arities: &known_fn_arities,
        defined_vars: RefCell::new(BTreeSet::new()),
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
                dv.clear();
                for (pname, _) in &params {
                    dv.insert(pname.clone());
                }
            }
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
