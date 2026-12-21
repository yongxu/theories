//! General dependent expression, structural-recursive `立定曰` lowerer, and
//! bracketless Classical Chinese formula lowerer for `daoli-wen4-elab`.
//!
//! Mirrors `daoli_wen4_goal::dep_expr` identically so `"DGOAL\x02"` and `"DCERT\x02"`
//! share exact `ConstId`s and bit-for-bit identical `Term`s.

use alloc::{
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{ConstId, Level, RoleSlot, Term};

use crate::error::Wen4ElabError;
use crate::prelude::{
    and_ty, apps, bool_ty, dint, dint_eq_ty, dint_le_ty, dint_lt_ty, dsrat, dsrat_eq_ty,
    dsrat_le_ty, dsrat_lt_ty, eq_ty, le_ty, lt_ty, nat, nat_lit, not_ty, succ, zero, CID_ADD,
    CID_BFALSE, CID_BNOT, CID_BOOL_REC, CID_BTRUE, CID_DPOW, CID_DUAL_Q_ADD, CID_DUAL_Q_INV,
    CID_DUAL_Q_MUL, CID_DUAL_Q_NEG, CID_DUAL_Q_POW, CID_DUAL_Q_SND, CID_DUAL_Q_SUB, CID_EXISTS,
    CID_FALSE, CID_INT_ADD, CID_INT_MUL, CID_INT_NEG, CID_INT_OF_NAT, CID_INT_SUB,
    CID_MUL, CID_NAT_REC, CID_OR, CID_PAIR0_MK, CID_SRAT_ADD, CID_SRAT_DIV, CID_SRAT_FRAC,
    CID_SRAT_INV, CID_SRAT_MUL, CID_SRAT_NEG, CID_SRAT_OF_INT, CID_SRAT_OF_NAT, CID_SRAT_POW,
    CID_SRAT_SUB, CID_SUB, CID_TRUE,
};
use crate::universe_head::parse_chinese_nat;

#[derive(Clone, Debug)]
pub struct DepAdtCtor {
    pub name: String,
    pub cid: ConstId,
    pub fields: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub struct DepAdtInfo {
    pub name: String,
    pub ind_id: ConstId,
    pub rec_id: ConstId,
    pub ctors: Vec<DepAdtCtor>,
}

#[derive(Clone, Debug)]
pub struct DepRecordInfo {
    pub name: String,
    pub ind_id: ConstId,
    pub fields: Vec<(String, String, ConstId)>,
}

#[derive(Clone, Debug)]
pub struct DepFnInfo {
    pub name: String,
    pub cid: ConstId,
    pub params: Vec<(String, String)>,
    pub ret_ty_name: String,
    pub ret_ty: Term,
}

#[derive(Clone, Copy)]
pub struct DepRegistry<'a> {
    pub records: &'a [DepRecordInfo],
    pub adts: &'a [DepAdtInfo],
    pub dep_fns: &'a [DepFnInfo],
    pub nat_preds: &'a [(String, ConstId)],
    /// Carrier-blind reading: every carrier check (numeric alignment, argument and exponent
    /// carriers, `继`, constructor fields) is waived. Used only to decide whether a statement that
    /// did not lower is a formula of the typed language at all (then it is ill-typed), never to
    /// emit a term.
    pub lax: bool,
}

pub fn resolve_carrier_term(name: &str, reg: &DepRegistry<'_>) -> Option<Term> {
    let n = name.trim();
    if n == "自然数" {
        return Some(nat());
    }
    if n == "整数" {
        return Some(dint());
    }
    if n == "有理" {
        return Some(dsrat());
    }
    if n == "然否" {
        return Some(bool_ty());
    }
    if n == "命题" {
        return Some(Term::prop());
    }
    if let Some(rec) = reg.records.iter().find(|r| r.name == n) {
        return Some(Term::const_simple(rec.ind_id));
    }
    if let Some(adt) = reg.adts.iter().find(|a| a.name == n) {
        return Some(Term::const_simple(adt.ind_id));
    }
    None
}

pub fn clean_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if !ch.is_whitespace() {
            out.push(ch);
        }
    }
    out
}

pub fn strip_outer_quotes(mut s: &str) -> &str {
    loop {
        s = s.trim();
        let (open, close) = if s.starts_with('「') && s.ends_with('」') {
            ('「', '」')
        } else if s.starts_with('『') && s.ends_with('』') {
            ('『', '』')
        } else {
            return s;
        };
        let mut depth = 0usize;
        let mut closes_at_end = false;
        let mut iter = s.char_indices().peekable();
        while let Some((idx, ch)) = iter.next() {
            if ch == open {
                depth += 1;
            } else if ch == close {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    closes_at_end = iter.peek().is_none() && idx + ch.len_utf8() == s.len();
                    break;
                }
            }
        }
        if closes_at_end {
            s = &s[open.len_utf8()..s.len() - close.len_utf8()];
        } else {
            return s;
        }
    }
}

fn find_top_level_pat<'a>(s: &'a str, pat: &str, rightmost: bool) -> Option<usize> {
    let mut q_depth = 0usize;
    let mut found: Option<usize> = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 => {
                if s[idx..].starts_with(pat) {
                    if rightmost {
                        found = Some(idx);
                    } else {
                        return Some(idx);
                    }
                }
            }
            _ => {}
        }
    }
    found
}

fn split_top_level_by(s: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let mut q_depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            c if q_depth == 0 && c == sep => {
                out.push(s[start..idx].trim());
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    out.push(s[start..].trim());
    out
}

fn find_nat_lit(s: &str) -> Option<u32> {
    if s == "零" {
        return Some(0);
    }
    parse_chinese_nat(s)
}

fn is_cn_numeral_char(ch: char) -> bool {
    matches!(
        ch,
        '零' | '一' | '二' | '三' | '四' | '五' | '六' | '七' | '八' | '九' | '十' | '百'
    )
}

/// Fail closed with `E-WEN4-DIFF-ZERO-DENOM` whenever any rational literal in `s` has denominator 0 (`零分之…`).
pub fn check_zero_denom_literal(s: &str) -> Result<(), Wen4ElabError> {
    let mut rest = s;
    while let Some(pos) = rest.find("分之") {
        let before = &rest[..pos];
        let trimmed = before.trim_end().trim_end_matches(|c| c == '」' || c == '』');
        let num_start = trimmed
            .char_indices()
            .rev()
            .take_while(|&(_, ch)| is_cn_numeral_char(ch))
            .last()
            .map(|(idx, _)| idx);
        if let Some(ns) = num_start {
            let denom_str = &trimmed[ns..];
            if find_nat_lit(denom_str) == Some(0) {
                return Err(Wen4ElabError::new(
                    "E-WEN4-DIFF-ZERO-DENOM",
                    format!("rational literal has zero denominator in '{}'", s),
                ));
            }
        }
        rest = &rest[pos + "分之".len()..];
    }
    Ok(())
}

/// Promote `t : src_ty` up the numeric tower 自然数 → 整数 → 有理 by the prelude cast
/// (`dint_of_nat`, `dsrat_of_int`, `dsrat_of_nat`); any term, never downward. A numeral
/// lowers exactly as before: the cast applied to the literal.
fn promote_numeric(t: &Term, src_ty: &Term, target_ty: &Term) -> Option<Term> {
    if src_ty == target_ty {
        return Some(t.clone());
    }
    let cast = if *src_ty == nat() && *target_ty == dint() {
        CID_INT_OF_NAT
    } else if *src_ty == nat() && *target_ty == dsrat() {
        CID_SRAT_OF_NAT
    } else if *src_ty == dint() && *target_ty == dsrat() {
        CID_SRAT_OF_INT
    } else {
        return None;
    };
    Some(Term::app(Term::const_simple(cast), t.clone()))
}

pub(crate) fn align_numeric_pair(lt: Term, lty: Term, rt: Term, rty: Term) -> Option<(Term, Term, Term)> {
    if lty == rty {
        return Some((lt, rt, lty));
    }
    if let Some(rt_p) = promote_numeric(&rt, &rty, &lty) {
        return Some((lt, rt_p, lty));
    }
    if let Some(lt_p) = promote_numeric(&lt, &lty, &rty) {
        return Some((lt_p, rt, rty));
    }
    None
}

/// `promote_numeric`, or under a carrier-blind registry the term itself.
fn promote_in(reg: &DepRegistry<'_>, t: &Term, src_ty: &Term, target_ty: &Term) -> Option<Term> {
    promote_numeric(t, src_ty, target_ty).or_else(|| reg.lax.then(|| t.clone()))
}

/// `align_numeric_pair`, or under a carrier-blind registry the pair at the left carrier.
fn align_in(reg: &DepRegistry<'_>, lt: Term, lty: Term, rt: Term, rty: Term) -> Option<(Term, Term, Term)> {
    if reg.lax && align_numeric_pair(lt.clone(), lty.clone(), rt.clone(), rty.clone()).is_none() {
        return Some((lt, rt, lty));
    }
    align_numeric_pair(lt, lty, rt, rty)
}

fn find_srat_lit(s: &str) -> Option<(u32, u32)> {
    let (den_s, num_s) = s.split_once("分之")?;
    let d = find_nat_lit(strip_outer_quotes(den_s))?;
    if d == 0 {
        return None;
    }
    let n = find_nat_lit(strip_outer_quotes(num_s))?;
    Some((n, d))
}

fn term_mentions_var(t: &Term, target_db: u32) -> bool {
    let mut stack: Vec<(&Term, u32)> = vec![(t, 0)];
    while let Some((node, depth)) = stack.pop() {
        match node {
            Term::Var(v) if *v == target_db + depth => return true,
            Term::Var(_) | Term::Sort(_) | Term::Const(_, _) => {}
            Term::Pi { dom, cod, .. } => {
                stack.push((dom, depth));
                stack.push((cod, depth + 1));
            }
            Term::Lam { dom, body, .. } => {
                stack.push((dom, depth));
                stack.push((body, depth + 1));
            }
            Term::App(f, a) => {
                stack.push((a, depth));
                stack.push((f, depth));
            }
            Term::Let { dom, val, body } => {
                stack.push((dom, depth));
                stack.push((val, depth));
                stack.push((body, depth + 1));
            }
            Term::Quote { inner, .. } => stack.push((inner, depth)),
        }
    }
    false
}

fn lower_dsrat_term_to_dual_q(t: &Term, target_db: u32) -> Option<Term> {
    let dq_zero = Term::app(Term::const_simple(CID_SRAT_OF_NAT), zero());
    let dq_one = Term::app(Term::const_simple(CID_SRAT_OF_NAT), succ(zero()));
    let mk_dq = |v: Term, dv: Term| {
        apps(
            Term::const_simple(CID_PAIR0_MK),
            vec![dsrat(), dsrat(), v, dv],
        )
    };
    if !term_mentions_var(t, target_db) {
        return Some(mk_dq(t.clone(), dq_zero));
    }
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Var(v), []) if *v == target_db => Some(mk_dq(Term::Var(*v), dq_one)),
        (Term::Const(CID_SRAT_ADD, _), [a, b]) => Some(apps(
            Term::const_simple(CID_DUAL_Q_ADD),
            vec![
                lower_dsrat_term_to_dual_q(a, target_db)?,
                lower_dsrat_term_to_dual_q(b, target_db)?,
            ],
        )),
        (Term::Const(CID_SRAT_SUB, _), [a, b]) => Some(apps(
            Term::const_simple(CID_DUAL_Q_SUB),
            vec![
                lower_dsrat_term_to_dual_q(a, target_db)?,
                lower_dsrat_term_to_dual_q(b, target_db)?,
            ],
        )),
        (Term::Const(CID_SRAT_NEG, _), [a]) => Some(Term::app(
            Term::const_simple(CID_DUAL_Q_NEG),
            lower_dsrat_term_to_dual_q(a, target_db)?,
        )),
        (Term::Const(CID_SRAT_MUL, _), [a, b]) => Some(apps(
            Term::const_simple(CID_DUAL_Q_MUL),
            vec![
                lower_dsrat_term_to_dual_q(a, target_db)?,
                lower_dsrat_term_to_dual_q(b, target_db)?,
            ],
        )),
        (Term::Const(CID_SRAT_INV, _), [a]) => Some(Term::app(
            Term::const_simple(CID_DUAL_Q_INV),
            lower_dsrat_term_to_dual_q(a, target_db)?,
        )),
        (Term::Const(CID_SRAT_DIV, _), [a, b]) => {
            let da = lower_dsrat_term_to_dual_q(a, target_db)?;
            let db_inv = Term::app(
                Term::const_simple(CID_DUAL_Q_INV),
                lower_dsrat_term_to_dual_q(b, target_db)?,
            );
            Some(apps(Term::const_simple(CID_DUAL_Q_MUL), vec![da, db_inv]))
        }
        (Term::Const(CID_SRAT_POW, _), [a, n]) if !term_mentions_var(n, target_db) => Some(apps(
            Term::const_simple(CID_DUAL_Q_POW),
            vec![lower_dsrat_term_to_dual_q(a, target_db)?, (*n).clone()],
        )),
        _ => None,
    }
}

fn try_parse_srat_deriv_prefix(
    s: &str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
) -> Option<(Term, Term)> {
    let mut best: Option<(u32, usize)> = None;
    let (prefix_ch, follow_ch, rest_after_prefix) = if let Some(after) = s.strip_prefix('以') {
        ('以', '导', after)
    } else if let Some(after) = s.strip_prefix('导') {
        ('导', '于', after)
    } else {
        return None;
    };
    let _ = prefix_ch;
    for (rev_idx, (vname, vty)) in locals.iter().rev().enumerate() {
        if *vty != dsrat() || vname.is_empty() {
            continue;
        }
        if let Some(tail) = rest_after_prefix.strip_prefix(vname.as_str()) {
            if tail.starts_with(follow_ch) {
                let len = vname.len();
                if best.map_or(true, |(_, blen)| len > blen) {
                    best = Some((rev_idx as u32, len));
                }
            }
        }
    }
    let (var_db, vlen) = best?;
    let body_s = &rest_after_prefix[vlen + follow_ch.len_utf8()..];
    if body_s.is_empty() {
        return None;
    }
    let (inner_t, inner_ty) = parse_dep_term_clean(body_s, locals, reg)?;
    let inner_rat = if inner_ty == dsrat() {
        inner_t
    } else {
        promote_in(reg, &inner_t, &inner_ty, &dsrat())?
    };
    let dq = lower_dsrat_term_to_dual_q(&inner_rat, var_db)?;
    Some((Term::app(Term::const_simple(CID_DUAL_Q_SND), dq), dsrat()))
}

pub fn carrier_slot(ty: &Term) -> RoleSlot {
    if *ty == Term::prop() {
        RoleSlot::Premise
    } else {
        RoleSlot::Value
    }
}

/// Parse a bracketless Classical Chinese dependent term into `(term, inferred_ty)`.
/// `locals` is ordered outermost -> innermost (`index len-1` has `Var(0)`).
pub fn parse_dep_term(
    raw: &str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
) -> Option<(Term, Term)> {
    let owned = clean_ws(raw);
    parse_dep_term_clean(owned.as_str(), locals, reg)
}

fn parse_dep_term_clean(
    raw: &str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
) -> Option<(Term, Term)> {
    let s = strip_outer_quotes(raw);
    if s.is_empty() {
        return None;
    }

    // 1. Exact local variable lookup (innermost-first).
    if let Some((rev_idx, (_, ty))) = locals.iter().rev().enumerate().find(|(_, (n, _))| n == s) {
        return Some((Term::Var(rev_idx as u32), ty.clone()));
    }

    // 1b. Rational prefix derivative `以<var>导<expr>` / `导<var>于<expr>` over `有理` (`Dual_Q`).
    if let Some(deriv) = try_parse_srat_deriv_prefix(s, locals, reg) {
        return Some(deriv);
    }

    // 2. Addition / Subtraction (left-associative -> split rightmost top-level `益` / `加` / `损` / `减`).
    let mut add_sub_candidates: Vec<(usize, &'static str, bool)> = Vec::new();
    let mut q_depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            '益' if q_depth == 0 => add_sub_candidates.push((idx, "益", true)),
            '加' if q_depth == 0 => add_sub_candidates.push((idx, "加", true)),
            '损' if q_depth == 0 => add_sub_candidates.push((idx, "损", false)),
            '减' if q_depth == 0 => add_sub_candidates.push((idx, "减", false)),
            _ => {}
        }
    }
    for (idx, sep, is_add) in add_sub_candidates.into_iter().rev() {
        let lhs_s = &s[..idx];
        let rhs_s = &s[idx + sep.len()..];
        if !lhs_s.is_empty() && !rhs_s.is_empty() {
            if let (Some((lt, lty)), Some((rt, rty))) = (
                parse_dep_term_clean(lhs_s, locals, reg),
                parse_dep_term_clean(rhs_s, locals, reg),
            ) {
                if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                    if cty == nat() {
                        let cid = if is_add { CID_ADD } else { CID_SUB };
                        return Some((apps(Term::const_simple(cid), vec![lt_a, rt_a]), nat()));
                    }
                    if cty == dint() {
                        let cid = if is_add { CID_INT_ADD } else { CID_INT_SUB };
                        return Some((apps(Term::const_simple(cid), vec![lt_a, rt_a]), dint()));
                    }
                    if cty == dsrat() {
                        let cid = if is_add { CID_SRAT_ADD } else { CID_SRAT_SUB };
                        return Some((apps(Term::const_simple(cid), vec![lt_a, rt_a]), dsrat()));
                    }
                    if reg.lax {
                        return Some((apps(Term::const_simple(CID_ADD), vec![lt_a, rt_a]), cty));
                    }
                }
            }
        }
    }

    // 3. Multiplication / Division (`乘` / `除`, left-associative).
    let mut mul_div_candidates: Vec<(usize, &'static str, bool)> = Vec::new();
    let mut q_depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            '乘' if q_depth == 0 => mul_div_candidates.push((idx, "乘", true)),
            '除' if q_depth == 0 => mul_div_candidates.push((idx, "除", false)),
            _ => {}
        }
    }
    for (idx, sep, is_mul) in mul_div_candidates.into_iter().rev() {
        let lhs_s = &s[..idx];
        let rhs_s = &s[idx + sep.len()..];
        if !lhs_s.is_empty() && !rhs_s.is_empty() {
            if let (Some((lt, lty)), Some((rt, rty))) = (
                parse_dep_term_clean(lhs_s, locals, reg),
                parse_dep_term_clean(rhs_s, locals, reg),
            ) {
                if is_mul {
                    if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                        if cty == nat() {
                            return Some((apps(Term::const_simple(CID_MUL), vec![lt_a, rt_a]), nat()));
                        }
                        if cty == dint() {
                            return Some((apps(Term::const_simple(CID_INT_MUL), vec![lt_a, rt_a]), dint()));
                        }
                        if cty == dsrat() {
                            return Some((apps(Term::const_simple(CID_SRAT_MUL), vec![lt_a, rt_a]), dsrat()));
                        }
                        if reg.lax {
                            return Some((apps(Term::const_simple(CID_MUL), vec![lt_a, rt_a]), cty));
                        }
                    }
                } else if let (Some(lt_q), Some(rt_q)) = (
                    promote_in(reg, &lt, &lty, &dsrat()),
                    promote_in(reg, &rt, &rty, &dsrat()),
                ) {
                    return Some((apps(Term::const_simple(CID_SRAT_DIV), vec![lt_q, rt_q]), dsrat()));
                }
            }
        }
    }

    // 3b. Exponentiation: `<base>平方`, `<base>立方`, `<base>之幂<k>`, `<base>幂<k>`.
    for (suf, exp_val) in [("之平方", 2u32), ("平方", 2u32), ("之立方", 3u32), ("立方", 3u32)] {
        if let Some(base_s) = s.strip_suffix(suf) {
            if !base_s.is_empty() {
                if let Some((bt, bty)) = parse_dep_term_clean(base_s, locals, reg) {
                    if bty == dsrat() {
                        return Some((
                            apps(Term::const_simple(CID_SRAT_POW), vec![bt, nat_lit(exp_val)]),
                            dsrat(),
                        ));
                    }
                    if bty == nat() || reg.lax {
                        return Some((
                            apps(Term::const_simple(CID_DPOW), vec![bt, nat_lit(exp_val)]),
                            bty,
                        ));
                    }
                }
            }
        }
    }
    if let Some((idx, pat)) = find_top_level_pat(s, "之幂", true)
        .map(|i| (i, "之幂"))
        .or_else(|| find_top_level_pat(s, "幂", true).map(|i| (i, "幂")))
    {
        let base_s = &s[..idx];
        let exp_s = strip_outer_quotes(&s[idx + pat.len()..]);
        if !base_s.is_empty() && !exp_s.is_empty() {
            // The exponent is any `自然数` term (variable, sum, `继…`, numeral). A numeral lowers
            // to the same `nat_lit` as before; a non-`自然数` exponent does not lower (type error).
            let exp_t = match find_nat_lit(exp_s).filter(|&k| k <= 16) {
                Some(exp_val) => Some(nat_lit(exp_val)),
                None => parse_dep_term_clean(exp_s, locals, reg)
                    .and_then(|(et, ety)| (ety == nat() || reg.lax).then_some(et)),
            };
            if let Some(exp_t) = exp_t {
                if let Some((bt, bty)) = parse_dep_term_clean(base_s, locals, reg) {
                    if bty == dsrat() {
                        return Some((apps(Term::const_simple(CID_SRAT_POW), vec![bt, exp_t]), dsrat()));
                    }
                    if bty == nat() || reg.lax {
                        return Some((apps(Term::const_simple(CID_DPOW), vec![bt, exp_t]), bty));
                    }
                }
            }
        }
    }

    // 4. Function call: `<fn_name>于<arg_1>与...与<arg_k>`
    let mut fn_candidates: Vec<&DepFnInfo> = reg
        .dep_fns
        .iter()
        .filter(|f| {
            !f.params.is_empty()
                && s.strip_prefix(f.name.as_str())
                    .map_or(false, |r| r.starts_with('于'))
        })
        .collect();
    fn_candidates.sort_by(|a, b| b.name.len().cmp(&a.name.len()));
    for f in fn_candidates {
        let rest = &s[f.name.len() + '于'.len_utf8()..];
        let arg_strs = if f.params.len() == 1 {
            vec![rest]
        } else {
            split_top_level_by(rest, '与')
        };
        if arg_strs.len() == f.params.len() {
            let mut arg_terms = Vec::with_capacity(arg_strs.len());
            let mut ok = true;
            for (astr, (_, pty_name)) in arg_strs.iter().zip(f.params.iter()) {
                let Some(expected_pty) = resolve_carrier_term(pty_name, reg) else {
                    ok = false;
                    break;
                };
                if let Some((at, aty)) = parse_dep_term_clean(astr, locals, reg) {
                    if let Some(at_p) = promote_in(reg, &at, &aty, &expected_pty) {
                        arg_terms.push(at_p);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Some((apps(Term::const_simple(f.cid), arg_terms), f.ret_ty.clone()));
            }
        }
    }

    // 5. Inductive ADT constructor application:
    //    - Nullary `<ctor>`
    //    - N-ary `<ctor>以<arg_1>与...与<arg_k>`
    for adt in reg.adts {
        for ctor in &adt.ctors {
            if ctor.fields.is_empty() && s == ctor.name {
                return Some((
                    Term::const_simple(ctor.cid),
                    Term::const_simple(adt.ind_id),
                ));
            }
        }
    }
    let mut ctor_candidates: Vec<(&DepAdtInfo, &DepAdtCtor)> = Vec::new();
    for adt in reg.adts {
        for ctor in &adt.ctors {
            if !ctor.fields.is_empty()
                && s.strip_prefix(ctor.name.as_str())
                    .map_or(false, |r| r.starts_with('以'))
            {
                ctor_candidates.push((adt, ctor));
            }
        }
    }
    ctor_candidates.sort_by(|a, b| b.1.name.len().cmp(&a.1.name.len()));
    for (adt, ctor) in ctor_candidates {
        let rest = &s[ctor.name.len() + '以'.len_utf8()..];
        let arg_strs = if ctor.fields.len() == 1 {
            vec![rest]
        } else {
            split_top_level_by(rest, '与')
        };
        if arg_strs.len() == ctor.fields.len() {
            let mut arg_terms = Vec::with_capacity(arg_strs.len());
            let mut ok = true;
            for (astr, (_, fty_name)) in arg_strs.iter().zip(ctor.fields.iter()) {
                let Some(expected_fty) = resolve_carrier_term(fty_name, reg) else {
                    ok = false;
                    break;
                };
                if let Some((at, aty)) = parse_dep_term_clean(astr, locals, reg) {
                    if aty == expected_fty || reg.lax {
                        arg_terms.push(at);
                    } else {
                        ok = false;
                        break;
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Some((
                    apps(Term::const_simple(ctor.cid), arg_terms),
                    Term::const_simple(adt.ind_id),
                ));
            }
        }
    }

    // 6. Prefix unary operators: `继<nat>`, `非<bool>`, `负<int|rat>`, `倒<rat>`.
    if let Some(rest) = s.strip_prefix('继') {
        if !rest.is_empty() {
            if let Some((inner, ty)) = parse_dep_term_clean(rest, locals, reg) {
                if ty == nat() || reg.lax {
                    return Some((succ(inner), nat()));
                }
            }
        }
    }
    if let Some(rest) = s.strip_prefix('非') {
        if !rest.is_empty() {
            if let Some((inner, ty)) = parse_dep_term_clean(rest, locals, reg) {
                if ty == bool_ty() {
                    return Some((Term::app(Term::const_simple(CID_BNOT), inner), bool_ty()));
                }
            }
        }
    }
    if let Some(rest) = s.strip_prefix('负') {
        if !rest.is_empty() {
            if let Some((inner, ty)) = parse_dep_term_clean(rest, locals, reg) {
                if ty == dsrat() {
                    return Some((Term::app(Term::const_simple(CID_SRAT_NEG), inner), dsrat()));
                }
                if ty == dint() {
                    return Some((Term::app(Term::const_simple(CID_INT_NEG), inner), dint()));
                }
                if ty == nat() {
                    return Some((
                        Term::app(
                            Term::const_simple(CID_INT_NEG),
                            Term::app(Term::const_simple(CID_INT_OF_NAT), inner),
                        ),
                        dint(),
                    ));
                }
            }
        }
    }
    if let Some(rest) = s.strip_prefix('倒') {
        if !rest.is_empty() {
            if let Some((inner, ty)) = parse_dep_term_clean(rest, locals, reg) {
                if let Some(q_inner) = promote_in(reg, &inner, &ty, &dsrat()) {
                    return Some((Term::app(Term::const_simple(CID_SRAT_INV), q_inner), dsrat()));
                }
            }
        }
    }
    if let Some(base_s) = s.strip_suffix("之倒") {
        if !base_s.is_empty() {
            if let Some((inner, ty)) = parse_dep_term_clean(base_s, locals, reg) {
                if let Some(q_inner) = promote_in(reg, &inner, &ty, &dsrat()) {
                    return Some((Term::app(Term::const_simple(CID_SRAT_INV), q_inner), dsrat()));
                }
            }
        }
    }

    // 7. Record field projection `<rec_expr>之<field_name>`.
    if let Some(idx) = find_top_level_pat(s, "之", true) {
        let base_s = &s[..idx];
        let field_s = &s[idx + "之".len()..];
        if !base_s.is_empty() && !field_s.is_empty() {
            if let Some((base_t, base_ty)) = parse_dep_term_clean(base_s, locals, reg) {
                if let Term::Const(rec_ind_id, _) = base_ty {
                    if let Some(rec) = reg.records.iter().find(|r| r.ind_id == rec_ind_id) {
                        if let Some((_, fty_name, proj_cid)) =
                            rec.fields.iter().find(|(fname, _, _)| fname == field_s)
                        {
                            if let Some(fty) = resolve_carrier_term(fty_name, reg) {
                                return Some((
                                    Term::app(Term::const_simple(*proj_cid), base_t),
                                    fty,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // 8. Ground `DBool`, `DSRat` (`<den>分之<num>`), and `DNat` literals.
    if s == "然" {
        return Some((Term::const_simple(CID_BTRUE), bool_ty()));
    }
    if s == "否" {
        return Some((Term::const_simple(CID_BFALSE), bool_ty()));
    }
    if let Some((num, den)) = find_srat_lit(s) {
        return Some((
            apps(
                Term::const_simple(CID_SRAT_FRAC),
                vec![
                    Term::app(Term::const_simple(CID_INT_OF_NAT), nat_lit(num)),
                    nat_lit(den - 1),
                ],
            ),
            dsrat(),
        ));
    }
    if let Some(n) = find_nat_lit(s) {
        return Some((nat_lit(n), nat()));
    }

    None
}

pub fn parse_binder_list(clause: &str, out: &mut Vec<(String, String)>) {
    let clause = clause.trim();
    if clause.is_empty() {
        return;
    }
    if let Some(idx) = clause.find("皆属") {
        let lhs = clause[..idx].trim();
        let ty = clause[idx + "皆属".len()..].trim();
        if !ty.is_empty() {
            for n in lhs.split('、') {
                let n = n.trim().strip_prefix('凡').unwrap_or(n.trim());
                if !n.is_empty() {
                    out.push((String::from(n), String::from(ty)));
                }
            }
        }
        return;
    }
    let mut pending: Vec<String> = Vec::new();
    for seg in clause.split('、') {
        let seg = seg.trim().strip_prefix('凡').unwrap_or(seg.trim());
        if seg.is_empty() {
            continue;
        }
        if let Some(idx) = seg.find('属') {
            let n = seg[..idx].trim();
            let ty = seg[idx + '属'.len_utf8()..].trim();
            if ty.is_empty() {
                continue;
            }
            for pn in pending.drain(..) {
                out.push((pn, String::from(ty)));
            }
            if !n.is_empty() {
                out.push((String::from(n), String::from(ty)));
            }
        } else {
            pending.push(String::from(seg));
        }
    }
}

fn find_fan_binder_end(after_fan: &str) -> usize {
    for (idx, ch) in after_fan.char_indices() {
        if matches!(ch, '，' | '；' | '若' | '则' | '使') {
            return idx;
        }
        if ch == '皆' && !after_fan[idx..].starts_with("皆属") {
            return idx;
        }
    }
    after_fan.len()
}

/// Parse a bracketless Classical Chinese dependent proposition (`Prop` / `Sort 0`).
pub fn parse_dep_formula(
    raw: &str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
) -> Option<Term> {
    let owned = clean_ws(raw);
    parse_dep_formula_clean(owned.as_str(), locals, reg, &mut None)
}

/// A successful alternative discards any misses from its speculative parses.
fn parse_dep_formula_clean<'a>(
    raw: &'a str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
    first: &mut Option<&'a str>,
) -> Option<Term> {
    let previous = *first;
    let result = parse_formula_parts(raw, locals, reg, first);
    if result.is_some() {
        *first = previous;
    } else {
        first.get_or_insert(raw);
    }
    result
}

fn parse_formula_parts<'a>(
    raw: &'a str,
    locals: &[(String, Term)],
    reg: &DepRegistry<'_>,
    first: &mut Option<&'a str>,
) -> Option<Term> {
    let s = strip_outer_quotes(raw);
    if s.is_empty() {
        return None;
    }

    // 1. Universal quantification: `凡<binders>，<body>` / `凡<binders>皆有<body>`
    if let Some(after_fan) = s.strip_prefix('凡') {
        let end = find_fan_binder_end(after_fan);
        let clause = &after_fan[..end];
        if clause.contains('属') {
            let mut parsed = Vec::new();
            parse_binder_list(clause, &mut parsed);
            if !parsed.is_empty() {
                let tail = &after_fan[end..];
                let body_s = tail
                    .strip_prefix('，')
                    .or_else(|| tail.strip_prefix("皆有"))
                    .or_else(|| tail.strip_prefix('皆'))
                    .unwrap_or(tail);
                let mut sub_locals = locals.to_vec();
                let mut binder_terms = Vec::with_capacity(parsed.len());
                for (v, dom) in parsed {
                    let dom_ty = resolve_carrier_term(&dom, reg).or_else(|| {
                        first.get_or_insert(clause);
                        None
                    })?;
                    binder_terms.push((carrier_slot(&dom_ty), dom_ty.clone()));
                    sub_locals.push((v, dom_ty));
                }
                let mut inner = parse_dep_formula_clean(body_s, &sub_locals, reg, first)?;
                for (slot, dom_ty) in binder_terms.into_iter().rev() {
                    inner = Term::pi(slot, dom_ty, inner);
                }
                return Some(inner);
            }
        }
    }

    // 2. Existential quantification: `有<v>属<T>，使<body>` or `有<v>属<T>使<body>`
    if let Some(after_you) = s.strip_prefix('有') {
        if let Some(shi_pos) = after_you.find("，使").or_else(|| after_you.find('使')) {
            let binder_s = &after_you[..shi_pos];
            let sep_len = if after_you[shi_pos..].starts_with("，使") {
                "，使".len()
            } else {
                "使".len()
            };
            let body_s = &after_you[shi_pos + sep_len..];
            if let Some(shu_pos) = binder_s.find('属') {
                let v = binder_s[..shu_pos].trim();
                let dom = binder_s[shu_pos + '属'.len_utf8()..].trim();
                if !v.is_empty() && !dom.is_empty() {
                    if let Some(dom_ty) = resolve_carrier_term(dom, reg) {
                        let lvl = if dom_ty == Term::prop() {
                            Level::zero()
                        } else {
                            Level::one()
                        };
                        let mut sub_locals = locals.to_vec();
                        sub_locals.push((String::from(v), dom_ty.clone()));
                        if let Some(body_term) = parse_dep_formula_clean(body_s, &sub_locals, reg, first) {
                            return Some(apps(
                                Term::const_with(CID_EXISTS, vec![lvl]),
                                vec![
                                    dom_ty.clone(),
                                    Term::lam(carrier_slot(&dom_ty), dom_ty, body_term),
                                ],
                            ));
                        }
                    } else {
                        first.get_or_insert(dom);
                    }
                }
            }
        }
    }

    // 3. Implication: `若<A>，则<B>` / `若<A>则<B>`
    if let Some(after_ruo) = s.strip_prefix('若') {
        let mut q_depth = 0usize;
        let mut if_depth = 1usize;
        let mut split_info: Option<(usize, usize)> = None;
        for (idx, ch) in after_ruo.char_indices() {
            match ch {
                '「' | '『' => q_depth += 1,
                '」' | '』' => q_depth = q_depth.saturating_sub(1),
                _ if q_depth == 0 => {
                    if ch == '若' {
                        if_depth += 1;
                    } else if ch == '则' {
                        if_depth -= 1;
                        if if_depth == 0 {
                            split_info = Some((idx, ch.len_utf8()));
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some((ze_pos, ze_len)) = split_info {
            let ant_raw = after_ruo[..ze_pos].trim_end_matches('，');
            let con_raw = &after_ruo[ze_pos + ze_len..];
            if !ant_raw.is_empty() && !con_raw.is_empty() {
                if let Some(ant) = parse_dep_formula_clean(ant_raw, locals, reg, first) {
                    let mut sub_locals = locals.to_vec();
                    sub_locals.push((String::from("_hyp"), ant.clone()));
                    if let Some(con) = parse_dep_formula_clean(con_raw, &sub_locals, reg, first) {
                        return Some(Term::pi(RoleSlot::Premise, ant, con));
                    }
                }
            }
        }
    }

    // 4. Disjunction `<A>或<B>`
    {
        let mut q_depth = 0usize;
        let mut if_depth = 0usize;
        let mut candidates = Vec::new();
        for (idx, ch) in s.char_indices() {
            match ch {
                '「' | '『' => q_depth += 1,
                '」' | '』' => q_depth = q_depth.saturating_sub(1),
                '若' if q_depth == 0 => if_depth += 1,
                '则' if q_depth == 0 => if_depth = if_depth.saturating_sub(1),
                '或' if q_depth == 0 && if_depth == 0 => candidates.push(idx),
                _ => {}
            }
        }
        for idx in candidates.into_iter().rev() {
            let lhs = &s[..idx];
            let rhs = &s[idx + '或'.len_utf8()..];
            if !lhs.is_empty() && !rhs.is_empty() {
                if let (Some(lt), Some(rt)) = (
                    parse_dep_formula_clean(lhs, locals, reg, first),
                    parse_dep_formula_clean(rhs, locals, reg, first),
                ) {
                    return Some(apps(Term::const_simple(CID_OR), vec![lt, rt]));
                }
            }
        }
    }

    // 5. Conjunction `<A>且<B>`
    {
        let mut q_depth = 0usize;
        let mut if_depth = 0usize;
        let mut candidates = Vec::new();
        for (idx, ch) in s.char_indices() {
            match ch {
                '「' | '『' => q_depth += 1,
                '」' | '』' => q_depth = q_depth.saturating_sub(1),
                '若' if q_depth == 0 => if_depth += 1,
                '则' if q_depth == 0 => if_depth = if_depth.saturating_sub(1),
                '且' if q_depth == 0 && if_depth == 0 => candidates.push(idx),
                _ => {}
            }
        }
        for idx in candidates.into_iter().rev() {
            let lhs = &s[..idx];
            let rhs = &s[idx + '且'.len_utf8()..];
            if !lhs.is_empty() && !rhs.is_empty() {
                if let (Some(lt), Some(rt)) = (
                    parse_dep_formula_clean(lhs, locals, reg, first),
                    parse_dep_formula_clean(rhs, locals, reg, first),
                ) {
                    return Some(and_ty(lt, rt));
                }
            }
        }
    }

    // 6. Negation `非<P>` / `非「<P>」`
    if let Some(rest) = s.strip_prefix('非') {
        if !rest.is_empty() {
            if let Some(inner) = parse_dep_formula_clean(rest, locals, reg, first) {
                return Some(not_ty(inner));
            }
        }
    }

    let mut read_operand = |operand: &'a str| {
        let term = parse_dep_term_clean(operand, locals, reg);
        if term.is_none() {
            first.get_or_insert(operand);
        }
        term
    };

    // 7. Atomic propositions
    if s == "悖" || s == "假" {
        return Some(Term::const_simple(CID_FALSE));
    }
    if s == "真" {
        return Some(Term::const_simple(CID_TRUE));
    }
    if let Some((rev_idx, (_, ty))) = locals.iter().rev().enumerate().find(|(_, (n, _))| n == s) {
        if *ty == Term::prop() {
            return Some(Term::Var(rev_idx as u32));
        }
    }

    if let Some((idx, pat)) = find_top_level_pat(s, "异于", false)
        .map(|i| (i, "异于"))
        .or_else(|| find_top_level_pat(s, "异", false).map(|i| (i, "异")))
    {
        let lhs = &s[..idx];
        let rhs = &s[idx + pat.len()..];
        if let (Some((lt, lty)), Some((rt, rty))) = (
            read_operand(lhs),
            read_operand(rhs),
        ) {
            if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                if cty == dsrat() {
                    return Some(not_ty(dsrat_eq_ty(lt_a, rt_a)));
                }
                if cty == dint() {
                    return Some(not_ty(dint_eq_ty(lt_a, rt_a)));
                }
                let lvl = if cty == Term::prop() {
                    Level::zero()
                } else {
                    Level::one()
                };
                return Some(not_ty(eq_ty(lvl, cty, lt_a, rt_a)));
            }
        }
    }

    if let Some(inner_s) = s.strip_suffix("非零") {
        if !inner_s.is_empty() {
            if let Some((t, ty)) = read_operand(inner_s) {
                if ty == dsrat() {
                    return Some(not_ty(dsrat_eq_ty(
                        t,
                        Term::app(Term::const_simple(CID_SRAT_OF_NAT), zero()),
                    )));
                }
                if ty == dint() {
                    return Some(not_ty(dint_eq_ty(
                        t,
                        Term::app(Term::const_simple(CID_INT_OF_NAT), zero()),
                    )));
                }
                if ty == nat() {
                    return Some(not_ty(eq_ty(Level::one(), nat(), t, zero())));
                }
            }
        }
    }

    if let Some(idx) = find_top_level_pat(s, "不逾", false) {
        if let (Some((lt, lty)), Some((rt, rty))) = (
            read_operand(&s[..idx]),
            read_operand(&s[idx + "不逾".len()..]),
        ) {
            if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                if cty == nat() {
                    return Some(le_ty(lt_a, rt_a));
                }
                if cty == dint() {
                    return Some(dint_le_ty(lt_a, rt_a));
                }
                if cty == dsrat() {
                    return Some(dsrat_le_ty(lt_a, rt_a));
                }
                if reg.lax {
                    return Some(le_ty(lt_a, rt_a));
                }
            }
        }
    }
    if let Some(idx) = find_top_level_pat(s, "严不及", false) {
        if let (Some((lt, lty)), Some((rt, rty))) = (
            read_operand(&s[..idx]),
            read_operand(&s[idx + "严不及".len()..]),
        ) {
            if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                if cty == nat() {
                    return Some(lt_ty(lt_a, rt_a));
                }
                if cty == dint() {
                    return Some(dint_lt_ty(lt_a, rt_a));
                }
                if cty == dsrat() {
                    return Some(dsrat_lt_ty(lt_a, rt_a));
                }
                if reg.lax {
                    return Some(lt_ty(lt_a, rt_a));
                }
            }
        }
    }
    if let Some(idx) = find_top_level_pat(s, "逾", false) {
        if let (Some((lt, lty)), Some((rt, rty))) = (
            read_operand(&s[..idx]),
            read_operand(&s[idx + "逾".len()..]),
        ) {
            if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                if cty == nat() {
                    return Some(lt_ty(rt_a, lt_a));
                }
                if cty == dint() {
                    return Some(dint_lt_ty(rt_a, lt_a));
                }
                if cty == dsrat() {
                    return Some(dsrat_lt_ty(rt_a, lt_a));
                }
                if reg.lax {
                    return Some(lt_ty(rt_a, lt_a));
                }
            }
        }
    }

    if let Some(idx) = find_top_level_pat(s, "同", false) {
        let lhs = &s[..idx];
        let rhs = &s[idx + "同".len()..];
        if !lhs.is_empty() && !rhs.is_empty() {
            if let (Some((lt, lty)), Some((rt, rty))) = (
                read_operand(lhs),
                read_operand(rhs),
            ) {
                if let Some((lt_a, rt_a, cty)) = align_in(reg, lt, lty, rt, rty) {
                    if cty == dsrat() {
                        return Some(dsrat_eq_ty(lt_a, rt_a));
                    }
                    if cty == dint() {
                        return Some(dint_eq_ty(lt_a, rt_a));
                    }
                    let lvl = if cty == Term::prop() {
                        Level::zero()
                    } else {
                        Level::one()
                    };
                    return Some(eq_ty(lvl, cty, lt_a, rt_a));
                }
            }
        }
    }

    for (pname, pcid) in reg.nat_preds {
        if let Some(arg_s) = s
            .strip_prefix(pname.as_str())
            .and_then(|r| r.strip_prefix('于'))
        {
            if let Some((at, aty)) = read_operand(arg_s) {
                if aty == nat() || reg.lax {
                    return Some(Term::app(Term::const_simple(*pcid), at));
                }
            }
        }
    }

    // A defined predicate (a `立定曰` whose body is a proposition) applied:
    // `<名>于<实参>（与<实参>）*`, each argument at its parameter's carrier.
    if reg.dep_fns.iter().any(|f| {
        f.ret_ty == Term::prop()
            && s.strip_prefix(f.name.as_str()).is_some_and(|r| r.starts_with('于'))
    }) {
        if let Some((t, ty)) = read_operand(s) {
            if ty == Term::prop() {
                return Some(t);
            }
        }
    }

    None
}

struct RecMeta {
    rec_id: ConstId,
    ind_ty: Term,
    ctors: Vec<RecCtorMeta>,
}

struct RecCtorMeta {
    name: String,
    fields: Vec<(String, Term, bool)>,
}

fn resolve_inductive_rec_meta(ty_name: &str, reg: &DepRegistry<'_>) -> Option<RecMeta> {
    if ty_name == "自然数" {
        return Some(RecMeta {
            rec_id: CID_NAT_REC,
            ind_ty: nat(),
            ctors: vec![
                RecCtorMeta {
                    name: String::from("零"),
                    fields: vec![],
                },
                RecCtorMeta {
                    name: String::from("继"),
                    fields: vec![(String::from("前"), nat(), true)],
                },
            ],
        });
    }
    if ty_name == "然否" {
        return Some(RecMeta {
            rec_id: CID_BOOL_REC,
            ind_ty: bool_ty(),
            ctors: vec![
                RecCtorMeta {
                    name: String::from("否"),
                    fields: vec![],
                },
                RecCtorMeta {
                    name: String::from("然"),
                    fields: vec![],
                },
            ],
        });
    }
    let adt = reg.adts.iter().find(|a| a.name == ty_name)?;
    let mut ctors = Vec::with_capacity(adt.ctors.len());
    for c in &adt.ctors {
        let mut fields = Vec::with_capacity(c.fields.len());
        for (fname, fty_name) in &c.fields {
            let fty = resolve_carrier_term(fty_name, reg)?;
            fields.push((fname.clone(), fty, fty_name == ty_name));
        }
        ctors.push(RecCtorMeta {
            name: c.name.clone(),
            fields,
        });
    }
    Some(RecMeta {
        rec_id: adt.rec_id,
        ind_ty: Term::const_simple(adt.ind_id),
        ctors,
    })
}

fn split_top_branches(inner: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut q_depth = 0usize;
    let mut b_depth = 0usize;
    let mut start = 0usize;
    let mut pos = 0usize;
    while pos < inner.len() {
        let sub = &inner[pos..];
        let ch = sub.chars().next().unwrap();
        match ch {
            '「' | '『' => q_depth += 1,
            '」' | '』' => q_depth = q_depth.saturating_sub(1),
            _ if q_depth == 0 => {
                if sub.starts_with("而归：") {
                    b_depth += 1;
                } else if sub.starts_with("合归") && b_depth > 0 {
                    b_depth -= 1;
                } else if ch == '；' && b_depth == 0 {
                    out.push(inner[start..pos].trim());
                    start = pos + ch.len_utf8();
                }
            }
            _ => {}
        }
        pos += ch.len_utf8();
    }
    if start < inner.len() {
        out.push(inner[start..].trim());
    }
    out
}

/// Lower a structural-recursive or closed dependent `立定曰` body into `(fn_ty, fn_val, ret_ty_name, ret_ty)`
/// ready to register as a transparent `DeclInputV2::Def`.
pub fn lower_dep_fn_def(
    fn_name: &str,
    params: &[(String, String)],
    explicit_ty: Option<&str>,
    body: &str,
    reg: &DepRegistry<'_>,
) -> Result<Option<(Term, Term, String, Term)>, Wen4ElabError> {
    // A predicate: a definition with parameters whose body is a proposition, declared `属命题`.
    // Without `属<型>` only the original form is one: a single `自然数` parameter and a body
    // stating `…同零` (every other untyped definition keeps lowering to nothing, as before).
    let untyped = explicit_ty.is_none();
    let legacy_nat_pred =
        untyped && params.len() == 1 && params[0].1 == "自然数" && body.contains("同零");
    if untyped && !legacy_nat_pred {
        return Ok(None);
    }
    let ret_ty_name = explicit_ty.unwrap_or("命题");
    let Some(ret_ty) = resolve_carrier_term(ret_ty_name, reg) else {
        return Ok(None);
    };
    let is_pred = ret_ty == Term::prop() && !params.is_empty();

    let mut outer_locals = Vec::with_capacity(params.len());
    for (pname, pty_name) in params {
        let Some(pty) = resolve_carrier_term(pty_name, reg) else {
            return Ok(None);
        };
        outer_locals.push((pname.clone(), pty));
    }

    let trimmed = body.trim().trim_end_matches('。').trim();
    if let Some(after_xun) = trimmed.strip_prefix('循').filter(|_| !untyped) {
        if let Some(er_gui) = after_xun.find("而归：") {
            let rec_var = after_xun[..er_gui].trim();
            let rest = after_xun[er_gui + "而归：".len()..].trim();
            let inner = rest.strip_suffix("合归").ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-DEF-REC-BRANCH",
                    format!("recursive def '{}' missing closing '合归'", fn_name),
                )
            })?;
            let r_idx = params
                .iter()
                .position(|(p, _)| p == rec_var)
                .ok_or_else(|| {
                    Wen4ElabError::new(
                        "E-WEN4-DEF-REC-PARAM",
                        format!(
                            "recursive def '{}' inducts on unknown param '{}'",
                            fn_name, rec_var
                        ),
                    )
                })?;
            let ind_meta = resolve_inductive_rec_meta(&params[r_idx].1, reg).ok_or_else(|| {
                Wen4ElabError::new(
                    "E-WEN4-DEF-REC-PARAM",
                    format!(
                        "recursive def '{}' param '{}' has non-inductive domain '{}'",
                        fn_name, rec_var, params[r_idx].1
                    ),
                )
            })?;

            let mut parsed_branches: Vec<Option<String>> = vec![None; ind_meta.ctors.len()];
            for seg in split_top_branches(inner) {
                if seg.is_empty() {
                    continue;
                }
                let after_yu = seg.strip_prefix('于').ok_or_else(|| {
                    Wen4ElabError::new(
                        "E-WEN4-DEF-REC-BRANCH",
                        format!("def '{}' branch must begin with '于<ctor>，': '{}'", fn_name, seg),
                    )
                })?;
                let comma = after_yu.find('，').ok_or_else(|| {
                    Wen4ElabError::new(
                        "E-WEN4-DEF-REC-BRANCH",
                        format!("def '{}' branch missing '，': '{}'", fn_name, seg),
                    )
                })?;
                let ctor_name = after_yu[..comma].trim();
                let rhs = after_yu[comma + '，'.len_utf8()..].trim();
                let c_idx = ind_meta
                    .ctors
                    .iter()
                    .position(|c| c.name == ctor_name)
                    .ok_or_else(|| {
                        Wen4ElabError::new(
                            "E-WEN4-DEF-REC-BRANCH",
                            format!(
                                "def '{}' branch references unknown constructor '{}'",
                                fn_name, ctor_name
                            ),
                        )
                    })?;
                if parsed_branches[c_idx].is_some() {
                    return Err(Wen4ElabError::new(
                        "E-WEN4-DEF-REC-BRANCH",
                        format!(
                            "def '{}' has duplicate branch for constructor '{}'",
                            fn_name, ctor_name
                        ),
                    ));
                }
                parsed_branches[c_idx] = Some(String::from(rhs));
            }

            let mut minors = Vec::with_capacity(ind_meta.ctors.len());
            for (c_idx, cmeta) in ind_meta.ctors.iter().enumerate() {
                let rhs_str = parsed_branches[c_idx].as_deref().ok_or_else(|| {
                    Wen4ElabError::new(
                        "E-WEN4-DEF-REC-BRANCH",
                        format!(
                            "def '{}' missing branch for constructor '{}'",
                            fn_name, cmeta.name
                        ),
                    )
                })?;
                let mut minor_locals = outer_locals.clone();
                let mut binder_tys: Vec<(RoleSlot, Term)> = Vec::new();
                for (fname, fty, _) in &cmeta.fields {
                    minor_locals.push((fname.clone(), fty.clone()));
                    binder_tys.push((RoleSlot::Value, fty.clone()));
                }
                let rec_fields: Vec<&String> = cmeta
                    .fields
                    .iter()
                    .filter(|(_, _, is_rec)| *is_rec)
                    .map(|(n, _, _)| n)
                    .collect();
                for fname in &rec_fields {
                    minor_locals.push((format!("{}归", fname), ret_ty.clone()));
                    binder_tys.push((RoleSlot::Premise, ret_ty.clone()));
                }
                let rhs_prop = if is_pred {
                    parse_dep_formula(rhs_str, &minor_locals, reg).map(|p| (p, Term::prop()))
                } else {
                    None
                };
                let (rhs_term, rhs_ty) = rhs_prop
                    .or_else(|| parse_dep_term(rhs_str, &minor_locals, reg))
                    .ok_or_else(|| {
                        Wen4ElabError::new(
                            "E-WEN4-DEF-REC-BODY",
                            format!(
                                "def '{}' branch '{}' failed dependent term parsing: '{}'",
                                fn_name, cmeta.name, rhs_str
                            ),
                        )
                    })?;
                if rhs_ty != ret_ty {
                    return Err(Wen4ElabError::new(
                        "E-TYPE-MISMATCH",
                        format!(
                            "def '{}' branch '{}' type mismatch against declared '{}'",
                            fn_name, cmeta.name, ret_ty_name
                        ),
                    ));
                }
                let mut minor = rhs_term;
                for (slot, bty) in binder_tys.into_iter().rev() {
                    minor = Term::lam(slot, bty, minor);
                }
                minors.push(minor);
            }

            let motive = Term::lam(RoleSlot::Motive, ind_meta.ind_ty, ret_ty.clone());
            let major = Term::Var((params.len() - 1 - r_idx) as u32);
            let mut rec_args = Vec::with_capacity(2 + minors.len());
            rec_args.push(motive);
            rec_args.extend(minors);
            rec_args.push(major);
            let mut fn_val = apps(Term::const_with(ind_meta.rec_id, vec![Level::one()]), rec_args);
            let mut fn_ty = ret_ty.clone();
            for (_, pty) in outer_locals.iter().rev() {
                fn_val = Term::lam(carrier_slot(pty), pty.clone(), fn_val);
                fn_ty = Term::pi(carrier_slot(pty), pty.clone(), fn_ty);
            }
            return Ok(Some((fn_ty, fn_val, String::from(ret_ty_name), ret_ty)));
        }
    }

    if is_pred {
        if let Some(prop) = parse_dep_formula(trimmed, &outer_locals, reg) {
            let mut fn_val = prop;
            let mut fn_ty = Term::prop();
            for (_, pty) in outer_locals.iter().rev() {
                fn_val = Term::lam(carrier_slot(pty), pty.clone(), fn_val);
                fn_ty = Term::pi(carrier_slot(pty), pty.clone(), fn_ty);
            }
            return Ok(Some((fn_ty, fn_val, String::from(ret_ty_name), ret_ty)));
        }
    }
    if untyped {
        return Ok(None);
    }
    let (body_term, body_ty) = match parse_dep_term(trimmed, &outer_locals, reg) {
        Some(v) => v,
        None => return Ok(None),
    };
    if body_ty != ret_ty {
        return Err(Wen4ElabError::new(
            "E-TYPE-MISMATCH",
            format!(
                "def '{}' body type mismatch against declared '{}'",
                fn_name, ret_ty_name
            ),
        ));
    }
    let mut fn_val = body_term;
    let mut fn_ty = ret_ty.clone();
    for (_, pty) in outer_locals.iter().rev() {
        fn_val = Term::lam(carrier_slot(pty), pty.clone(), fn_val);
        fn_ty = Term::pi(carrier_slot(pty), pty.clone(), fn_ty);
    }
    Ok(Some((fn_ty, fn_val, String::from(ret_ty_name), ret_ty)))
}

/// Diagnostic for a goal that did not lower: the first `幂` exponent that is not a `自然数` term
/// (another carrier, or no term at all; the exponent of `x^n` must be a `自然数`). Quoted exponents are
/// taken as their balanced `「…」` group; a bare one runs up to the next operator.
pub fn find_non_nat_power_exponent(
    binders: &[(String, String)],
    body: &str,
    reg: &DepRegistry<'_>,
) -> Option<String> {
    let mut locals = Vec::with_capacity(binders.len());
    for (v, dom) in binders {
        locals.push((v.clone(), resolve_carrier_term(dom, reg)?));
    }
    for (idx, _) in body.match_indices('幂') {
        let after = &body[idx + '幂'.len_utf8()..];
        let end = if after.starts_with('「') || after.starts_with('『') {
            let mut depth = 0usize;
            let mut close = 0usize;
            for (i, ch) in after.char_indices() {
                match ch {
                    '「' | '『' => depth += 1,
                    '」' | '』' => {
                        depth -= 1;
                        if depth == 0 {
                            close = i + ch.len_utf8();
                            break;
                        }
                    }
                    _ => {}
                }
            }
            close
        } else {
            after
                .char_indices()
                .find(|&(_, ch)| ch.is_whitespace() || "益加损减乘除同不严且或则若，。；、幂之「」『』".contains(ch))
                .map_or(after.len(), |(i, _)| i)
        };
        let exp = &after[..end];
        if exp.is_empty() {
            continue;
        }
        if !matches!(parse_dep_term(exp, &locals, reg), Some((_, ty)) if ty == nat()) {
            return Some(String::from(exp));
        }
    }
    None
}

/// The name of a defined predicate (a `立定曰` whose body is a proposition) that `body` applies
/// as `<名>于…`. A statement doing so that did not lower is a type error (an argument off its
/// parameter's carrier), never left to a later, weaker route.
pub fn applied_predicate<'r>(body: &str, reg: &DepRegistry<'r>) -> Option<&'r str> {
    reg.dep_fns
        .iter()
        .filter(|f| f.ret_ty == Term::prop())
        .find(|f| {
            body.match_indices(f.name.as_str())
                .any(|(i, m)| body[i + m.len()..].starts_with('于'))
        })
        .map(|f| f.name.as_str())
}

/// Lower a concrete dependent goal `body` under `binders` using Route 0g.
pub fn try_lower_dep_goal(
    binders: &[(String, String)],
    body: &str,
    reg: &DepRegistry<'_>,
) -> Option<Term> {
    let mut locals = Vec::with_capacity(binders.len());
    for (v, dom) in binders {
        let ty = resolve_carrier_term(dom, reg)?;
        locals.push((v.clone(), ty));
    }
    parse_dep_formula(body, &locals, reg)
}

/// Probe the strict reader in the same declaration environment. Return its first failed
/// carrier, operand or subformula; a fully readable statement has no failed expression.
pub(crate) fn first_unread_expression(
    binders: &[(String, String)], body: &str, reg: &DepRegistry<'_>,
) -> Option<String> {
    let mut locals = Vec::new();
    for (name, dom) in binders {
        let Some(ty) = resolve_carrier_term(dom, reg) else { return Some(dom.clone()) };
        locals.push((name.clone(), ty));
    }
    let body = clean_ws(body.trim().trim_matches('，').trim_matches('。'));
    let mut first = None;
    parse_dep_formula_clean(&body, &locals, reg, &mut first);
    first.map(String::from)
}

/// Where a statement that no earlier route lowered stands with respect to the typed language.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatementReading {
    /// A well-typed formula: lowered to what it says.
    Typed(Term),
    /// A formula of the typed language (it lowers once carriers are ignored) that does not
    /// type-check: an argument, operand, exponent or field off its carrier.
    IllTyped,
    /// Not a formula of the typed language at all (undeclared vocabulary or prose): left to
    /// the relational skeleton.
    Untyped,
}

/// Read `body` under `binders`: typed if it lowers, ill-typed if it lowers only carrier-blind.
pub fn read_statement(binders: &[(String, String)], body: &str, reg: &DepRegistry<'_>) -> StatementReading {
    if let Some(t) = try_lower_dep_goal(binders, body, reg) {
        return StatementReading::Typed(t);
    }
    let blind = DepRegistry { lax: true, ..*reg };
    if try_lower_dep_goal(binders, body, &blind).is_some() {
        StatementReading::IllTyped
    } else {
        StatementReading::Untyped
    }
}

/// A built-in carrier (`自然数`, `整数`, `有理`, `然否`, `命题`): a binder over one declares no
/// relational vocabulary of its own.
pub fn is_builtin_carrier(dom: &str) -> bool {
    matches!(dom.trim(), "自然数" | "整数" | "有理" | "然否" | "命题")
}

/// Detail for an ill-typed statement: the `幂` exponent off `自然数`, or the predicate applied off
/// its parameters' carriers, when one can be named; otherwise the general case.
pub fn ill_typed_detail(binders: &[(String, String)], body: &str, reg: &DepRegistry<'_>) -> String {
    if let Some(exp) = find_non_nat_power_exponent(binders, body, reg) {
        return format!("exponent '{}' of 幂 is not a 自然数", exp);
    }
    if let Some(pred) = applied_predicate(body, reg) {
        return format!("statement applying predicate '{}' does not type-check: '{}'", pred, body);
    }
    format!(
        "statement '{}' is a formula only when carriers are ignored: an operand, argument, exponent or field is off its carrier (coercion goes up 自然数 → 整数 → 有理, never down)",
        body
    )
}
