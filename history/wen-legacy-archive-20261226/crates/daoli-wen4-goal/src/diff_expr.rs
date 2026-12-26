//! Bracketless Classical Chinese composite differential-expression parser and lowerer
//! for `daoli-wen4-goal` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero `elab` dependency).
//!
//! Lowers arbitrary multivariate polynomials (`益`, `乘`, `幂`/`之幂`, `继`, `「…」`),
//! registered differentiable functions (`立定曰<名>，入<参>属自然数，谓<式>`),
//! and nested partial derivatives (`以<变>导<式>` / `导<变>于<式>`) into exact
//! `DNat` / `Dual` (`DPair0 DNat DNat`) μCIC `Term`s matching `daoli-wen4-elab` bit-for-bit.

use alloc::{
    boxed::Box,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{ConstId, Term};

use crate::prelude::{
    apps, nat, nat_lit, succ, zero, CID_ADD, CID_DPOW, CID_DUAL_ADD, CID_DUAL_MUL, CID_DUAL_POW,
    CID_DUAL_SND, CID_MUL, CID_PAIR0_MK,
};
use crate::Wen4GoalError;

pub const MAX_DIFF_EXPONENT: u32 = 12;
pub const MAX_DIFF_LIT: u32 = 256;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiffFnDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: DiffExpr,
    pub val_cid: ConstId,
    pub dual_cid: ConstId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DiffExpr {
    Lit(u32),
    Var(usize),
    Succ(Box<DiffExpr>),
    Add(Box<DiffExpr>, Box<DiffExpr>),
    Mul(Box<DiffExpr>, Box<DiffExpr>),
    Pow(Box<DiffExpr>, u32),
    Call { fn_idx: usize, args: Vec<DiffExpr> },
    Deriv { var_idx: usize, inner: Box<DiffExpr> },
}

/// Fail-closed syntactic domain guard: reject `倒零` / `取对零` inside differential claims.
pub fn check_diff_domain_guard(body: &str) -> Result<(), Wen4GoalError> {
    if body.contains('导')
        && (body.contains("取对零")
            || body.contains("倒零")
            || body.contains("取对「零」")
            || body.contains("倒「零」"))
    {
        return Err(Wen4GoalError::new(
            "E-WEN4-DIFF-DOMAIN-GUARD",
            format!("differential domain guard rejected singular form in '{}'", body),
        ));
    }
    Ok(())
}

/// Heuristic router deciding whether a `自然数` equality should use the general composite
/// differential-expression compiler rather than the simple concrete `DNat` folder.
pub fn should_route_to_diff_eq(body: &str, fns: &[DiffFnDef]) -> bool {
    if split_top_level_eq(body).is_none() {
        return false;
    }
    if body.contains('导') || body.contains('幂') || body.contains('「') {
        return true;
    }
    fns.iter().any(|f| body.contains(&f.name))
}

/// Split `lhs 同 rhs` ONLY at `quote_depth == 0` and ONLY when `'同'` appears uniquely at top level.
pub fn split_top_level_eq(s: &str) -> Option<(&str, &str)> {
    let mut quote_depth = 0usize;
    let mut found: Option<usize> = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '「' | '『' => quote_depth += 1,
            '」' | '』' => quote_depth = quote_depth.saturating_sub(1),
            '同' if quote_depth == 0 => {
                if found.is_some() {
                    return None;
                }
                found = Some(idx);
            }
            _ => {}
        }
    }
    let eq_idx = found?;
    let lhs = s[..eq_idx].trim();
    let rhs = s[eq_idx + '同'.len_utf8()..].trim();
    if lhs.is_empty() || rhs.is_empty() {
        return None;
    }
    Some((lhs, rhs))
}

/// Parse an equation `lhs 同 rhs` as two `DiffExpr`s over `var_names` and `fns`.
pub fn parse_diff_equation(
    body: &str,
    var_names: &[String],
    fns: &[DiffFnDef],
) -> Result<Option<(DiffExpr, DiffExpr)>, Wen4GoalError> {
    let Some((lhs_s, rhs_s)) = split_top_level_eq(body) else {
        return Ok(None);
    };
    let lhs = parse_diff_expr(lhs_s, var_names, fns)?;
    let rhs = parse_diff_expr(rhs_s, var_names, fns)?;
    match (lhs, rhs) {
        (Some(l), Some(r)) => Ok(Some((l, r))),
        _ => Ok(None),
    }
}

/// Parse a standalone bracketless `DiffExpr` requiring full consumption of `input`.
pub fn parse_diff_expr(
    input: &str,
    var_names: &[String],
    fns: &[DiffFnDef],
) -> Result<Option<DiffExpr>, Wen4GoalError> {
    let mut p = Parser {
        src: input.trim(),
        pos: 0,
        var_names,
        fns,
    };
    let Some(expr) = p.parse_expr()? else {
        return Ok(None);
    };
    p.skip_ws();
    if p.pos != p.src.len() {
        return Ok(None);
    }
    Ok(Some(expr))
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
    var_names: &'a [String],
    fns: &'a [DiffFnDef],
}

impl<'a> Parser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn parse_expr(&mut self) -> Result<Option<DiffExpr>, Wen4GoalError> {
        self.skip_ws();
        // Form 1: `以<var>导<expr>`
        if let Some(after_yi) = self.rest().strip_prefix('以') {
            if let Some((var_idx, consumed)) = self.match_longest_var_followed_by(after_yi, '导') {
                self.pos += '以'.len_utf8() + consumed + '导'.len_utf8();
                let Some(inner) = self.parse_expr()? else {
                    return Ok(None);
                };
                return Ok(Some(DiffExpr::Deriv {
                    var_idx,
                    inner: Box::new(inner),
                }));
            }
        }
        // Form 2: `导<var>于<expr>`
        if let Some(after_dao) = self.rest().strip_prefix('导') {
            if let Some((var_idx, consumed)) = self.match_longest_var_followed_by(after_dao, '于') {
                self.pos += '导'.len_utf8() + consumed + '于'.len_utf8();
                let Some(inner) = self.parse_expr()? else {
                    return Ok(None);
                };
                return Ok(Some(DiffExpr::Deriv {
                    var_idx,
                    inner: Box::new(inner),
                }));
            }
        }
        self.parse_add()
    }

    fn match_longest_var_followed_by(&self, s: &str, follow: char) -> Option<(usize, usize)> {
        let mut best: Option<(usize, usize)> = None;
        for (idx, vname) in self.var_names.iter().enumerate() {
            if vname.is_empty() {
                continue;
            }
            if let Some(tail) = s.strip_prefix(vname.as_str()) {
                if tail.trim_start().starts_with(follow) {
                    let len = vname.len();
                    if best.map_or(true, |(_, blen)| len > blen) {
                        best = Some((idx, len));
                    }
                }
            }
        }
        best
    }

    fn parse_add(&mut self) -> Result<Option<DiffExpr>, Wen4GoalError> {
        let Some(mut acc) = self.parse_mul()? else {
            return Ok(None);
        };
        loop {
            self.skip_ws();
            if let Some(after) = self.rest().strip_prefix('益') {
                let _ = after;
                self.pos += '益'.len_utf8();
                let Some(rhs) = self.parse_mul()? else {
                    return Ok(None);
                };
                acc = DiffExpr::Add(Box::new(acc), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(Some(acc))
    }

    fn parse_mul(&mut self) -> Result<Option<DiffExpr>, Wen4GoalError> {
        let Some(mut acc) = self.parse_pow()? else {
            return Ok(None);
        };
        loop {
            self.skip_ws();
            if self.rest().starts_with('乘') {
                self.pos += '乘'.len_utf8();
                let Some(rhs) = self.parse_pow()? else {
                    return Ok(None);
                };
                acc = DiffExpr::Mul(Box::new(acc), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(Some(acc))
    }

    fn parse_pow(&mut self) -> Result<Option<DiffExpr>, Wen4GoalError> {
        let Some(mut acc) = self.parse_unary()? else {
            return Ok(None);
        };
        loop {
            self.skip_ws();
            let pow_kw_len = if self.rest().starts_with("之幂") {
                "之幂".len()
            } else if self.rest().starts_with('幂') {
                '幂'.len_utf8()
            } else {
                break;
            };
            self.pos += pow_kw_len;
            self.skip_ws();
            let Some((exp_val, consumed)) = parse_cn_nat_prefix(self.rest()) else {
                return Ok(None);
            };
            self.pos += consumed;
            if exp_val > MAX_DIFF_EXPONENT {
                return Err(Wen4GoalError::new(
                    "E-WEN4-DIFF-EXP-CAP",
                    format!("exponent {} exceeds cap {}", exp_val, MAX_DIFF_EXPONENT),
                ));
            }
            acc = DiffExpr::Pow(Box::new(acc), exp_val);
        }
        Ok(Some(acc))
    }

    fn parse_unary(&mut self) -> Result<Option<DiffExpr>, Wen4GoalError> {
        self.skip_ws();
        // 1. Classical corner-quote grouping `「...」`
        if self.rest().starts_with('「') {
            self.pos += '「'.len_utf8();
            let Some(inner) = self.parse_expr()? else {
                return Ok(None);
            };
            self.skip_ws();
            if !self.rest().starts_with('」') {
                return Ok(None);
            }
            self.pos += '」'.len_utf8();
            return Ok(Some(inner));
        }

        // 2. Registered differentiable function call `<fn>于<args>` (longest match)
        let mut best_fn: Option<(usize, usize)> = None;
        for (idx, f) in self.fns.iter().enumerate() {
            if let Some(after) = self.rest().strip_prefix(f.name.as_str()) {
                if after.starts_with('于') {
                    if best_fn.map_or(true, |(_, blen)| f.name.len() > blen) {
                        best_fn = Some((idx, f.name.len()));
                    }
                }
            }
        }
        if let Some((fn_idx, flen)) = best_fn {
            self.pos += flen + '于'.len_utf8();
            let arity = self.fns[fn_idx].params.len();
            let mut args = Vec::with_capacity(arity);
            if arity <= 1 {
                let Some(arg0) = self.parse_pow()? else {
                    return Ok(None);
                };
                args.push(arg0);
            } else {
                for arg_i in 0..arity {
                    if arg_i > 0 {
                        self.skip_ws();
                        if !self.rest().starts_with('与') {
                            return Ok(None);
                        }
                        self.pos += '与'.len_utf8();
                    }
                    let Some(arg) = self.parse_add()? else {
                        return Ok(None);
                    };
                    args.push(arg);
                }
            }
            return Ok(Some(DiffExpr::Call { fn_idx, args }));
        }

        // 3. Longest matching bound variable
        let mut best_var: Option<(usize, usize)> = None;
        for (idx, vname) in self.var_names.iter().enumerate() {
            if !vname.is_empty() && self.rest().starts_with(vname.as_str()) {
                if best_var.map_or(true, |(_, blen)| vname.len() > blen) {
                    best_var = Some((idx, vname.len()));
                }
            }
        }
        if let Some((var_idx, vlen)) = best_var {
            self.pos += vlen;
            return Ok(Some(DiffExpr::Var(var_idx)));
        }

        // 4. Successor `继<unary>` (only when not shadowed by a bound var)
        if self.rest().starts_with('继') {
            self.pos += '继'.len_utf8();
            let Some(inner) = self.parse_unary()? else {
                return Ok(None);
            };
            return Ok(Some(DiffExpr::Succ(Box::new(inner))));
        }

        // 5. Chinese natural numeral literal (`零`..`二百五十六`)
        if let Some((val, consumed)) = parse_cn_nat_prefix(self.rest()) {
            self.pos += consumed;
            if val > MAX_DIFF_LIT {
                return Err(Wen4GoalError::new(
                    "E-WEN4-DIFF-EXP-CAP",
                    format!("literal {} exceeds cap {}", val, MAX_DIFF_LIT),
                ));
            }
            return Ok(Some(DiffExpr::Lit(val)));
        }

        Ok(None)
    }
}

fn cn_digit(ch: char) -> Option<u32> {
    match ch {
        '一' => Some(1),
        '二' => Some(2),
        '三' => Some(3),
        '四' => Some(4),
        '五' => Some(5),
        '六' => Some(6),
        '七' => Some(7),
        '八' => Some(8),
        '九' => Some(9),
        _ => None,
    }
}

/// Greedy parser for Classical Chinese numerals (`零`..`九百九十九`), returning `(value, byte_len)`.
pub fn parse_cn_nat_prefix(s: &str) -> Option<(u32, usize)> {
    let mut total_bytes = 0usize;
    let first = s.chars().next()?;
    if first == '零' {
        return Some((0, '零'.len_utf8()));
    }

    let mut val = 0u32;
    let mut rem = s;

    // Optional hundreds digit (`<d>百...`)
    if let Some(d1) = cn_digit(first) {
        let after_d1 = &rem[first.len_utf8()..];
        if let Some(after_bai) = after_d1.strip_prefix('百') {
            val += d1 * 100;
            total_bytes += first.len_utf8() + '百'.len_utf8();
            rem = after_bai;
            if let Some(after_ling) = rem.strip_prefix('零') {
                let d_ch = after_ling.chars().next()?;
                let d_unit = cn_digit(d_ch)?;
                val += d_unit;
                total_bytes += '零'.len_utf8() + d_ch.len_utf8();
                return Some((val, total_bytes));
            }
            if rem.is_empty() {
                return Some((val, total_bytes));
            }
            // Fall through to optional tens/units inside hundreds!
            let next_ch = rem.chars().next()?;
            if let Some(d_tens) = cn_digit(next_ch) {
                let after_dt = &rem[next_ch.len_utf8()..];
                if let Some(after_shi) = after_dt.strip_prefix('十') {
                    val += d_tens * 10;
                    total_bytes += next_ch.len_utf8() + '十'.len_utf8();
                    if let Some(u_ch) = after_shi.chars().next() {
                        if let Some(u) = cn_digit(u_ch) {
                            val += u;
                            total_bytes += u_ch.len_utf8();
                        }
                    }
                } else {
                    // Classical shorthand like `一百一` -> 110
                    val += d_tens * 10;
                    total_bytes += next_ch.len_utf8();
                }
                return Some((val, total_bytes));
            }
            if let Some(after_shi) = rem.strip_prefix('十') {
                val += 10;
                total_bytes += '十'.len_utf8();
                if let Some(u_ch) = after_shi.chars().next() {
                    if let Some(u) = cn_digit(u_ch) {
                        val += u;
                        total_bytes += u_ch.len_utf8();
                    }
                }
                return Some((val, total_bytes));
            }
            return Some((val, total_bytes));
        }
    }

    // `十` or `十<d>` (10..19)
    if let Some(after_shi) = rem.strip_prefix('十') {
        val += 10;
        total_bytes += '十'.len_utf8();
        if let Some(u_ch) = after_shi.chars().next() {
            if let Some(u) = cn_digit(u_ch) {
                val += u;
                total_bytes += u_ch.len_utf8();
            }
        }
        return Some((val, total_bytes));
    }

    // `<d>` or `<d>十` or `<d>十<u>` (1..99)
    if let Some(d1) = cn_digit(first) {
        let after_d1 = &rem[first.len_utf8()..];
        total_bytes += first.len_utf8();
        if let Some(after_shi) = after_d1.strip_prefix('十') {
            val = d1 * 10;
            total_bytes += '十'.len_utf8();
            if let Some(u_ch) = after_shi.chars().next() {
                if let Some(u) = cn_digit(u_ch) {
                    val += u;
                    total_bytes += u_ch.len_utf8();
                }
            }
            return Some((val, total_bytes));
        }
        return Some((d1, total_bytes));
    }

    None
}

/// Symbolic AST differentiation used for nested `Deriv(v1, Deriv(v2, e))` lowering
/// so inner derivative `e'` is βδι-definitionally equal to `dual_snd(lower_dual(e, v2))`.
pub fn sym_deriv_expr(expr: &DiffExpr, target: usize, fns: &[DiffFnDef]) -> DiffExpr {
    match expr {
        DiffExpr::Lit(_) => DiffExpr::Lit(0),
        DiffExpr::Var(idx) => DiffExpr::Lit(if *idx == target { 1 } else { 0 }),
        DiffExpr::Succ(e) => DiffExpr::Add(
            Box::new(sym_deriv_expr(e, target, fns)),
            Box::new(DiffExpr::Lit(0)),
        ),
        DiffExpr::Add(a, b) => DiffExpr::Add(
            Box::new(sym_deriv_expr(a, target, fns)),
            Box::new(sym_deriv_expr(b, target, fns)),
        ),
        DiffExpr::Mul(a, b) => DiffExpr::Add(
            Box::new(DiffExpr::Mul(
                a.clone(),
                Box::new(sym_deriv_expr(b, target, fns)),
            )),
            Box::new(DiffExpr::Mul(
                Box::new(sym_deriv_expr(a, target, fns)),
                b.clone(),
            )),
        ),
        DiffExpr::Pow(a, k) => {
            if *k == 0 {
                DiffExpr::Lit(0)
            } else {
                let mut acc_val = DiffExpr::Lit(1);
                let mut acc_der = DiffExpr::Lit(0);
                for _ in 0..*k {
                    let next_der = DiffExpr::Add(
                        Box::new(DiffExpr::Mul(
                            Box::new(acc_val.clone()),
                            Box::new(sym_deriv_expr(a, target, fns)),
                        )),
                        Box::new(DiffExpr::Mul(Box::new(acc_der), a.clone())),
                    );
                    let next_val = DiffExpr::Mul(Box::new(acc_val), a.clone());
                    acc_val = next_val;
                    acc_der = next_der;
                }
                acc_der
            }
        }
        DiffExpr::Call { fn_idx, args } => {
            let expanded = subst_call(&fns[*fn_idx].body, args);
            sym_deriv_expr(&expanded, target, fns)
        }
        DiffExpr::Deriv { var_idx, inner } => {
            let inner_d = sym_deriv_expr(inner, *var_idx, fns);
            sym_deriv_expr(&inner_d, target, fns)
        }
    }
}

fn subst_call(body: &DiffExpr, args: &[DiffExpr]) -> DiffExpr {
    match body {
        DiffExpr::Lit(n) => DiffExpr::Lit(*n),
        DiffExpr::Var(idx) => args.get(*idx).cloned().unwrap_or(DiffExpr::Lit(0)),
        DiffExpr::Succ(e) => DiffExpr::Succ(Box::new(subst_call(e, args))),
        DiffExpr::Add(a, b) => DiffExpr::Add(
            Box::new(subst_call(a, args)),
            Box::new(subst_call(b, args)),
        ),
        DiffExpr::Mul(a, b) => DiffExpr::Mul(
            Box::new(subst_call(a, args)),
            Box::new(subst_call(b, args)),
        ),
        DiffExpr::Pow(a, k) => DiffExpr::Pow(Box::new(subst_call(a, args)), *k),
        DiffExpr::Call {
            fn_idx,
            args: inner_args,
        } => DiffExpr::Call {
            fn_idx: *fn_idx,
            args: inner_args.iter().map(|a| subst_call(a, args)).collect(),
        },
        DiffExpr::Deriv { var_idx, inner } => DiffExpr::Deriv {
            var_idx: *var_idx,
            inner: Box::new(subst_call(inner, args)),
        },
    }
}

fn db_var(binders_len: usize, extra_depth: u32, idx: usize) -> Term {
    Term::Var((binders_len - 1 - idx) as u32 + extra_depth)
}

fn mk_dual(v: Term, dv: Term) -> Term {
    apps(Term::const_simple(CID_PAIR0_MK), vec![nat(), nat(), v, dv])
}

/// Lower a `DiffExpr` into a `DNat` μCIC `Term`.
pub fn lower_val(
    expr: &DiffExpr,
    binders_len: usize,
    extra_depth: u32,
    fns: &[DiffFnDef],
) -> Term {
    match expr {
        DiffExpr::Lit(n) => nat_lit(*n),
        DiffExpr::Var(idx) => db_var(binders_len, extra_depth, *idx),
        DiffExpr::Succ(e) => succ(lower_val(e, binders_len, extra_depth, fns)),
        DiffExpr::Add(a, b) => apps(
            Term::const_simple(CID_ADD),
            vec![
                lower_val(a, binders_len, extra_depth, fns),
                lower_val(b, binders_len, extra_depth, fns),
            ],
        ),
        DiffExpr::Mul(a, b) => apps(
            Term::const_simple(CID_MUL),
            vec![
                lower_val(a, binders_len, extra_depth, fns),
                lower_val(b, binders_len, extra_depth, fns),
            ],
        ),
        DiffExpr::Pow(a, k) => apps(
            Term::const_simple(CID_DPOW),
            vec![lower_val(a, binders_len, extra_depth, fns), nat_lit(*k)],
        ),
        DiffExpr::Call { fn_idx, args } => apps(
            Term::const_simple(fns[*fn_idx].val_cid),
            args.iter()
                .map(|a| lower_val(a, binders_len, extra_depth, fns))
                .collect(),
        ),
        DiffExpr::Deriv { var_idx, inner } => Term::app(
            Term::const_simple(CID_DUAL_SND),
            lower_dual(inner, *var_idx, binders_len, extra_depth, fns),
        ),
    }
}

/// Lower a `DiffExpr` into a `Dual` (`DPair0 DNat DNat`) μCIC `Term` differentiating wrt `target_var`.
pub fn lower_dual(
    expr: &DiffExpr,
    target_var: usize,
    binders_len: usize,
    extra_depth: u32,
    fns: &[DiffFnDef],
) -> Term {
    match expr {
        DiffExpr::Lit(n) => mk_dual(nat_lit(*n), zero()),
        DiffExpr::Var(idx) => mk_dual(
            db_var(binders_len, extra_depth, *idx),
            if *idx == target_var {
                succ(zero())
            } else {
                zero()
            },
        ),
        DiffExpr::Succ(e) => apps(
            Term::const_simple(CID_DUAL_ADD),
            vec![
                lower_dual(e, target_var, binders_len, extra_depth, fns),
                mk_dual(succ(zero()), zero()),
            ],
        ),
        DiffExpr::Add(a, b) => apps(
            Term::const_simple(CID_DUAL_ADD),
            vec![
                lower_dual(a, target_var, binders_len, extra_depth, fns),
                lower_dual(b, target_var, binders_len, extra_depth, fns),
            ],
        ),
        DiffExpr::Mul(a, b) => apps(
            Term::const_simple(CID_DUAL_MUL),
            vec![
                lower_dual(a, target_var, binders_len, extra_depth, fns),
                lower_dual(b, target_var, binders_len, extra_depth, fns),
            ],
        ),
        DiffExpr::Pow(a, k) => apps(
            Term::const_simple(CID_DUAL_POW),
            vec![
                lower_dual(a, target_var, binders_len, extra_depth, fns),
                nat_lit(*k),
            ],
        ),
        DiffExpr::Call { fn_idx, args } => apps(
            Term::const_simple(fns[*fn_idx].dual_cid),
            args.iter()
                .map(|a| lower_dual(a, target_var, binders_len, extra_depth, fns))
                .collect(),
        ),
        DiffExpr::Deriv { var_idx, inner } => {
            let expanded = sym_deriv_expr(inner, *var_idx, fns);
            lower_dual(&expanded, target_var, binders_len, extra_depth, fns)
        }
    }
}

/// Lower a `DiffExpr` inside the body of a dual-lifted `立定曰` function where each
/// bound parameter `p_0..p_{k-1}` already has type `Dual` (`DPair0 DNat DNat`).
pub fn lower_dual_from_dual_params(
    expr: &DiffExpr,
    params_len: usize,
    fns: &[DiffFnDef],
) -> Term {
    match expr {
        DiffExpr::Lit(n) => mk_dual(nat_lit(*n), zero()),
        DiffExpr::Var(idx) => db_var(params_len, 0, *idx),
        DiffExpr::Succ(e) => apps(
            Term::const_simple(CID_DUAL_ADD),
            vec![
                lower_dual_from_dual_params(e, params_len, fns),
                mk_dual(succ(zero()), zero()),
            ],
        ),
        DiffExpr::Add(a, b) => apps(
            Term::const_simple(CID_DUAL_ADD),
            vec![
                lower_dual_from_dual_params(a, params_len, fns),
                lower_dual_from_dual_params(b, params_len, fns),
            ],
        ),
        DiffExpr::Mul(a, b) => apps(
            Term::const_simple(CID_DUAL_MUL),
            vec![
                lower_dual_from_dual_params(a, params_len, fns),
                lower_dual_from_dual_params(b, params_len, fns),
            ],
        ),
        DiffExpr::Pow(a, k) => apps(
            Term::const_simple(CID_DUAL_POW),
            vec![lower_dual_from_dual_params(a, params_len, fns), nat_lit(*k)],
        ),
        DiffExpr::Call { fn_idx, args } => apps(
            Term::const_simple(fns[*fn_idx].dual_cid),
            args.iter()
                .map(|a| lower_dual_from_dual_params(a, params_len, fns))
                .collect(),
        ),
        DiffExpr::Deriv { var_idx, inner } => {
            let expanded = sym_deriv_expr(inner, *var_idx, fns);
            lower_dual_from_dual_params(&expanded, params_len, fns)
        }
    }
}
