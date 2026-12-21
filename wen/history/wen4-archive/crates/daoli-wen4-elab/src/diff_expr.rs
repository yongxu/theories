//! Bracketless Classical Chinese composite differential-expression parser, lowerer,
//! and zero-axiom constructive commutative-semiring proof reconstructor for `daoli-wen4-elab`.
//!
//! Computes exact `DEq DNat lhs rhs` proof terms strictly from the `#[]`-axiom Prelude
//! (`CID_EQ_REFL`, `CID_EQ_SYMM`, `CID_EQ_TRANS`, `CID_NAT_CONGR2`, and `CID 107..118`)
//! and fails closed with `E-WEN4-UNPROVABLE-GOAL` whenever two differential/polynomial
//! expressions have unequal canonical multivariate normal forms.

use alloc::{
    boxed::Box,
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{
    is_def_eq_with_ctx, ConstId, DeclKindV2, Env, KernelBudget, Level, LocalEntry, RoleSlot, Term,
};

use crate::error::Wen4ElabError;
use crate::prelude::{
    apps, eq_refl, nat, nat_lit, succ, zero, CID_ADD, CID_ADD_ASSOC, CID_ADD_COMM,
    CID_ADD_ZERO_LEFT, CID_DPOW, CID_DUAL_ADD, CID_DUAL_MUL, CID_DUAL_POW, CID_DUAL_SND,
    CID_EQ_CONGR_ARG, CID_EQ_SYMM, CID_EQ_TRANS, CID_MUL, CID_MUL_ASSOC, CID_MUL_COMM,
    CID_MUL_LEFT_DISTRIB, CID_MUL_ONE_LEFT, CID_MUL_ONE_RIGHT, CID_MUL_RIGHT_DISTRIB,
    CID_MUL_ZERO_LEFT, CID_NAT_CONGR2, CID_PAIR0_MK, CID_SUCC, CID_ZERO,
};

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
pub fn check_diff_domain_guard(body: &str) -> Result<(), Wen4ElabError> {
    if body.contains('导')
        && (body.contains("取对零")
            || body.contains("倒零")
            || body.contains("取对「零」")
            || body.contains("倒「零」"))
    {
        return Err(Wen4ElabError::new(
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
) -> Result<Option<(DiffExpr, DiffExpr)>, Wen4ElabError> {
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
) -> Result<Option<DiffExpr>, Wen4ElabError> {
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

    fn parse_expr(&mut self) -> Result<Option<DiffExpr>, Wen4ElabError> {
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

    fn parse_add(&mut self) -> Result<Option<DiffExpr>, Wen4ElabError> {
        let Some(mut acc) = self.parse_mul()? else {
            return Ok(None);
        };
        loop {
            self.skip_ws();
            if self.rest().starts_with('益') {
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

    fn parse_mul(&mut self) -> Result<Option<DiffExpr>, Wen4ElabError> {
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

    fn parse_pow(&mut self) -> Result<Option<DiffExpr>, Wen4ElabError> {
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
                return Err(Wen4ElabError::new(
                    "E-WEN4-DIFF-EXP-CAP",
                    format!("exponent {} exceeds cap {}", exp_val, MAX_DIFF_EXPONENT),
                ));
            }
            acc = DiffExpr::Pow(Box::new(acc), exp_val);
        }
        Ok(Some(acc))
    }

    fn parse_unary(&mut self) -> Result<Option<DiffExpr>, Wen4ElabError> {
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

        // 4. Successor `继<unary>`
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
                return Err(Wen4ElabError::new(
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

// ---------------------------------------------------------------------------
// Zero-Axiom Commutative Semiring Normalization-by-Proof (`DNat`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
enum PolyExpr {
    Lit(u32),
    Var(usize),
    Succ(Box<PolyExpr>),
    Add(Box<PolyExpr>, Box<PolyExpr>),
    Mul(Box<PolyExpr>, Box<PolyExpr>),
}

type Monom = Vec<usize>; // sorted ascending variable indices
type NormTerm = (u32, Monom); // coeff >= 1
type NormPoly = Vec<NormTerm>; // strictly ascending by Monom

fn subst_poly(e: &PolyExpr, args: &[PolyExpr]) -> PolyExpr {
    match e {
        PolyExpr::Lit(n) => PolyExpr::Lit(*n),
        PolyExpr::Var(idx) => args.get(*idx).cloned().unwrap_or(PolyExpr::Lit(0)),
        PolyExpr::Succ(a) => PolyExpr::Succ(Box::new(subst_poly(a, args))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(subst_poly(a, args)),
            Box::new(subst_poly(b, args)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(subst_poly(a, args)),
            Box::new(subst_poly(b, args)),
        ),
    }
}

fn unroll_to_poly(expr: &DiffExpr, fns: &[DiffFnDef]) -> PolyExpr {
    match expr {
        DiffExpr::Lit(n) => PolyExpr::Lit(*n),
        DiffExpr::Var(idx) => PolyExpr::Var(*idx),
        DiffExpr::Succ(e) => PolyExpr::Succ(Box::new(unroll_to_poly(e, fns))),
        DiffExpr::Add(a, b) => PolyExpr::Add(
            Box::new(unroll_to_poly(a, fns)),
            Box::new(unroll_to_poly(b, fns)),
        ),
        DiffExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(unroll_to_poly(a, fns)),
            Box::new(unroll_to_poly(b, fns)),
        ),
        DiffExpr::Pow(a, k) => {
            let base = unroll_to_poly(a, fns);
            let mut acc = PolyExpr::Lit(1);
            for _ in 0..*k {
                acc = PolyExpr::Mul(Box::new(acc), Box::new(base.clone()));
            }
            acc
        }
        DiffExpr::Call { fn_idx, args } => {
            let fn_body_poly = unroll_to_poly(&fns[*fn_idx].body, fns);
            let unrolled_args: Vec<PolyExpr> = args.iter().map(|a| unroll_to_poly(a, fns)).collect();
            subst_poly(&fn_body_poly, &unrolled_args)
        }
        DiffExpr::Deriv { var_idx, inner } => unroll_dual_to_poly(inner, *var_idx, fns).1,
    }
}

fn unroll_dual_to_poly(
    expr: &DiffExpr,
    target_var: usize,
    fns: &[DiffFnDef],
) -> (PolyExpr, PolyExpr) {
    let max_idx = max_var_in(expr).max(target_var);
    let env: Vec<(PolyExpr, PolyExpr)> = (0..=max_idx)
        .map(|i| {
            (
                PolyExpr::Var(i),
                PolyExpr::Lit(if i == target_var { 1 } else { 0 }),
            )
        })
        .collect();
    unroll_dual_with_env(expr, &env, fns)
}

fn max_var_in(expr: &DiffExpr) -> usize {
    match expr {
        DiffExpr::Lit(_) => 0,
        DiffExpr::Var(i) => *i,
        DiffExpr::Succ(e) | DiffExpr::Pow(e, _) => max_var_in(e),
        DiffExpr::Add(a, b) | DiffExpr::Mul(a, b) => max_var_in(a).max(max_var_in(b)),
        DiffExpr::Call { args, .. } => args.iter().map(max_var_in).max().unwrap_or(0),
        DiffExpr::Deriv { var_idx, inner } => (*var_idx).max(max_var_in(inner)),
    }
}

fn unroll_dual_with_env(
    expr: &DiffExpr,
    env: &[(PolyExpr, PolyExpr)],
    fns: &[DiffFnDef],
) -> (PolyExpr, PolyExpr) {
    match expr {
        DiffExpr::Lit(n) => (PolyExpr::Lit(*n), PolyExpr::Lit(0)),
        DiffExpr::Var(idx) => env
            .get(*idx)
            .cloned()
            .unwrap_or_else(|| (PolyExpr::Lit(0), PolyExpr::Lit(0))),
        DiffExpr::Succ(e) => {
            let (v, dv) = unroll_dual_with_env(e, env, fns);
            (
                PolyExpr::Add(Box::new(v), Box::new(PolyExpr::Lit(1))),
                PolyExpr::Add(Box::new(dv), Box::new(PolyExpr::Lit(0))),
            )
        }
        DiffExpr::Add(a, b) => {
            let (va, da) = unroll_dual_with_env(a, env, fns);
            let (vb, db) = unroll_dual_with_env(b, env, fns);
            (
                PolyExpr::Add(Box::new(va), Box::new(vb)),
                PolyExpr::Add(Box::new(da), Box::new(db)),
            )
        }
        DiffExpr::Mul(a, b) => {
            let (va, da) = unroll_dual_with_env(a, env, fns);
            let (vb, db) = unroll_dual_with_env(b, env, fns);
            (
                PolyExpr::Mul(Box::new(va.clone()), Box::new(vb.clone())),
                PolyExpr::Add(
                    Box::new(PolyExpr::Mul(Box::new(va), Box::new(db))),
                    Box::new(PolyExpr::Mul(Box::new(da), Box::new(vb))),
                ),
            )
        }
        DiffExpr::Pow(a, k) => {
            let (va, da) = unroll_dual_with_env(a, env, fns);
            let mut acc_v = PolyExpr::Lit(1);
            let mut acc_d = PolyExpr::Lit(0);
            for _ in 0..*k {
                let next_v = PolyExpr::Mul(Box::new(acc_v.clone()), Box::new(va.clone()));
                let next_d = PolyExpr::Add(
                    Box::new(PolyExpr::Mul(Box::new(acc_v), Box::new(da.clone()))),
                    Box::new(PolyExpr::Mul(Box::new(acc_d), Box::new(va.clone()))),
                );
                acc_v = next_v;
                acc_d = next_d;
            }
            (acc_v, acc_d)
        }
        DiffExpr::Call { fn_idx, args } => {
            let sub_env: Vec<(PolyExpr, PolyExpr)> = args
                .iter()
                .map(|a| unroll_dual_with_env(a, env, fns))
                .collect();
            unroll_dual_with_env(&fns[*fn_idx].body, &sub_env, fns)
        }
        DiffExpr::Deriv { var_idx, inner } => {
            let expanded = sym_deriv_expr(inner, *var_idx, fns);
            unroll_dual_with_env(&expanded, env, fns)
        }
    }
}

#[derive(Clone, Copy)]
enum AtomEnv<'a> {
    Binders { binders_len: usize, extra_depth: u32 },
    Terms(&'a [Term]),
}

impl<'a> AtomEnv<'a> {
    fn get(&self, idx: usize) -> Term {
        match *self {
            AtomEnv::Binders {
                binders_len,
                extra_depth,
            } => db_var(binders_len, extra_depth, idx),
            AtomEnv::Terms(atoms) => atoms[idx].clone(),
        }
    }
}

fn lower_poly(e: &PolyExpr, aenv: AtomEnv<'_>) -> Term {
    match e {
        PolyExpr::Lit(n) => nat_lit(*n),
        PolyExpr::Var(idx) => aenv.get(*idx),
        PolyExpr::Succ(a) => succ(lower_poly(a, aenv)),
        PolyExpr::Add(a, b) => apps(
            Term::const_simple(CID_ADD),
            vec![lower_poly(a, aenv), lower_poly(b, aenv)],
        ),
        PolyExpr::Mul(a, b) => apps(
            Term::const_simple(CID_MUL),
            vec![lower_poly(a, aenv), lower_poly(b, aenv)],
        ),
    }
}

fn refl(x: Term) -> Term {
    eq_refl(Level::one(), nat(), x)
}

fn symm(x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
        vec![nat(), x, y, h],
    )
}

fn trans(x: Term, y: Term, z: Term, h1: Term, h2: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_TRANS, vec![Level::one()]),
        vec![nat(), x, y, z, h1, h2],
    )
}

fn congr1(f: Term, x: Term, y: Term, h: Term) -> Term {
    apps(
        Term::const_with(CID_EQ_CONGR_ARG, vec![Level::one(), Level::one()]),
        vec![nat(), nat(), f, x, y, h],
    )
}

fn congr2(op_cid: ConstId, a1: Term, a2: Term, b1: Term, b2: Term, ha: Term, hb: Term) -> Term {
    apps(
        Term::const_simple(CID_NAT_CONGR2),
        vec![Term::const_simple(op_cid), a1, a2, b1, b2, ha, hb],
    )
}

fn dadd(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_ADD), vec![a, b])
}

fn dmul(a: Term, b: Term) -> Term {
    apps(Term::const_simple(CID_MUL), vec![a, b])
}

struct EqP {
    lhs: Term,
    rhs: Term,
    pf: Term,
    is_refl: bool,
}

impl EqP {
    fn from_refl(t: Term) -> Self {
        Self {
            pf: refl(t.clone()),
            lhs: t.clone(),
            rhs: t,
            is_refl: true,
        }
    }

    fn known(lhs: Term, rhs: Term, pf: Term) -> Self {
        Self {
            lhs,
            rhs,
            pf,
            is_refl: false,
        }
    }

    fn then(self, next: EqP) -> EqP {
        if self.is_refl {
            next
        } else if next.is_refl {
            EqP::known(self.lhs, next.rhs, self.pf)
        } else {
            let pf = trans(self.lhs.clone(), self.rhs, next.rhs.clone(), self.pf, next.pf);
            EqP::known(self.lhs, next.rhs, pf)
        }
    }

    fn map_add_left(self, b: Term) -> EqP {
        if self.is_refl {
            EqP::from_refl(dadd(self.rhs, b))
        } else {
            let lhs = dadd(self.lhs.clone(), b.clone());
            let rhs = dadd(self.rhs.clone(), b.clone());
            let pf = congr2(CID_ADD, self.lhs, self.rhs, b.clone(), b.clone(), self.pf, refl(b));
            EqP::known(lhs, rhs, pf)
        }
    }

    fn map_add_right(a: Term, rhs_eq: EqP) -> EqP {
        if rhs_eq.is_refl {
            EqP::from_refl(dadd(a, rhs_eq.rhs))
        } else {
            let lhs = dadd(a.clone(), rhs_eq.lhs.clone());
            let rhs = dadd(a.clone(), rhs_eq.rhs.clone());
            let f = Term::app(Term::const_simple(CID_ADD), a);
            EqP::known(lhs, rhs, congr1(f, rhs_eq.lhs, rhs_eq.rhs, rhs_eq.pf))
        }
    }

    fn map_mul_left(self, b: Term) -> EqP {
        if self.is_refl {
            EqP::from_refl(dmul(self.rhs, b))
        } else {
            let lhs = dmul(self.lhs.clone(), b.clone());
            let rhs = dmul(self.rhs.clone(), b.clone());
            let pf = congr2(CID_MUL, self.lhs, self.rhs, b.clone(), b.clone(), self.pf, refl(b));
            EqP::known(lhs, rhs, pf)
        }
    }

    fn map_mul_right(a: Term, rhs_eq: EqP) -> EqP {
        if rhs_eq.is_refl {
            EqP::from_refl(dmul(a, rhs_eq.rhs))
        } else {
            let lhs = dmul(a.clone(), rhs_eq.lhs.clone());
            let rhs = dmul(a.clone(), rhs_eq.rhs.clone());
            let f = Term::app(Term::const_simple(CID_MUL), a);
            EqP::known(lhs, rhs, congr1(f, rhs_eq.lhs, rhs_eq.rhs, rhs_eq.pf))
        }
    }

    fn combine_bin(op: ConstId, a: EqP, b: EqP) -> EqP {
        let bin = |x, y| apps(Term::const_simple(op), vec![x, y]);
        if a.is_refl && b.is_refl {
            EqP::from_refl(bin(a.rhs, b.rhs))
        } else if b.is_refl {
            if op == CID_ADD {
                a.map_add_left(b.rhs)
            } else {
                a.map_mul_left(b.rhs)
            }
        } else if a.is_refl {
            if op == CID_ADD {
                EqP::map_add_right(a.rhs, b)
            } else {
                EqP::map_mul_right(a.rhs, b)
            }
        } else {
            let lhs = bin(a.lhs.clone(), b.lhs.clone());
            let rhs = bin(a.rhs.clone(), b.rhs.clone());
            let pf = congr2(op, a.lhs, a.rhs, b.lhs, b.rhs, a.pf, b.pf);
            EqP::known(lhs, rhs, pf)
        }
    }
}

fn denote_monom(m: &[usize], aenv: AtomEnv<'_>) -> Term {
    match m {
        [] => nat_lit(1),
        [v] => aenv.get(*v),
        [v, rest @ ..] => dmul(aenv.get(*v), denote_monom(rest, aenv)),
    }
}

fn denote_term((c, m): &NormTerm, aenv: AtomEnv<'_>) -> Term {
    if m.is_empty() {
        nat_lit(*c)
    } else {
        dmul(nat_lit(*c), denote_monom(m, aenv))
    }
}

fn denote_poly(p: &[NormTerm], aenv: AtomEnv<'_>) -> Term {
    match p {
        [] => zero(),
        [t] => denote_term(t, aenv),
        [t, rest @ ..] => dadd(denote_term(t, aenv), denote_poly(rest, aenv)),
    }
}

fn thm_add_zero_left(a: Term) -> EqP {
    EqP::known(
        dadd(zero(), a.clone()),
        a.clone(),
        Term::app(Term::const_simple(CID_ADD_ZERO_LEFT), a),
    )
}

fn thm_add_assoc(a: Term, b: Term, c: Term) -> EqP {
    EqP::known(
        dadd(dadd(a.clone(), b.clone()), c.clone()),
        dadd(a.clone(), dadd(b.clone(), c.clone())),
        apps(Term::const_simple(CID_ADD_ASSOC), vec![a, b, c]),
    )
}

fn thm_add_assoc_symm(a: Term, b: Term, c: Term) -> EqP {
    let l = dadd(dadd(a.clone(), b.clone()), c.clone());
    let r = dadd(a.clone(), dadd(b.clone(), c.clone()));
    let pf = symm(
        l.clone(),
        r.clone(),
        apps(Term::const_simple(CID_ADD_ASSOC), vec![a, b, c]),
    );
    EqP::known(r, l, pf)
}

fn thm_add_comm(a: Term, b: Term) -> EqP {
    EqP::known(
        dadd(a.clone(), b.clone()),
        dadd(b.clone(), a.clone()),
        apps(Term::const_simple(CID_ADD_COMM), vec![a, b]),
    )
}

fn thm_mul_zero_left(a: Term) -> EqP {
    EqP::known(
        dmul(zero(), a.clone()),
        zero(),
        Term::app(Term::const_simple(CID_MUL_ZERO_LEFT), a),
    )
}

fn thm_mul_comm(a: Term, b: Term) -> EqP {
    EqP::known(
        dmul(a.clone(), b.clone()),
        dmul(b.clone(), a.clone()),
        apps(Term::const_simple(CID_MUL_COMM), vec![a, b]),
    )
}

fn thm_mul_assoc(a: Term, b: Term, c: Term) -> EqP {
    EqP::known(
        dmul(dmul(a.clone(), b.clone()), c.clone()),
        dmul(a.clone(), dmul(b.clone(), c.clone())),
        apps(Term::const_simple(CID_MUL_ASSOC), vec![a, b, c]),
    )
}

fn thm_mul_assoc_symm(a: Term, b: Term, c: Term) -> EqP {
    let l = dmul(dmul(a.clone(), b.clone()), c.clone());
    let r = dmul(a.clone(), dmul(b.clone(), c.clone()));
    let pf = symm(
        l.clone(),
        r.clone(),
        apps(Term::const_simple(CID_MUL_ASSOC), vec![a, b, c]),
    );
    EqP::known(r, l, pf)
}

fn thm_mul_left_distrib(a: Term, b: Term, c: Term) -> EqP {
    EqP::known(
        dmul(a.clone(), dadd(b.clone(), c.clone())),
        dadd(dmul(a.clone(), b.clone()), dmul(a.clone(), c.clone())),
        apps(Term::const_simple(CID_MUL_LEFT_DISTRIB), vec![a, b, c]),
    )
}

fn thm_mul_right_distrib(a: Term, b: Term, c: Term) -> EqP {
    EqP::known(
        dmul(dadd(a.clone(), b.clone()), c.clone()),
        dadd(dmul(a.clone(), c.clone()), dmul(b.clone(), c.clone())),
        apps(Term::const_simple(CID_MUL_RIGHT_DISTRIB), vec![a, b, c]),
    )
}

fn thm_mul_right_distrib_symm(a: Term, b: Term, c: Term) -> EqP {
    let l = dmul(dadd(a.clone(), b.clone()), c.clone());
    let r = dadd(dmul(a.clone(), c.clone()), dmul(b.clone(), c.clone()));
    let pf = symm(
        l.clone(),
        r.clone(),
        apps(Term::const_simple(CID_MUL_RIGHT_DISTRIB), vec![a, b, c]),
    );
    EqP::known(r, l, pf)
}

fn thm_mul_one_left(a: Term) -> EqP {
    EqP::known(
        dmul(nat_lit(1), a.clone()),
        a.clone(),
        Term::app(Term::const_simple(CID_MUL_ONE_LEFT), a),
    )
}

fn thm_mul_one_left_symm(a: Term) -> EqP {
    let l = dmul(nat_lit(1), a.clone());
    let pf = symm(
        l.clone(),
        a.clone(),
        Term::app(Term::const_simple(CID_MUL_ONE_LEFT), a.clone()),
    );
    EqP::known(a, l, pf)
}

fn thm_mul_one_right(a: Term) -> EqP {
    EqP::known(
        dmul(a.clone(), nat_lit(1)),
        a.clone(),
        Term::app(Term::const_simple(CID_MUL_ONE_RIGHT), a),
    )
}

fn pf_var_mul_monom(v: usize, m: &[usize], aenv: AtomEnv<'_>) -> (Monom, EqP) {
    let vv = aenv.get(v);
    match m {
        [] => (vec![v], thm_mul_one_right(vv)),
        [w] => {
            let vw = aenv.get(*w);
            if v <= *w {
                (vec![v, *w], EqP::from_refl(dmul(vv, vw)))
            } else {
                (vec![*w, v], thm_mul_comm(vv, vw))
            }
        }
        [w, rest @ ..] => {
            let vw = aenv.get(*w);
            let d_rest = denote_monom(rest, aenv);
            if v <= *w {
                let mut out = Vec::with_capacity(m.len() + 1);
                out.push(v);
                out.extend_from_slice(m);
                let term = dmul(vv, denote_monom(m, aenv));
                (out, EqP::from_refl(term))
            } else {
                let s1 = thm_mul_assoc_symm(vv.clone(), vw.clone(), d_rest.clone());
                let s2 = thm_mul_comm(vv.clone(), vw.clone()).map_mul_left(d_rest.clone());
                let s3 = thm_mul_assoc(vw.clone(), vv, d_rest);
                let (m_tail, pf_tail) = pf_var_mul_monom(v, rest, aenv);
                let s4 = EqP::map_mul_right(vw, pf_tail);
                let mut out = Vec::with_capacity(m_tail.len() + 1);
                out.push(*w);
                out.extend(m_tail);
                (out, s1.then(s2).then(s3).then(s4))
            }
        }
    }
}

fn pf_monom_mul(m1: &[usize], m2: &[usize], aenv: AtomEnv<'_>) -> (Monom, EqP) {
    match m1 {
        [] => (m2.to_vec(), thm_mul_one_left(denote_monom(m2, aenv))),
        [v] => pf_var_mul_monom(*v, m2, aenv),
        [v, rest @ ..] => {
            let vv = aenv.get(*v);
            let d_rest = denote_monom(rest, aenv);
            let dm2 = denote_monom(m2, aenv);
            let s1 = thm_mul_assoc(vv.clone(), d_rest, dm2);
            let (m_rec, pf_rec) = pf_monom_mul(rest, m2, aenv);
            let s2 = EqP::map_mul_right(vv, pf_rec);
            let (m_fin, pf_fin) = pf_var_mul_monom(*v, &m_rec, aenv);
            (m_fin, s1.then(s2).then(pf_fin))
        }
    }
}

fn checked_mul_coeff(c1: u32, c2: u32) -> Result<u32, Wen4ElabError> {
    c1.checked_mul(c2).ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-DIFF-EXP-CAP", "semiring coefficient u32 overflow")
    })
}

fn checked_add_coeff(c1: u32, c2: u32) -> Result<u32, Wen4ElabError> {
    c1.checked_add(c2).ok_or_else(|| {
        Wen4ElabError::new("E-WEN4-DIFF-EXP-CAP", "semiring coefficient u32 overflow")
    })
}

fn pf_term_mul(
    t1: &NormTerm,
    t2: &NormTerm,
    aenv: AtomEnv<'_>,
) -> Result<(NormTerm, EqP), Wen4ElabError> {
    let prod_c = checked_mul_coeff(t1.0, t2.0)?;
    let lc1 = nat_lit(t1.0);
    let lc2 = nat_lit(t2.0);
    let lprod = nat_lit(prod_c);
    match (t1.1.is_empty(), t2.1.is_empty()) {
        (true, true) => {
            Ok(((prod_c, vec![]), EqP::known(dmul(lc1.clone(), lc2.clone()), lprod.clone(), refl(lprod))))
        }
        (true, false) => {
            let dm2 = denote_monom(&t2.1, aenv);
            let s1 = thm_mul_assoc_symm(lc1, lc2, dm2.clone());
            let eq = EqP::known(s1.lhs, dmul(lprod, dm2), s1.pf);
            Ok(((prod_c, t2.1.clone()), eq))
        }
        (false, true) => {
            let dm1 = denote_monom(&t1.1, aenv);
            let s1 = thm_mul_assoc(lc1.clone(), dm1.clone(), lc2.clone());
            let s2 = EqP::map_mul_right(lc1.clone(), thm_mul_comm(dm1.clone(), lc2.clone()));
            let s3 = thm_mul_assoc_symm(lc1, lc2, dm1.clone());
            let chain = s1.then(s2).then(s3);
            let eq = EqP::known(chain.lhs, dmul(lprod, dm1), chain.pf);
            Ok(((prod_c, t1.1.clone()), eq))
        }
        (false, false) => {
            let dm1 = denote_monom(&t1.1, aenv);
            let dm2 = denote_monom(&t2.1, aenv);
            let s1 = thm_mul_assoc(lc1.clone(), dm1.clone(), dmul(lc2.clone(), dm2.clone()));
            let i1 = thm_mul_assoc_symm(dm1.clone(), lc2.clone(), dm2.clone());
            let i2 = thm_mul_comm(dm1, lc2.clone()).map_mul_left(dm2.clone());
            let i3 = thm_mul_assoc(lc2.clone(), denote_monom(&t1.1, aenv), dm2);
            let (m12, pf_m) = pf_monom_mul(&t1.1, &t2.1, aenv);
            let dm12 = denote_monom(&m12, aenv);
            let i4 = EqP::map_mul_right(lc2.clone(), pf_m);
            let s2 = EqP::map_mul_right(lc1.clone(), i1.then(i2).then(i3).then(i4));
            let s3 = thm_mul_assoc_symm(lc1, lc2, dm12.clone());
            let chain = s1.then(s2).then(s3);
            let eq = EqP::known(chain.lhs, dmul(lprod, dm12), chain.pf);
            Ok(((prod_c, m12), eq))
        }
    }
}

fn pf_term_add_same_monom(
    t1: &NormTerm,
    t2: &NormTerm,
    aenv: AtomEnv<'_>,
) -> Result<(NormTerm, EqP), Wen4ElabError> {
    let sum_c = checked_add_coeff(t1.0, t2.0)?;
    let lc1 = nat_lit(t1.0);
    let lc2 = nat_lit(t2.0);
    let lsum = nat_lit(sum_c);
    if t1.1.is_empty() {
        Ok((
            (sum_c, vec![]),
            EqP::known(dadd(lc1, lc2), lsum.clone(), refl(lsum)),
        ))
    } else {
        let dm = denote_monom(&t1.1, aenv);
        let s1 = thm_mul_right_distrib_symm(lc1, lc2, dm.clone());
        let eq = EqP::known(s1.lhs, dmul(lsum, dm), s1.pf);
        Ok(((sum_c, t1.1.clone()), eq))
    }
}

fn pf_poly_add_term(
    t: &NormTerm,
    p: &NormPoly,
    aenv: AtomEnv<'_>,
) -> Result<(NormPoly, EqP), Wen4ElabError> {
    let dt = denote_term(t, aenv);
    match p.as_slice() {
        [] => Ok((
            vec![t.clone()],
            EqP::known(dadd(dt.clone(), zero()), dt.clone(), refl(dt)),
        )),
        [u] => {
            let du = denote_term(u, aenv);
            match t.1.cmp(&u.1) {
                core::cmp::Ordering::Less => Ok((
                    vec![t.clone(), u.clone()],
                    EqP::from_refl(dadd(dt, du)),
                )),
                core::cmp::Ordering::Equal => {
                    let (tu, eq) = pf_term_add_same_monom(t, u, aenv)?;
                    Ok((vec![tu], eq))
                }
                core::cmp::Ordering::Greater => {
                    Ok((vec![u.clone(), t.clone()], thm_add_comm(dt, du)))
                }
            }
        }
        [u, rest @ ..] => {
            let du = denote_term(u, aenv);
            let dr = denote_poly(rest, aenv);
            match t.1.cmp(&u.1) {
                core::cmp::Ordering::Less => {
                    let mut out = Vec::with_capacity(p.len() + 1);
                    out.push(t.clone());
                    out.extend_from_slice(p);
                    Ok((out, EqP::from_refl(dadd(dt, dadd(du, dr)))))
                }
                core::cmp::Ordering::Equal => {
                    let s1 = thm_add_assoc_symm(dt, du, dr.clone());
                    let (tu, eq_tu) = pf_term_add_same_monom(t, u, aenv)?;
                    let s2 = eq_tu.map_add_left(dr);
                    let mut out = Vec::with_capacity(p.len());
                    out.push(tu);
                    out.extend_from_slice(rest);
                    Ok((out, s1.then(s2)))
                }
                core::cmp::Ordering::Greater => {
                    let s1 = thm_add_assoc_symm(dt.clone(), du.clone(), dr.clone());
                    let s2 = thm_add_comm(dt, du.clone()).map_add_left(dr.clone());
                    let s3 = thm_add_assoc(du.clone(), denote_term(t, aenv), dr);
                    let rest_vec = rest.to_vec();
                    let (p_rest, eq_rest) = pf_poly_add_term(t, &rest_vec, aenv)?;
                    let s4 = EqP::map_add_right(du, eq_rest);
                    let mut out = Vec::with_capacity(p_rest.len() + 1);
                    out.push(u.clone());
                    out.extend(p_rest);
                    Ok((out, s1.then(s2).then(s3).then(s4)))
                }
            }
        }
    }
}

fn pf_poly_add(
    p1: &NormPoly,
    p2: &NormPoly,
    aenv: AtomEnv<'_>,
) -> Result<(NormPoly, EqP), Wen4ElabError> {
    if p1.is_empty() {
        let dp2 = denote_poly(p2, aenv);
        return Ok((p2.clone(), thm_add_zero_left(dp2)));
    }
    if p2.is_empty() {
        let dp1 = denote_poly(p1, aenv);
        return Ok((
            p1.clone(),
            EqP::known(dadd(dp1.clone(), zero()), dp1.clone(), refl(dp1)),
        ));
    }
    match p1.as_slice() {
        [] => unreachable!(),
        [t1] => pf_poly_add_term(t1, p2, aenv),
        [t1, rest @ ..] => {
            let dt1 = denote_term(t1, aenv);
            let drest = denote_poly(rest, aenv);
            let dp2 = denote_poly(p2, aenv);
            let s1 = thm_add_assoc(dt1.clone(), drest, dp2);
            let rest_vec = rest.to_vec();
            let (p_mid, eq_mid) = pf_poly_add(&rest_vec, p2, aenv)?;
            let s2 = EqP::map_add_right(dt1, eq_mid);
            let (p_fin, eq_fin) = pf_poly_add_term(t1, &p_mid, aenv)?;
            Ok((p_fin, s1.then(s2).then(eq_fin)))
        }
    }
}

fn pf_poly_mul_term(
    t: &NormTerm,
    p: &NormPoly,
    aenv: AtomEnv<'_>,
) -> Result<(NormPoly, EqP), Wen4ElabError> {
    let dt = denote_term(t, aenv);
    match p.as_slice() {
        [] => Ok((
            vec![],
            EqP::known(dmul(dt, zero()), zero(), refl(zero())),
        )),
        [u] => {
            let (tu, eq) = pf_term_mul(t, u, aenv)?;
            Ok((vec![tu], eq))
        }
        [u, rest @ ..] => {
            let du = denote_term(u, aenv);
            let dr = denote_poly(rest, aenv);
            let s1 = thm_mul_left_distrib(dt, du, dr);
            let (tu, eq_tu) = pf_term_mul(t, u, aenv)?;
            let rest_vec = rest.to_vec();
            let (p_rest, eq_rest) = pf_poly_mul_term(t, &rest_vec, aenv)?;
            let s2 = EqP::combine_bin(CID_ADD, eq_tu, eq_rest);
            let (p_fin, eq_add) = pf_poly_add_term(&tu, &p_rest, aenv)?;
            Ok((p_fin, s1.then(s2).then(eq_add)))
        }
    }
}

fn pf_poly_mul(
    p1: &NormPoly,
    p2: &NormPoly,
    aenv: AtomEnv<'_>,
) -> Result<(NormPoly, EqP), Wen4ElabError> {
    if p1.is_empty() {
        let dp2 = denote_poly(p2, aenv);
        return Ok((vec![], thm_mul_zero_left(dp2)));
    }
    if p2.is_empty() {
        let dp1 = denote_poly(p1, aenv);
        return Ok((
            vec![],
            EqP::known(dmul(dp1, zero()), zero(), refl(zero())),
        ));
    }
    // Unit fast paths: one `mul_one` step instead of a full distribution pass.
    if p1.as_slice() == [(1, vec![])] {
        return Ok((p2.clone(), thm_mul_one_left(denote_poly(p2, aenv))));
    }
    if p2.as_slice() == [(1, vec![])] {
        return Ok((p1.clone(), thm_mul_one_right(denote_poly(p1, aenv))));
    }
    match p1.as_slice() {
        [] => unreachable!(),
        [t1] => pf_poly_mul_term(t1, p2, aenv),
        [t1, rest @ ..] => {
            let dt1 = denote_term(t1, aenv);
            let drest = denote_poly(rest, aenv);
            let dp2 = denote_poly(p2, aenv);
            let s1 = thm_mul_right_distrib(dt1, drest, dp2);
            let (pa, eq_a) = pf_poly_mul_term(t1, p2, aenv)?;
            let rest_vec = rest.to_vec();
            let (pb, eq_b) = pf_poly_mul(&rest_vec, p2, aenv)?;
            let s2 = EqP::combine_bin(CID_ADD, eq_a, eq_b);
            let (p_fin, eq_add) = pf_poly_add(&pa, &pb, aenv)?;
            Ok((p_fin, s1.then(s2).then(eq_add)))
        }
    }
}

fn prove_poly_to_norm(
    e: &PolyExpr,
    aenv: AtomEnv<'_>,
) -> Result<(NormPoly, EqP), Wen4ElabError> {
    match e {
        PolyExpr::Lit(0) => Ok((vec![], EqP::from_refl(zero()))),
        PolyExpr::Lit(n) => Ok((vec![(*n, vec![])], EqP::from_refl(nat_lit(*n)))),
        PolyExpr::Var(idx) => {
            let v = aenv.get(*idx);
            Ok((vec![(1, vec![*idx])], thm_mul_one_left_symm(v)))
        }
        PolyExpr::Succ(a) => {
            let (pa, eq_a) = prove_poly_to_norm(a, aenv)?;
            let la = lower_poly(a, aenv);
            let one = nat_lit(1);
            let s0 = EqP::known(succ(la.clone()), dadd(la.clone(), one.clone()), refl(succ(la)));
            let s1 = eq_a.map_add_left(one);
            let one_poly = vec![(1, vec![])];
            let (p_fin, eq_add) = pf_poly_add(&pa, &one_poly, aenv)?;
            Ok((p_fin, s0.then(s1).then(eq_add)))
        }
        PolyExpr::Add(a, b) => {
            let (pa, eq_a) = prove_poly_to_norm(a, aenv)?;
            let (pb, eq_b) = prove_poly_to_norm(b, aenv)?;
            let s1 = EqP::combine_bin(CID_ADD, eq_a, eq_b);
            let (p_fin, eq_add) = pf_poly_add(&pa, &pb, aenv)?;
            Ok((p_fin, s1.then(eq_add)))
        }
        PolyExpr::Mul(a, b) => {
            let (pa, eq_a) = prove_poly_to_norm(a, aenv)?;
            let (pb, eq_b) = prove_poly_to_norm(b, aenv)?;
            let s1 = EqP::combine_bin(CID_MUL, eq_a, eq_b);
            let (p_fin, eq_mul) = pf_poly_mul(&pa, &pb, aenv)?;
            Ok((p_fin, s1.then(eq_mul)))
        }
    }
}

/// Prove `DEq DNat (lower_val lhs) (lower_val rhs)` with ZERO axioms (`#print axioms = []`),
/// failing closed with `E-WEN4-UNPROVABLE-GOAL` whenever canonical normal forms differ.
pub fn prove_diff_eq(
    thm_name: &str,
    lhs_ast: &DiffExpr,
    rhs_ast: &DiffExpr,
    binders_len: usize,
    extra_depth: u32,
    fns: &[DiffFnDef],
) -> Result<Term, Wen4ElabError> {
    let aenv = AtomEnv::Binders {
        binders_len,
        extra_depth,
    };
    let poly_l = unroll_to_poly(lhs_ast, fns);
    let poly_r = unroll_to_poly(rhs_ast, fns);
    let (nf_l, eq_l) = prove_poly_to_norm(&poly_l, aenv)?;
    let (nf_r, eq_r) = prove_poly_to_norm(&poly_r, aenv)?;
    if nf_l != nf_r {
        return Err(Wen4ElabError::new(
            "E-WEN4-UNPROVABLE-GOAL",
            format!(
                "differential/polynomial equality in '{}' failed semiring verification: {:?} != {:?}",
                thm_name, nf_l, nf_r
            ),
        ));
    }
    let lhs_term = lower_val(lhs_ast, binders_len, extra_depth, fns);
    let rhs_term = lower_val(rhs_ast, binders_len, extra_depth, fns);
    let norm_term = denote_poly(&nf_l, aenv);
    let sym_r = symm(rhs_term.clone(), norm_term.clone(), eq_r.pf);
    Ok(trans(lhs_term, norm_term, rhs_term, eq_l.pf, sym_r))
}

fn decompose_ground_lit(term: &Term) -> Option<u32> {
    let mut cur = term;
    let mut count = 0u32;
    loop {
        match cur {
            Term::Const(CID_ZERO, _) => return Some(count),
            Term::App(f, a) if matches!(f.as_ref(), Term::Const(CID_SUCC, _)) => {
                count = count.checked_add(1)?;
                if count > MAX_DIFF_LIT {
                    return None;
                }
                cur = a.as_ref();
            }
            _ => return None,
        }
    }
}

fn intern_atom(
    env: &Env,
    ctx: &[LocalEntry],
    atoms: &mut Vec<Term>,
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<usize, Wen4ElabError> {
    for (i, existing) in atoms.iter().enumerate() {
        if existing == term
            || is_def_eq_with_ctx(env, ctx, existing, term, budget)?
        {
            return Ok(i);
        }
    }
    let idx = atoms.len();
    atoms.push(term.clone());
    Ok(idx)
}

fn factor_den_val_syntactic(arg: &Term) -> Option<Term> {
    use crate::prelude::{
        CID_SRAT_ADD, CID_SRAT_DEN_VAL, CID_SRAT_DIV, CID_SRAT_INV, CID_SRAT_MUL, CID_SRAT_NEG,
        CID_SRAT_SUB,
    };
    let dv = |x: &Term| Term::app(Term::const_simple(CID_SRAT_DEN_VAL), x.clone());
    let (hd, args) = arg.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_SRAT_ADD | CID_SRAT_SUB | CID_SRAT_MUL, _), [a, b]) => Some(dmul(dv(a), dv(b))),
        // `a / b ≡ a * inv b`
        (Term::Const(CID_SRAT_DIV, _), [a, b]) => Some(dmul(
            dv(a),
            dv(&Term::app(Term::const_simple(CID_SRAT_INV), (*b).clone())),
        )),
        (Term::Const(CID_SRAT_NEG, _), [a]) => Some(dv(a)),
        _ => None,
    }
}

fn whnf_preserving_semiring(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    keep_var_den: bool,
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let mut cur = term.clone();
    loop {
        budget.charge_step()?;
        match cur {
            Term::Quote {
                meta_stratum,
                target_stratum,
                inner,
            } => {
                if target_stratum >= meta_stratum {
                    return Err(Wen4ElabError::new(
                        "E-WALL4-STRATA",
                        "Wall-4 stratification violation during semiring normalization",
                    ));
                }
                cur = *inner;
            }
            Term::Let { val, body, .. } => {
                cur = body.subst_var(0, &val, budget)?;
            }
            Term::Var(i) => {
                let idx = i as usize;
                if idx < ctx.len() {
                    let entry = &ctx[ctx.len() - 1 - idx];
                    if let Some(ref v) = entry.val {
                        cur = v.shift(i + 1, 0, budget)?;
                        continue;
                    }
                }
                return Ok(Term::Var(i));
            }
            Term::Const(cid, ref lvls) => {
                if matches!(cid, CID_ZERO | CID_SUCC | CID_ADD | CID_MUL | CID_DPOW) {
                    return Ok(cur);
                }
                if let Some(decl) = env.get(cid) {
                    match &decl.kind {
                        DeclKindV2::Def {
                            val,
                            transparent: true,
                        } => {
                            cur = val.subst_levels(lvls, budget)?;
                            continue;
                        }
                        DeclKindV2::PromotedExec { val, .. } => {
                            cur = val.subst_levels(lvls, budget)?;
                            continue;
                        }
                        DeclKindV2::StageOpen { cert, .. } => {
                            cur = cert.embed_state.subst_levels(lvls, budget)?;
                            continue;
                        }
                        _ => {}
                    }
                }
                return Ok(cur);
            }
            Term::App(_, _) => {
                let (head, args) = cur.collect_app_spine();
                let args_owned: Vec<Term> = args.into_iter().cloned().collect();
                if keep_var_den
                    && args_owned.len() == 1
                    && matches!(head, Term::Const(crate::prelude::CID_SRAT_DEN_VAL, _))
                {
                    let arg_r = whnf_preserving_semiring(
                        env,
                        ctx,
                        &args_owned[0],
                        keep_var_den,
                        budget,
                    )?;
                    if matches!(arg_r, Term::Var(_)) {
                        return Ok(Term::app(head.clone(), arg_r));
                    }
                    // `den_val (a ⊕ b) ≡ dmul (den_val a) (den_val b)` for `⊕ ∈ {add, sub, mul}` (and `div`
                    // as `a * inv b`) and
                    // `den_val (-a) ≡ den_val a` hold DEFINITIONALLY (`den_pred (a ⊕ b) =
                    // den_val a * den_pred b + den_pred a`, `dmul`/`dadd` recurse on the right).
                    // Factoring syntactically keeps every compound denominator a product of
                    // atomic `den_val` factors instead of mixing `den_val`/`den_pred` atoms.
                    if let Some(fac) = factor_den_val_syntactic(&args_owned[0]) {
                        // Products are returned (their factors are normalized when the caller
                        // recurses); `den_val a` from a negation keeps reducing here so a literal
                        // `a` still computes to its numeral.
                        if matches!(fac.collect_app_spine().0, Term::Const(CID_MUL, _)) {
                            return Ok(fac);
                        }
                        cur = fac;
                        continue;
                    }
                }
                let head_whnf = whnf_preserving_semiring(env, ctx, head, keep_var_den, budget)?;
                match head_whnf {
                    Term::Lam { body, .. } => {
                        let first = &args_owned[0];
                        let reduced = body.subst_var(0, first, budget)?;
                        cur = Term::app_many(reduced, args_owned.into_iter().skip(1));
                        continue;
                    }
                    Term::Const(rec_id, rec_lvls) => {
                        if let Some(reduced) = try_iota_preserving_semiring(
                            env,
                            ctx,
                            rec_id,
                            &rec_lvls,
                            &args_owned,
                            keep_var_den,
                            budget,
                        )? {
                            cur = reduced;
                            continue;
                        }
                        return Ok(Term::app_many(Term::Const(rec_id, rec_lvls), args_owned));
                    }
                    other => {
                        return Ok(Term::app_many(other, args_owned));
                    }
                }
            }
            other => return Ok(other),
        }
    }
}

fn try_iota_preserving_semiring(
    env: &Env,
    ctx: &[LocalEntry],
    rec_id: ConstId,
    rec_lvls: &[Level],
    args: &[Term],
    keep_var_den: bool,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let decl = match env.get(rec_id) {
        Some(d) => d,
        None => return Ok(None),
    };
    let rec_info = match &decl.kind {
        DeclKindV2::Recursor(info) => info,
        _ => return Ok(None),
    };
    if args.len() <= rec_info.major_arg_pos {
        return Ok(None);
    }
    let major_whnf = whnf_preserving_semiring(
        env,
        ctx,
        &args[rec_info.major_arg_pos],
        keep_var_den,
        budget,
    )?;
    let (ctor_head, ctor_args) = major_whnf.collect_app_spine();
    let ctor_id = match ctor_head {
        Term::Const(cid, _) => *cid,
        _ => return Ok(None),
    };
    let ctor_decl = match env.get(ctor_id) {
        Some(d) => d,
        None => return Ok(None),
    };
    let ctor_info = match &ctor_decl.kind {
        DeclKindV2::Ctor(info) if info.ind_id == rec_info.ind_id => info,
        _ => return Ok(None),
    };
    let expected_ctor_args = (ctor_info.num_params + ctor_info.num_fields) as usize;
    if ctor_args.len() != expected_ctor_args {
        return Ok(None);
    }
    let num_params = rec_info.num_params as usize;
    let minor_idx = num_params + 1 + ctor_info.ctor_idx as usize;
    if minor_idx >= args.len() {
        return Ok(None);
    }
    let mut result = args[minor_idx].clone();
    let field_slice = &ctor_args[num_params..];
    for &field_val in field_slice {
        result = Term::app(result, field_val.clone());
    }
    let params_and_minors = &args[..num_params + 1 + rec_info.num_minors as usize];
    for rf in &ctor_info.rec_fields {
        let field_val = field_slice[rf.field_idx as usize].clone();
        let k = rf.binder_count;
        let mut ih = Term::Const(rec_id, rec_lvls.to_vec());
        for a in params_and_minors {
            ih = Term::app(ih, a.shift(k, 0, budget)?);
        }
        for idx_term in &rf.target_indices {
            let mut inst = idx_term.clone();
            let total_subst = num_params + rf.field_idx as usize;
            for pos in (0..total_subst).rev() {
                let replacement = if pos < num_params {
                    args[pos].clone()
                } else {
                    field_slice[pos - num_params].clone()
                };
                let target_db = k + (total_subst - 1 - pos) as u32;
                inst = inst.subst_var(target_db, &replacement, budget)?;
            }
            ih = Term::app(ih, inst);
        }
        let mut major_call = field_val.shift(k, 0, budget)?;
        for b in (0..k).rev() {
            major_call = Term::app(major_call, Term::Var(b));
        }
        ih = Term::app(ih, major_call);
        for (rev_i, (role, dom_t)) in rf.binders.iter().enumerate().rev() {
            let mut dom_inst = dom_t.clone();
            let total_subst = num_params + rf.field_idx as usize;
            let inner_depth = rev_i as u32;
            for pos in (0..total_subst).rev() {
                let replacement = if pos < num_params {
                    args[pos].clone()
                } else {
                    field_slice[pos - num_params].clone()
                };
                let target_db = inner_depth + (total_subst - 1 - pos) as u32;
                dom_inst = dom_inst.subst_var(target_db, &replacement, budget)?;
            }
            ih = Term::lam(*role, dom_inst, ih);
        }
        result = Term::app(result, ih);
    }
    for extra in &args[rec_info.major_arg_pos + 1..] {
        result = Term::app(result, extra.clone());
    }
    Ok(Some(result))
}

fn term_to_poly_expr(
    env: &Env,
    ctx: &[LocalEntry],
    term: &Term,
    atoms: &mut Vec<Term>,
    keep_var_den: bool,
    budget: &mut KernelBudget,
    depth: usize,
) -> Result<PolyExpr, Wen4ElabError> {
    if depth > 64 {
        let idx = intern_atom(env, ctx, atoms, term, budget)?;
        return Ok(PolyExpr::Var(idx));
    }
    // Head-reduce only if not already a recognized semiring constructor/op,
    // and never unfold `dadd` / `dmul` / `dpow` / `0` / `succ` into `DNat.rec`.
    let head_term = {
        let (hd, _) = term.collect_app_spine();
        match hd {
            Term::Const(CID_ZERO, _)
            | Term::Const(CID_SUCC, _)
            | Term::Const(CID_ADD, _)
            | Term::Const(CID_MUL, _)
            | Term::Var(_) => term.clone(),
            _ => whnf_preserving_semiring(env, ctx, term, keep_var_den, budget)?,
        }
    };
    let (hd, args) = head_term.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_ZERO, _), []) => Ok(PolyExpr::Lit(0)),
        (Term::Const(CID_SUCC, _), [a]) => {
            if let Some(n) = decompose_ground_lit(&head_term) {
                Ok(PolyExpr::Lit(n))
            } else {
                Ok(PolyExpr::Succ(Box::new(term_to_poly_expr(
                    env,
                    ctx,
                    a,
                    atoms,
                    keep_var_den,
                    budget,
                    depth + 1,
                )?)))
            }
        }
        (Term::Const(CID_ADD, _), [a, b]) => Ok(PolyExpr::Add(
            Box::new(term_to_poly_expr(env, ctx, a, atoms, keep_var_den, budget, depth + 1)?),
            Box::new(term_to_poly_expr(env, ctx, b, atoms, keep_var_den, budget, depth + 1)?),
        )),
        (Term::Const(CID_MUL, _), [a, b]) => Ok(PolyExpr::Mul(
            Box::new(term_to_poly_expr(env, ctx, a, atoms, keep_var_den, budget, depth + 1)?),
            Box::new(term_to_poly_expr(env, ctx, b, atoms, keep_var_den, budget, depth + 1)?),
        )),
        (Term::Const(CID_DPOW, _), [base, exp]) => {
            if let Some(k) = decompose_ground_lit(exp) {
                if k <= MAX_DIFF_EXPONENT {
                    let bp = term_to_poly_expr(env, ctx, base, atoms, keep_var_den, budget, depth + 1)?;
                    let mut acc = PolyExpr::Lit(1);
                    for _ in 0..k {
                        acc = PolyExpr::Mul(Box::new(acc), Box::new(bp.clone()));
                    }
                    return Ok(acc);
                }
            }
            // Symbolic exponent: one ι-step of `dpow` (`b^0 ≡ 1`, `b^(succ e) ≡ b^e * b`) when the
            // exponent is visibly `0` / `succ _` (also through `dadd _ <succ …>`); else an atom.
            match nat_exp_head(exp).filter(|_| decompose_ground_lit(exp).is_none()) {
                Some(None) => return Ok(PolyExpr::Lit(1)),
                Some(Some(prev)) => {
                    let prev_pow = apps(Term::const_simple(CID_DPOW), vec![(*base).clone(), prev]);
                    let pp = term_to_poly_expr(env, ctx, &prev_pow, atoms, keep_var_den, budget, depth + 1)?;
                    let bp = term_to_poly_expr(env, ctx, base, atoms, keep_var_den, budget, depth + 1)?;
                    return Ok(PolyExpr::Mul(Box::new(pp), Box::new(bp)));
                }
                None => {}
            }
            let idx = intern_atom(env, ctx, atoms, &head_term, budget)?;
            Ok(PolyExpr::Var(idx))
        }
        _ => {
            let idx = intern_atom(env, ctx, atoms, &head_term, budget)?;
            Ok(PolyExpr::Var(idx))
        }
    }
}

/// Syntactic constructor view of a `DNat` exponent: `Some(None)` for `0`, `Some(Some(p))` for a
/// term definitionally `succ p` (`succ p`, or `dadd a b` with `b` itself `0` / `succ _`, since
/// `dadd` recurses on its right argument); `None` when the head is stuck (a variable, …).
pub(crate) fn nat_exp_head(t: &Term) -> Option<Option<Term>> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_ZERO, _), []) => Some(None),
        (Term::Const(CID_SUCC, _), [a]) => Some(Some((*a).clone())),
        (Term::Const(CID_ADD, _), [a, b]) => match nat_exp_head(b)? {
            None => nat_exp_head(a),
            Some(c) => Some(Some(apps(Term::const_simple(CID_ADD), vec![(*a).clone(), c]))),
        },
        _ => None,
    }
}

/// Fold every closed (atom-free) subexpression into its numeral, and drop right-hand zeros
/// (`e + 0 ≡ e`, `e * 0 ≡ 0`). Sound by computation: every fold is a definitional
/// reduction, so the kernel accepts the folded `lower_poly` against the original term.
fn fold_ground(e: PolyExpr) -> PolyExpr {
    let lit = |e: &PolyExpr| match e {
        PolyExpr::Lit(n) => Some(*n),
        _ => None,
    };
    let capped = |v: Option<u32>, orig: PolyExpr| match v {
        Some(n) if n <= MAX_DIFF_LIT => PolyExpr::Lit(n),
        _ => orig,
    };
    match e {
        PolyExpr::Succ(a) => {
            let a = fold_ground(*a);
            let v = lit(&a).and_then(|n| n.checked_add(1));
            capped(v, PolyExpr::Succ(Box::new(a)))
        }
        PolyExpr::Add(a, b) => {
            let (a, b) = (fold_ground(*a), fold_ground(*b));
            // `dadd e 0 ≡ e` (recursion on the right argument).
            if lit(&b) == Some(0) {
                return a;
            }
            let v = lit(&a).zip(lit(&b)).and_then(|(x, y)| x.checked_add(y));
            capped(v, PolyExpr::Add(Box::new(a), Box::new(b)))
        }
        PolyExpr::Mul(a, b) => {
            let (a, b) = (fold_ground(*a), fold_ground(*b));
            // `dmul e 0 ≡ 0` (recursion on the right argument).
            if lit(&b) == Some(0) {
                return PolyExpr::Lit(0);
            }
            let v = lit(&a).zip(lit(&b)).and_then(|(x, y)| x.checked_mul(y));
            capped(v, PolyExpr::Mul(Box::new(a), Box::new(b)))
        }
        other => other,
    }
}

/// Slack form of the semiring prover: when the canonical polynomials satisfy
/// `lhs = rhs + S` with `S` a NONZERO polynomial with nonnegative coefficients, return
/// `(S, pf : DEq DNat lhs (dadd rhs S))`; `Ok(None)` otherwise. `den_val (Var _)` atoms are kept
/// (`keep_var_den`), and a monomial made only of `den_val` atoms (or the constant term) is
/// placed last in `S`, so that `S` head-reduces to `succ _` whenever such a monomial exists.
pub fn prove_nat_eq_with_slack(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<(Term, Term)>, Wen4ElabError> {
    let mut atoms = Vec::new();
    let poly_l = fold_ground(term_to_poly_expr(env, ctx, lhs, &mut atoms, true, budget, 0)?);
    let poly_r = fold_ground(term_to_poly_expr(env, ctx, rhs, &mut atoms, true, budget, 0)?);
    let k = atoms.len();
    let vars: Vec<Term> = (0..k).map(|j| Term::Var((k - 1 - j) as u32)).collect();
    let aenv = AtomEnv::Terms(&vars);
    let (nf_l, _) = prove_poly_to_norm(&poly_l, aenv)?;
    let (nf_r, _) = prove_poly_to_norm(&poly_r, aenv)?;
    let mut diff: NormPoly = Vec::new();
    for (c_l, m) in &nf_l {
        let c_r = nf_r.iter().find(|(_, mr)| mr == m).map(|(c, _)| *c).unwrap_or(0);
        if c_r > *c_l {
            return Ok(None);
        }
        if c_r < *c_l {
            diff.push((*c_l - c_r, m.clone()));
        }
    }
    if nf_r.iter().any(|(_, mr)| !nf_l.iter().any(|(_, ml)| ml == mr)) || diff.is_empty() {
        return Ok(None);
    }
    let is_pos_atom = |i: &usize| {
        matches!(
            atoms[*i].collect_app_spine().0,
            Term::Const(crate::prelude::CID_SRAT_DEN_VAL, _)
        )
    };
    if let Some(pos) = diff
        .iter()
        .position(|(_, m)| m.is_empty())
        .or_else(|| diff.iter().position(|(_, m)| m.iter().all(is_pos_atom)))
    {
        let t = diff.remove(pos);
        diff.push(t);
    }
    let s_term = denote_poly(&diff, AtomEnv::Terms(&atoms));
    let target = dadd(rhs.clone(), s_term.clone());
    Ok(prove_term_semiring_eq_opts(env, ctx, lhs, &target, true, budget)?.map(|pf| (s_term, pf)))
}

/// General zero-axiom `DNat` commutative-semiring prover over arbitrary kernel `Term`s
/// with opaque atomic subterms (`表长于乙表`, `树节于左`, local variables, etc.).
/// Returns `Ok(Some(proof))` proving `DEq.{1} DNat lhs rhs`, or `Ok(None)` if not semiring-equal.
pub fn prove_term_semiring_eq(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    prove_term_semiring_eq_opts(env, ctx, lhs, rhs, false, budget)
}

/// Variant of `prove_term_semiring_eq` that preserves `dsrat_den_val (Var _)` as an atomic factor,
/// shrinking `DSRat` field proofs by keeping denominator variables unexpanded.
pub fn prove_term_semiring_eq_keep_var_den(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    prove_term_semiring_eq_opts(env, ctx, lhs, rhs, true, budget)
}

fn prove_term_semiring_eq_opts(
    env: &Env,
    ctx: &[LocalEntry],
    lhs: &Term,
    rhs: &Term,
    keep_var_den: bool,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if is_def_eq_with_ctx(env, ctx, lhs, rhs, budget)? {
        return Ok(Some(refl(lhs.clone())));
    }
    let mut atoms = Vec::new();
    let poly_l = fold_ground(term_to_poly_expr(env, ctx, lhs, &mut atoms, keep_var_den, budget, 0)?);
    let poly_r = fold_ground(term_to_poly_expr(env, ctx, rhs, &mut atoms, keep_var_den, budget, 0)?);
    // Build the rewrite chain over fresh `DNat` binders (one per atom) and apply it to the
    // atoms once: every `trans`/`congr` node then mentions 1-node variables instead of
    // repeating whole (whnf-reduced) atom terms, shrinking the kernel check by an order of
    // magnitude. The application's type is `l_red = r_red` by plain substitution.
    let k = atoms.len();
    let vars: Vec<Term> = (0..k).map(|j| Term::Var((k - 1 - j) as u32)).collect();
    let aenv = AtomEnv::Terms(&vars);
    let (nf_l, eq_l) = prove_poly_to_norm(&poly_l, aenv)?;
    let (nf_r, eq_r) = prove_poly_to_norm(&poly_r, aenv)?;
    if nf_l != nf_r {
        return Ok(None);
    }
    let l_red = lower_poly(&poly_l, aenv);
    let r_red = lower_poly(&poly_r, aenv);
    let norm_term = denote_poly(&nf_l, aenv);
    let sym_r = symm(r_red.clone(), norm_term.clone(), eq_r.pf);
    let mut pf = trans(l_red, norm_term, r_red, eq_l.pf, sym_r);
    for _ in 0..k {
        pf = Term::lam(RoleSlot::Value, nat(), pf);
    }
    Ok(Some(Term::app_many(pf, atoms)))
}
