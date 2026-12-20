//! Zero-axiom algebraic differential ring and first-order dual-number evaluator (`导`).
//!
//! Anchors `Dao.Core.WenSemantics.DifferentialRing`:
//! - Pure commutative-ring expressions (`Const`, `Var`, `Add`, `Neg`, `Sub`, `Mul`, `Pow`)
//!   along with domain-guarded `Inv`, `Exp`, `Ln`.
//! - Zero floats (`f32`/`f64`), zero `unsafe`, exact arbitrary-precision `BigRat`.
//! - Verifies `eval(sym_deriv(e)) == eval_dual(e).eps` (`P-DIFF-EQUIV`) and rejects `inv 0` /
//!   `ln (<= 0)` with explicit domain-guard diagnostics (`P-DOMAIN-GUARD`).

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};

use daoli_core::json::Value as V;

use crate::bigrat::BigRat;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiffDomainError {
    pub code: &'static str,
    pub detail: String,
}

impl DiffDomainError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("ok", V::Bool(false)),
            ("error_code", V::from(self.code)),
            ("detail", V::String(self.detail.clone())),
        ])
    }
}

/// First-order dual number `val + eps * ε` (`ε² = 0`) over exact `BigRat`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DualRat {
    pub val: BigRat,
    pub eps: BigRat,
}

impl DualRat {
    pub fn constant(c: BigRat) -> Self {
        Self {
            val: c,
            eps: BigRat::zero(),
        }
    }

    pub fn var(val: BigRat, is_target: bool) -> Self {
        Self {
            val,
            eps: if is_target {
                BigRat::one()
            } else {
                BigRat::zero()
            },
        }
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, DiffDomainError> {
        Ok(Self {
            val: self
                .val
                .add(&rhs.val)
                .map_err(|e| DiffDomainError::new(e, "dual add val overflow"))?,
            eps: self
                .eps
                .add(&rhs.eps)
                .map_err(|e| DiffDomainError::new(e, "dual add eps overflow"))?,
        })
    }

    pub fn neg(&self) -> Self {
        Self {
            val: self.val.neg(),
            eps: self.eps.neg(),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, DiffDomainError> {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, DiffDomainError> {
        let val = self
            .val
            .mul(&rhs.val)
            .map_err(|e| DiffDomainError::new(e, "dual mul val overflow"))?;
        let t1 = self
            .eps
            .mul(&rhs.val)
            .map_err(|e| DiffDomainError::new(e, "dual mul leibniz left overflow"))?;
        let t2 = self
            .val
            .mul(&rhs.eps)
            .map_err(|e| DiffDomainError::new(e, "dual mul leibniz right overflow"))?;
        let eps = t1
            .add(&t2)
            .map_err(|e| DiffDomainError::new(e, "dual mul eps sum overflow"))?;
        Ok(Self { val, eps })
    }

    pub fn inv(&self) -> Result<Self, DiffDomainError> {
        if self.val.is_zero() {
            return Err(DiffDomainError::new(
                "DOMAIN_GUARD_ZERO_INV",
                "division / reciprocal at zero blocked by domain guard",
            ));
        }
        let inv_v = BigRat::one()
            .div(&self.val)
            .map_err(|e| DiffDomainError::new(e, "dual inv overflow"))?;
        let sq_inv = inv_v
            .mul(&inv_v)
            .map_err(|e| DiffDomainError::new(e, "dual inv square overflow"))?;
        let eps = self
            .eps
            .mul(&sq_inv)
            .map_err(|e| DiffDomainError::new(e, "dual inv deriv overflow"))?
            .neg();
        Ok(Self { val: inv_v, eps })
    }

    pub fn pow_u32(&self, k: u32) -> Result<Self, DiffDomainError> {
        let mut acc = Self::constant(BigRat::one());
        let mut base = self.clone();
        let mut exp = k;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(acc)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("val", V::String(self.val.to_display())),
            ("eps", V::String(self.eps.to_display())),
            (
                "val_wire",
                V::Array(
                    self.val
                        .to_wire()
                        .into_iter()
                        .map(V::String)
                        .collect(),
                ),
            ),
            (
                "eps_wire",
                V::Array(
                    self.eps
                        .to_wire()
                        .into_iter()
                        .map(V::String)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Symbolic differential expression AST (`导` / `指` / `取对`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DiffExpr {
    Const(BigRat),
    Var(String),
    Add(Box<DiffExpr>, Box<DiffExpr>),
    Neg(Box<DiffExpr>),
    Sub(Box<DiffExpr>, Box<DiffExpr>),
    Mul(Box<DiffExpr>, Box<DiffExpr>),
    Pow(Box<DiffExpr>, u32),
    Inv(Box<DiffExpr>),
    Exp(Box<DiffExpr>),
    Ln(Box<DiffExpr>),
}

pub fn parse_rat_json(v: &V) -> Result<BigRat, DiffDomainError> {
    match v {
        V::String(s) => BigRat::from_decimal_or_frac(s)
            .map_err(|e| DiffDomainError::new("INVALID_RATIONAL", format!("{}: {}", e, s))),
        V::Array(items) if items.len() == 2 => {
            let n = items[0]
                .string()
                .ok_or_else(|| DiffDomainError::new("INVALID_RATIONAL", "rat array[0] not str"))?;
            let d = items[1]
                .string()
                .ok_or_else(|| DiffDomainError::new("INVALID_RATIONAL", "rat array[1] not str"))?;
            BigRat::from_wire(n, d)
                .map_err(|e| DiffDomainError::new("INVALID_RATIONAL", format!("{}: {}/{}", e, n, d)))
        }
        V::Number(s) => {
            if s.contains('.') || s.contains('e') || s.contains('E') {
                return Err(DiffDomainError::new(
                    "FLOAT_FORBIDDEN",
                    format!("floating-point JSON scalar forbidden: {}", s),
                ));
            }
            BigRat::from_decimal_or_frac(s)
                .map_err(|e| DiffDomainError::new("INVALID_RATIONAL", format!("{}: {}", e, s)))
        }
        _ => Err(DiffDomainError::new(
            "INVALID_RATIONAL",
            "expected integer, fractional string, or [num, den] rational",
        )),
    }
}

impl DiffExpr {
    pub fn from_json(v: &V) -> Result<Self, DiffDomainError> {
        match v {
            V::Number(_) | V::Array(_) => Ok(Self::Const(parse_rat_json(v)?)),
            V::String(s) => {
                if let Ok(r) = BigRat::from_decimal_or_frac(s) {
                    Ok(Self::Const(r))
                } else {
                    Ok(Self::Var(s.clone()))
                }
            }
            V::Object(map) => {
                let op = map
                    .get("op")
                    .and_then(|x| x.string())
                    .ok_or_else(|| DiffDomainError::new("INVALID_EXPR", "missing 'op' in DiffExpr"))?;
                match op {
                    "const" => {
                        let raw = map.get("val").or_else(|| map.get("value")).ok_or_else(|| {
                            DiffDomainError::new("INVALID_EXPR", "const missing 'val'")
                        })?;
                        Ok(Self::Const(parse_rat_json(raw)?))
                    }
                    "var" => {
                        let name = map
                            .get("name")
                            .and_then(|x| x.string())
                            .ok_or_else(|| DiffDomainError::new("INVALID_EXPR", "var missing 'name'"))?;
                        Ok(Self::Var(name.to_string()))
                    }
                    "add" | "sub" | "mul" => {
                        let (l, r) = if let Some(V::Array(args)) = map.get("args") {
                            if args.len() != 2 {
                                return Err(DiffDomainError::new(
                                    "INVALID_EXPR",
                                    "binary op requires 2 args",
                                ));
                            }
                            (&args[0], &args[1])
                        } else {
                            let l = map.get("left").ok_or_else(|| {
                                DiffDomainError::new("INVALID_EXPR", "missing 'left'")
                            })?;
                            let r = map.get("right").ok_or_else(|| {
                                DiffDomainError::new("INVALID_EXPR", "missing 'right'")
                            })?;
                            (l, r)
                        };
                        let lhs = Box::new(Self::from_json(l)?);
                        let rhs = Box::new(Self::from_json(r)?);
                        match op {
                            "add" => Ok(Self::Add(lhs, rhs)),
                            "sub" => Ok(Self::Sub(lhs, rhs)),
                            _ => Ok(Self::Mul(lhs, rhs)),
                        }
                    }
                    "neg" | "inv" | "exp" | "ln" => {
                        let inner = map
                            .get("arg")
                            .or_else(|| map.get("x"))
                            .ok_or_else(|| DiffDomainError::new("INVALID_EXPR", "unary op missing 'arg'"))?;
                        let boxed = Box::new(Self::from_json(inner)?);
                        match op {
                            "neg" => Ok(Self::Neg(boxed)),
                            "inv" => Ok(Self::Inv(boxed)),
                            "exp" => Ok(Self::Exp(boxed)),
                            _ => Ok(Self::Ln(boxed)),
                        }
                    }
                    "pow" => {
                        let inner = map
                            .get("arg")
                            .or_else(|| map.get("base"))
                            .ok_or_else(|| DiffDomainError::new("INVALID_EXPR", "pow missing 'arg'"))?;
                        let exp_u = map
                            .get("exp")
                            .and_then(|x| x.usize().ok())
                            .ok_or_else(|| DiffDomainError::new("INVALID_EXPR", "pow missing u32 'exp'"))?;
                        Ok(Self::Pow(Box::new(Self::from_json(inner)?), exp_u as u32))
                    }
                    _ => Err(DiffDomainError::new(
                        "INVALID_EXPR",
                        format!("unsupported DiffExpr op: {}", op),
                    )),
                }
            }
            _ => Err(DiffDomainError::new("INVALID_EXPR", "expected DiffExpr JSON")),
        }
    }

    pub fn is_pure_algebraic(&self) -> bool {
        match self {
            Self::Const(_) | Self::Var(_) => true,
            Self::Neg(a) | Self::Inv(a) | Self::Pow(a, _) => a.is_pure_algebraic(),
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) => {
                a.is_pure_algebraic() && b.is_pure_algebraic()
            }
            Self::Exp(_) | Self::Ln(_) => false,
        }
    }

    pub fn to_display(&self) -> String {
        match self {
            Self::Const(c) => c.to_display(),
            Self::Var(v) => v.clone(),
            Self::Add(a, b) => format!("合({}, {})", a.to_display(), b.to_display()),
            Self::Neg(a) => format!("反({})", a.to_display()),
            Self::Sub(a, b) => format!("减({}, {})", a.to_display(), b.to_display()),
            Self::Mul(a, b) => format!("积({}, {})", a.to_display(), b.to_display()),
            Self::Pow(a, k) => format!("幂({}, {})", a.to_display(), k),
            Self::Inv(a) => format!("倒({})", a.to_display()),
            Self::Exp(a) => format!("指({})", a.to_display()),
            Self::Ln(a) => format!("取对({})", a.to_display()),
        }
    }
}

/// Symbolic derivative `导_{target}` with syntactic domain guard on `Inv(0)` / `Ln(<= 0)`.
pub fn sym_deriv(expr: &DiffExpr, target: &str) -> Result<DiffExpr, DiffDomainError> {
    match expr {
        DiffExpr::Const(_) => Ok(DiffExpr::Const(BigRat::zero())),
        DiffExpr::Var(name) => Ok(DiffExpr::Const(if name == target {
            BigRat::one()
        } else {
            BigRat::zero()
        })),
        DiffExpr::Add(a, b) => Ok(DiffExpr::Add(
            Box::new(sym_deriv(a, target)?),
            Box::new(sym_deriv(b, target)?),
        )),
        DiffExpr::Neg(a) => Ok(DiffExpr::Neg(Box::new(sym_deriv(a, target)?))),
        DiffExpr::Sub(a, b) => Ok(DiffExpr::Sub(
            Box::new(sym_deriv(a, target)?),
            Box::new(sym_deriv(b, target)?),
        )),
        DiffExpr::Mul(a, b) => {
            let da = Box::new(sym_deriv(a, target)?);
            let db = Box::new(sym_deriv(b, target)?);
            Ok(DiffExpr::Add(
                Box::new(DiffExpr::Mul(da, b.clone())),
                Box::new(DiffExpr::Mul(a.clone(), db)),
            ))
        }
        DiffExpr::Pow(a, k) => {
            if *k == 0 {
                Ok(DiffExpr::Const(BigRat::zero()))
            } else {
                let da = Box::new(sym_deriv(a, target)?);
                let coeff = Box::new(DiffExpr::Const(BigRat::from_i64(*k as i64)));
                let pow_km1 = Box::new(DiffExpr::Pow(a.clone(), k - 1));
                Ok(DiffExpr::Mul(
                    Box::new(DiffExpr::Mul(coeff, pow_km1)),
                    da,
                ))
            }
        }
        DiffExpr::Inv(a) => {
            if let DiffExpr::Const(c) = a.as_ref() {
                if c.is_zero() {
                    return Err(DiffDomainError::new(
                        "DOMAIN_GUARD_ZERO_INV",
                        "symbolic 导 blocked on 倒(0)",
                    ));
                }
            }
            let da = Box::new(sym_deriv(a, target)?);
            let sq = Box::new(DiffExpr::Mul(a.clone(), a.clone()));
            Ok(DiffExpr::Neg(Box::new(DiffExpr::Mul(
                da,
                Box::new(DiffExpr::Inv(sq)),
            ))))
        }
        DiffExpr::Exp(a) => {
            let da = Box::new(sym_deriv(a, target)?);
            Ok(DiffExpr::Mul(Box::new(DiffExpr::Exp(a.clone())), da))
        }
        DiffExpr::Ln(a) => {
            if let DiffExpr::Const(c) = a.as_ref() {
                if !c.is_pos() {
                    return Err(DiffDomainError::new(
                        "DOMAIN_GUARD_NONPOS_LN",
                        format!("symbolic 导 blocked on 取对({})", c.to_display()),
                    ));
                }
            }
            let da = Box::new(sym_deriv(a, target)?);
            Ok(DiffExpr::Mul(da, Box::new(DiffExpr::Inv(a.clone()))))
        }
    }
}

/// Evaluate the pure algebraic fragment `(Const, Var, Add, Neg, Sub, Mul, Pow, Inv)` in `BigRat`,
/// while strictly checking domain guards on `Inv(0)` and syntactic/evaluated `Ln(<= 0)`.
pub fn eval_ring(expr: &DiffExpr, env: &BTreeMap<String, BigRat>) -> Result<BigRat, DiffDomainError> {
    match expr {
        DiffExpr::Const(c) => Ok(c.clone()),
        DiffExpr::Var(name) => env.get(name).cloned().ok_or_else(|| {
            DiffDomainError::new("UNBOUND_VAR", format!("missing rational binding for {}", name))
        }),
        DiffExpr::Add(a, b) => {
            let va = eval_ring(a, env)?;
            let vb = eval_ring(b, env)?;
            va.add(&vb)
                .map_err(|e| DiffDomainError::new(e, "ring add overflow"))
        }
        DiffExpr::Neg(a) => Ok(eval_ring(a, env)?.neg()),
        DiffExpr::Sub(a, b) => {
            let va = eval_ring(a, env)?;
            let vb = eval_ring(b, env)?;
            va.sub(&vb)
                .map_err(|e| DiffDomainError::new(e, "ring sub overflow"))
        }
        DiffExpr::Mul(a, b) => {
            let va = eval_ring(a, env)?;
            let vb = eval_ring(b, env)?;
            va.mul(&vb)
                .map_err(|e| DiffDomainError::new(e, "ring mul overflow"))
        }
        DiffExpr::Pow(a, k) => {
            let base = eval_ring(a, env)?;
            let dual = DualRat::constant(base).pow_u32(*k)?;
            Ok(dual.val)
        }
        DiffExpr::Inv(a) => {
            let va = eval_ring(a, env)?;
            if va.is_zero() {
                return Err(DiffDomainError::new(
                    "DOMAIN_GUARD_ZERO_INV",
                    "reciprocal at zero blocked by domain guard",
                ));
            }
            BigRat::one()
                .div(&va)
                .map_err(|e| DiffDomainError::new(e, "ring inv overflow"))
        }
        DiffExpr::Exp(_) => Err(DiffDomainError::new(
            "TRANSCENDENTAL_REQUIRES_F7",
            "exp expression requires F7 interval bracketing",
        )),
        DiffExpr::Ln(a) => {
            if let Ok(va) = eval_ring(a, env) {
                if !va.is_pos() {
                    return Err(DiffDomainError::new(
                        "DOMAIN_GUARD_NONPOS_LN",
                        format!("取对({}) <= 0 blocked by domain guard", va.to_display()),
                    ));
                }
            }
            Err(DiffDomainError::new(
                "TRANSCENDENTAL_REQUIRES_F7",
                "ln expression requires F7 interval bracketing",
            ))
        }
    }
}

/// Forward-mode dual evaluation of the pure algebraic fragment over exact `BigRat`.
pub fn eval_dual_ring(
    expr: &DiffExpr,
    target: &str,
    env: &BTreeMap<String, BigRat>,
) -> Result<DualRat, DiffDomainError> {
    match expr {
        DiffExpr::Const(c) => Ok(DualRat::constant(c.clone())),
        DiffExpr::Var(name) => {
            let val = env.get(name).cloned().ok_or_else(|| {
                DiffDomainError::new("UNBOUND_VAR", format!("missing rational binding for {}", name))
            })?;
            Ok(DualRat::var(val, name == target))
        }
        DiffExpr::Add(a, b) => eval_dual_ring(a, target, env)?.add(&eval_dual_ring(b, target, env)?),
        DiffExpr::Neg(a) => Ok(eval_dual_ring(a, target, env)?.neg()),
        DiffExpr::Sub(a, b) => eval_dual_ring(a, target, env)?.sub(&eval_dual_ring(b, target, env)?),
        DiffExpr::Mul(a, b) => eval_dual_ring(a, target, env)?.mul(&eval_dual_ring(b, target, env)?),
        DiffExpr::Pow(a, k) => eval_dual_ring(a, target, env)?.pow_u32(*k),
        DiffExpr::Inv(a) => eval_dual_ring(a, target, env)?.inv(),
        DiffExpr::Exp(_) => Err(DiffDomainError::new(
            "TRANSCENDENTAL_REQUIRES_F7",
            "dual exp requires F7 interval mode",
        )),
        DiffExpr::Ln(a) => {
            if let Ok(da) = eval_dual_ring(a, target, env) {
                if !da.val.is_pos() {
                    return Err(DiffDomainError::new(
                        "DOMAIN_GUARD_NONPOS_LN",
                        format!("取对({}) <= 0 blocked by domain guard", da.val.to_display()),
                    ));
                }
            }
            Err(DiffDomainError::new(
                "TRANSCENDENTAL_REQUIRES_F7",
                "dual ln requires F7 interval mode",
            ))
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiffRingReport {
    pub expr_display: String,
    pub deriv_display: String,
    pub target_var: String,
    pub symbolic_val: BigRat,
    pub symbolic_deriv_val: BigRat,
    pub dual: DualRat,
    pub eq_verified: bool,
}

impl DiffRingReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("ok", V::Bool(true)),
            ("expr_display", V::String(self.expr_display.clone())),
            ("deriv_display", V::String(self.deriv_display.clone())),
            ("target_var", V::String(self.target_var.clone())),
            ("symbolic_val", V::String(self.symbolic_val.to_display())),
            (
                "symbolic_deriv_val",
                V::String(self.symbolic_deriv_val.to_display()),
            ),
            ("dual", self.dual.to_json()),
            ("eq_verified", V::Bool(self.eq_verified)),
        ])
    }
}

/// Evaluate symbolic derivation + dual-number evaluation and assert exact equivalence (`P-DIFF-EQUIV`).
pub fn verify_sym_eq_dual(
    expr: &DiffExpr,
    target: &str,
    env: &BTreeMap<String, BigRat>,
) -> Result<DiffRingReport, DiffDomainError> {
    let deriv = sym_deriv(expr, target)?;
    let sym_val = eval_ring(expr, env)?;
    let sym_deriv_val = eval_ring(&deriv, env)?;
    let dual = eval_dual_ring(expr, target, env)?;
    let eq_verified = sym_val == dual.val && sym_deriv_val == dual.eps;
    if !eq_verified {
        return Err(DiffDomainError::new(
            "DIFF_EQUIV_MISMATCH",
            "symbolic derivative diverged from dual-number tangent",
        ));
    }
    Ok(DiffRingReport {
        expr_display: expr.to_display(),
        deriv_display: deriv.to_display(),
        target_var: target.to_string(),
        symbolic_val: sym_val,
        symbolic_deriv_val: sym_deriv_val,
        dual,
        eq_verified,
    })
}

pub fn parse_rat_env(v: &V) -> Result<BTreeMap<String, BigRat>, DiffDomainError> {
    let mut env = BTreeMap::new();
    if let V::Object(map) = v {
        for (k, val) in map {
            env.insert(k.clone(), parse_rat_json(val)?);
        }
    }
    Ok(env)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diff_equiv_and_chain_rule_zero_float() {
        // f(x) = (x^2 + 3/2) * (2*x - 1) at x = 5/3
        let x = Box::new(DiffExpr::Var(String::from("x")));
        let e1 = Box::new(DiffExpr::Add(
            Box::new(DiffExpr::Pow(x.clone(), 2)),
            Box::new(DiffExpr::Const(BigRat::from_decimal_or_frac("3/2").unwrap())),
        ));
        let e2 = Box::new(DiffExpr::Sub(
            Box::new(DiffExpr::Mul(
                Box::new(DiffExpr::Const(BigRat::from_i64(2))),
                x,
            )),
            Box::new(DiffExpr::Const(BigRat::one())),
        ));
        let expr = DiffExpr::Mul(e1, e2);
        let mut env = BTreeMap::new();
        env.insert(String::from("x"), BigRat::from_decimal_or_frac("5/3").unwrap());
        let rep = verify_sym_eq_dual(&expr, "x", &env).unwrap();
        assert!(rep.eq_verified);
        assert_eq!(rep.symbolic_val, rep.dual.val);
        assert_eq!(rep.symbolic_deriv_val, rep.dual.eps);
    }

    #[test]
    fn domain_guards_block_zero_inv_and_nonpos_ln() {
        let zero = BigRat::zero();
        let mut env = BTreeMap::new();
        env.insert(String::from("x"), zero);
        let inv_zero = DiffExpr::Inv(Box::new(DiffExpr::Var(String::from("x"))));
        assert_eq!(
            verify_sym_eq_dual(&inv_zero, "x", &env).unwrap_err().code,
            "DOMAIN_GUARD_ZERO_INV"
        );
        let ln_zero = DiffExpr::Ln(Box::new(DiffExpr::Const(BigRat::zero())));
        assert_eq!(sym_deriv(&ln_zero, "x").unwrap_err().code, "DOMAIN_GUARD_NONPOS_LN");
        assert_eq!(eval_ring(&ln_zero, &env).unwrap_err().code, "DOMAIN_GUARD_NONPOS_LN");
    }
}
