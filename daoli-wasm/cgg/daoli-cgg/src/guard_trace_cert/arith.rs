//! Fail-closed exact integer and rational arithmetic for `Op 16` (`pcgt-v1`).
//!
//! - Zero floats (`f32`/`f64`), `#![no_std]`, `#![forbid(unsafe_code)]`.
//! - Tier 1: `CheckedI64` + exact `i64 x i64 -> i128` cross-multiplication (`Q64`).
//! - Tier 2: Automatic lossless escalation to arbitrary-precision `daoli_core::rat::BigNat`.
//! - Fail-closed error taxonomy: `Overflow`, `DivByZero`, `InvalidDen`, `BudgetExhausted`.

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

use daoli_core::rat::BigNat;

use crate::ir::Diagnostic;
use crate::json::Value;

pub const MAX_RAT_DIGITS: usize = 1024;

pub const UNMAPPED_MARKERS: [&str; 3] = ["依然未知", "unmapped_yet", "UNMAPPED_YET"];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArithErr {
    Overflow,
    DivByZero,
    InvalidDen,
    BudgetExhausted,
}

impl ArithErr {
    pub fn code(self) -> &'static str {
        match self {
            Self::Overflow => "E-PCGT-ARITH-OVERFLOW",
            Self::DivByZero => "E-PCGT-DIV-ZERO",
            Self::InvalidDen => "E-PCGT-INVALID-DEN",
            Self::BudgetExhausted => "E-PCGT-BUDGET",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Overflow => "overflow",
            Self::DivByZero => "divByZero",
            Self::InvalidDen => "invalidDen",
            Self::BudgetExhausted => "budgetExhausted",
        }
    }

    pub fn to_diagnostic(self, detail: impl Into<String>) -> Diagnostic {
        Diagnostic::err(self.code(), detail)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArithTier {
    I64I128Fast,
    BigNatExact,
    Escalated,
}

impl ArithTier {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::I64I128Fast => "i64_i128_fast",
            Self::BigNatExact => "bignat_exact",
            Self::Escalated => "escalated",
        }
    }

    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Escalated, _) | (_, Self::Escalated) => Self::Escalated,
            (Self::BigNatExact, _) | (_, Self::BigNatExact) => Self::BigNatExact,
            (Self::I64I128Fast, Self::I64I128Fast) => Self::I64I128Fast,
        }
    }
}

pub fn checked_add_i64(a: i64, b: i64) -> Result<i64, ArithErr> {
    a.checked_add(b).ok_or(ArithErr::Overflow)
}

pub fn checked_sub_i64(a: i64, b: i64) -> Result<i64, ArithErr> {
    a.checked_sub(b).ok_or(ArithErr::Overflow)
}

pub fn checked_mul_i64(a: i64, b: i64) -> Result<i64, ArithErr> {
    a.checked_mul(b).ok_or(ArithErr::Overflow)
}

/// Truncating signed division matching WASM `i64.div_s`, guarding `b == 0` and `i64::MIN / -1`.
pub fn checked_tdiv_i64(a: i64, b: i64) -> Result<i64, ArithErr> {
    if b == 0 {
        return Err(ArithErr::DivByZero);
    }
    a.checked_div(b).ok_or(ArithErr::Overflow)
}

/// Flooring signed division matching Python `//`, guarding `b == 0` and `i64::MIN // -1`.
pub fn checked_fdiv_i64(a: i64, b: i64) -> Result<i64, ArithErr> {
    if b == 0 {
        return Err(ArithErr::DivByZero);
    }
    if a == i64::MIN && b == -1 {
        return Err(ArithErr::Overflow);
    }
    Ok(a.div_euclid(b) - if b < 0 && a % b != 0 { 1 } else { 0 })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Q64 {
    pub num: i64,
    pub den: i64,
}

impl Q64 {
    pub fn new(num: i64, den: i64) -> Result<Self, ArithErr> {
        if den <= 0 {
            return Err(ArithErr::InvalidDen);
        }
        Ok(Self { num, den })
    }

    /// Exact comparison `(a.num * b.den) vs (b.num * a.den)` in `i128`.
    /// For `num: i64` and `den >= 1: i64`, `|num * den| <= 2^63 * (2^63 - 1) < 2^126 < i128::MAX`.
    pub fn cmp_exact(self, other: Self) -> Ordering {
        let lhs = (self.num as i128) * (other.den as i128);
        let rhs = (other.num as i128) * (self.den as i128);
        lhs.cmp(&rhs)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NonnegRat {
    pub num: BigNat,
    pub den: BigNat,
    pub tier: ArithTier,
    pub q64: Option<Q64>,
}

impl NonnegRat {
    pub fn zero() -> Self {
        Self {
            num: BigNat::zero(),
            den: BigNat::one(),
            tier: ArithTier::I64I128Fast,
            q64: Some(Q64 { num: 0, den: 1 }),
        }
    }

    pub fn from_u64(n: u64) -> Self {
        let q64 = i64::try_from(n).ok().map(|v| Q64 { num: v, den: 1 });
        Self {
            num: BigNat::from_u64(n),
            den: BigNat::one(),
            tier: if q64.is_some() {
                ArithTier::I64I128Fast
            } else {
                ArithTier::BigNatExact
            },
            q64,
        }
    }

    pub fn cmp_exact(&self, other: &Self) -> Ordering {
        if let (Some(a), Some(b)) = (self.q64, other.q64) {
            return a.cmp_exact(b);
        }
        self.num.mul(&other.den).cmp(&other.num.mul(&self.den))
    }

    pub fn le_exact(&self, other: &Self) -> bool {
        self.cmp_exact(other) != Ordering::Greater
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignedRat {
    pub neg: bool,
    pub num: BigNat,
    pub den: BigNat,
    pub tier: ArithTier,
    pub q64: Option<Q64>,
}

impl SignedRat {
    pub fn cmp_exact(&self, other: &Self) -> Ordering {
        if let (Some(a), Some(b)) = (self.q64, other.q64) {
            return a.cmp_exact(b);
        }
        match (self.neg && !self.num.is_zero(), other.neg && !other.num.is_zero()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.num.mul(&other.den).cmp(&other.num.mul(&self.den)),
            (true, true) => other.num.mul(&self.den).cmp(&self.num.mul(&other.den)),
        }
    }
}

pub fn is_unmapped_marker(s: &str) -> bool {
    UNMAPPED_MARKERS.contains(&s)
}

fn parse_bignat_checked(digits: &str, path: &str) -> Result<BigNat, Diagnostic> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Diagnostic::err(
            "E-PCGT-SYNTAX",
            format!("`{path}` = `{digits}` is not a valid decimal integer"),
        ));
    }
    if digits.len() > MAX_RAT_DIGITS {
        return Err(ArithErr::BudgetExhausted.to_diagnostic(format!(
            "`{path}` exceeds {MAX_RAT_DIGITS} decimal digits"
        )));
    }
    BigNat::parse(digits).map_err(|_| Diagnostic::err("E-PCGT-SYNTAX", format!("invalid digits at `{path}`")))
}

fn try_i64_pair(neg: bool, num_s: &str, den_s: &str) -> Option<Q64> {
    let d = den_s.parse::<i64>().ok()?;
    if d <= 0 {
        return None;
    }
    let n = if neg {
        let with_sign = format!("-{num_s}");
        with_sign.parse::<i64>().ok()?
    } else {
        num_s.parse::<i64>().ok()?
    };
    Q64::new(n, d).ok()
}

pub enum ParsedRatOrUnmapped {
    Exact(SignedRat),
    Unmapped,
}

pub fn parse_signed_rat_value(v: &Value, path: &str) -> Result<ParsedRatOrUnmapped, Diagnostic> {
    match v {
        Value::Int(n) => {
            let neg = *n < 0;
            let abs_u64 = n.unsigned_abs();
            Ok(ParsedRatOrUnmapped::Exact(SignedRat {
                neg,
                num: BigNat::from_u64(abs_u64),
                den: BigNat::one(),
                tier: ArithTier::I64I128Fast,
                q64: Some(Q64 { num: *n, den: 1 }),
            }))
        }
        Value::String(s) => {
            let trimmed = s.trim();
            if is_unmapped_marker(trimmed) {
                return Ok(ParsedRatOrUnmapped::Unmapped);
            }
            let (raw_num, raw_den) = if let Some((a, b)) = trimmed.split_once('/') {
                (a.trim(), b.trim())
            } else {
                (trimmed, "1")
            };
            if raw_den.starts_with('-') {
                return Err(ArithErr::InvalidDen.to_diagnostic(format!(
                    "`{path}` denominator `{raw_den}` must be strictly positive (> 0)"
                )));
            }
            let den_digits = raw_den.strip_prefix('+').unwrap_or(raw_den);
            let den = parse_bignat_checked(den_digits, path)?;
            if den.is_zero() {
                return Err(ArithErr::InvalidDen.to_diagnostic(format!(
                    "`{path}` denominator `{raw_den}` must be non-zero"
                )));
            }
            let (neg, num_digits) = if let Some(rest) = raw_num.strip_prefix('-') {
                (true, rest)
            } else if let Some(rest) = raw_num.strip_prefix('+') {
                (false, rest)
            } else {
                (false, raw_num)
            };
            let num = parse_bignat_checked(num_digits, path)?;
            let eff_neg = neg && !num.is_zero();
            let q64 = try_i64_pair(eff_neg, num_digits, den_digits);
            let tier = if q64.is_some() {
                ArithTier::I64I128Fast
            } else {
                ArithTier::BigNatExact
            };
            Ok(ParsedRatOrUnmapped::Exact(SignedRat {
                neg: eff_neg,
                num,
                den,
                tier,
                q64,
            }))
        }
        _ => Err(Diagnostic::err(
            "E-PCGT-SYNTAX",
            format!("`{path}` must be an exact integer or \"p/q\" rational string"),
        )),
    }
}

pub enum ParsedNonnegOrUnmapped {
    Exact(NonnegRat),
    Unmapped,
}

pub fn parse_nonneg_rat_value(v: &Value, path: &str) -> Result<ParsedNonnegOrUnmapped, Diagnostic> {
    match parse_signed_rat_value(v, path)? {
        ParsedRatOrUnmapped::Unmapped => Ok(ParsedNonnegOrUnmapped::Unmapped),
        ParsedRatOrUnmapped::Exact(sr) => {
            if sr.neg {
                return Err(Diagnostic::err(
                    "E-PCGT-SYNTAX",
                    format!("`{path}` must be non-negative"),
                ));
            }
            Ok(ParsedNonnegOrUnmapped::Exact(NonnegRat {
                num: sr.num,
                den: sr.den,
                tier: sr.tier,
                q64: sr.q64,
            }))
        }
    }
}

/// Exact division-free check of `(a + b) <= (c + d)` returning `(holds, lhs_nat, rhs_nat)`
/// with `lhs_nat = (a.num*b.den + b.num*a.den) * (c.den*d.den)`
/// and  `rhs_nat = (c.num*d.den + d.num*c.den) * (a.den*b.den)`.
pub fn nonneg_sum_le_sum(
    a: &NonnegRat,
    b: &NonnegRat,
    c: &NonnegRat,
    d: &NonnegRat,
) -> (bool, BigNat, BigNat) {
    let ab_num = a.num.mul(&b.den).add(&b.num.mul(&a.den));
    let cd_num = c.num.mul(&d.den).add(&d.num.mul(&c.den));
    let ab_den = a.den.mul(&b.den);
    let cd_den = c.den.mul(&d.den);
    let lhs = ab_num.mul(&cd_den);
    let rhs = cd_num.mul(&ab_den);
    (lhs <= rhs, lhs, rhs)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivBracketMode {
    Ceil,
    Floor,
}

impl DivBracketMode {
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "ceil" => Some(Self::Ceil),
            "floor" => Some(Self::Floor),
            _ => None,
        }
    }
}

/// Exact division-free bracket verification for integer quotient `k`:
/// - `Ceil` (`k = ceil(a / b)`): `a == 0 ∧ k == 0`, OR `k >= 1 ∧ (k - 1)*b < a ∧ a <= k*b`.
/// - `Floor` (`k = floor(a / b)`): `k*b <= a ∧ a < (k + 1)*b`.
/// Returns `(holds, lower_lhs, lower_rhs, upper_lhs, upper_rhs, strict_lower)` so the
/// kernel can check the exact cleared `BigNat` inequalities with zero division!
pub fn compute_div_bracket(
    a: &NonnegRat,
    b: &NonnegRat,
    k: &BigNat,
    mode: DivBracketMode,
) -> Result<(bool, BigNat, BigNat, BigNat, BigNat, bool), Diagnostic> {
    if b.is_zero() {
        return Err(ArithErr::DivByZero.to_diagnostic("step_witness divisor `b` must be > 0"));
    }
    let a_scaled = a.num.mul(&b.den);
    let b_scaled = b.num.mul(&a.den);
    match mode {
        DivBracketMode::Ceil => {
            if a.is_zero() {
                let ok = k.is_zero();
                return Ok((
                    ok,
                    BigNat::zero(),
                    BigNat::zero(),
                    a_scaled,
                    k.mul(&b_scaled),
                    false,
                ));
            }
            if k.is_zero() {
                return Ok((
                    false,
                    BigNat::one(),
                    BigNat::zero(),
                    a_scaled,
                    BigNat::zero(),
                    false,
                ));
            }
            let k_minus_1 = k.sub(&BigNat::one()).expect("k >= 1");
            let lower = k_minus_1.mul(&b_scaled);
            let upper = k.mul(&b_scaled);
            let ok = lower < a_scaled && a_scaled <= upper;
            Ok((ok, lower, a_scaled.clone(), a_scaled, upper, true))
        }
        DivBracketMode::Floor => {
            let k_plus_1 = k.add(&BigNat::one());
            let lower = k.mul(&b_scaled);
            let upper = k_plus_1.mul(&b_scaled);
            let ok = lower <= a_scaled && a_scaled < upper;
            Ok((ok, lower, a_scaled.clone(), a_scaled, upper, false))
        }
    }
}

pub fn push_unique_str(items: &mut Vec<String>, s: String) {
    if !items.contains(&s) {
        items.push(s);
    }
}
