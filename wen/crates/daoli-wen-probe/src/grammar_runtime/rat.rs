//! Exact `i128` rationals, four-state gradable verdicts, and overflow-free
//! base-10 integer helpers (zero floats, `#![no_std]` + `alloc`).

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt;

// ============================================================================
// 1. Exact rational numbers (i128/i128, zero floats, overflow-safe comparison)
// ============================================================================

/// Reduced exact rational number `num / den` with `den > 0`.
///
/// All arithmetic and ordering use integer/256-bit widening helpers — zero
/// floating point anywhere.
#[derive(Clone, Copy, Debug)]
pub struct ExactRat {
    pub(super) num: i128,
    pub(super) den: i128,
}

pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

/// Exact 256-bit product `(hi, lo)` of two `u128` values.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xffff_ffff_ffff_ffff;
    let a_hi = a >> 64;
    let b_lo = b & 0xffff_ffff_ffff_ffff;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 & 0xffff_ffff_ffff_ffff) + (p2 & 0xffff_ffff_ffff_ffff);
    let lo = (p0 & 0xffff_ffff_ffff_ffff) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

impl ExactRat {
    /// Construct a reduced rational `num / den`. Rejects zero denominators and
    /// unnegatable `i128::MIN` denominators.
    pub fn new(num: i128, den: i128) -> Result<Self, &'static str> {
        if den == 0 {
            return Err("denominator cannot be zero");
        }
        if den == i128::MIN {
            return Err("denominator i128::MIN is out of range");
        }
        if num == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let (n, d) = if den < 0 {
            let nn = num
                .checked_neg()
                .ok_or("numerator overflow when normalizing negative denominator")?;
            (nn, -den)
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    /// Construct an integer rational `n / 1`.
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    /// Parse an exact integer (`42`, `-7`) or rational (`3/4`, `-5/2`).
    /// Strictly rejects decimal points / scientific notation (no floats).
    pub fn parse(raw: &str) -> Result<Self, &'static str> {
        let s = raw.trim();
        if s.is_empty() {
            return Err("empty rational string");
        }
        if s.contains('.') || s.contains('e') || s.contains('E') {
            return Err("floating-point notation is forbidden; use exact integer or n/d rational");
        }
        if let Some((n_str, d_str)) = s.split_once('/') {
            if d_str.contains('/') {
                return Err("malformed rational: multiple '/' separators");
            }
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| "invalid rational numerator")?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| "invalid rational denominator")?;
            Self::new(n, d)
        } else {
            let n: i128 = s.parse().map_err(|_| "invalid integer")?;
            Ok(Self::from_int(n))
        }
    }

    /// Reduced numerator.
    pub const fn num(&self) -> i128 {
        self.num
    }

    /// Positive reduced denominator (`>= 1`).
    pub const fn den(&self) -> i128 {
        self.den
    }

    /// Exact integer-ratio string (`n` when `den == 1`, else `n/d`).
    pub fn to_compact_string(&self) -> String {
        if self.den == 1 {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

impl PartialEq for ExactRat {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for ExactRat {}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        let s_neg = self.num < 0;
        let o_neg = other.num < 0;
        match (s_neg, o_neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
                lhs.cmp(&rhs)
            }
            (true, true) => {
                let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
                let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
                rhs.cmp(&lhs)
            }
        }
    }
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// ============================================================================
// 2. 4-State Gradable Verdict (`定`/`悖`/`缺`/`未`)
// ============================================================================

/// Four-state epistemic verdict aligned with `GradableScaleDrift.GradableVerdict`.
///
/// Gray zones and missing/tied focus resolutions stay `Que` (`缺`) — never
/// silently collapsed to booleans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GradableVerdict {
    /// Established / above threshold (`定`).
    Ding,
    /// Refuted / below threshold / contradiction (`悖`).
    Bei,
    /// Open locus / gray zone / missing / ambiguous (`缺`).
    Que,
    /// Unobserved / not yet evaluated (`未`).
    Wei,
}

impl GradableVerdict {
    pub const fn as_zh(self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Bei => "悖",
            Self::Que => "缺",
            Self::Wei => "未",
        }
    }

    pub const fn as_en(self) -> &'static str {
        match self {
            Self::Ding => "DING",
            Self::Bei => "BEI",
            Self::Que => "QUE",
            Self::Wei => "WEI",
        }
    }

    /// Projection onto `Dao.Core.Kernel.Openness.TriVerdict` (`allow`/`reject`/`openLocus`).
    pub const fn to_tri_verdict(self) -> &'static str {
        match self {
            Self::Ding => "allow",
            Self::Bei => "reject",
            Self::Que | Self::Wei => "openLocus",
        }
    }

    /// Monotone rank on observed 3-state verdicts (`Bei=0 < Que=1 < Ding=2`).
    /// Returns `None` for `Wei` (unobserved).
    pub const fn monotone_rank(self) -> Option<u8> {
        match self {
            Self::Bei => Some(0),
            Self::Que => Some(1),
            Self::Ding => Some(2),
            Self::Wei => None,
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "定" | "ding" | "DING" | "Ding" | "above" => Some(Self::Ding),
            "悖" | "bei" | "BEI" | "Bei" | "below" => Some(Self::Bei),
            "缺" | "que" | "QUE" | "Que" | "gray" => Some(Self::Que),
            "未" | "wei" | "WEI" | "Wei" | "unobserved" => Some(Self::Wei),
            _ => None,
        }
    }
}


// ============================================================================
// 5b. Overflow-free base-10 arbitrary-precision integer helpers (`no_std`)
// ============================================================================

/// Non-negative arbitrary-precision integer stored as little-endian base-10 digits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DecUint {
    pub(super) digits_le: Vec<u8>,
}

impl DecUint {
    pub(super) fn from_u128(mut n: u128) -> Self {
        if n == 0 {
            return Self { digits_le: vec![0] };
        }
        let mut d = Vec::new();
        while n > 0 {
            d.push((n % 10) as u8);
            n /= 10;
        }
        Self { digits_le: d }
    }

    fn trim(&mut self) {
        while self.digits_le.len() > 1 && *self.digits_le.last().unwrap() == 0 {
            self.digits_le.pop();
        }
    }

    pub(super) fn mul_u128(&self, rhs: u128) -> Self {
        if rhs == 0 {
            return Self::from_u128(0);
        }
        let mut out = Vec::with_capacity(self.digits_le.len() + 39);
        let mut carry: u128 = 0;
        for &d in &self.digits_le {
            let prod = (d as u128) * rhs + carry;
            out.push((prod % 10) as u8);
            carry = prod / 10;
        }
        while carry > 0 {
            out.push((carry % 10) as u8);
            carry /= 10;
        }
        let mut res = Self { digits_le: out };
        res.trim();
        res
    }

    pub(super) fn cmp_mag(&self, other: &Self) -> Ordering {
        if self.digits_le.len() != other.digits_le.len() {
            return self.digits_le.len().cmp(&other.digits_le.len());
        }
        for (&a, &b) in self.digits_le.iter().rev().zip(other.digits_le.iter().rev()) {
            if a != b {
                return a.cmp(&b);
            }
        }
        Ordering::Equal
    }

    pub(super) fn add_mag(&self, other: &Self) -> Self {
        let len = self.digits_le.len().max(other.digits_le.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry = 0u8;
        for i in 0..len {
            let a = self.digits_le.get(i).copied().unwrap_or(0);
            let b = other.digits_le.get(i).copied().unwrap_or(0);
            let s = a + b + carry;
            out.push(s % 10);
            carry = s / 10;
        }
        if carry > 0 {
            out.push(carry);
        }
        let mut res = Self { digits_le: out };
        res.trim();
        res
    }

    pub(super) fn sub_mag(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.digits_le.len());
        let mut borrow = 0i8;
        for i in 0..self.digits_le.len() {
            let a = self.digits_le[i] as i8;
            let b = other.digits_le.get(i).copied().unwrap_or(0) as i8;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 10;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u8);
        }
        let mut res = Self { digits_le: out };
        res.trim();
        res
    }

    pub(super) fn to_be_string(&self) -> String {
        let mut s = String::with_capacity(self.digits_le.len());
        for &d in self.digits_le.iter().rev() {
            s.push((b'0' + d) as char);
        }
        s
    }

    pub(super) fn to_padded_be_digits(&self, width: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(width);
        let pad = width.saturating_sub(self.digits_le.len());
        for _ in 0..pad {
            out.push(0);
        }
        for &d in self.digits_le.iter().rev() {
            out.push(d);
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DecInt {
    neg: bool,
    mag: DecUint,
}

impl DecInt {
    pub(super) fn from_i128(n: i128) -> Self {
        if n < 0 {
            Self {
                neg: true,
                mag: DecUint::from_u128(n.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: DecUint::from_u128(n as u128),
            }
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.mag.digits_le.len() == 1 && self.mag.digits_le[0] == 0
    }

    pub(super) fn mul_u128(&self, rhs: u128) -> Self {
        let mag = self.mag.mul_u128(rhs);
        let neg = self.neg && !(mag.digits_le.len() == 1 && mag.digits_le[0] == 0);
        Self { neg, mag }
    }

    pub(super) fn cmp_val(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp_mag(&other.mag),
            (true, true) => other.mag.cmp_mag(&self.mag),
        }
    }

    /// Return `self - other` assuming `self >= other` (guaranteed non-negative).
    pub(super) fn sub_nonneg(&self, other: &Self) -> DecUint {
        match (self.neg, other.neg) {
            (false, false) => self.mag.sub_mag(&other.mag),
            (false, true) => self.mag.add_mag(&other.mag),
            (true, true) => other.mag.sub_mag(&self.mag),
            (true, false) => unreachable!("sub_nonneg requires self >= other"),
        }
    }

    pub(super) fn to_signed_string(&self) -> String {
        if self.neg && !self.is_zero() {
            format!("-{}", self.mag.to_be_string())
        } else {
            self.mag.to_be_string()
        }
    }
}
