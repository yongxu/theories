//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float arbitrary-precision
//! integer and rational arithmetic (`BigInt` / `BigRat`) with fail-closed overflow.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

/// Base 10^9 limbs (little-endian). Max 64 limbs = 576 decimal digits.
const BASE: u64 = 1_000_000_000;
const MAX_LIMBS: usize = 64;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigUint {
    limbs: Vec<u32>,
}

impl BigUint {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    pub fn from_u64(mut n: u64) -> Self {
        let mut limbs = Vec::new();
        while n > 0 {
            limbs.push((n % BASE) as u32);
            n /= BASE;
        }
        Self { limbs }
    }

    pub fn from_decimal(s: &str) -> Result<Self, &'static str> {
        let s = s.trim();
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("ARITH_OVERFLOW");
        }
        let s = s.trim_start_matches('0');
        if s.is_empty() {
            return Ok(Self::zero());
        }
        let mut limbs = Vec::new();
        let bytes = s.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let mut val: u32 = 0;
            for &b in &bytes[start..end] {
                val = val * 10 + (b - b'0') as u32;
            }
            limbs.push(val);
            end = start;
        }
        if limbs.len() > MAX_LIMBS {
            return Err("ARITH_OVERFLOW");
        }
        let mut out = Self { limbs };
        out.trim();
        Ok(out)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.limbs.is_empty() {
            return Some(0);
        }
        let mut acc: u64 = 0;
        for &l in self.limbs.iter().rev() {
            acc = acc.checked_mul(BASE)?.checked_add(l as u64)?;
        }
        Some(acc)
    }

    pub fn to_decimal(&self) -> String {
        if self.limbs.is_empty() {
            return String::from("0");
        }
        let mut out = format!("{}", self.limbs[self.limbs.len() - 1]);
        for &l in self.limbs[..self.limbs.len() - 1].iter().rev() {
            out.push_str(&format!("{:09}", l));
        }
        out
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, &'static str> {
        let len = self.limbs.len().max(rhs.limbs.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry: u64 = 0;
        for i in 0..len {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *rhs.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        if out.len() > MAX_LIMBS {
            return Err("ARITH_OVERFLOW");
        }
        let mut res = Self { limbs: out };
        res.trim();
        Ok(res)
    }

    /// Returns `self - rhs` assuming `self >= rhs`.
    pub fn sub(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self < rhs {
            return Err("ARITH_OVERFLOW");
        }
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: i64 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *rhs.limbs.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        Ok(res)
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero());
        }
        let total = self.limbs.len() + rhs.limbs.len();
        if total > MAX_LIMBS + 1 {
            return Err("ARITH_OVERFLOW");
        }
        let mut acc = vec![0u64; total];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let cur = acc[i + j] + (a as u64) * (b as u64) + carry;
                acc[i + j] = cur % BASE;
                carry = cur / BASE;
            }
            acc[i + rhs.limbs.len()] += carry;
        }
        let mut out = Vec::with_capacity(total);
        let mut carry: u64 = 0;
        for v in acc {
            let cur = v + carry;
            out.push((cur % BASE) as u32);
            carry = cur / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        let mut res = Self { limbs: out };
        res.trim();
        if res.limbs.len() > MAX_LIMBS {
            return Err("ARITH_OVERFLOW");
        }
        Ok(res)
    }

    pub fn mul_u32(&self, k: u32) -> Result<Self, &'static str> {
        if k == 0 || self.is_zero() {
            return Ok(Self::zero());
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &a in &self.limbs {
            let cur = (a as u64) * (k as u64) + carry;
            out.push((cur % BASE) as u32);
            carry = cur / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        if out.len() > MAX_LIMBS {
            return Err("ARITH_OVERFLOW");
        }
        Ok(Self { limbs: out })
    }

    /// Quotient and remainder `(q, r)` where `self = q * rhs + r`, `0 <= r < rhs`.
    pub fn div_rem(&self, rhs: &Self) -> Result<(Self, Self), &'static str> {
        if rhs.is_zero() {
            return Err("ARITH_OVERFLOW");
        }
        if self < rhs {
            return Ok((Self::zero(), self.clone()));
        }
        if rhs.limbs.len() == 1 {
            let d = rhs.limbs[0] as u64;
            let mut q = vec![0u32; self.limbs.len()];
            let mut rem: u64 = 0;
            for i in (0..self.limbs.len()).rev() {
                let cur = rem * BASE + self.limbs[i] as u64;
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            let mut q_res = Self { limbs: q };
            q_res.trim();
            return Ok((q_res, Self::from_u64(rem)));
        }
        // Long division in base 10^9 using binary search per limb.
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem = Self::zero();
        for i in (0..self.limbs.len()).rev() {
            rem = rem.mul_u32(BASE as u32)?;
            rem = rem.add(&Self::from_u64(self.limbs[i] as u64))?;
            if &rem >= rhs {
                let mut lo: u32 = 1;
                let mut hi: u32 = (BASE - 1) as u32;
                let mut best: u32 = 0;
                while lo <= hi {
                    let mid = lo + (hi - lo) / 2;
                    let prod = rhs.mul_u32(mid)?;
                    match prod.cmp(&rem) {
                        Ordering::Less | Ordering::Equal => {
                            best = mid;
                            lo = mid + 1;
                        }
                        Ordering::Greater => {
                            if mid == 0 {
                                break;
                            }
                            hi = mid - 1;
                        }
                    }
                }
                if best > 0 {
                    let prod = rhs.mul_u32(best)?;
                    rem = rem.sub(&prod)?;
                    q[i] = best;
                }
            }
        }
        let mut q_res = Self { limbs: q };
        q_res.trim();
        Ok((q_res, rem))
    }

    pub fn gcd(&self, rhs: &Self) -> Result<Self, &'static str> {
        let mut a = self.clone();
        let mut b = rhs.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b)?;
            a = b;
            b = r;
        }
        Ok(a)
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            match self.limbs[i].cmp(&other.limbs[i]) {
                Ordering::Equal => {}
                ord => return ord,
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigInt {
    pub neg: bool,
    pub mag: BigUint,
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: BigUint::zero(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        if n == 0 {
            Self::zero()
        } else if n < 0 {
            Self {
                neg: true,
                mag: BigUint::from_u64(n.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: BigUint::from_u64(n as u64),
            }
        }
    }

    pub fn from_decimal(s: &str) -> Result<Self, &'static str> {
        let s = s.trim();
        if s.is_empty() {
            return Err("ARITH_OVERFLOW");
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };
        let mag = BigUint::from_decimal(rest)?;
        if mag.is_zero() {
            Ok(Self::zero())
        } else {
            Ok(Self { neg, mag })
        }
    }

    pub fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    pub fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.is_zero() {
            return Ok(rhs.clone());
        }
        if rhs.is_zero() {
            return Ok(self.clone());
        }
        if self.neg == rhs.neg {
            let mag = self.mag.add(&rhs.mag)?;
            Ok(Self { neg: self.neg, mag })
        } else {
            match self.mag.cmp(&rhs.mag) {
                Ordering::Equal => Ok(Self::zero()),
                Ordering::Greater => Ok(Self {
                    neg: self.neg,
                    mag: self.mag.sub(&rhs.mag)?,
                }),
                Ordering::Less => Ok(Self {
                    neg: rhs.neg,
                    mag: rhs.mag.sub(&self.mag)?,
                }),
            }
        }
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, &'static str> {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.is_zero() || rhs.is_zero() {
            return Ok(Self::zero());
        }
        let mag = self.mag.mul(&rhs.mag)?;
        Ok(Self {
            neg: self.neg != rhs.neg,
            mag,
        })
    }

    pub fn to_decimal(&self) -> String {
        if self.is_zero() {
            String::from("0")
        } else if self.neg {
            format!("-{}", self.mag.to_decimal())
        } else {
            self.mag.to_decimal()
        }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.is_zero() && other.is_zero() {
            return Ordering::Equal;
        }
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp(&other.mag),
            (true, true) => other.mag.cmp(&self.mag),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Normalized exact rational `num / den` (`den > 0`, `gcd(|num|, den) == 1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigUint,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigUint::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::from_i64(1),
            den: BigUint::one(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self {
            num: BigInt::from_i64(n),
            den: BigUint::one(),
        }
    }

    pub fn new(num: BigInt, den: BigUint) -> Result<Self, &'static str> {
        if den.is_zero() {
            return Err("ARITH_OVERFLOW");
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        let g = num.mag.gcd(&den)?;
        if g.is_one() {
            Ok(Self { num, den })
        } else {
            let (nq, _) = num.mag.div_rem(&g)?;
            let (dq, _) = den.div_rem(&g)?;
            Ok(Self {
                num: BigInt {
                    neg: num.neg,
                    mag: nq,
                },
                den: dq,
            })
        }
    }

    pub fn from_decimal_or_frac(s: &str) -> Result<Self, &'static str> {
        let s = s.trim();
        if let Some((n_s, d_s)) = s.split_once('/') {
            let n = BigInt::from_decimal(n_s)?;
            let d = BigInt::from_decimal(d_s)?;
            if d.is_zero() {
                return Err("ARITH_OVERFLOW");
            }
            let num = if d.neg { n.neg() } else { n };
            Self::new(num, d.mag)
        } else {
            let n = BigInt::from_decimal(s)?;
            Ok(Self {
                num: n,
                den: BigUint::one(),
            })
        }
    }

    pub fn from_wire(num_s: &str, den_s: &str) -> Result<Self, &'static str> {
        let n = BigInt::from_decimal(num_s)?;
        let d = BigInt::from_decimal(den_s)?;
        if d.is_zero() {
            return Err("ARITH_OVERFLOW");
        }
        let num = if d.neg { n.neg() } else { n };
        Self::new(num, d.mag)
    }

    pub fn to_wire(&self) -> [String; 2] {
        [self.num.to_decimal(), self.den.to_decimal()]
    }

    pub fn to_display(&self) -> String {
        if self.den.is_one() {
            self.num.to_decimal()
        } else {
            format!("{}/{}", self.num.to_decimal(), self.den.to_decimal())
        }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_pos(&self) -> bool {
        !self.num.is_zero() && !self.num.neg
    }

    pub fn is_neg(&self) -> bool {
        !self.num.is_zero() && self.num.neg
    }

    pub fn is_int(&self) -> bool {
        self.den.is_one()
    }

    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, &'static str> {
        let a = self.num.mul(&BigInt {
            neg: false,
            mag: rhs.den.clone(),
        })?;
        let b = rhs.num.mul(&BigInt {
            neg: false,
            mag: self.den.clone(),
        })?;
        let num = a.add(&b)?;
        let den = self.den.mul(&rhs.den)?;
        Self::new(num, den)
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, &'static str> {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, &'static str> {
        let num = self.num.mul(&rhs.num)?;
        let den = self.den.mul(&rhs.den)?;
        Self::new(num, den)
    }

    pub fn div(&self, rhs: &Self) -> Result<Self, &'static str> {
        if rhs.is_zero() {
            return Err("ARITH_OVERFLOW");
        }
        let num = self.num.mul(&BigInt {
            neg: rhs.num.neg,
            mag: rhs.den.clone(),
        })?;
        let den = self.den.mul(&rhs.num.mag)?;
        Self::new(num, den)
    }

    /// Floor integer value (`BigInt`) for exact rational `self`.
    pub fn floor(&self) -> Result<BigInt, &'static str> {
        if self.den.is_one() {
            return Ok(self.num.clone());
        }
        let (q, r) = self.num.mag.div_rem(&self.den)?;
        if !self.num.neg || r.is_zero() {
            Ok(BigInt {
                neg: self.num.neg,
                mag: q,
            })
        } else {
            let q1 = q.add(&BigUint::one())?;
            Ok(BigInt {
                neg: true,
                mag: q1,
            })
        }
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Safe exact cross-multiplication (or fallback on overflow to sign comparison).
        let lhs = self.num.mul(&BigInt {
            neg: false,
            mag: other.den.clone(),
        });
        let rhs = other.num.mul(&BigInt {
            neg: false,
            mag: self.den.clone(),
        });
        match (lhs, rhs) {
            (Ok(l), Ok(r)) => l.cmp(&r),
            _ => self.num.neg.cmp(&other.num.neg).reverse(),
        }
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn checked_add_i64(a: i64, b: i64) -> Result<i64, &'static str> {
    a.checked_add(b).ok_or("ARITH_OVERFLOW")
}

pub fn checked_sub_i64(a: i64, b: i64) -> Result<i64, &'static str> {
    a.checked_sub(b).ok_or("ARITH_OVERFLOW")
}

pub fn checked_mul_i64(a: i64, b: i64) -> Result<i64, &'static str> {
    a.checked_mul(b).ok_or("ARITH_OVERFLOW")
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    #[test]
    fn bigrat_ops_and_floor() {
        let a = BigRat::from_decimal_or_frac("10/3").unwrap();
        let b = BigRat::from_decimal_or_frac("1/6").unwrap();
        let c = a.add(&b).unwrap();
        assert_eq!(c.to_wire(), ["7".to_string(), "2".to_string()]);
        assert_eq!(c.floor().unwrap().to_decimal(), "3");
        assert!(BigRat::from_decimal_or_frac("1/0").is_err());
    }

    #[test]
    fn bigrat_overflow_fails_closed() {
        let huge = "9".repeat(700);
        assert_eq!(BigUint::from_decimal(&huge), Err("ARITH_OVERFLOW"));
    }
}
