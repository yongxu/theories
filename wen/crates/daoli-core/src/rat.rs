//! Exact arithmetic, base 2^30, little-endian limbs. No host numeric conversion.
use alloc::{string::String, vec, vec::Vec};
use core::cmp::Ordering;
use crate::{Result, json::Value};
const BASE: u64 = 1 << 30;
const MASK: u64 = BASE - 1;
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BigNat(Vec<u32>);
impl Ord for BigNat {
    fn cmp(&self, b: &Self) -> Ordering {
        self.0.len().cmp(&b.0.len()).then_with(||
                self.0.iter().rev().cmp(b.0.iter().rev()))
    }
}
impl PartialOrd for BigNat {
    fn partial_cmp(&self, b: &Self) -> Option<Ordering> { Some(self.cmp(b)) }
}
impl BigNat {
    pub fn limbs(&self) -> &[u32] { &self.0 }
    pub fn zero() -> Self { Self(Vec::new()) }
    pub fn one() -> Self { Self(vec![1]) }
    pub fn from_u64(mut n: u64) -> Self {
        let mut v = Vec::new();
        while n > 0 { v.push((n & MASK) as u32); n >>= 30; }
        Self(v)
    }
    pub fn is_zero(&self) -> bool { self.0.is_empty() }
    fn trim(&mut self) { while self.0.last() == Some(&0) { self.0.pop(); } }
    pub fn parse(s: &str) -> Result<Self> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("E-RAT-SYNTAX");
        }
        if s.len() > 1024 { return Err("E-LIMIT:DIGITS"); }
        let mut n = Self::zero();
        for d in s.bytes() {
            n = n.mul_small(10);
            n = n.add(&Self::from_u64((d - b'0') as u64));
        }
        Ok(n)
    }
    pub fn decimal(&self) -> String {
        if self.is_zero() { return "0".into(); }
        let mut n = self.clone();
        let mut ds = Vec::new();
        while !n.is_zero() {
            let (q, r) = n.div_small(10);
            ds.push(b'0' + r as u8);
            n = q;
        }
        ds.reverse();
        String::from_utf8(ds).unwrap()
    }
    pub fn add(&self, b: &Self) -> Self {
        let mut out = Vec::new();
        let mut c = 0u64;
        for i in 0..self.0.len().max(b.0.len()) {
            let v =
                self.0.get(i).copied().unwrap_or(0) as u64 +
                        b.0.get(i).copied().unwrap_or(0) as u64 + c;
            out.push((v & MASK) as u32);
            c = v >> 30;
        }
        if c != 0 { out.push(c as u32); }
        Self(out)
    }
    pub fn sub(&self, b: &Self) -> Result<Self> {
        if self < b { return Err("E-NAT-UNDERFLOW"); }
        let mut out = Vec::new();
        let mut borrow = 0u64;
        for i in 0..self.0.len() {
            let a = self.0[i] as u64;
            let v = b.0.get(i).copied().unwrap_or(0) as u64 + borrow;
            out.push(((a + BASE - v) & MASK) as u32);
            borrow = u64::from(a < v);
        }
        let mut n = Self(out);
        n.trim();
        Ok(n)
    }
    pub fn mul(&self, b: &Self) -> Self {
        if self.is_zero() || b.is_zero() { return Self::zero(); }
        let mut out = vec![0u32;self.0.len()+b.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut c = 0u64;
            for (j, &bb) in b.0.iter().enumerate() {
                let v = a as u64 * bb as u64 + out[i + j] as u64 + c;
                out[i + j] = (v & MASK) as u32;
                c = v >> 30;
            }
            out[i + b.0.len()] = c as u32;
        }
        let mut n = Self(out);
        n.trim();
        n
    }
    fn mul_small(&self, b: u32) -> Self {
        self.mul(&Self::from_u64(b as u64))
    }
    fn div_small(&self, b: u32) -> (Self, u32) {
        let mut out = vec![0;self.0.len()];
        let mut r = 0u64;
        for i in (0..self.0.len()).rev() {
            let x = (r << 30) + self.0[i] as u64;
            out[i] = (x / b as u64) as u32;
            r = x % b as u64;
        }
        let mut q = Self(out);
        q.trim();
        (q, r as u32)
    }
    /// Knuth Algorithm D: normalized trial quotient, correction, subtract, add back.
    pub fn div_rem(&self, b: &Self) -> Result<(Self, Self)> {
        if b.is_zero() { return Err("E-DIV-ZERO"); }
        if self < b { return Ok((Self::zero(), self.clone())); }
        if b.0.len() == 1 {
            let (q, r) = self.div_small(b.0[0]);
            return Ok((q, Self::from_u64(r as u64)));
        }
        let n = b.0.len();
        let m = self.0.len() - n;
        let d = (BASE / (b.0[n - 1] as u64 + 1)) as u32;
        let v = b.mul_small(d);
        let mut u = self.mul_small(d).0;
        u.resize(self.0.len() + 1, 0);
        let mut q = vec![0u32;m+1];
        for j in (0..=m).rev() {
            let top = u[j + n] as u64 * BASE + u[j + n - 1] as u64;
            let mut qh = top / v.0[n - 1] as u64;
            let mut rh = top % v.0[n - 1] as u64;
            while qh == BASE ||
                    qh * v.0[n - 2] as u64 > BASE * rh + u[j + n - 2] as u64 {
                qh -= 1;
                rh += v.0[n - 1] as u64;
                if rh >= BASE { break; }
            }
            let mut borrow = 0u64;
            for i in 0..n {
                let p = qh * v.0[i] as u64 + borrow;
                let low = p & MASK;
                let a = u[j + i] as u64;
                u[j + i] = ((a + BASE - low) & MASK) as u32;
                borrow = (p >> 30) + u64::from(a < low);
            }
            let negative = (u[j + n] as u64) < borrow;
            u[j + n] = ((u[j + n] as u64 + BASE - borrow) & MASK) as u32;
            if negative {
                qh -= 1;
                let mut carry = 0u64;
                for i in 0..n {
                    let x = u[j + i] as u64 + v.0[i] as u64 + carry;
                    u[j + i] = (x & MASK) as u32;
                    carry = x >> 30;
                }
                u[j + n] = ((u[j + n] as u64 + carry) & MASK) as u32;
            }
            q[j] = qh as u32;
        }
        let mut qq = Self(q);
        qq.trim();
        let mut r = Self(u[..n].to_vec()).div_small(d).0;
        r.trim();
        Ok((qq, r))
    }
    pub fn gcd(mut a: Self, mut b: Self) -> Self {
        while !b.is_zero() { let r = a.div_rem(&b).unwrap().1; a = b; b = r; }
        a
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct Rat {
    sign: i8,
    num: BigNat,
    den: BigNat,
}
impl Ord for Rat {
    fn cmp(&self, b: &Self) -> Ordering {
        self.sign.cmp(&b.sign).then_with(||
                {
                    let c = self.num.mul(&b.den).cmp(&b.num.mul(&self.den));
                    if self.sign < 0 { c.reverse() } else { c }
                })
    }
}
impl PartialOrd for Rat {
    fn partial_cmp(&self, b: &Self) -> Option<Ordering> { Some(self.cmp(b)) }
}
impl Rat {
    fn normalize(sign: i8, num: BigNat, den: BigNat) -> Result<Self> {
        if den.is_zero() { return Err("E-DIV-ZERO"); }
        if num.is_zero() {
            return Ok(Self { sign: 0, num, den: BigNat::one() });
        }
        let g = BigNat::gcd(num.clone(), den.clone());
        Ok(Self { sign, num: num.div_rem(&g)?.0, den: den.div_rem(&g)?.0 })
    }
    pub fn from_strings_normalized(n: &str, d: &str) -> Result<Self> {
        let ns = if n.starts_with('-') { -1 } else { 1 };
        let ds = if d.starts_with('-') { -1 } else { 1 };
        Self::normalize(ns * ds,
            BigNat::parse(n.strip_prefix('-').unwrap_or(n))?,
            BigNat::parse(d.strip_prefix('-').unwrap_or(d))?)
    }
    pub fn strict(n: &str, d: &str) -> Result<Self> {
        if d.starts_with('-') { return Err("E-RAT-NEGATIVE-DEN"); }
        let r = Self::from_strings_normalized(n, d)?;
        if r.num_string() != n || r.den.decimal() != d {
            return Err("E-RAT-UNREDUCED");
        }
        Ok(r)
    }
    pub fn from_value(v: &Value) -> Result<Self> {
        match v {
            Value::Number(n) => Self::from_strings_normalized(n, "1"),
            Value::String(s) => {
                let mut it = s.split('/');
                let n = it.next().unwrap();
                let d = it.next().unwrap_or("1");
                if it.next().is_some() { return Err("E-RAT-SYNTAX"); }
                Self::from_strings_normalized(n, d)
            }
            _ if v.str("tag") == Some("Rat") =>
                Self::strict(v.text("num")?, v.text("den")?),
            _ => Err("E-RAT-SYNTAX"),
        }
    }
    pub fn zero() -> Self {
        Self { sign: 0, num: BigNat::zero(), den: BigNat::one() }
    }
    pub fn integer(n: i64) -> Self {
        Self {
            sign: if n == 0 { 0 } else if n < 0 { -1 } else { 1 },
            num: BigNat::from_u64(n.unsigned_abs()),
            den: BigNat::one(),
        }
    }
    pub fn sign(&self) -> i8 { self.sign }
    pub fn num_string(&self) -> String {
        let n = self.num.decimal();
        if self.sign < 0 {
            let mut s = String::from("-");
            s.push_str(&n);
            s
        } else { n }
    }
    pub fn den_string(&self) -> String { self.den.decimal() }
    pub fn wire(&self) -> Value {
        Value::object(&[("tag", Value::from("Rat")),
                        ("num", Value::String(self.num_string())),
                        ("den", Value::String(self.den_string()))])
    }
    pub fn neg(&self) -> Self {
        let mut n = self.clone();
        n.sign = -n.sign;
        n
    }
    pub fn add(&self, b: &Self) -> Self {
        let a1 = self.num.mul(&b.den);
        let b1 = b.num.mul(&self.den);
        let (s, n) =
            if self.sign == b.sign {
                (self.sign, a1.add(&b1))
            } else if a1 >= b1 {
                (self.sign, a1.sub(&b1).unwrap())
            } else { (b.sign, b1.sub(&a1).unwrap()) };
        Self::normalize(s, n, self.den.mul(&b.den)).unwrap()
    }
    pub fn sub(&self, b: &Self) -> Self { self.add(&b.neg()) }
    pub fn mul(&self, b: &Self) -> Self {
        Self::normalize(self.sign * b.sign, self.num.mul(&b.num),
                self.den.mul(&b.den)).unwrap()
    }
    pub fn div(&self, b: &Self) -> Result<Self> {
        Self::normalize(self.sign * b.sign, self.num.mul(&b.den),
            self.den.mul(&b.num))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    #[test]
    fn codecs() {
        assert_eq!(Rat::strict("2","4"),Err("E-RAT-UNREDUCED"));
        assert_eq!(Rat::strict("0","2"),Err("E-RAT-UNREDUCED"));
        assert_eq!(Rat::strict("1","-2"),Err("E-RAT-NEGATIVE-DEN"));
        assert_eq!(Rat::strict("1","0"),Err("E-DIV-ZERO"));
        assert_eq!(Rat::from_strings_normalized("2","-4").unwrap(),Rat::strict("-1","2").unwrap());
        assert_eq!(Rat::from_strings_normalized("-0","2").unwrap(),Rat::zero());
    }
    #[test]
    fn thousand_digits() {
        let s = "9".repeat(1024);
        let n = BigNat::parse(&s).unwrap();
        assert_eq!(n.decimal(),s);
        assert_eq!(Rat::strict(&s,"1").unwrap().num_string(),s);
        let b = BigNat::parse(&"7".repeat(511)).unwrap();
        let (q, r) = n.div_rem(&b).unwrap();
        assert_eq!(q.mul(&b).add(&r),n);
        assert!(r<b);
    }
    #[test]
    fn division_properties() {
        let mut seed = 0x87654321u64;
        for _ in 0..2000 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let a =
                BigNat::from_u64(seed).mul(&BigNat::from_u64(seed.rotate_left(17)));
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let b = BigNat::from_u64(seed | 1);
            let (q, r) = a.div_rem(&b).unwrap();
            assert_eq!(q.mul(&b).add(&r),a);
            assert!(r<b);
        }
    }
    #[test]
    fn rational_arithmetic() {
        for a in -15..15 {
            for b in 1..20 {
                let x =
                    Rat::from_strings_normalized(&a.to_string(),
                            &b.to_string()).unwrap();
                let y = Rat::strict("7", "13").unwrap();
                assert_eq!(x.add(&y).sub(&y),x);
                assert_eq!(x.mul(&y).div(&y).unwrap(),x);
            }
        }
    }
}
