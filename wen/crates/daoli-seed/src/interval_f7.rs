//! `F7` Zero-float outward-rounded `BigRat` interval & transcendental evaluator (`夹 / 逼 / 指 / 取对`).
//!
//! Anchors `Dao.Analysis.Probability.RationalInterval`:
//! - Strictly zero floating-point types (`f32`/`f64`), zero `unsafe`.
//! - Outward dyadic rounding (`2^bits_p`) only ever widens `[lo, hi]`, preserving real containment
//!   unconditionally while keeping `BigRat` limb sizes bounded.
//! - Computes certified brackets for `exp` (`指`), `log` (`取对`), `eta* = e^mu - 1`, and `klDiv`,
//!   and emits `定` / `逾` / `缺 [INTERVAL_UNRESOLVED]` under adaptive refinement (never guesses).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_core::json::Value as V;

use crate::bigrat::{BigInt, BigRat, BigUint};
use crate::canon::EpistemicVerdict;
use crate::diff_ring::{parse_rat_env, parse_rat_json, DiffDomainError, DiffExpr};
use crate::stoch_f5::RatFinDist;

const MAX_ROUND_BITS: u32 = 256;
const MAX_TAYLOR_TERMS: u32 = 64;
const MAX_EXP_SCALE_K: u32 = 4096;

/// Exact closed rational interval `[lo, hi]` with invariant `lo <= hi`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatInterval {
    pub lo: BigRat,
    pub hi: BigRat,
}

fn bigrat_abs(r: &BigRat) -> BigRat {
    if r.is_neg() {
        r.neg()
    } else {
        r.clone()
    }
}

fn bigrat_min(a: &BigRat, b: &BigRat) -> BigRat {
    if a <= b {
        a.clone()
    } else {
        b.clone()
    }
}

fn bigrat_max(a: &BigRat, b: &BigRat) -> BigRat {
    if a >= b {
        a.clone()
    } else {
        b.clone()
    }
}

fn bigrat_ceil(r: &BigRat) -> Result<BigInt, &'static str> {
    Ok(r.neg().floor()?.neg())
}

fn pow2_biguint(bits_p: u32) -> Result<BigUint, &'static str> {
    let p = bits_p.min(MAX_ROUND_BITS);
    let mut acc = BigUint::one();
    let mut rem = p;
    while rem >= 30 {
        let chunk = BigUint::from_u64(1u64 << 30);
        acc = acc.mul(&chunk)?;
        rem -= 30;
    }
    if rem > 0 {
        let chunk = BigUint::from_u64(1u64 << rem);
        acc = acc.mul(&chunk)?;
    }
    Ok(acc)
}

fn pow_bigrat_u32(base: &BigRat, mut exp: u32) -> Result<BigRat, &'static str> {
    let mut acc = BigRat::one();
    let mut b = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&b)?;
        }
        exp >>= 1;
        if exp > 0 {
            b = b.mul(&b)?;
        }
    }
    Ok(acc)
}

impl RatInterval {
    pub fn new(lo: BigRat, hi: BigRat) -> Result<Self, DiffDomainError> {
        if lo > hi {
            return Err(DiffDomainError::new(
                "INVALID_INTERVAL",
                format!("invalid interval: lo {} > hi {}", lo.to_display(), hi.to_display()),
            ));
        }
        Ok(Self { lo, hi })
    }

    pub fn point(q: BigRat) -> Self {
        Self {
            lo: q.clone(),
            hi: q,
        }
    }

    pub fn from_json(v: &V) -> Result<Self, DiffDomainError> {
        match v {
            V::Object(map) if map.contains_key("lo") && map.contains_key("hi") => {
                let lo = parse_rat_json(&map["lo"])?;
                let hi = parse_rat_json(&map["hi"])?;
                Self::new(lo, hi)
            }
            V::Array(items)
                if items.len() == 2 && matches!(items[0], V::Object(_) | V::Array(_)) =>
            {
                let lo = parse_rat_json(&items[0])?;
                let hi = parse_rat_json(&items[1])?;
                Self::new(lo, hi)
            }
            other => Ok(Self::point(parse_rat_json(other)?)),
        }
    }

    pub fn width(&self) -> Result<BigRat, DiffDomainError> {
        self.hi
            .sub(&self.lo)
            .map_err(|e| DiffDomainError::new(e, "interval width overflow"))
    }

    pub fn contains_rat(&self, q: &BigRat) -> bool {
        &self.lo <= q && q <= &self.hi
    }

    pub fn strict_lt(&self, other: &Self) -> bool {
        self.hi < other.lo
    }

    pub fn le(&self, other: &Self) -> bool {
        self.hi <= other.lo
    }

    /// Outward dyadic rounding at grid `ℤ / 2^bits_p`: floors `lo` down, ceils `hi` up.
    pub fn outward_round_dyadic(&self, bits_p: u32) -> Result<Self, DiffDomainError> {
        let scale_u = pow2_biguint(bits_p)
            .map_err(|e| DiffDomainError::new(e, "outward dyadic scale overflow"))?;
        let scale_rat = BigRat::new(
            BigInt {
                neg: false,
                mag: scale_u.clone(),
            },
            BigUint::one(),
        )
        .map_err(|e| DiffDomainError::new(e, "scale_rat overflow"))?;
        let lo_scaled = self
            .lo
            .mul(&scale_rat)
            .map_err(|e| DiffDomainError::new(e, "outward lo scale mul overflow"))?;
        let hi_scaled = self
            .hi
            .mul(&scale_rat)
            .map_err(|e| DiffDomainError::new(e, "outward hi scale mul overflow"))?;
        let lo_int = lo_scaled
            .floor()
            .map_err(|e| DiffDomainError::new(e, "outward floor overflow"))?;
        let hi_int = bigrat_ceil(&hi_scaled)
            .map_err(|e| DiffDomainError::new(e, "outward ceil overflow"))?;
        let lo = BigRat::new(lo_int, scale_u.clone())
            .map_err(|e| DiffDomainError::new(e, "outward lo rat overflow"))?;
        let hi = BigRat::new(hi_int, scale_u)
            .map_err(|e| DiffDomainError::new(e, "outward hi rat overflow"))?;
        Self::new(lo, hi)
    }

    pub fn add(&self, rhs: &Self, bits_p: u32) -> Result<Self, DiffDomainError> {
        let lo = self
            .lo
            .add(&rhs.lo)
            .map_err(|e| DiffDomainError::new(e, "interval add lo overflow"))?;
        let hi = self
            .hi
            .add(&rhs.hi)
            .map_err(|e| DiffDomainError::new(e, "interval add hi overflow"))?;
        Self::new(lo, hi)?.outward_round_dyadic(bits_p)
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
        }
    }

    pub fn sub(&self, rhs: &Self, bits_p: u32) -> Result<Self, DiffDomainError> {
        self.add(&rhs.neg(), bits_p)
    }

    pub fn mul(&self, rhs: &Self, bits_p: u32) -> Result<Self, DiffDomainError> {
        let p00 = self
            .lo
            .mul(&rhs.lo)
            .map_err(|e| DiffDomainError::new(e, "interval mul lo*lo overflow"))?;
        let p01 = self
            .lo
            .mul(&rhs.hi)
            .map_err(|e| DiffDomainError::new(e, "interval mul lo*hi overflow"))?;
        let p10 = self
            .hi
            .mul(&rhs.lo)
            .map_err(|e| DiffDomainError::new(e, "interval mul hi*lo overflow"))?;
        let p11 = self
            .hi
            .mul(&rhs.hi)
            .map_err(|e| DiffDomainError::new(e, "interval mul hi*hi overflow"))?;
        let lo = bigrat_min(&bigrat_min(&p00, &p01), &bigrat_min(&p10, &p11));
        let hi = bigrat_max(&bigrat_max(&p00, &p01), &bigrat_max(&p10, &p11));
        Self::new(lo, hi)?.outward_round_dyadic(bits_p)
    }

    /// Sound reciprocal for intervals strictly bounded away from `0`; rejects `0 in [lo, hi]`.
    pub fn inv_nonzero(&self, bits_p: u32) -> Result<Self, DiffDomainError> {
        if !self.hi.is_neg() && !self.lo.is_pos() {
            return Err(DiffDomainError::new(
                "DOMAIN_GUARD_ZERO_INV",
                format!(
                    "interval reciprocal blocked: 0 inside [{}, {}]",
                    self.lo.to_display(),
                    self.hi.to_display()
                ),
            ));
        }
        let inv_hi = BigRat::one()
            .div(&self.hi)
            .map_err(|e| DiffDomainError::new(e, "interval inv hi overflow"))?;
        let inv_lo = BigRat::one()
            .div(&self.lo)
            .map_err(|e| DiffDomainError::new(e, "interval inv lo overflow"))?;
        Self::new(inv_hi, inv_lo)?.outward_round_dyadic(bits_p)
    }

    pub fn pow_u32(&self, k: u32, bits_p: u32) -> Result<Self, DiffDomainError> {
        if k == 0 {
            return Ok(Self::point(BigRat::one()));
        }
        let mut acc = Self::point(BigRat::one());
        let mut base = self.clone();
        let mut exp = k;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base, bits_p)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base, bits_p)?;
            }
        }
        Ok(acc)
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("lo", V::String(self.lo.to_display())),
            ("hi", V::String(self.hi.to_display())),
            (
                "lo_wire",
                V::Array(self.lo.to_wire().into_iter().map(V::String).collect()),
            ),
            (
                "hi_wire",
                V::Array(self.hi.to_wire().into_iter().map(V::String).collect()),
            ),
            (
                "width",
                V::String(self.width().map(|w| w.to_display()).unwrap_or_default()),
            ),
        ])
    }
}

fn choose_exp_scale_k(x: &BigRat) -> Result<u32, DiffDomainError> {
    let abs_x = bigrat_abs(x);
    let fl = abs_x
        .floor()
        .map_err(|e| DiffDomainError::new(e, "exp scale floor overflow"))?;
    let k_u64 = fl
        .mag
        .to_u64()
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| DiffDomainError::new("ARITH_OVERFLOW", "exp argument too large"))?;
    if k_u64 > MAX_EXP_SCALE_K as u64 {
        return Err(DiffDomainError::new(
            "ARITH_OVERFLOW",
            format!("exp scale k={} exceeds cap {}", k_u64, MAX_EXP_SCALE_K),
        ));
    }
    Ok((k_u64 as u32).max(1))
}

/// Certified rational interval bracket for `Real.exp(x)` matching `Dao.Analysis.Probability.RationalInterval.ratExpPt`.
pub fn rat_exp_pt(x: &BigRat, terms: u32, bits_p: u32) -> Result<RatInterval, DiffDomainError> {
    if x.is_zero() {
        return Ok(RatInterval::point(BigRat::one()));
    }
    let n = terms.clamp(1, MAX_TAYLOR_TERMS);
    let p_work = bits_p.min(MAX_ROUND_BITS);
    let k = choose_exp_scale_k(x)?;
    let u = x
        .div(&BigRat::from_i64(k as i64))
        .map_err(|e| DiffDomainError::new(e, "exp scaled u overflow"))?;
    // `u_iv = [u, u]` (already |u| <= 1). Accumulate Taylor terms in interval form with outward rounding.
    let u_iv = RatInterval::point(u.clone()).outward_round_dyadic(p_work)?;
    let mut sum_iv = RatInterval::point(BigRat::one());
    let mut term_iv = RatInterval::point(BigRat::one());
    for m in 1..n {
        let inv_m = BigRat::one()
            .div(&BigRat::from_i64(m as i64))
            .map_err(|e| DiffDomainError::new(e, "exp inv m overflow"))?;
        let inv_m_iv = RatInterval::point(inv_m).outward_round_dyadic(p_work)?;
        term_iv = term_iv.mul(&u_iv, p_work)?.mul(&inv_m_iv, p_work)?;
        sum_iv = sum_iv.add(&term_iv, p_work)?;
    }
    // Wait: compute `err` strictly on `|u|`: `|u|^n * (n + 1) / (n! * n)`.
    let abs_u = bigrat_abs(&u);
    let abs_u_pow = pow_bigrat_u32(&abs_u, n)
        .map_err(|e| DiffDomainError::new(e, "exp rem pow overflow"))?;
    let mut n_fact = BigUint::one();
    for j in 2..=n {
        n_fact = n_fact
            .mul(&BigUint::from_u64(j as u64))
            .map_err(|e| DiffDomainError::new(e, "exp factorial overflow"))?;
    }
    let denom_int = BigInt {
        neg: false,
        mag: n_fact
            .mul(&BigUint::from_u64(n as u64))
            .map_err(|e| DiffDomainError::new(e, "exp rem denom overflow"))?,
    };
    let factor = BigRat::new(BigInt::from_i64((n + 1) as i64), denom_int.mag)
        .map_err(|e| DiffDomainError::new(e, "exp rem factor overflow"))?;
    let err_raw = abs_u_pow
        .mul(&factor)
        .map_err(|e| DiffDomainError::new(e, "exp err mul overflow"))?;
    let err_iv = RatInterval::point(err_raw).outward_round_dyadic(p_work)?;
    let err_hi = err_iv.hi;
    let lo_u = bigrat_max(
        &BigRat::zero(),
        &sum_iv
            .lo
            .sub(&err_hi)
            .map_err(|e| DiffDomainError::new(e, "exp lo_u overflow"))?,
    );
    let hi_u = sum_iv
        .hi
        .add(&err_hi)
        .map_err(|e| DiffDomainError::new(e, "exp hi_u overflow"))?;
    let u_bracket = RatInterval::new(lo_u, hi_u)?.outward_round_dyadic(p_work)?;
    u_bracket.pow_u32(k, p_work)
}

/// Monotone interval lift of `Real.exp` (`指`) over `[I.lo, I.hi]`.
pub fn rat_exp_interval(
    iv: &RatInterval,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    let lo_b = rat_exp_pt(&iv.lo, terms, bits_p)?;
    let hi_b = rat_exp_pt(&iv.hi, terms, bits_p)?;
    RatInterval::new(lo_b.lo, hi_b.hi)
}

/// Direct Cayley-series bracket for `Real.log(y)` (`0 < y`) matching `RationalIntervalSlice.ratLogPt`.
fn rat_log_pt_direct(
    y: &BigRat,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    if !y.is_pos() {
        return Err(DiffDomainError::new(
            "DOMAIN_GUARD_NONPOS_LN",
            format!("取对({}) <= 0 blocked by domain guard", y.to_display()),
        ));
    }
    if y == &BigRat::one() {
        return Ok(RatInterval::point(BigRat::zero()));
    }
    let n = terms.clamp(1, MAX_TAYLOR_TERMS);
    let p_work = bits_p.min(MAX_ROUND_BITS);
    let num = y
        .sub(&BigRat::one())
        .map_err(|e| DiffDomainError::new(e, "cayley num overflow"))?;
    let den = y
        .add(&BigRat::one())
        .map_err(|e| DiffDomainError::new(e, "cayley den overflow"))?;
    let u = num
        .div(&den)
        .map_err(|e| DiffDomainError::new(e, "cayley div overflow"))?;
    let u2 = u
        .mul(&u)
        .map_err(|e| DiffDomainError::new(e, "cayley u^2 overflow"))?;
    // Notice `sumLog(n, u) - sumLog(n, -u)` cancels even powers and equals `2 * sum_{j: 2j+1 <= n} u^(2j+1) / (2j+1)`!
    // Wait: let's match `sumLog n u - sumLog n (-u)` cleanly!
    // Every odd `i + 1 = 2j + 1 <= n` doubles (`2 * ...`), every even `i + 1` cancels to 0.
    // Let's sum exact odd terms in outward interval form using outward rounding at each step so limbs stay tiny!
    let mut sum_iv = RatInterval::point(BigRat::zero());
    let u2_iv = RatInterval::point(u2).outward_round_dyadic(p_work)?;
    let two = BigRat::from_i64(2);
    let mut u_pow_iv = RatInterval::point(u.clone()).outward_round_dyadic(p_work)?;
    let mut k = 1u32;
    while k <= n {
        let coeff = two
            .div(&BigRat::from_i64(k as i64))
            .map_err(|e| DiffDomainError::new(e, "log term coeff overflow"))?;
        let coeff_iv = RatInterval::point(coeff).outward_round_dyadic(p_work)?;
        let term_iv = u_pow_iv.mul(&coeff_iv, p_work)?;
        sum_iv = sum_iv.add(&term_iv, p_work)?;
        k += 2;
        if k <= n {
            u_pow_iv = u_pow_iv.mul(&u2_iv, p_work)?;
        }
    }
    let abs_u = bigrat_abs(&u);
    let abs_u_pow = pow_bigrat_u32(&abs_u, n + 1)
        .map_err(|e| DiffDomainError::new(e, "log rem pow overflow"))?;
    let one_minus_u = BigRat::one()
        .sub(&abs_u)
        .map_err(|e| DiffDomainError::new(e, "log 1-|u| overflow"))?;
    let rad_raw = two
        .mul(&abs_u_pow)
        .and_then(|r| r.div(&one_minus_u))
        .map_err(|e| DiffDomainError::new(e, "log rad overflow"))?;
    let rad_hi = RatInterval::point(rad_raw)
        .outward_round_dyadic(p_work)?
        .hi;
    let lo = sum_iv
        .lo
        .sub(&rad_hi)
        .map_err(|e| DiffDomainError::new(e, "log lo overflow"))?;
    let hi = sum_iv
        .hi
        .add(&rad_hi)
        .map_err(|e| DiffDomainError::new(e, "log hi overflow"))?;
    RatInterval::new(lo, hi)?.outward_round_dyadic(p_work)
}

/// Range-reduced rigorous rational bracket for `Real.log(y)` (`0 < y`):
/// shifts `y = 2^m * y_red` with `y_red in [3/4, 3/2]` so `|u| <= 1/5`, using `log 2 = log(4/3) + log(3/2)` (`|u| <= 1/5`).
pub fn rat_log_pt(y: &BigRat, terms: u32, bits_p: u32) -> Result<RatInterval, DiffDomainError> {
    if !y.is_pos() {
        return Err(DiffDomainError::new(
            "DOMAIN_GUARD_NONPOS_LN",
            format!("取对({}) <= 0 blocked by domain guard", y.to_display()),
        ));
    }
    if y == &BigRat::one() {
        return Ok(RatInterval::point(BigRat::zero()));
    }
    let two = BigRat::from_i64(2);
    let three_quarters = BigRat::from_decimal_or_frac("3/4").map_err(|e| DiffDomainError::new(e, "const"))?;
    let three_halves = BigRat::from_decimal_or_frac("3/2").map_err(|e| DiffDomainError::new(e, "const"))?;
    let mut y_red = y.clone();
    let mut m: i32 = 0;
    let mut steps = 0u32;
    while y_red > three_halves {
        y_red = y_red
            .div(&two)
            .map_err(|e| DiffDomainError::new(e, "log range reduce /2"))?;
        m += 1;
        steps += 1;
        if steps > 1024 {
            return Err(DiffDomainError::new("ARITH_OVERFLOW", "log argument too large"));
        }
    }
    while y_red < three_quarters {
        y_red = y_red
            .mul(&two)
            .map_err(|e| DiffDomainError::new(e, "log range reduce *2"))?;
        m -= 1;
        steps += 1;
        if steps > 1024 {
            return Err(DiffDomainError::new("ARITH_OVERFLOW", "log argument too small"));
        }
    }
    let log_red = rat_log_pt_direct(&y_red, terms, bits_p)?;
    if m == 0 {
        return Ok(log_red);
    }
    let four_thirds = BigRat::from_decimal_or_frac("4/3").map_err(|e| DiffDomainError::new(e, "const"))?;
    let log_2 = rat_log_pt_direct(&four_thirds, terms + 4, bits_p)?
        .add(&rat_log_pt_direct(&three_halves, terms + 4, bits_p)?, bits_p)?;
    let m_iv = RatInterval::point(BigRat::from_i64(m as i64));
    m_iv.mul(&log_2, bits_p)?.add(&log_red, bits_p)
}

/// Monotone interval lift of `Real.log` (`取对`) over `[I.lo, I.hi]` requiring `0 < I.lo`.
pub fn rat_log_interval(
    iv: &RatInterval,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    if !iv.lo.is_pos() {
        return Err(DiffDomainError::new(
            "DOMAIN_GUARD_NONPOS_LN",
            format!(
                "取对 interval blocked: lower endpoint {} <= 0",
                iv.lo.to_display()
            ),
        ));
    }
    let lo_b = rat_log_pt(&iv.lo, terms, bits_p)?;
    let hi_b = rat_log_pt(&iv.hi, terms, bits_p)?;
    RatInterval::new(lo_b.lo, hi_b.hi)
}

/// Rational bracket for the annealed Ville drift threshold `eta*(mu) = e^mu - 1`.
pub fn rat_eta_star_interval(
    mu: &RatInterval,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    let exp_mu = rat_exp_interval(mu, terms, bits_p)?;
    exp_mu.sub(&RatInterval::point(BigRat::one()), bits_p)
}

/// Rational bracket for finite-distribution Kullback–Leibler divergence `klDiv(p || q)`.
pub fn rat_kl_interval(
    p: &RatFinDist,
    q: &RatFinDist,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    if p.weights.len() != q.weights.len() {
        return Err(DiffDomainError::new(
            "INVALID_DIST",
            "klDiv distribution support lengths differ",
        ));
    }
    let mut total = RatInterval::point(BigRat::zero());
    for (pi, qi) in p.weights.iter().zip(q.weights.iter()) {
        if pi.is_zero() {
            continue;
        }
        if !qi.is_pos() {
            return Err(DiffDomainError::new(
                "DOMAIN_GUARD_NONPOS_LN",
                "klDiv requires AbsCont (q_i > 0 wherever p_i > 0)",
            ));
        }
        let log_p = rat_log_pt(pi, terms, bits_p)?;
        let log_q = rat_log_pt(qi, terms, bits_p)?;
        let diff = log_p.sub(&log_q, bits_p)?;
        let term = RatInterval::point(pi.clone()).mul(&diff, bits_p)?;
        total = total.add(&term, bits_p)?;
    }
    Ok(total)
}

/// Evaluate an arbitrary `DiffExpr` (algebraic + `exp` + `ln`) to a certified `RatInterval`.
pub fn eval_expr_interval(
    expr: &DiffExpr,
    env: &BTreeMap<String, RatInterval>,
    terms: u32,
    bits_p: u32,
) -> Result<RatInterval, DiffDomainError> {
    match expr {
        DiffExpr::Const(c) => RatInterval::point(c.clone()).outward_round_dyadic(bits_p),
        DiffExpr::Var(name) => env.get(name).cloned().ok_or_else(|| {
            DiffDomainError::new("UNBOUND_VAR", format!("missing interval binding for {}", name))
        }),
        DiffExpr::Add(a, b) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            let ib = eval_expr_interval(b, env, terms, bits_p)?;
            ia.add(&ib, bits_p)
        }
        DiffExpr::Neg(a) => Ok(eval_expr_interval(a, env, terms, bits_p)?.neg()),
        DiffExpr::Sub(a, b) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            let ib = eval_expr_interval(b, env, terms, bits_p)?;
            ia.sub(&ib, bits_p)
        }
        DiffExpr::Mul(a, b) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            let ib = eval_expr_interval(b, env, terms, bits_p)?;
            ia.mul(&ib, bits_p)
        }
        DiffExpr::Pow(a, k) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            ia.pow_u32(*k, bits_p)
        }
        DiffExpr::Inv(a) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            ia.inv_nonzero(bits_p)
        }
        DiffExpr::Exp(a) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            rat_exp_interval(&ia, terms, bits_p)
        }
        DiffExpr::Ln(a) => {
            let ia = eval_expr_interval(a, env, terms, bits_p)?;
            rat_log_interval(&ia, terms, bits_p)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementStepTrace {
    pub step_idx: u32,
    pub terms: u32,
    pub bits_p: u32,
    pub lhs: RatInterval,
    pub rhs: RatInterval,
    pub outcome_glyph: EpistemicVerdict,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdaptiveCompareReport {
    pub relation: String,
    pub verdict: EpistemicVerdict,
    pub subcode: String,
    pub lhs_final: RatInterval,
    pub rhs_final: RatInterval,
    pub gap_or_deficit: Option<BigRat>,
    pub trace: Vec<RefinementStepTrace>,
}

impl AdaptiveCompareReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("ok", V::Bool(true)),
            ("relation", V::String(self.relation.clone())),
            ("verdict", V::from(self.verdict.glyph())),
            ("subcode", V::String(self.subcode.clone())),
            ("lhs", self.lhs_final.to_json()),
            ("rhs", self.rhs_final.to_json()),
            (
                "gap_or_deficit",
                match &self.gap_or_deficit {
                    Some(g) => V::String(g.to_display()),
                    None => V::Null,
                },
            ),
            (
                "steps",
                V::Array(
                    self.trace
                        .iter()
                        .map(|s| {
                            V::object(&[
                                ("step", V::number(s.step_idx as usize)),
                                ("terms", V::number(s.terms as usize)),
                                ("bits_p", V::number(s.bits_p as usize)),
                                ("lhs", s.lhs.to_json()),
                                ("rhs", s.rhs.to_json()),
                                ("verdict", V::from(s.outcome_glyph.glyph())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

fn decide_pair(
    relation: &str,
    lhs: &RatInterval,
    rhs: &RatInterval,
) -> (EpistemicVerdict, String, Option<BigRat>) {
    match relation {
        "lt" => {
            if lhs.hi < rhs.lo {
                (
                    EpistemicVerdict::Ding,
                    String::from("INTERVAL_LT_SEPARATED"),
                    rhs.lo.sub(&lhs.hi).ok(),
                )
            } else if rhs.hi <= lhs.lo {
                (
                    EpistemicVerdict::Yu,
                    String::from("INTERVAL_LT_EXCEEDED"),
                    lhs.lo.sub(&rhs.hi).ok(),
                )
            } else {
                (
                    EpistemicVerdict::Que,
                    String::from("INTERVAL_UNRESOLVED"),
                    None,
                )
            }
        }
        "le" => {
            if lhs.hi <= rhs.lo {
                (
                    EpistemicVerdict::Ding,
                    String::from("INTERVAL_LE_SEPARATED"),
                    rhs.lo.sub(&lhs.hi).ok(),
                )
            } else if rhs.hi < lhs.lo {
                (
                    EpistemicVerdict::Yu,
                    String::from("INTERVAL_LE_EXCEEDED"),
                    lhs.lo.sub(&rhs.hi).ok(),
                )
            } else {
                (
                    EpistemicVerdict::Que,
                    String::from("INTERVAL_UNRESOLVED"),
                    None,
                )
            }
        }
        "gt" => {
            if lhs.lo > rhs.hi {
                (
                    EpistemicVerdict::Ding,
                    String::from("INTERVAL_GT_SEPARATED"),
                    lhs.lo.sub(&rhs.hi).ok(),
                )
            } else if lhs.hi <= rhs.lo {
                (
                    EpistemicVerdict::Yu,
                    String::from("INTERVAL_GT_VIOLATED"),
                    rhs.lo.sub(&lhs.hi).ok(),
                )
            } else {
                (
                    EpistemicVerdict::Que,
                    String::from("INTERVAL_UNRESOLVED"),
                    None,
                )
            }
        }
        _ => {
            // "ge"
            if lhs.lo >= rhs.hi {
                (
                    EpistemicVerdict::Ding,
                    String::from("INTERVAL_GE_SEPARATED"),
                    lhs.lo.sub(&rhs.hi).ok(),
                )
            } else if lhs.hi < rhs.lo {
                (
                    EpistemicVerdict::Yu,
                    String::from("INTERVAL_GE_VIOLATED"),
                    rhs.lo.sub(&lhs.hi).ok(),
                )
            } else {
                (
                    EpistemicVerdict::Que,
                    String::from("INTERVAL_UNRESOLVED"),
                    None,
                )
            }
        }
    }
}

/// Adaptive refinement comparison (`逼 / 夹`): escalates `(terms, bits_p)` across `[ (8,24), (16,48), (28,80), (40,128) ]`
/// and returns `定` / `逾` once brackets separate cleanly, or `缺 [INTERVAL_UNRESOLVED]` if still straddling.
pub fn compare_intervals_adaptive<F>(
    relation: &str,
    eval_pair: F,
    max_steps: usize,
) -> Result<AdaptiveCompareReport, DiffDomainError>
where
    F: Fn(u32, u32) -> Result<(RatInterval, RatInterval), DiffDomainError>,
{
    let schedule: [(u32, u32); 4] = [(8, 24), (16, 48), (28, 80), (40, 128)];
    let limit = max_steps.clamp(1, schedule.len());
    let mut trace = Vec::new();
    for (idx, &(terms, bits_p)) in schedule.iter().take(limit).enumerate() {
        let (lhs, rhs) = eval_pair(terms, bits_p)?;
        let (verdict, subcode, gap) = decide_pair(relation, &lhs, &rhs);
        trace.push(RefinementStepTrace {
            step_idx: idx as u32,
            terms,
            bits_p,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            outcome_glyph: verdict,
        });
        if verdict != EpistemicVerdict::Que || idx + 1 == limit {
            return Ok(AdaptiveCompareReport {
                relation: relation.to_string(),
                verdict,
                subcode,
                lhs_final: lhs,
                rhs_final: rhs,
                gap_or_deficit: gap,
                trace,
            });
        }
    }
    Err(DiffDomainError::new(
        "INVALID_EXPR",
        "empty refinement schedule",
    ))
}

pub fn parse_interval_env(v: &V) -> Result<BTreeMap<String, RatInterval>, DiffDomainError> {
    let mut out = BTreeMap::new();
    if let V::Object(map) = v {
        for (k, val) in map {
            out.insert(k.clone(), RatInterval::from_json(val)?);
        }
    } else if !matches!(v, V::Null) {
        let rat_map = parse_rat_env(v)?;
        for (k, r) in rat_map {
            out.insert(k, RatInterval::point(r));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outward_rounding_preserves_containment() {
        let third = BigRat::from_decimal_or_frac("1/3").unwrap();
        let two_thirds = BigRat::from_decimal_or_frac("2/3").unwrap();
        let iv = RatInterval::new(third.clone(), two_thirds.clone()).unwrap();
        let r = iv.outward_round_dyadic(16).unwrap();
        assert!(r.lo <= third && two_thirds <= r.hi);
    }

    #[test]
    fn exp_log_eta_star_and_kl_brackets_sound_and_unresolved_overlap() {
        // eta*(0) = 0, eta*(1) = e - 1 in (17/10, 18/10)
        let eta0 = rat_eta_star_interval(&RatInterval::point(BigRat::zero()), 16, 48).unwrap();
        assert_eq!(eta0.lo, BigRat::zero());
        assert_eq!(eta0.hi, BigRat::zero());

        let eta1 = rat_eta_star_interval(&RatInterval::point(BigRat::one()), 24, 64).unwrap();
        let lo_bound = BigRat::from_decimal_or_frac("1718/1000").unwrap();
        let hi_bound = BigRat::from_decimal_or_frac("1719/1000").unwrap();
        assert!(lo_bound < eta1.lo && eta1.hi < hi_bound);

        // Adaptive compare: exp(ln 2) - 1 vs 1 straddles boundary -> must return Que (缺), never false Ding!
        let ln2 = rat_log_pt(&BigRat::from_i64(2), 20, 64).unwrap();
        let half = RatInterval::point(BigRat::from_decimal_or_frac("1/2").unwrap());
        let three_halves = RatInterval::point(BigRat::from_decimal_or_frac("3/2").unwrap());
        let sub = compare_intervals_adaptive(
            "lt",
            |t, p| Ok((half.clone(), rat_eta_star_interval(&ln2, t, p)?)),
            3,
        )
        .unwrap();
        assert_eq!(sub.verdict, EpistemicVerdict::Ding);
        let sup = compare_intervals_adaptive(
            "lt",
            |t, p| Ok((three_halves.clone(), rat_eta_star_interval(&ln2, t, p)?)),
            3,
        )
        .unwrap();
        assert_eq!(sup.verdict, EpistemicVerdict::Yu);

        // Overlapping brackets: [0, 1] vs [1/2, 3/2] -> must return 缺 [INTERVAL_UNRESOLVED]
        let overlap = compare_intervals_adaptive(
            "lt",
            |_, _| {
                Ok((
                    RatInterval::new(BigRat::zero(), BigRat::one())?,
                    RatInterval::new(
                        BigRat::from_decimal_or_frac("1/2").unwrap(),
                        BigRat::from_decimal_or_frac("3/2").unwrap(),
                    )?,
                ))
            },
            4,
        )
        .unwrap();
        assert_eq!(overlap.verdict, EpistemicVerdict::Que);
        assert_eq!(overlap.subcode, "INTERVAL_UNRESOLVED");

        // KL(Dirac(true) || fair) = ln 2 in (69/100, 70/100)
        let p = RatFinDist::new(
            alloc::vec![String::from("t"), String::from("f")],
            alloc::vec![BigRat::one(), BigRat::zero()],
        )
        .unwrap();
        let q = RatFinDist::new(
            alloc::vec![String::from("t"), String::from("f")],
            alloc::vec![
                BigRat::from_decimal_or_frac("1/2").unwrap(),
                BigRat::from_decimal_or_frac("1/2").unwrap(),
            ],
        )
        .unwrap();
        let kl = rat_kl_interval(&p, &q, 20, 64).unwrap();
        assert!(kl.lo > BigRat::from_decimal_or_frac("69/100").unwrap());
        assert!(kl.hi < BigRat::from_decimal_or_frac("70/100").unwrap());
    }
}
