//! Public query / candidate / outcome / verdict types and overflow-free
//! arbitrary-precision decimal arithmetic helpers (`#![no_std]`, zero floats).

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::counterexample::{NonCommutingGeneratorsWitness, PrefixSplitMonitorFailureWitness};
use crate::grammar_runtime::{json_escape, json_key, ExactRat, GradableVerdict, ThresholdBand};

// ============================================================================
// 1. Public Query / Candidate / Outcome / Verdict types
// ============================================================================

/// Exact refutation query submitted to an untrusted [`CounterexampleOracle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleQuery {
    /// Find two observations `(x, vx)` and `(y, vy)` with `x <= y` and
    /// `rank(vx) > rank(vy)` (both non-`Wei`), optionally inside `[min_state, max_state]`.
    MonotoneScaleContradiction {
        min_state: Option<ExactRat>,
        max_state: Option<ExactRat>,
    },
    /// Find an unchanged state `s` that evaluates to `Ding` under `from_band`
    /// and degrades to `Que` or `Bei` under `to_band` across `from_step < to_step`.
    ThresholdDriftInvalidation {
        from_band: ThresholdBand,
        to_band: ThresholdBand,
    },
    /// Find an initial reserve `initial_reserve > floor` and step count
    /// `1 <= steps <= max_steps` such that
    /// `initial_reserve - steps * cost_per_step < floor` with `cost_per_step > 0`.
    LinearMarginExhaustion {
        floor: ExactRat,
        cost_per_step: ExactRat,
        max_steps: u64,
    },
    /// Find finite `(n, f, g, obs)` with `2 <= n <= max_n` where `f` conserves
    /// non-constant `obs`, `f ∘ g ≠ g ∘ f`, `g` breaks `obs`, and `obs` separates
    /// `f(g(x))` from `g(f(x))`.
    NonCommutingActionSplit { max_n: usize },
    /// Find a finite trace pair `(t1, t2)` sharing a non-empty prefix with
    /// `safe(t1) = true` and `safe(t2) = false` within `max_trace_len`/`max_alpha`.
    PrefixSplitTrace {
        max_trace_len: usize,
        max_alpha: usize,
    },
}

impl OracleQuery {
    /// Canonical lowercase slug for this query family.
    pub fn as_slug(&self) -> &'static str {
        match self {
            Self::MonotoneScaleContradiction { .. } => "monotone-scale-contradiction",
            Self::ThresholdDriftInvalidation { .. } => "threshold-drift-invalidation",
            Self::LinearMarginExhaustion { .. } => "linear-margin-exhaustion",
            Self::NonCommutingActionSplit { .. } => "non-commuting-action-split",
            Self::PrefixSplitTrace { .. } => "prefix-split-trace",
        }
    }
}

/// Explicitly untrusted witness candidate proposed by an oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleCandidate {
    /// Proposed counterexample for [`OracleQuery::MonotoneScaleContradiction`].
    MonotoneScaleContradiction {
        step_index: usize,
        x: ExactRat,
        x_verdict: GradableVerdict,
        y: ExactRat,
        y_verdict: GradableVerdict,
    },
    /// Proposed counterexample for [`OracleQuery::ThresholdDriftInvalidation`].
    ThresholdDriftInvalidation {
        state: ExactRat,
        from_step: usize,
        to_step: usize,
        from_verdict: GradableVerdict,
        to_verdict: GradableVerdict,
    },
    /// Proposed counterexample for [`OracleQuery::LinearMarginExhaustion`].
    LinearMarginExhaustion {
        initial_reserve: ExactRat,
        cost_per_step: ExactRat,
        steps: u64,
        /// Optional oracle-claimed final reserve; independently recomputed and checked.
        claimed_final_reserve: Option<ExactRat>,
    },
    /// Proposed counterexample for [`OracleQuery::NonCommutingActionSplit`].
    NonCommutingActionSplit(NonCommutingGeneratorsWitness),
    /// Proposed counterexample for [`OracleQuery::PrefixSplitTrace`].
    PrefixSplitTrace(PrefixSplitMonitorFailureWitness),
    /// Syntactically invalid payload produced by an external/JSON oracle.
    InvalidPayload { reason: String },
}

/// Result returned by an untrusted oracle search.
///
/// There is intentionally **no `Proved` variant**: bounded or heuristic search
/// can only propose a candidate for independent kernel certification, report
/// exhaustion (`未`), or report budget exhaustion (`未`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleOutcome {
    Candidate(OracleCandidate),
    Exhausted { searched_note: String },
    BudgetExceeded { reason: String },
}

/// Trait implemented by untrusted counterexample search engines.
pub trait CounterexampleOracle {
    /// Human-readable oracle identifier (for provenance/reporting only).
    fn oracle_name(&self) -> &'static str;

    /// Search for a counterexample to `query`. Must never claim proof.
    fn search(&mut self, query: &OracleQuery) -> OracleOutcome;
}

/// Final certified epistemic verdict produced by the tiny checked certifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertifiedVerdict {
    /// Refutation independently validated AND kernel-checked pure-`理`
    /// (`wall_bits == 0 && dual_edition_verified == true`).
    BeiCertified {
        family: String,
        summary: String,
        witness_gwen: String,
        face_hex: String,
        root_hex: String,
        dual_edition_verified: bool,
        wall_bits: u8,
    },
    /// Untrusted oracle candidate failed independent validation or kernel check.
    CandidateRejected { reason: String },
    /// Oracle exhausted its domain/budget without producing a candidate (`未`).
    WeiUnresolved { reason: String },
}

impl CertifiedVerdict {
    /// Epistemic 4-state verdict label (`BEI`, `QUE`, or `WEI`).
    pub fn verdict_code(&self) -> &'static str {
        match self {
            Self::BeiCertified { .. } => "BEI",
            Self::CandidateRejected { .. } => "REJECTED",
            Self::WeiUnresolved { .. } => "WEI",
        }
    }

    /// Classical Chinese epistemic verdict label (`悖` / `拒` / `未`).
    pub fn verdict_zh(&self) -> &'static str {
        match self {
            Self::BeiCertified { .. } => "悖",
            Self::CandidateRejected { .. } => "拒",
            Self::WeiUnresolved { .. } => "未",
        }
    }

    /// Deterministic zero-float JSON (`"wen-oracle-verdict/v1"`).
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        let mut first = true;
        out.push('{');
        json_key(&mut out, &mut first, "schema");
        json_escape(&mut out, "wen-oracle-verdict/v1");
        json_key(&mut out, &mut first, "status");
        json_escape(&mut out, self.verdict_code());
        json_key(&mut out, &mut first, "status_zh");
        json_escape(&mut out, self.verdict_zh());
        match self {
            Self::BeiCertified {
                family,
                summary,
                witness_gwen,
                face_hex,
                root_hex,
                dual_edition_verified,
                wall_bits,
            } => {
                json_key(&mut out, &mut first, "family");
                json_escape(&mut out, family);
                json_key(&mut out, &mut first, "summary");
                json_escape(&mut out, summary);
                json_key(&mut out, &mut first, "face_hex");
                json_escape(&mut out, face_hex);
                json_key(&mut out, &mut first, "root_hex");
                json_escape(&mut out, root_hex);
                json_key(&mut out, &mut first, "dual_edition_verified");
                out.push_str(if *dual_edition_verified {
                    "true"
                } else {
                    "false"
                });
                json_key(&mut out, &mut first, "wall_bits");
                out.push_str(&format!("{wall_bits}"));
                json_key(&mut out, &mut first, "witness_gwen");
                json_escape(&mut out, witness_gwen);
            }
            Self::CandidateRejected { reason } | Self::WeiUnresolved { reason } => {
                json_key(&mut out, &mut first, "reason");
                json_escape(&mut out, reason);
            }
        }
        out.push('}');
        out
    }
}

// ============================================================================
// 2. Overflow-free exact decimal big-integer & rational helpers (`no_std`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BigNat {
    /// Little-endian base-10 digits (0..=9), minimal (single `[0]` for zero).
    digits_le: Vec<u8>,
}

impl BigNat {
    pub(super) fn zero() -> Self {
        Self { digits_le: vec![0] }
    }

    pub(super) fn one() -> Self {
        Self { digits_le: vec![1] }
    }

    pub(super) fn from_u128(mut n: u128) -> Self {
        if n == 0 {
            return Self::zero();
        }
        let mut digits_le = Vec::new();
        while n > 0 {
            digits_le.push((n % 10) as u8);
            n /= 10;
        }
        Self { digits_le }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.digits_le.len() == 1 && self.digits_le[0] == 0
    }

    pub(super) fn trim(&mut self) {
        while self.digits_le.len() > 1 && *self.digits_le.last().unwrap() == 0 {
            self.digits_le.pop();
        }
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

    pub(super) fn mul_mag(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.digits_le.len() + other.digits_le.len()];
        for (i, &a) in self.digits_le.iter().enumerate() {
            let mut carry = 0u32;
            for (j, &b) in other.digits_le.iter().enumerate() {
                let v = out[i + j] + (a as u32) * (b as u32) + carry;
                out[i + j] = v % 10;
                carry = v / 10;
            }
            out[i + other.digits_le.len()] += carry;
        }
        let digits_le = out.into_iter().map(|v| v as u8).collect();
        let mut res = Self { digits_le };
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
pub(super) struct BigInt {
    neg: bool,
    mag: BigNat,
}

impl BigInt {
    pub(super) fn from_i128(n: i128) -> Self {
        if n < 0 {
            Self {
                neg: true,
                mag: BigNat::from_u128(n.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: BigNat::from_u128(n as u128),
            }
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.neg == other.neg {
            Self {
                neg: self.neg,
                mag: self.mag.add_mag(&other.mag),
            }
        } else {
            match self.mag.cmp_mag(&other.mag) {
                Ordering::Equal => Self {
                    neg: false,
                    mag: BigNat::zero(),
                },
                Ordering::Greater => Self {
                    neg: self.neg,
                    mag: self.mag.sub_mag(&other.mag),
                },
                Ordering::Less => Self {
                    neg: other.neg,
                    mag: other.mag.sub_mag(&self.mag),
                },
            }
        }
    }

    pub(super) fn neg(&self) -> Self {
        if self.is_zero() {
            self.clone()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(super) fn mul_nat(&self, rhs: &BigNat) -> Self {
        let mag = self.mag.mul_mag(rhs);
        let neg = self.neg && !mag.is_zero();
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

    pub(super) fn sub_nonneg(&self, other: &Self) -> BigNat {
        let diff = self.sub(other);
        debug_assert!(!diff.neg || diff.is_zero());
        diff.mag
    }

    pub(super) fn to_signed_string(&self) -> String {
        if self.neg && !self.is_zero() {
            format!("-{}", self.mag.to_be_string())
        } else {
            self.mag.to_be_string()
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BigRat {
    num: BigInt,
    den: BigNat,
}

impl BigRat {
    pub(super) fn from_exact(r: ExactRat) -> Self {
        Self {
            num: BigInt::from_i128(r.num()),
            den: BigNat::from_u128(r.den() as u128),
        }
    }

    pub(super) fn mul_u64(&self, k: u64) -> Self {
        Self {
            num: self.num.mul_nat(&BigNat::from_u128(k as u128)),
            den: self.den.clone(),
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        let lhs = self.num.mul_nat(&other.den);
        let rhs = other.num.mul_nat(&self.den);
        Self {
            num: lhs.sub(&rhs),
            den: self.den.mul_mag(&other.den),
        }
    }

    pub(super) fn cmp_val(&self, other: &Self) -> Ordering {
        let lhs = self.num.mul_nat(&other.den);
        let rhs = other.num.mul_nat(&self.den);
        lhs.cmp_val(&rhs)
    }

    pub(super) fn is_pos(&self) -> bool {
        !self.num.neg && !self.num.is_zero()
    }

    pub(super) fn to_compact_string(&self) -> String {
        if self.den == BigNat::one() || self.num.is_zero() {
            self.num.to_signed_string()
        } else {
            format!("{}/{}", self.num.to_signed_string(), self.den.to_be_string())
        }
    }
}

/// Scale `floor`, `initial`, `final_val`, and `total_cost` over a common positive
/// denominator with shift `min_val = final_val` so that:
/// - `final_s = 0` (shifted)
/// - `final_s < floor_s < initial_s`
/// - `total_cost_s = initial_s - final_s > 0`
/// - `final_s + total_cost_s == initial_s` holds digit-by-digit at equal width!
pub(super) struct ScaledMargin {
    pub(super) common_den: String,
    pub(super) offset: String,
    pub(super) zero_be: Vec<u8>,
    pub(super) floor_be: Vec<u8>,
    pub(super) initial_be: Vec<u8>,
    pub(super) final_be: Vec<u8>,
    pub(super) total_cost_be: Vec<u8>,
}

pub(super) fn scale_margin_witness(
    floor: &BigRat,
    initial: &BigRat,
    final_val: &BigRat,
    total_cost: &BigRat,
) -> ScaledMargin {
    // Common denominator = floor.den * initial.den * final_val.den * total_cost.den
    // (exact integer scaling; deduplicated by equal BigNat factors).
    let raw_dens = [&floor.den, &initial.den, &final_val.den, &total_cost.den];
    let mut unique_dens: Vec<&BigNat> = Vec::new();
    for d in raw_dens {
        if !unique_dens.iter().any(|u| *u == d) {
            unique_dens.push(d);
        }
    }
    let mut common_den = BigNat::one();
    for d in &unique_dens {
        common_den = common_den.mul_mag(d);
    }
    let scale = |r: &BigRat| -> BigInt {
        let mut val = r.num.clone();
        let mut skipped = false;
        for d in &unique_dens {
            if !skipped && *d == &r.den {
                skipped = true;
                continue;
            }
            val = val.mul_nat(d);
        }
        val
    };
    let floor_i = scale(floor);
    let init_i = scale(initial);
    let final_i = scale(final_val);
    let total_i = scale(total_cost);

    // Shift positions by `final_i` (guaranteed < floor_i < init_i).
    // Keep `total_i` unshifted so `final_s + total_i == init_i` holds verbatim!
    let final_s = final_i.sub_nonneg(&final_i);
    let floor_s = floor_i.sub_nonneg(&final_i);
    let init_s = init_i.sub_nonneg(&final_i);
    let total_s = total_i.mag;
    let zero_s = BigNat::zero();

    let width = [
        final_s.digits_le.len(),
        floor_s.digits_le.len(),
        init_s.digits_le.len(),
        total_s.digits_le.len(),
    ]
    .into_iter()
    .max()
    .unwrap_or(1)
    .max(1);

    ScaledMargin {
        common_den: common_den.to_be_string(),
        offset: final_i.to_signed_string(),
        zero_be: zero_s.to_padded_be_digits(width),
        floor_be: floor_s.to_padded_be_digits(width),
        initial_be: init_s.to_padded_be_digits(width),
        final_be: final_s.to_padded_be_digits(width),
        total_cost_be: total_s.to_padded_be_digits(width),
    }
}

pub(super) fn digits_to_gwen_expr(digits: &[u8]) -> String {
    let mut expr = String::from("位终");
    for &d in digits.iter().rev() {
        expr = format!("(位接 {d} {expr})");
    }
    expr
}

pub(super) fn be_digits_to_le_gwen_expr(be_digits: &[u8]) -> String {
    let mut expr = String::from("位终");
    for &d in be_digits {
        expr = format!("(位接 {d} {expr})");
    }
    expr
}

