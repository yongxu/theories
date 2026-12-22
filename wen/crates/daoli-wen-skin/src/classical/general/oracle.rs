//! Untrusted counterexample oracle interface and tiny pure-`理` certifier.
//!
//! Architecture: **Untrusted Search + Tiny Checked Certificate**.
//!
//! Any external search engine (e.g., `daoli-smt` `QF_LRA` + `CDCL(T)` + `EUF`,
//! bounded exhaustive search, or an AI/human-proposed JSON payload) implements
//! [`CounterexampleOracle`]. Crucially, [`OracleOutcome`] has **no `Proved`
//! variant**: an oracle can only propose an untrusted [`OracleCandidate`],
//! report bounded exhaustion, or hit a resource budget.
//!
//! [`certify_oracle_candidate`] never trusts the oracle:
//! 1. It independently validates every arithmetic, ordering, step-relation,
//!    and safety-table requirement of the exact [`OracleQuery`] predicate
//!    using overflow-free exact rational arithmetic (zero floats).
//! 2. It emits a genuinely non-vacuous pure-`理` `.gwen` witness document
//!    encoding the actual scaled digit coordinates (`DwDigits` + 4-state
//!    `DwVerdict`, reusing `grammar_runtime::emit_drift_witness_gwen` and
//!    `counterexample::emit_gwen` directly whenever applicable — zero dummy
//!    boolean placeholders and zero `立据` axioms).
//! 3. It compiles the witness through [`GeneralSession::with_bootstrap`] and
//!    returns [`CertifiedVerdict::BeiCertified`] **only** when
//!    `wall_bits == 0 && dual_edition_verified`.
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, zero floating-point
//! arithmetic, no external crates.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use super::counterexample::{
    emit_gwen, search_with_stats, CounterexampleFamily, NonCommutingGeneratorsWitness,
    PrefixSplitMonitorFailureWitness, SearchBounds, WitnessPayload,
};
use super::elab_bridge::GeneralSession;
use super::grammar_runtime::{
    emit_drift_witness_gwen, DriftFinding, ExactRat, GradableVerdict, ThresholdBand,
};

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
struct BigNat {
    /// Little-endian base-10 digits (0..=9), minimal (single `[0]` for zero).
    digits_le: Vec<u8>,
}

impl BigNat {
    fn zero() -> Self {
        Self { digits_le: vec![0] }
    }

    fn one() -> Self {
        Self { digits_le: vec![1] }
    }

    fn from_u128(mut n: u128) -> Self {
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

    fn is_zero(&self) -> bool {
        self.digits_le.len() == 1 && self.digits_le[0] == 0
    }

    fn trim(&mut self) {
        while self.digits_le.len() > 1 && *self.digits_le.last().unwrap() == 0 {
            self.digits_le.pop();
        }
    }

    fn cmp_mag(&self, other: &Self) -> Ordering {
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

    fn add_mag(&self, other: &Self) -> Self {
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

    fn sub_mag(&self, other: &Self) -> Self {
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

    fn mul_mag(&self, other: &Self) -> Self {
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

    fn to_be_string(&self) -> String {
        let mut s = String::with_capacity(self.digits_le.len());
        for &d in self.digits_le.iter().rev() {
            s.push((b'0' + d) as char);
        }
        s
    }

    fn to_padded_be_digits(&self, width: usize) -> Vec<u8> {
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
struct BigInt {
    neg: bool,
    mag: BigNat,
}

impl BigInt {
    fn from_i128(n: i128) -> Self {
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

    fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    fn add(&self, other: &Self) -> Self {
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

    fn neg(&self) -> Self {
        if self.is_zero() {
            self.clone()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul_nat(&self, rhs: &BigNat) -> Self {
        let mag = self.mag.mul_mag(rhs);
        let neg = self.neg && !mag.is_zero();
        Self { neg, mag }
    }

    fn cmp_val(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp_mag(&other.mag),
            (true, true) => other.mag.cmp_mag(&self.mag),
        }
    }

    fn sub_nonneg(&self, other: &Self) -> BigNat {
        let diff = self.sub(other);
        debug_assert!(!diff.neg || diff.is_zero());
        diff.mag
    }

    fn to_signed_string(&self) -> String {
        if self.neg && !self.is_zero() {
            format!("-{}", self.mag.to_be_string())
        } else {
            self.mag.to_be_string()
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigRat {
    num: BigInt,
    den: BigNat,
}

impl BigRat {
    fn from_exact(r: ExactRat) -> Self {
        Self {
            num: BigInt::from_i128(r.num()),
            den: BigNat::from_u128(r.den() as u128),
        }
    }

    fn mul_u64(&self, k: u64) -> Self {
        Self {
            num: self.num.mul_nat(&BigNat::from_u128(k as u128)),
            den: self.den.clone(),
        }
    }

    fn sub(&self, other: &Self) -> Self {
        let lhs = self.num.mul_nat(&other.den);
        let rhs = other.num.mul_nat(&self.den);
        Self {
            num: lhs.sub(&rhs),
            den: self.den.mul_mag(&other.den),
        }
    }

    fn cmp_val(&self, other: &Self) -> Ordering {
        let lhs = self.num.mul_nat(&other.den);
        let rhs = other.num.mul_nat(&self.den);
        lhs.cmp_val(&rhs)
    }

    fn is_pos(&self) -> bool {
        !self.num.neg && !self.num.is_zero()
    }

    fn to_compact_string(&self) -> String {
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
struct ScaledMargin {
    common_den: String,
    offset: String,
    zero_be: Vec<u8>,
    floor_be: Vec<u8>,
    initial_be: Vec<u8>,
    final_be: Vec<u8>,
    total_cost_be: Vec<u8>,
}

fn scale_margin_witness(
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

fn digits_to_gwen_expr(digits: &[u8]) -> String {
    let mut expr = String::from("位终");
    for &d in digits.iter().rev() {
        expr = format!("(位接 {d} {expr})");
    }
    expr
}

fn be_digits_to_le_gwen_expr(be_digits: &[u8]) -> String {
    let mut expr = String::from("位终");
    for &d in be_digits {
        expr = format!("(位接 {d} {expr})");
    }
    expr
}

// ============================================================================
// 3. Non-vacuous pure-`理` `.gwen` witness emitters
// ============================================================================

/// Shared `DwOrd` / `DwVerdict` / `DwDigits` header matching `grammar_runtime`.
const DW_HEADER: &str = "\
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
定读 = 先于 ∧。
定读 ∧ 先于 ∨。
定读 ∧ 右结合。
定读 ∨ 右结合。
定读 = 不结合。

立型 序判|DwOrd 归 序判归|DwOrd.rec : Type 0
  | 构 序小|DwOrd.lt : 序判
  | 构 序等|DwOrd.eq : 序判
  | 构 序大|DwOrd.gt : 序判。

立型 度判|DwVerdict 归 度判归|DwVerdict.rec : Type 0
  | 构 定|DwVerdict.ding : 度判
  | 构 悖|DwVerdict.bei : 度判
  | 构 缺|DwVerdict.que : 度判
  | 构 未|DwVerdict.wei : 度判。

立型 数位|DwDigits 归 数位归|DwDigits.rec : Type 0
  | 构 位终|DwDigits.nil : 数位
  | 构 位接|DwDigits.cons (d : 数) (rest : 数位) : 数位。

定义 数比|dw_cmp_nat (a : 数) (b : 数) : 序判 :=
  析 (数逾然 a b) 归 (λ (_ : 然否) => 序判) {
    | 真然 () =>
      析 (数逾然 b a) 归 (λ (_ : 然否) => 序判) {
        | 真然 () => 序等
        | 假然 () => 序小
      }
    | 假然 () => 序大
  }。

定义 位比|dw_cmp_digits (a : 数位) : 数位 → 序判 :=
  析 a 归 (λ (_ : 数位) => 数位 → 序判) {
    | 位终 () => λ (_b : 数位) => 序等
    | 位接 (da _ra ih) => λ (b : 数位) =>
      析 b 归 (λ (_ : 数位) => 序判) {
        | 位终 () => 序大
        | 位接 (db rb _ihb) =>
          析 (数比 da db) 归 (λ (_ : 序判) => 序判) {
            | 序小 () => 序小
            | 序大 () => 序大
            | 序等 () => ih rb
          }
      }
  }。

定义 减十|dw_sub10 (n : 数) : 数 :=
  数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 (数前 n)))))))))。

定义 进一然|dw_ge10 (n : 数) : 然否 := 数逾然 10 n。

定义 位加|dw_add_le (a : 数位) : 数位 → 数 → 数位 :=
  析 a 归 (λ (_ : 数位) => 数位 → 数 → 数位) {
    | 位终 () => λ (b : 数位) (c : 数) =>
      析 b 归 (λ (_ : 数位) => 数位) {
        | 位终 () =>
          析 (数判同 c 0) 归 (λ (_ : 然否) => 数位) {
            | 真然 () => 位终
            | 假然 () => 位接 c 位终
          }
        | 位接 (db rb _ihb) => 位接 (数加 db c) rb
      }
    | 位接 (da _ra ih) => λ (b : 数位) (c : 数) =>
      析 b 归 (λ (_ : 数位) => 数位) {
        | 位终 () => 位接 (数加 da c) _ra
        | 位接 (db rb _ihb) =>
          析 (进一然 (数加 (数加 da db) c)) 归 (λ (_ : 然否) => 数位) {
            | 真然 () => 位接 (减十 (数加 (数加 da db) c)) (ih rb 1)
            | 假然 () => 位接 (数加 (数加 da db) c) (ih rb 0)
          }
      }
  }。

定义 判度|dw_eval_band (lo : 数位) (hi : 数位) (x : 数位) : 度判 :=
  析 (位比 hi x) 归 (λ (_ : 序判) => 度判) {
    | 序小 () => 定
    | 序等 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
    | 序大 () =>
      析 (位比 x lo) 归 (λ (_ : 序判) => 度判) {
        | 序小 () => 悖
        | 序等 () => 缺
        | 序大 () => 缺
      }
  }。

定义 判等然|dw_verdict_eq (a : 度判) (b : 度判) : 然否 :=
  析 a 归 (λ (_ : 度判) => 然否) {
    | 定 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 真然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 假然 }
    | 悖 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 真然 | 缺 () => 假然 | 未 () => 假然 }
    | 缺 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 真然 | 未 () => 假然 }
    | 未 () => 析 b 归 (λ (_ : 度判) => 然否) { | 定 () => 假然 | 悖 () => 假然 | 缺 () => 假然 | 未 () => 真然 }
  }。

律曰 判等自真|dw_verdict_eq_self (a : 度判) : 判等然 a a = 真然
  证 :=
    析 a 归 (λ (x : 度判) => 判等然 x x = 真然) {
      | 定 () => 同反 真然
      | 悖 () => 同反 真然
      | 缺 () => 同反 真然
      | 未 () => 同反 真然
    }。

律曰 判态异|dw_verdict_ne (a : 度判) (b : 度判) (h : 判等然 a b = 假然) : ¬ (a = b)
  证 :=
    λ (heq : a = b) =>
      真异假
        ((@ 同传 1) 然否 真然 (判等然 a b) 假然
          ((@ 同对 1) 然否 (判等然 a b) 真然
            (同延(λ (y : 度判) => 判等然 a y = 真然, heq, 判等自真 a)))
          h)。

";

fn emit_linear_margin_gwen(
    floor: &ExactRat,
    initial: &ExactRat,
    cost_per_step: &ExactRat,
    steps: u64,
    total_cost: &BigRat,
    final_val: &BigRat,
) -> String {
    let sc = scale_margin_witness(
        &BigRat::from_exact(*floor),
        &BigRat::from_exact(*initial),
        final_val,
        total_cost,
    );
    let zero_e = digits_to_gwen_expr(&sc.zero_be);
    let floor_e = digits_to_gwen_expr(&sc.floor_be);
    let init_e = digits_to_gwen_expr(&sc.initial_be);
    let final_e = digits_to_gwen_expr(&sc.final_be);
    let total_e = digits_to_gwen_expr(&sc.total_cost_be);

    let init_le_e = be_digits_to_le_gwen_expr(&sc.initial_be);
    let final_le_e = be_digits_to_le_gwen_expr(&sc.final_be);
    let total_le_e = be_digits_to_le_gwen_expr(&sc.total_cost_be);

    format!(
        "篇 ORACLE-LINEAR-MARGIN 「线性余量竭尽见证」 「LinearMarginExhaustionWitness」。\n\n\
         // 由 daoli_wen_skin::classical::general::oracle 验证生成（纯「理」壁，零公设，双语同核）。\n\
         {DW_HEADER}\
         // initial = {initial}, cost_per_step = {cost_per_step}, steps = {steps}, total_cost = {}, floor = {floor}, final = {}；公母 = {}, 平移偏置 = {}。\n\
         定义 零耗|lm_zero : 数位 := {zero_e}。\n\
         定义 竭阈|lm_floor : 数位 := {floor_e}。\n\
         定义 初余|lm_initial : 数位 := {init_e}。\n\
         定义 末余|lm_final : 数位 := {final_e}。\n\
         定义 总耗|lm_total_cost : 数位 := {total_e}。\n\
         定义 低初余|lm_initial_le : 数位 := {init_le_e}。\n\
         定义 低末余|lm_final_le : 数位 := {final_le_e}。\n\
         定义 低总耗|lm_total_cost_le : 数位 := {total_le_e}。\n\
         定义 昔判|lm_initial_verdict : 度判 := 定。\n\
         定义 今判|lm_final_verdict : 度判 := 悖。\n\n\
         律曰 余量竭尽见证|linear_margin_exhaustion_witness :\n  \
           (判度 竭阈 竭阈 初余 = 昔判) ∧\n  \
           ((判度 竭阈 竭阈 末余 = 今判) ∧\n   \
            ((位比 零耗 总耗 = 序小) ∧\n    \
             ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))))\n  \
           证 := 合立\n    \
             (判度 竭阈 竭阈 初余 = 昔判)\n    \
             ((判度 竭阈 竭阈 末余 = 今判) ∧ ((位比 零耗 总耗 = 序小) ∧ ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))))\n    \
             (同反 昔判)\n    \
             (合立\n      \
               (判度 竭阈 竭阈 末余 = 今判)\n      \
               ((位比 零耗 总耗 = 序小) ∧ ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判))))\n      \
               (同反 今判)\n      \
               (合立\n        \
                 (位比 零耗 总耗 = 序小)\n        \
                 ((位加 低末余 低总耗 0 = 低初余) ∧ (¬ (昔判 = 今判)))\n        \
                 (同反 序小)\n        \
                 (合立\n          \
                   (位加 低末余 低总耗 0 = 低初余)\n          \
                   (¬ (昔判 = 今判))\n          \
                   (同反 低初余)\n          \
                   (判态异 昔判 今判 (同反 假然)))))。\n",
        total_cost.to_compact_string(),
        final_val.to_compact_string(),
        sc.common_den,
        sc.offset,
    )
}

fn zh_digit_word(i: usize) -> String {
    const DIGITS: [&str; 10] = ["零", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
    if i < 10 {
        return String::from(DIGITS[i]);
    }
    let mut rev = Vec::new();
    let mut x = i;
    while x > 0 {
        rev.push(DIGITS[x % 10]);
        x /= 10;
    }
    let mut out = String::new();
    for d in rev.into_iter().rev() {
        out.push_str(d);
    }
    out
}

fn zh_ctor(prefix: &str, i: usize) -> String {
    format!("{prefix}{}", zh_digit_word(i))
}

fn trace_index_to_digits(mut idx: usize, trace_len: usize, alpha: usize) -> Vec<usize> {
    let mut digits = vec![0usize; trace_len];
    for pos in (0..trace_len).rev() {
        digits[pos] = idx % alpha;
        idx /= alpha;
    }
    digits
}

/// General `.gwen` emitter for non-singleton `safe_table` prefix-split witnesses.
/// Singleton tables delegate directly to `counterexample::emit_gwen`.
fn emit_general_prefix_split_gwen(w: &PrefixSplitMonitorFailureWitness) -> String {
    let mut out = format!(
        "篇 ORACLE-PREFIX-SPLIT 「前缀分裂拒判监测见证」 「PrefixSplitOracleWitness」。\n\n\
         // 由 daoli_wen_skin::classical::general::oracle 验证生成（纯「理」壁，零公设，双语同核）。\n\
         // trace_len = {}, alphabet_size = {}, prefix_len = {}, t1 = {:?}, t2 = {:?}\n\
         记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。\n\
         记法 前缀 ¬ 〔P〕 := 非 〔P〕。\n\
         记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。\n\
         记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。\n\
         定读 = 先于 ∧。\n\
         定读 ∧ 右结合。\n\
         定读 ∧ 先于 ↔。\n\
         定读 ↔ 不结合。\n\
         定读 = 不结合。\n\n",
        w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
    );

    out.push_str("立型 符|Sym 归 符归|Sym.rec : Type 0\n");
    for i in 0..w.alphabet_size {
        let sep = if i + 1 == w.alphabet_size { "。" } else { "" };
        out.push_str(&format!("  | 构 {}|Sym.a{i} : 符{sep}\n", zh_ctor("符", i)));
    }
    out.push('\n');

    out.push_str("定义 符判同|sym_eq (x : 符) (y : 符) : 然否 :=\n  析 x 归 (λ (_ : 符) => 然否) {\n");
    for i in 0..w.alphabet_size {
        out.push_str(&format!("    | {} () => 析 y 归 (λ (_ : 符) => 然否) {{\n", zh_ctor("符", i)));
        for j in 0..w.alphabet_size {
            let b = if i == j { "真然" } else { "假然" };
            out.push_str(&format!("      | {} () => {b}\n", zh_ctor("符", j)));
        }
        out.push_str("    }\n");
    }
    out.push_str("  }。\n\n");

    out.push_str("立型 前缀|Prefix 归 前缀归|Prefix.rec : Type 0\n  | 构 前立|Prefix.mk");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" (p{i} : 符)"));
    }
    out.push_str(" : 前缀。\n\n");

    out.push_str("立型 轨|Trace 归 轨归|Trace.rec : Type 0\n  | 构 轨立|Trace.mk");
    for i in 0..w.trace_len {
        out.push_str(&format!(" (s{i} : 符)"));
    }
    out.push_str(" : 轨。\n\n");

    out.push_str("定义 取前|prefix_of (t : 轨) : 前缀 :=\n  析 t 归 (λ (_ : 轨) => 前缀) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(") => 前立");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" x{i}"));
    }
    out.push_str("\n  }。\n\n");

    // Encode exact `safe_table` as disjunction of trace equalities.
    let safe_indices: Vec<usize> = w
        .safe_table
        .iter()
        .enumerate()
        .filter_map(|(idx, &s)| if s { Some(idx) } else { None })
        .collect();
    let trace_match_expr = |idx: usize| -> String {
        let syms = trace_index_to_digits(idx, w.trace_len, w.alphabet_size);
        let mut expr = format!(
            "符判同 x{} {}",
            w.trace_len - 1,
            zh_ctor("符", syms[w.trace_len - 1])
        );
        for i in (0..(w.trace_len - 1)).rev() {
            expr = format!("然合 (符判同 x{i} {}) ({expr})", zh_ctor("符", syms[i]));
        }
        expr
    };
    let mut safe_expr = trace_match_expr(safe_indices[safe_indices.len() - 1]);
    for &idx in safe_indices[..safe_indices.len() - 1].iter().rev() {
        safe_expr = format!("然或 ({}) ({safe_expr})", trace_match_expr(idx));
    }

    out.push_str("定义 安旗|safe_flag (t : 轨) : 然否 :=\n  析 t 归 (λ (_ : 轨) => 然否) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(&format!(") => {safe_expr}\n  }}。\n\n"));
    out.push_str("定义 安谓|Safe (t : 轨) : 理境 := 安旗 t = 真然。\n\n");

    let mut t1_expr = String::from("轨立");
    let mut t2_expr = String::from("轨立");
    let mut pref_expr = String::from("前立");
    for i in 0..w.trace_len {
        t1_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        t2_expr.push_str(&format!(" {}", zh_ctor("符", w.t2[i])));
        if i < w.prefix_len {
            pref_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        }
    }
    out.push_str(&format!(
        "定义 迹甲|trace_one : 轨 := {t1_expr}。\n\
         定义 迹乙|trace_two : 轨 := {t2_expr}。\n\n\
         律曰 前缀分裂见证|prefix_split_pair :\n  \
           (取前 迹甲 = 取前 迹乙) ∧ (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n  \
         证 :=\n    \
           合立\n      \
             (取前 迹甲 = 取前 迹乙)\n      \
             (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n      \
             (同反({pref_expr}))\n      \
             (合立\n        \
               (安谓 迹甲)\n        \
               (¬ (安谓 迹乙))\n        \
               (同反(真然))\n        \
               (λ (h : 假然 = 真然) => 真异假 (同对(h))))。\n\n\
         律曰 无精确前缀证|no_exact_prefix_cert :\n  \
           ¬ (∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t))\n  \
         证 :=\n    \
           λ (hCert : ∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t)) =>\n      \
             拆 hCert 得 (cert, hClf);\n      \
             拆 前缀分裂见证 得 (hPreEq, hSafe1, hNotSafe2);\n      \
             hNotSafe2\n        \
               (合右 (安谓 迹乙 → cert (取前 迹乙)) (cert (取前 迹乙) → 安谓 迹乙)\n          \
                 (hClf 迹乙)\n          \
                 (同延(cert, hPreEq,\n            \
                   合左 (安谓 迹甲 → cert (取前 迹甲)) (cert (取前 迹甲) → 安谓 迹甲)\n              \
                     (hClf 迹甲) hSafe1)))。\n"
    ));
    out
}

// ============================================================================
// 4. Independent validator + tiny pure-`理` kernel certifier
// ============================================================================

fn compile_and_certify_gwen(family: &str, summary: String, witness_gwen: String) -> CertifiedVerdict {
    if witness_gwen.contains("立据") {
        return CertifiedVerdict::CandidateRejected {
            reason: "generated witness unexpectedly contains 立据 axiom".into(),
        };
    }
    let mut session = match GeneralSession::with_bootstrap() {
        Ok(s) => s,
        Err(e) => {
            return CertifiedVerdict::CandidateRejected {
                reason: format!("bootstrap session failed: {e}"),
            }
        }
    };
    let bundle = match session.compile(&witness_gwen) {
        Ok(b) => b,
        Err(e) => {
            return CertifiedVerdict::CandidateRejected {
                reason: format!("witness failed kernel compilation: {e}"),
            }
        }
    };
    let Some(ch) = bundle.chapters.first() else {
        return CertifiedVerdict::CandidateRejected {
            reason: "compiled witness produced zero verified chapters".into(),
        };
    };
    if ch.wall_bits != 0 {
        return CertifiedVerdict::CandidateRejected {
            reason: format!("witness is not pure 理 (wall_bits={})", ch.wall_bits),
        };
    }
    if !ch.dual_edition_verified {
        return CertifiedVerdict::CandidateRejected {
            reason: "witness failed dual-edition (ZH/EN) bit-identity verification".into(),
        };
    }
    CertifiedVerdict::BeiCertified {
        family: String::from(family),
        summary,
        witness_gwen,
        face_hex: ch.face_hex.clone(),
        root_hex: ch.root_hex.clone(),
        dual_edition_verified: ch.dual_edition_verified,
        wall_bits: ch.wall_bits,
    }
}

fn trace_to_index(trace: &[usize], alpha: usize) -> Option<usize> {
    let mut acc = 0usize;
    for &sym in trace {
        if sym >= alpha {
            return None;
        }
        acc = acc.checked_mul(alpha)?.checked_add(sym)?;
    }
    Some(acc)
}

/// Independently validate an untrusted `candidate` against `query`, emit a
/// non-vacuous pure-`理` `.gwen` witness, and certify it through the kernel.
///
/// Never trusts any claim made by the oracle. Returns [`CertifiedVerdict::BeiCertified`]
/// **only** if independent predicate validation passes AND the emitted `.gwen`
/// compiles with `wall_bits == 0 && dual_edition_verified == true`.
pub fn certify_oracle_candidate(
    query: &OracleQuery,
    candidate: &OracleCandidate,
) -> CertifiedVerdict {
    if let OracleCandidate::InvalidPayload { reason } = candidate {
        return CertifiedVerdict::CandidateRejected {
            reason: reason.clone(),
        };
    }

    match (query, candidate) {
        (
            OracleQuery::MonotoneScaleContradiction {
                min_state,
                max_state,
            },
            OracleCandidate::MonotoneScaleContradiction {
                step_index,
                x,
                x_verdict,
                y,
                y_verdict,
            },
        ) => {
            if let Some(lo) = min_state {
                if x < lo || y < lo {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!("state below query min_state ({lo})"),
                    };
                }
            }
            if let Some(hi) = max_state {
                if x > hi || y > hi {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!("state above query max_state ({hi})"),
                    };
                }
            }
            if x > y {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("requires x <= y, got x={x} > y={y}"),
                };
            }
            let Some(rx) = x_verdict.monotone_rank() else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "x_verdict is Wei (unobserved), not a monotone contradiction".into(),
                };
            };
            let Some(ry) = y_verdict.monotone_rank() else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "y_verdict is Wei (unobserved), not a monotone contradiction".into(),
                };
            };
            if rx <= ry {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "no monotonicity violation: x={x} ({}) has rank {rx} <= y={y} ({}) rank {ry}",
                        x_verdict.as_en(),
                        y_verdict.as_en()
                    ),
                };
            }
            let finding = DriftFinding::MonotoneContradiction {
                step_index: *step_index,
                x: *x,
                x_verdict: *x_verdict,
                y: *y,
                y_verdict: *y_verdict,
            };
            let Some(witness_gwen) = emit_drift_witness_gwen(&finding) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "drift witness emitter returned None".into(),
                };
            };
            let summary = format!(
                "step={step_index}, x={x} ({}) <= y={y} ({}), rank({rx} > {ry})",
                x_verdict.as_zh(),
                y_verdict.as_zh()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::ThresholdDriftInvalidation { from_band, to_band },
            OracleCandidate::ThresholdDriftInvalidation {
                state,
                from_step,
                to_step,
                from_verdict,
                to_verdict,
            },
        ) => {
            if !from_band.is_valid() {
                return CertifiedVerdict::CandidateRejected {
                    reason: "query from_band is inverted (low > high)".into(),
                };
            }
            if !to_band.is_valid() {
                return CertifiedVerdict::CandidateRejected {
                    reason: "query to_band is inverted (low > high)".into(),
                };
            }
            if from_step >= to_step {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("requires from_step < to_step, got {from_step} >= {to_step}"),
                };
            }
            let actual_from = from_band.eval(state);
            let actual_to = to_band.eval(state);
            if actual_from != GradableVerdict::Ding {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "state {state} does not evaluate to Ding at from_band [{}, {}] (got {})",
                        from_band.low,
                        from_band.high,
                        actual_from.as_en()
                    ),
                };
            }
            if *from_verdict != actual_from {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "oracle claimed from_verdict {} but true eval is {}",
                        from_verdict.as_en(),
                        actual_from.as_en()
                    ),
                };
            }
            if !matches!(actual_to, GradableVerdict::Que | GradableVerdict::Bei) {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "state {state} stays {} at to_band [{}, {}]; no drift invalidation",
                        actual_to.as_en(),
                        to_band.low,
                        to_band.high
                    ),
                };
            }
            if *to_verdict != actual_to {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "oracle claimed to_verdict {} but true eval is {}",
                        to_verdict.as_en(),
                        actual_to.as_en()
                    ),
                };
            }
            let finding = DriftFinding::DriftInvalidation {
                state: *state,
                from_step: *from_step,
                from_verdict: actual_from,
                from_band: from_band.clone(),
                to_step: *to_step,
                to_verdict: actual_to,
                to_band: to_band.clone(),
            };
            let Some(witness_gwen) = emit_drift_witness_gwen(&finding) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "drift witness emitter returned None".into(),
                };
            };
            let summary = format!(
                "state={state}, step {from_step} [{}, {}] ({}) -> step {to_step} [{}, {}] ({})",
                from_band.low,
                from_band.high,
                actual_from.as_zh(),
                to_band.low,
                to_band.high,
                actual_to.as_zh()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::LinearMarginExhaustion {
                floor,
                cost_per_step: q_cost,
                max_steps,
            },
            OracleCandidate::LinearMarginExhaustion {
                initial_reserve,
                cost_per_step: c_cost,
                steps,
                claimed_final_reserve,
            },
        ) => {
            let q_cost_b = BigRat::from_exact(*q_cost);
            if !q_cost_b.is_pos() {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("query cost_per_step must be positive, got {q_cost}"),
                };
            }
            if c_cost != q_cost {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "candidate cost_per_step ({c_cost}) does not match query ({q_cost})"
                    ),
                };
            }
            if *steps == 0 || *steps > *max_steps {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("steps={steps} outside allowed range 1..={max_steps}"),
                };
            }
            let floor_b = BigRat::from_exact(*floor);
            let init_b = BigRat::from_exact(*initial_reserve);
            if init_b.cmp_val(&floor_b) != Ordering::Greater {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "initial_reserve ({initial_reserve}) must be strictly above floor ({floor})"
                    ),
                };
            }
            let total_cost = q_cost_b.mul_u64(*steps);
            let final_val = init_b.sub(&total_cost);
            if let Some(claimed) = claimed_final_reserve {
                let claimed_b = BigRat::from_exact(*claimed);
                if claimed_b.cmp_val(&final_val) != Ordering::Equal {
                    return CertifiedVerdict::CandidateRejected {
                        reason: format!(
                            "oracle claimed final_reserve={claimed} but exact value is {}",
                            final_val.to_compact_string()
                        ),
                    };
                }
            }
            if final_val.cmp_val(&floor_b) != Ordering::Less {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "margin not exhausted: final_reserve={} >= floor={floor}",
                        final_val.to_compact_string()
                    ),
                };
            }
            let witness_gwen = emit_linear_margin_gwen(
                floor,
                initial_reserve,
                q_cost,
                *steps,
                &total_cost,
                &final_val,
            );
            let summary = format!(
                "initial={initial_reserve}, cost={q_cost}, steps={steps}, total={}, final={} < floor={floor}",
                total_cost.to_compact_string(),
                final_val.to_compact_string()
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::NonCommutingActionSplit { max_n },
            OracleCandidate::NonCommutingActionSplit(w),
        ) => {
            let n = w.carrier_size;
            if n < 2 || n > *max_n {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!("carrier_size={n} outside allowed range 2..={max_n}"),
                };
            }
            if w.gen_f.len() != n || w.gen_g.len() != n || w.obs.len() != n {
                return CertifiedVerdict::CandidateRejected {
                    reason: "generator/observable table length does not match carrier_size".into(),
                };
            }
            if w.gen_f.iter().any(|&v| v >= n) || w.gen_g.iter().any(|&v| v >= n) {
                return CertifiedVerdict::CandidateRejected {
                    reason: "generator output state out of bounds".into(),
                };
            }
            if [w.obs_a, w.obs_b, w.non_comm_x, w.break_x, w.obs_non_comm_x]
                .iter()
                .any(|&idx| idx >= n)
            {
                return CertifiedVerdict::CandidateRejected {
                    reason: "witness state index out of bounds".into(),
                };
            }
            if w.obs[w.obs_a] == w.obs[w.obs_b] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "observable witness does not prove non-constancy".into(),
                };
            }
            if (0..n).any(|x| w.obs[w.gen_f[x]] != w.obs[x]) {
                return CertifiedVerdict::CandidateRejected {
                    reason: "gen_f does not conserve obs on all states".into(),
                };
            }
            if w.gen_f[w.gen_g[w.non_comm_x]] == w.gen_g[w.gen_f[w.non_comm_x]] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "non_comm_x does not witness f(g(x)) != g(f(x))".into(),
                };
            }
            if w.obs[w.gen_g[w.break_x]] == w.obs[w.break_x] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "break_x does not witness obs(g(x)) != obs(x)".into(),
                };
            }
            if w.obs[w.gen_f[w.gen_g[w.obs_non_comm_x]]]
                == w.obs[w.gen_g[w.gen_f[w.obs_non_comm_x]]]
            {
                return CertifiedVerdict::CandidateRejected {
                    reason: "obs_non_comm_x does not witness obs(f(g(x))) != obs(g(f(x)))".into(),
                };
            }
            let witness_gwen = emit_gwen(
                CounterexampleFamily::NonCommutingGeneratorsBreakConservation,
                &WitnessPayload::NonCommutingGeneratorsBreakConservation(w.clone()),
            );
            let summary = format!(
                "n={n}, f={:?}, g={:?}, obs={:?}, non_comm_x={}, break_x={}, obs_non_comm_x={}",
                w.gen_f, w.gen_g, w.obs, w.non_comm_x, w.break_x, w.obs_non_comm_x
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        (
            OracleQuery::PrefixSplitTrace {
                max_trace_len,
                max_alpha,
            },
            OracleCandidate::PrefixSplitTrace(w),
        ) => {
            if w.trace_len < 2 || w.trace_len > *max_trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "trace_len={} outside allowed range 2..={max_trace_len}",
                        w.trace_len
                    ),
                };
            }
            if w.alphabet_size < 2 || w.alphabet_size > *max_alpha {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "alphabet_size={} outside allowed range 2..={max_alpha}",
                        w.alphabet_size
                    ),
                };
            }
            if w.prefix_len == 0 || w.prefix_len >= w.trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "prefix_len={} must satisfy 1 <= prefix_len < trace_len ({})",
                        w.prefix_len, w.trace_len
                    ),
                };
            }
            if w.t1.len() != w.trace_len || w.t2.len() != w.trace_len {
                return CertifiedVerdict::CandidateRejected {
                    reason: "trace vector length does not match trace_len".into(),
                };
            }
            if w.t1[..w.prefix_len] != w.t2[..w.prefix_len] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 and t2 do not share the claimed prefix".into(),
                };
            }
            if w.t1[w.prefix_len..] == w.t2[w.prefix_len..] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 and t2 are identical (no split)".into(),
                };
            }
            let Some(total_traces) = w.alphabet_size.checked_pow(w.trace_len as u32) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "alphabet_size^trace_len overflows usize".into(),
                };
            };
            if w.safe_table.len() != total_traces {
                return CertifiedVerdict::CandidateRejected {
                    reason: format!(
                        "safe_table length {} != expected {total_traces}",
                        w.safe_table.len()
                    ),
                };
            }
            let Some(t1_idx) = trace_to_index(&w.t1, w.alphabet_size) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t1 contains symbol >= alphabet_size".into(),
                };
            };
            let Some(t2_idx) = trace_to_index(&w.t2, w.alphabet_size) else {
                return CertifiedVerdict::CandidateRejected {
                    reason: "t2 contains symbol >= alphabet_size".into(),
                };
            };
            if w.t1_idx != t1_idx || w.t2_idx != t2_idx {
                return CertifiedVerdict::CandidateRejected {
                    reason: "claimed trace indices do not match base-alpha encoding".into(),
                };
            }
            if !w.safe_table[t1_idx] || w.safe_table[t2_idx] {
                return CertifiedVerdict::CandidateRejected {
                    reason: "requires safe_table[t1] == true && safe_table[t2] == false".into(),
                };
            }
            let is_singleton = w
                .safe_table
                .iter()
                .enumerate()
                .all(|(i, &s)| s == (i == t1_idx));
            let witness_gwen = if is_singleton {
                emit_gwen(
                    CounterexampleFamily::PrefixSplitMonitorFailure,
                    &WitnessPayload::PrefixSplitMonitorFailure(w.clone()),
                )
            } else {
                emit_general_prefix_split_gwen(w)
            };
            let summary = format!(
                "len={}, alpha={}, prefix_len={}, t1={:?}, t2={:?}",
                w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
            );
            compile_and_certify_gwen(query.as_slug(), summary, witness_gwen)
        }

        _ => CertifiedVerdict::CandidateRejected {
            reason: format!(
                "candidate variant does not match query family `{}`",
                query.as_slug()
            ),
        },
    }
}

/// Execute an untrusted [`CounterexampleOracle`] on `query` and route its
/// outcome through the tiny pure-`理` certifier.
///
/// `Exhausted` and `BudgetExceeded` strictly map to
/// [`CertifiedVerdict::WeiUnresolved`] (`未`).
pub fn run_oracle_and_certify<O: CounterexampleOracle + ?Sized>(
    oracle: &mut O,
    query: &OracleQuery,
) -> CertifiedVerdict {
    match oracle.search(query) {
        OracleOutcome::Candidate(cand) => certify_oracle_candidate(query, &cand),
        OracleOutcome::Exhausted { searched_note } => CertifiedVerdict::WeiUnresolved {
            reason: format!("oracle `{}` exhausted without witness: {searched_note}", oracle.oracle_name()),
        },
        OracleOutcome::BudgetExceeded { reason } => CertifiedVerdict::WeiUnresolved {
            reason: format!("oracle `{}` hit budget limit: {reason}", oracle.oracle_name()),
        },
    }
}

// ============================================================================
// 5. Built-in untrusted oracles
// ============================================================================

/// Built-in untrusted finite-carrier exhaustive oracle delegating directly to
/// [`super::counterexample::search_with_stats`].
#[derive(Clone, Debug, Default)]
pub struct FiniteExhaustiveOracle;

impl FiniteExhaustiveOracle {
    pub const fn new() -> Self {
        Self
    }
}

impl CounterexampleOracle for FiniteExhaustiveOracle {
    fn oracle_name(&self) -> &'static str {
        "finite-exhaustive"
    }

    fn search(&mut self, query: &OracleQuery) -> OracleOutcome {
        match query {
            OracleQuery::NonCommutingActionSplit { max_n } => {
                let outcome = search_with_stats(
                    CounterexampleFamily::NonCommutingGeneratorsBreakConservation,
                    SearchBounds::new(*max_n),
                );
                match outcome.found {
                    Some(ce) => match ce.witness {
                        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
                            OracleOutcome::Candidate(OracleCandidate::NonCommutingActionSplit(w))
                        }
                        _ => OracleOutcome::Exhausted {
                            searched_note: "unexpected witness payload".into(),
                        },
                    },
                    None => OracleOutcome::Exhausted {
                        searched_note: format!(
                            "no non-commuting witness in n=1..={max_n} (checked={})",
                            outcome.candidates_checked
                        ),
                    },
                }
            }
            OracleQuery::PrefixSplitTrace {
                max_trace_len,
                max_alpha,
            } => {
                let outcome = search_with_stats(
                    CounterexampleFamily::PrefixSplitMonitorFailure,
                    SearchBounds::with_aux(*max_trace_len, *max_alpha),
                );
                match outcome.found {
                    Some(ce) => match ce.witness {
                        WitnessPayload::PrefixSplitMonitorFailure(w) => {
                            OracleOutcome::Candidate(OracleCandidate::PrefixSplitTrace(w))
                        }
                        _ => OracleOutcome::Exhausted {
                            searched_note: "unexpected witness payload".into(),
                        },
                    },
                    None => OracleOutcome::Exhausted {
                        searched_note: format!(
                            "no prefix-split witness in len=1..={max_trace_len}, alpha=1..={max_alpha} (checked={})",
                            outcome.candidates_checked
                        ),
                    },
                }
            }
            _ => OracleOutcome::Exhausted {
                searched_note: format!(
                    "finite exhaustive oracle does not search `{}`",
                    query.as_slug()
                ),
            },
        }
    }
}

/// Built-in untrusted oracle that parses external/AI-proposed JSON witnesses
/// without external crates or floating-point numbers.
#[derive(Clone, Debug)]
pub struct JsonCandidateOracle {
    raw_json: String,
}

impl JsonCandidateOracle {
    pub fn new(raw_json: impl Into<String>) -> Self {
        Self {
            raw_json: raw_json.into(),
        }
    }

    /// Parse the JSON payload into an untrusted [`OracleCandidate`].
    pub fn parse_candidate(&self, query: &OracleQuery) -> Result<OracleCandidate, String> {
        let val = parse_json(&self.raw_json)?;
        let obj = match &val {
            JsonVal::Obj(m) => m,
            _ => return Err("candidate JSON must be an object".into()),
        };

        if let Some(kind) = obj_str(obj, "kind") {
            let expected = query.as_slug();
            if kind != expected {
                return Err(format!("JSON kind `{kind}` does not match query `{expected}`"));
            }
        }

        match query {
            OracleQuery::MonotoneScaleContradiction { .. } => {
                let step_index = obj_usize(obj, "step_index").unwrap_or(0);
                let x = obj_rat(obj, "x")?;
                let x_verdict = obj_verdict(obj, "x_verdict")?;
                let y = obj_rat(obj, "y")?;
                let y_verdict = obj_verdict(obj, "y_verdict")?;
                Ok(OracleCandidate::MonotoneScaleContradiction {
                    step_index,
                    x,
                    x_verdict,
                    y,
                    y_verdict,
                })
            }
            OracleQuery::ThresholdDriftInvalidation { .. } => {
                let state = obj_rat(obj, "state")?;
                let from_step = obj_usize(obj, "from_step")?;
                let to_step = obj_usize(obj, "to_step")?;
                let from_verdict = obj_verdict(obj, "from_verdict")?;
                let to_verdict = obj_verdict(obj, "to_verdict")?;
                Ok(OracleCandidate::ThresholdDriftInvalidation {
                    state,
                    from_step,
                    to_step,
                    from_verdict,
                    to_verdict,
                })
            }
            OracleQuery::LinearMarginExhaustion { .. } => {
                let initial_reserve = obj_rat(obj, "initial_reserve")?;
                let cost_per_step = obj_rat(obj, "cost_per_step")?;
                let steps = obj_u64(obj, "steps")?;
                let claimed_final_reserve = if obj.contains_key("final_reserve") {
                    Some(obj_rat(obj, "final_reserve")?)
                } else {
                    None
                };
                Ok(OracleCandidate::LinearMarginExhaustion {
                    initial_reserve,
                    cost_per_step,
                    steps,
                    claimed_final_reserve,
                })
            }
            OracleQuery::NonCommutingActionSplit { .. } => {
                let carrier_size = obj_usize(obj, "carrier_size")?;
                let gen_f = obj_usize_vec(obj, "gen_f")?;
                let gen_g = obj_usize_vec(obj, "gen_g")?;
                let obs = obj_bool_vec(obj, "obs")?;
                let obs_a = obj_usize(obj, "obs_a")?;
                let obs_b = obj_usize(obj, "obs_b")?;
                let non_comm_x = obj_usize(obj, "non_comm_x")?;
                let break_x = obj_usize(obj, "break_x")?;
                let obs_non_comm_x = obj_usize(obj, "obs_non_comm_x")?;
                Ok(OracleCandidate::NonCommutingActionSplit(
                    NonCommutingGeneratorsWitness {
                        carrier_size,
                        gen_f,
                        gen_g,
                        obs,
                        obs_a,
                        obs_b,
                        non_comm_x,
                        break_x,
                        obs_non_comm_x,
                    },
                ))
            }
            OracleQuery::PrefixSplitTrace { .. } => {
                let trace_len = obj_usize(obj, "trace_len")?;
                let alphabet_size = obj_usize(obj, "alphabet_size")?;
                let prefix_len = obj_usize(obj, "prefix_len")?;
                let t1 = obj_usize_vec(obj, "t1")?;
                let t2 = obj_usize_vec(obj, "t2")?;
                let safe_table = obj_bool_vec(obj, "safe_table")?;
                let t1_idx = obj_usize(obj, "t1_idx")?;
                let t2_idx = obj_usize(obj, "t2_idx")?;
                Ok(OracleCandidate::PrefixSplitTrace(
                    PrefixSplitMonitorFailureWitness {
                        trace_len,
                        alphabet_size,
                        prefix_len,
                        t1,
                        t2,
                        safe_table,
                        t1_idx,
                        t2_idx,
                    },
                ))
            }
        }
    }
}

impl CounterexampleOracle for JsonCandidateOracle {
    fn oracle_name(&self) -> &'static str {
        "json-candidate"
    }

    fn search(&mut self, query: &OracleQuery) -> OracleOutcome {
        match self.parse_candidate(query) {
            Ok(c) => OracleOutcome::Candidate(c),
            Err(reason) => OracleOutcome::Candidate(OracleCandidate::InvalidPayload { reason }),
        }
    }
}

// ============================================================================
// 6. Tiny zero-dep, zero-float JSON parser & writer (`no_std`)
// ============================================================================

fn json_escape(out: &mut String, s: &str) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0F) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn json_key(out: &mut String, first: &mut bool, key: &str) {
    if !*first {
        out.push(',');
    }
    *first = false;
    json_escape(out, key);
    out.push(':');
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

const MAX_JSON_BYTES: usize = 131_072;
const MAX_JSON_DEPTH: usize = 32;

struct JsonReader<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> JsonReader<'a> {
    fn skip_ws(&mut self) {
        while self
            .src
            .as_bytes()
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\n' | b'\r' | b'\t'))
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            _ => Err(format!("expected '{}' at byte {}", expected as char, self.pos)),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let ch = self.src[self.pos..].chars().next().unwrap();
            self.pos += ch.len_utf8();
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = *self
                        .src
                        .as_bytes()
                        .get(self.pos)
                        .ok_or_else(|| String::from("unterminated escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{08}'),
                        b'f' => out.push('\u{0c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let bytes = self
                                .src
                                .as_bytes()
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| String::from("truncated \\u escape"))?;
                            let mut cp = 0u32;
                            for &b in bytes {
                                let d = (b as char)
                                    .to_digit(16)
                                    .ok_or_else(|| String::from("invalid \\u hex digit"))?;
                                cp = cp * 16 + d;
                            }
                            self.pos += 4;
                            let c = char::from_u32(cp)
                                .ok_or_else(|| String::from("invalid unicode scalar"))?;
                            out.push(c);
                        }
                        _ => return Err(String::from("unsupported JSON escape")),
                    }
                }
                c if (c as u32) < 0x20 => return Err(String::from("control char in JSON string")),
                c => out.push(c),
            }
        }
        Err(String::from("unterminated JSON string"))
    }

    fn parse_val(&mut self, depth: usize) -> Result<JsonVal, String> {
        if depth > MAX_JSON_DEPTH {
            return Err(String::from("JSON nesting depth exceeded"));
        }
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(String::from("unexpected EOF in JSON"));
        };
        match b {
            b'"' => self.parse_string().map(JsonVal::Str),
            b'{' => {
                self.pos += 1;
                let mut map = BTreeMap::new();
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                loop {
                    self.skip_ws();
                    let k = self.parse_string()?;
                    self.skip_ws();
                    self.expect_byte(b':')?;
                    let v = self.parse_val(depth + 1)?;
                    if map.insert(k.clone(), v).is_some() {
                        return Err(format!("duplicate JSON key `{k}`"));
                    }
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(JsonVal::Obj(map));
                        }
                        _ => return Err(String::from("expected ',' or '}' in JSON object")),
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(arr));
                }
                loop {
                    arr.push(self.parse_val(depth + 1)?);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(JsonVal::Arr(arr));
                        }
                        _ => return Err(String::from("expected ',' or ']' in JSON array")),
                    }
                }
            }
            _ if self.src[self.pos..].starts_with("true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            _ if self.src[self.pos..].starts_with("false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            _ if self.src[self.pos..].starts_with("null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            b'-' | b'0'..=b'9' => {
                let start = self.pos;
                if b == b'-' {
                    self.pos += 1;
                }
                let digits_start = self.pos;
                while self
                    .src
                    .as_bytes()
                    .get(self.pos)
                    .is_some_and(u8::is_ascii_digit)
                {
                    self.pos += 1;
                }
                if self.pos == digits_start {
                    return Err(String::from("invalid JSON integer"));
                }
                if self
                    .src
                    .as_bytes()
                    .get(self.pos)
                    .is_some_and(|c| matches!(c, b'.' | b'e' | b'E'))
                {
                    return Err(String::from(
                        "non-integer decimal or exponent forbidden; use exact integer or \"n/d\" string",
                    ));
                }
                Ok(JsonVal::Int(self.src[start..self.pos].to_string()))
            }
            _ => Err(format!("unexpected byte '{}' at {}", b as char, self.pos)),
        }
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    if src.len() > MAX_JSON_BYTES {
        return Err(String::from("JSON candidate exceeds byte limit"));
    }
    let mut r = JsonReader { src, pos: 0 };
    let v = r.parse_val(0)?;
    r.skip_ws();
    if r.pos != src.len() {
        return Err(format!("trailing bytes after JSON value at byte {}", r.pos));
    }
    Ok(v)
}

fn obj_str<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Option<&'a str> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

fn obj_u64(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64, String> {
    match obj.get(key) {
        Some(JsonVal::Int(s)) => s
            .parse::<u64>()
            .map_err(|_| format!("field `{key}` is not a valid u64 integer")),
        _ => Err(format!("missing or non-integer field `{key}`")),
    }
}

fn obj_usize(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<usize, String> {
    match obj.get(key) {
        Some(JsonVal::Int(s)) => s
            .parse::<usize>()
            .map_err(|_| format!("field `{key}` is not a valid usize integer")),
        _ => Err(format!("missing or non-integer field `{key}`")),
    }
}

fn obj_rat(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<ExactRat, String> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => {
            ExactRat::parse(s).map_err(|e| format!("field `{key}` invalid rational: {e}"))
        }
        Some(JsonVal::Obj(m)) => {
            let num_s = match m.get("num") {
                Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => s.as_str(),
                _ => return Err(format!("field `{key}.num` missing or invalid")),
            };
            let den_s = match m.get("den") {
                Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => s.as_str(),
                _ => return Err(format!("field `{key}.den` missing or invalid")),
            };
            let n: i128 = num_s
                .parse()
                .map_err(|_| format!("field `{key}.num` invalid i128"))?;
            let d: i128 = den_s
                .parse()
                .map_err(|_| format!("field `{key}.den` invalid i128"))?;
            ExactRat::new(n, d).map_err(|e| format!("field `{key}` invalid rational: {e}"))
        }
        _ => Err(format!("missing or invalid rational field `{key}`")),
    }
}

fn obj_verdict(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<GradableVerdict, String> {
    let s = obj_str(obj, key).ok_or_else(|| format!("missing or non-string field `{key}`"))?;
    GradableVerdict::parse(s)
        .ok_or_else(|| format!("field `{key}` invalid verdict `{s}`"))
}

fn obj_usize_vec(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<Vec<usize>, String> {
    let Some(JsonVal::Arr(arr)) = obj.get(key) else {
        return Err(format!("missing or non-array field `{key}`"));
    };
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        match item {
            JsonVal::Int(s) => out.push(
                s.parse::<usize>()
                    .map_err(|_| format!("field `{key}[{i}]` invalid usize"))?,
            ),
            _ => return Err(format!("field `{key}[{i}]` is not an integer")),
        }
    }
    Ok(out)
}

fn obj_bool_vec(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<Vec<bool>, String> {
    let Some(JsonVal::Arr(arr)) = obj.get(key) else {
        return Err(format!("missing or non-array field `{key}`"));
    };
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        match item {
            JsonVal::Bool(b) => out.push(*b),
            _ => return Err(format!("field `{key}[{i}]` is not a boolean")),
        }
    }
    Ok(out)
}
