//! F3 Exact Zero-Float Rational (`BigRat` over `i128`) & LCF Linear Arithmetic
//! μCIC Proof-Term Reconstructor (`算得`).
//!
//! Zero floats (`f32`/`f64`) and zero trusted `omega` axioms: every inequality proved by
//! `算得` is reconstructed as an explicit kernel-checked μCIC `Term` built strictly from
//! the zero-axiom `DLe` / `dlt` / `dadd` / `dsub` / `DEq` prelude theorems.

use alloc::{vec, vec::Vec};
use daoli_kernel_v2::{Level, Term};

use crate::error::Wen4ElabError;
use crate::prelude::{
    apps, eq_refl, nat, zero, CID_ADD, CID_LE_ADD_LE_ADD, CID_LE_OF_ADD_LE_ADD_RIGHT,
    CID_LE_REFL, CID_LE_TRANS, CID_LE_ZERO, CID_PRED_LE, CID_SUB, CID_SUB_LE_PRED,
    CID_SUB_LT_OF_POS,
};

/// Exact zero-float rational number (`num / den`, `den > 0`, reduced by GCD).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct BigRat {
    pub num: i128,
    pub den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 {
        a = a.saturating_neg();
    }
    if b < 0 {
        b = b.saturating_neg();
    }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

impl BigRat {
    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn new(num: i128, den: i128) -> Result<Self, Wen4ElabError> {
        if den == 0 {
            return Err(Wen4ElabError::new(
                "F5_BIGRAT_PRECISION_CAP",
                "division by zero in BigRat",
            ));
        }
        let (n, d) = if den < 0 {
            (
                num.checked_neg().ok_or_else(|| {
                    Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat sign overflow")
                })?,
                den.checked_neg().ok_or_else(|| {
                    Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat sign overflow")
                })?,
            )
        } else {
            (num, den)
        };
        let g = gcd_i128(n, d);
        Ok(Self {
            num: n / g,
            den: d / g,
        })
    }

    pub fn add(self, rhs: Self) -> Result<Self, Wen4ElabError> {
        let a = self
            .num
            .checked_mul(rhs.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat add overflow"))?;
        let b = rhs
            .num
            .checked_mul(self.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat add overflow"))?;
        let num = a
            .checked_add(b)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat add overflow"))?;
        let den = self
            .den
            .checked_mul(rhs.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat den overflow"))?;
        Self::new(num, den)
    }

    pub fn sub(self, rhs: Self) -> Result<Self, Wen4ElabError> {
        let neg = rhs
            .num
            .checked_neg()
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat sub overflow"))?;
        self.add(Self {
            num: neg,
            den: rhs.den,
        })
    }

    pub fn mul(self, rhs: Self) -> Result<Self, Wen4ElabError> {
        let num = self
            .num
            .checked_mul(rhs.num)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat mul overflow"))?;
        let den = self
            .den
            .checked_mul(rhs.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat mul overflow"))?;
        Self::new(num, den)
    }

    pub fn abs(self) -> Self {
        Self {
            num: self.num.saturating_abs(),
            den: self.den,
        }
    }

    pub fn le(self, rhs: Self) -> Result<bool, Wen4ElabError> {
        let lhs_cross = self
            .num
            .checked_mul(rhs.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat cmp overflow"))?;
        let rhs_cross = rhs
            .num
            .checked_mul(self.den)
            .ok_or_else(|| Wen4ElabError::new("F5_BIGRAT_PRECISION_CAP", "BigRat cmp overflow"))?;
        Ok(lhs_cross <= rhs_cross)
    }
}

/// F3 LCF Proof-Term Reconstructor: given hypotheses in scope, reconstructs an explicit
/// zero-axiom μCIC `Term` witnessing linear inequalities over `DNat`.
pub struct F3LcfReconstructor;

impl F3LcfReconstructor {
    /// Reconstruct `d <= s'` from:
    /// - `h_d_le_s : DLe d s`
    /// - `h_c_le_b : DLe c b`
    /// - `h_step   : DLe (dadd s b) (dadd s' c)`
    ///
    /// Proof tree:
    /// 1. `h1 := dle_add_le_add d s c b h_d_le_s h_c_le_b : DLe (dadd d c) (dadd s b)`
    /// 2. `h2 := dle_trans (dadd d c) (dadd s b) (dadd s' c) h1 h_step : DLe (dadd d c) (dadd s' c)`
    /// 3. `dle_of_add_le_add_right d s' c h2 : DLe d s'`
    pub fn reconstruct_add_cancel_step(
        d: Term,
        s: Term,
        s_next: Term,
        c: Term,
        b: Term,
        h_d_le_s: Term,
        h_c_le_b: Term,
        h_step: Term,
    ) -> Term {
        let d_plus_c = apps(Term::const_simple(CID_ADD), vec![d.clone(), c.clone()]);
        let s_plus_b = apps(Term::const_simple(CID_ADD), vec![s.clone(), b.clone()]);
        let sn_plus_c = apps(Term::const_simple(CID_ADD), vec![s_next.clone(), c.clone()]);

        let h1 = apps(
            Term::const_simple(CID_LE_ADD_LE_ADD),
            vec![d.clone(), s, c.clone(), b, h_d_le_s, h_c_le_b],
        );
        let h2 = apps(
            Term::const_simple(CID_LE_TRANS),
            vec![d_plus_c, s_plus_b, sn_plus_c, h1, h_step],
        );
        apps(
            Term::const_simple(CID_LE_OF_ADD_LE_ADD_RIGHT),
            vec![d, s_next, c, h2],
        )
    }

    /// Reconstruct `DLe (dsub s c) k` from:
    /// - `h_s_le_succ_k : DLe s (succ k)`
    /// - `h_c_pos       : DLe 1 c` (`dlt 0 c`)
    ///
    /// Proof tree:
    /// 1. `dsub_le_pred s c h_c_pos : DLe (dsub s c) (dpred s)`
    /// 2. `dpred_le s (succ k) h_s_le_succ_k : DLe (dpred s) k` (since `dpred (succ k) ≡ k`)
    /// 3. `dle_trans (dsub s c) (dpred s) k h1 h2 : DLe (dsub s c) k`
    pub fn reconstruct_sub_le_pred_bound(
        s: Term,
        c: Term,
        k: Term,
        h_s_le_succ_k: Term,
        h_c_pos: Term,
    ) -> Term {
        let sub_sc = apps(Term::const_simple(CID_SUB), vec![s.clone(), c.clone()]);
        let pred_s = Term::app(Term::const_simple(crate::prelude::CID_PRED), s.clone());
        let h1 = apps(
            Term::const_simple(CID_SUB_LE_PRED),
            vec![s.clone(), c, h_c_pos],
        );
        let h2 = apps(
            Term::const_simple(CID_PRED_LE),
            vec![s, crate::prelude::succ(k.clone()), h_s_le_succ_k],
        );
        apps(
            Term::const_simple(CID_LE_TRANS),
            vec![sub_sc, pred_s, k, h1, h2],
        )
    }

    /// Reconstruct `dlt (dsub r c) r` from `h_c_pos : dlt 0 c` and `h_c_lt_r : dlt c r`.
    pub fn reconstruct_rank_descent(r: Term, c: Term, h_c_pos: Term, h_c_lt_r: Term) -> Term {
        apps(
            Term::const_simple(CID_SUB_LT_OF_POS),
            vec![r, c, h_c_pos, h_c_lt_r],
        )
    }

    /// Reconstruct `DLe 0 x` via `dle_zero`.
    pub fn reconstruct_zero_le(x: Term) -> Term {
        Term::app(Term::const_simple(CID_LE_ZERO), x)
    }

    /// Reconstruct `DLe x x` via `DLe.refl`.
    pub fn reconstruct_le_refl(x: Term) -> Term {
        Term::app(Term::const_simple(CID_LE_REFL), x)
    }

    /// Reconstruct `DEq DNat n n` via `DEq.refl` (used after WHNF rational cross-multiplication).
    pub fn reconstruct_nat_eq_refl(n: Term) -> Term {
        eq_refl(Level::one(), nat(), n)
    }

    /// Reconstruct a multi-step `DLe` transitivity chain `[h_0, h_1, ..., h_k]` for nodes `[t_0, ..., t_{k+1}]`.
    pub fn reconstruct_le_chain(nodes: &[Term], proofs: Vec<Term>) -> Option<Term> {
        if proofs.is_empty() || nodes.len() != proofs.len() + 1 {
            return None;
        }
        let mut iter = proofs.into_iter();
        let mut acc = iter.next()?;
        for (i, h) in iter.enumerate() {
            acc = apps(
                Term::const_simple(CID_LE_TRANS),
                vec![
                    nodes[0].clone(),
                    nodes[i + 1].clone(),
                    nodes[i + 2].clone(),
                    acc,
                    h,
                ],
            );
        }
        Some(acc)
    }
}

/// Evaluate exact `BigRat` total variation distance `1/2 * sum |p_i - q_i|` with zero floats.
pub fn exact_tv_distance(p: &[BigRat], q: &[BigRat]) -> Result<BigRat, Wen4ElabError> {
    if p.len() != q.len() {
        return Err(Wen4ElabError::new(
            "F5_BIGRAT_PRECISION_CAP",
            "distribution support mismatch",
        ));
    }
    let mut sum = BigRat::from_int(0);
    for (&pi, &qi) in p.iter().zip(q.iter()) {
        sum = sum.add(pi.sub(qi)?.abs())?;
    }
    sum.mul(BigRat::new(1, 2)?)
}

/// Helper to construct `DNat` 0-based `zero()` reference without unused warnings.
pub fn nat_zero() -> Term {
    zero()
}
