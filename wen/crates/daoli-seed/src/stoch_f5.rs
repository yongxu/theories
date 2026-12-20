//! `F5` Exact Rational (`BigRat`) Finite Stochastic Engine (zero floating-point).
//!
//! Directly aligned with `Dao.Analysis.Probability.RationalStochastic`:
//! - `混`: finite simplex convex mixing (`convex_mix`, `convex_mix_many`)
//! - `并`: independent tensor product (`indep_tensor_product` + lazy Kronecker factor caps)
//!   strictly separated from correlated `合` joint couplings (`TV = 1/2` separation witness)
//! - `rat_bayes_recover`: exact rational Bayesian inversion (commutative diagonal Petz recovery)
//!   with exact detailed balance, prior reconstruction, and total-variation contraction
//! - `check_rat_supermartingale`: exact rational supermartingale / Ville inequality check.
//!
//! Boundary notice: classical `rat_bayes_recover` and TV/Pinsker-KL recovery bounds belong strictly
//! to the commutative diagonal layer (never transferred naively to non-commutative CPTP channels).

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;

/// Lazy Kronecker product safety caps (`wen4_canon_05.json`: `l0_plus_stochastic_atoms`).
pub const MAX_JOINT_SUPPORT: usize = 1024;
pub const MAX_SINGLE_FACTOR_SUPPORT: usize = 64;
pub const MAX_LAZY_FACTORS: usize = 64;

pub fn bigrat_abs(r: &BigRat) -> BigRat {
    if r.is_neg() {
        r.neg()
    } else {
        r.clone()
    }
}

/// Exact rational finite probability distribution (`RatFinDist` on `Δ_ℚ(α)`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatFinDist {
    pub labels: Vec<String>,
    pub weights: Vec<BigRat>,
}

impl RatFinDist {
    pub fn new(labels: Vec<String>, weights: Vec<BigRat>) -> Result<Self, &'static str> {
        if labels.is_empty() || labels.len() != weights.len() {
            return Err("F5_INVALID_SUPPORT");
        }
        let mut sum = BigRat::zero();
        for w in &weights {
            if w.is_neg() {
                return Err("F5_NEGATIVE_WEIGHT");
            }
            sum = sum.add(w)?;
        }
        if sum != BigRat::one() {
            return Err("F5_WEIGHTS_NOT_SUM_ONE");
        }
        Ok(Self { labels, weights })
    }

    /// Construct a point-mass Dirac distribution `δ_idx`.
    pub fn dirac(labels: Vec<String>, idx: usize) -> Result<Self, &'static str> {
        if idx >= labels.len() {
            return Err("F5_INVALID_SUPPORT");
        }
        let mut weights = vec![BigRat::zero(); labels.len()];
        weights[idx] = BigRat::one();
        Ok(Self { labels, weights })
    }

    /// Construct a uniform exact rational distribution on `labels`.
    pub fn uniform(labels: Vec<String>) -> Result<Self, &'static str> {
        if labels.is_empty() {
            return Err("F5_INVALID_SUPPORT");
        }
        let n = BigRat::from_i64(labels.len() as i64);
        let w = BigRat::one().div(&n)?;
        let weights = vec![w; labels.len()];
        Ok(Self { labels, weights })
    }

    pub fn support_len(&self) -> usize {
        self.weights.len()
    }

    pub fn weight_at(&self, idx: usize) -> Option<&BigRat> {
        self.weights.get(idx)
    }

    pub fn weight_by_label(&self, label: &str) -> Option<&BigRat> {
        self.labels
            .iter()
            .position(|l| l == label)
            .and_then(|i| self.weights.get(i))
    }

    /// `混`: binary convex mixture `p * self + (1 - p) * other` with exact `BigRat` `p ∈ [0, 1]`.
    pub fn convex_mix(&self, p: &BigRat, other: &Self) -> Result<Self, &'static str> {
        if p.is_neg() || p > &BigRat::one() {
            return Err("F5_MIX_WEIGHT_OUT_OF_RANGE");
        }
        if self.labels != other.labels {
            return Err("F5_SUPPORT_MISMATCH");
        }
        let one_minus_p = BigRat::one().sub(p)?;
        let mut out = Vec::with_capacity(self.weights.len());
        for (a, b) in self.weights.iter().zip(other.weights.iter()) {
            let term1 = p.mul(a)?;
            let term2 = one_minus_p.mul(b)?;
            out.push(term1.add(&term2)?);
        }
        Self::new(self.labels.clone(), out)
    }

    /// `混`: n-ary convex mixture `∑_i p_i * μ_i` (`p_i >= 0, ∑ p_i = 1`).
    pub fn convex_mix_many(components: &[(BigRat, RatFinDist)]) -> Result<Self, &'static str> {
        if components.is_empty() {
            return Err("F5_INVALID_SUPPORT");
        }
        let labels = components[0].1.labels.clone();
        let mut p_sum = BigRat::zero();
        for (p, d) in components {
            if p.is_neg() {
                return Err("F5_NEGATIVE_WEIGHT");
            }
            if d.labels != labels {
                return Err("F5_SUPPORT_MISMATCH");
            }
            p_sum = p_sum.add(p)?;
        }
        if p_sum != BigRat::one() {
            return Err("F5_WEIGHTS_NOT_SUM_ONE");
        }
        let mut weights = vec![BigRat::zero(); labels.len()];
        for (p, d) in components {
            for (acc, w) in weights.iter_mut().zip(d.weights.iter()) {
                let prod = p.mul(w)?;
                *acc = acc.add(&prod)?;
            }
        }
        Self::new(labels, weights)
    }

    /// `并`: independent tensor product `μ₁ ⊗ μ₂` (`Dao.Analysis.Probability.RationalStochastic.ratProdDist`).
    /// Enforces `F5_BIGRAT_PRECISION_CAP` against combinatorial blowup.
    pub fn indep_tensor_product(&self, other: &Self) -> Result<Self, &'static str> {
        if self.support_len() > MAX_SINGLE_FACTOR_SUPPORT
            || other.support_len() > MAX_SINGLE_FACTOR_SUPPORT
        {
            return Err("F5_BIGRAT_PRECISION_CAP");
        }
        let joint = self
            .support_len()
            .checked_mul(other.support_len())
            .ok_or("F5_BIGRAT_PRECISION_CAP")?;
        if joint > MAX_JOINT_SUPPORT {
            return Err("F5_BIGRAT_PRECISION_CAP");
        }
        let mut labels = Vec::with_capacity(joint);
        let mut weights = Vec::with_capacity(joint);
        for (li, wi) in self.labels.iter().zip(self.weights.iter()) {
            for (lj, wj) in other.labels.iter().zip(other.weights.iter()) {
                labels.push(format!("{}合{}", li, lj));
                weights.push(wi.mul(wj)?);
            }
        }
        Self::new(labels, weights)
    }

    /// First marginal of a joint distribution on `rows × cols` (row-major).
    pub fn marginal_fst(
        &self,
        row_labels: Vec<String>,
        cols: usize,
    ) -> Result<Self, &'static str> {
        let rows = row_labels.len();
        if rows == 0 || cols == 0 || rows * cols != self.weights.len() {
            return Err("F5_INVALID_JOINT_SHAPE");
        }
        let mut out = Vec::with_capacity(rows);
        for r in 0..rows {
            let mut acc = BigRat::zero();
            for c in 0..cols {
                acc = acc.add(&self.weights[r * cols + c])?;
            }
            out.push(acc);
        }
        Self::new(row_labels, out)
    }

    /// Second marginal of a joint distribution on `rows × cols` (row-major).
    pub fn marginal_snd(
        &self,
        rows: usize,
        col_labels: Vec<String>,
    ) -> Result<Self, &'static str> {
        let cols = col_labels.len();
        if rows == 0 || cols == 0 || rows * cols != self.weights.len() {
            return Err("F5_INVALID_JOINT_SHAPE");
        }
        let mut out = Vec::with_capacity(cols);
        for c in 0..cols {
            let mut acc = BigRat::zero();
            for r in 0..rows {
                acc = acc.add(&self.weights[r * cols + c])?;
            }
            out.push(acc);
        }
        Self::new(col_labels, out)
    }

    /// Exact rational total variation distance `TV(μ, ν) = (1/2) * ∑_x |μ(x) - ν(x)|`.
    pub fn tv_distance(&self, other: &Self) -> Result<BigRat, &'static str> {
        if self.weights.len() != other.weights.len() {
            return Err("F5_SUPPORT_MISMATCH");
        }
        let mut sum_abs = BigRat::zero();
        for (a, b) in self.weights.iter().zip(other.weights.iter()) {
            let diff = bigrat_abs(&a.sub(b)?);
            sum_abs = sum_abs.add(&diff)?;
        }
        sum_abs.div(&BigRat::from_i64(2))
    }

    /// Pushforward along deterministic map `f : {0..n-1} -> {0..m-1}`.
    pub fn push_map(&self, map: &[usize], cod_labels: Vec<String>) -> Result<Self, &'static str> {
        if map.len() != self.weights.len() || cod_labels.is_empty() {
            return Err("F5_INVALID_SUPPORT");
        }
        let mut out = vec![BigRat::zero(); cod_labels.len()];
        for (&dst, w) in map.iter().zip(self.weights.iter()) {
            if dst >= cod_labels.len() {
                return Err("F5_INVALID_SUPPORT");
            }
            out[dst] = out[dst].add(w)?;
        }
        Self::new(cod_labels, out)
    }

    /// Exact expectation of a rational observable `obs` under `self`.
    pub fn expectation(&self, obs: &[BigRat]) -> Result<BigRat, &'static str> {
        if obs.len() != self.weights.len() {
            return Err("F5_SUPPORT_MISMATCH");
        }
        let mut acc = BigRat::zero();
        for (w, v) in self.weights.iter().zip(obs.iter()) {
            let prod = w.mul(v)?;
            acc = acc.add(&prod)?;
        }
        Ok(acc)
    }

    /// Check whether a joint distribution on `rows × cols` is an independent product (`并`) vs
    /// correlated coupling (`合`), returning exact `TV(μ, μ₁ ⊗ μ₂)`, max `rank1_defect`,
    /// and a constructive witness cell `(i, j)`.
    pub fn analyze_independence(
        &self,
        row_labels: Vec<String>,
        col_labels: Vec<String>,
    ) -> Result<IndependenceReport, &'static str> {
        let rows = row_labels.len();
        let cols = col_labels.len();
        let m1 = self.marginal_fst(row_labels, cols)?;
        let m2 = self.marginal_snd(rows, col_labels)?;
        let prod = m1.indep_tensor_product(&m2)?;
        let tv = self.tv_distance(&prod)?;
        let mut max_defect = BigRat::zero();
        let mut witness_cell: Option<(usize, usize, String, BigRat, BigRat)> = None;
        for r in 0..rows {
            for c in 0..cols {
                let idx = r * cols + c;
                let actual = &self.weights[idx];
                let expected = &prod.weights[idx];
                let defect = bigrat_abs(&actual.sub(expected)?);
                if defect > max_defect {
                    max_defect = defect;
                    witness_cell = Some((
                        r,
                        c,
                        self.labels[idx].clone(),
                        actual.clone(),
                        expected.clone(),
                    ));
                }
            }
        }
        let is_independent = max_defect.is_zero();
        Ok(IndependenceReport {
            is_independent,
            tv_to_product: tv,
            rank1_defect: max_defect,
            marginal_fst: m1,
            marginal_snd: m2,
            product_of_marginals: prod,
            witness_cell,
        })
    }

    pub fn to_json(&self) -> V {
        let entries: Vec<V> = self
            .labels
            .iter()
            .zip(self.weights.iter())
            .map(|(l, w)| {
                V::object(&[
                    ("label", V::String(l.clone())),
                    ("weight", V::String(w.to_display())),
                    (
                        "wire",
                        V::Array(w.to_wire().into_iter().map(V::String).collect()),
                    ),
                ])
            })
            .collect();
        V::object(&[
            ("support_size", V::number(self.weights.len())),
            ("entries", V::Array(entries)),
        ])
    }
}

/// Lazy Kronecker representation of `μ₁ ⊗ ... ⊗ μ_k` avoiding eager combinatorial explosion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LazyTensorDist {
    pub factors: Vec<RatFinDist>,
}

impl LazyTensorDist {
    pub fn new(factors: Vec<RatFinDist>) -> Result<Self, &'static str> {
        if factors.is_empty() {
            return Err("F5_INVALID_SUPPORT");
        }
        if factors.len() > MAX_LAZY_FACTORS {
            return Err("F5_BIGRAT_PRECISION_CAP");
        }
        for f in &factors {
            if f.support_len() > MAX_SINGLE_FACTOR_SUPPORT {
                return Err("F5_BIGRAT_PRECISION_CAP");
            }
        }
        Ok(Self { factors })
    }

    pub fn push_factor(&mut self, factor: RatFinDist) -> Result<(), &'static str> {
        if self.factors.len() >= MAX_LAZY_FACTORS
            || factor.support_len() > MAX_SINGLE_FACTOR_SUPPORT
        {
            return Err("F5_BIGRAT_PRECISION_CAP");
        }
        self.factors.push(factor);
        Ok(())
    }

    /// Evaluate weight at a multi-index without materializing the full joint table!
    pub fn weight_at_coords(&self, coords: &[usize]) -> Result<BigRat, &'static str> {
        if coords.len() != self.factors.len() {
            return Err("F5_INVALID_SUPPORT");
        }
        let mut acc = BigRat::one();
        for (f, &idx) in self.factors.iter().zip(coords.iter()) {
            let w = f.weight_at(idx).ok_or("F5_INVALID_SUPPORT")?;
            acc = acc.mul(w)?;
        }
        Ok(acc)
    }

    /// Materialize into an explicit `RatFinDist`, failing closed with `F5_BIGRAT_PRECISION_CAP`
    /// if the joint support exceeds `MAX_JOINT_SUPPORT`.
    pub fn materialize(&self) -> Result<RatFinDist, &'static str> {
        let mut acc = self.factors[0].clone();
        for f in &self.factors[1..] {
            acc = acc.indep_tensor_product(f)?;
        }
        Ok(acc)
    }
}

/// Exact rational Markov transition kernel `K : X -> Δ_ℚ(Y)` (`RatFinKernel`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatFinKernel {
    pub dom_labels: Vec<String>,
    pub cod_labels: Vec<String>,
    pub rows: Vec<RatFinDist>,
}

impl RatFinKernel {
    pub fn new(
        dom_labels: Vec<String>,
        cod_labels: Vec<String>,
        rows: Vec<RatFinDist>,
    ) -> Result<Self, &'static str> {
        if dom_labels.is_empty() || dom_labels.len() != rows.len() || cod_labels.is_empty() {
            return Err("F5_INVALID_KERNEL");
        }
        for r in &rows {
            if r.labels != cod_labels {
                return Err("F5_SUPPORT_MISMATCH");
            }
        }
        Ok(Self {
            dom_labels,
            cod_labels,
            rows,
        })
    }

    /// Chapman-Kolmogorov exact rational pushforward `(K_* μ)(y) = ∑_x μ(x) * K(x, y)`.
    pub fn push_dist(&self, mu: &RatFinDist) -> Result<RatFinDist, &'static str> {
        if mu.support_len() != self.rows.len() {
            return Err("F5_SUPPORT_MISMATCH");
        }
        let m = self.cod_labels.len();
        let mut weights = vec![BigRat::zero(); m];
        for (x, mx) in mu.weights.iter().enumerate() {
            for y in 0..m {
                let term = mx.mul(&self.rows[x].weights[y])?;
                weights[y] = weights[y].add(&term)?;
            }
        }
        RatFinDist::new(self.cod_labels.clone(), weights)
    }

    /// Tensor product of two independent Markov kernels `K₁ ⊗ K₂`.
    pub fn tensor(&self, other: &Self) -> Result<Self, &'static str> {
        let dom_size = self
            .dom_labels
            .len()
            .checked_mul(other.dom_labels.len())
            .ok_or("F5_BIGRAT_PRECISION_CAP")?;
        let cod_size = self
            .cod_labels
            .len()
            .checked_mul(other.cod_labels.len())
            .ok_or("F5_BIGRAT_PRECISION_CAP")?;
        if dom_size > MAX_JOINT_SUPPORT || cod_size > MAX_JOINT_SUPPORT {
            return Err("F5_BIGRAT_PRECISION_CAP");
        }
        let mut dom_labels = Vec::with_capacity(dom_size);
        let mut rows = Vec::with_capacity(dom_size);
        for (i, d1) in self.dom_labels.iter().enumerate() {
            for (j, d2) in other.dom_labels.iter().enumerate() {
                dom_labels.push(format!("{}合{}", d1, d2));
                rows.push(self.rows[i].indep_tensor_product(&other.rows[j])?);
            }
        }
        let mut cod_labels = Vec::with_capacity(cod_size);
        for c1 in &self.cod_labels {
            for c2 in &other.cod_labels {
                cod_labels.push(format!("{}合{}", c1, c2));
            }
        }
        Self::new(dom_labels, cod_labels, rows)
    }

    /// Exact rational Bayesian recovery kernel `ratBayesRecover π K : Y -> Δ_ℚ(X)`
    /// (`Dao.Analysis.Probability.RationalStochastic.ratBayesRecover`).
    ///
    /// For each outcome `y`:
    /// - if `(K_* π)(y) == 0`, returns `π`;
    /// - else `R(y)(x) = (π(x) * K(x, y)) / (K_* π)(y)`.
    pub fn rat_bayes_recover(&self, prior: &RatFinDist) -> Result<Self, &'static str> {
        if prior.support_len() != self.rows.len() {
            return Err("F5_SUPPORT_MISMATCH");
        }
        let pushed = self.push_dist(prior)?;
        let n_x = self.dom_labels.len();
        let n_y = self.cod_labels.len();
        let mut rev_rows = Vec::with_capacity(n_y);
        for y in 0..n_y {
            let qy = &pushed.weights[y];
            if qy.is_zero() {
                rev_rows.push(RatFinDist::new(
                    self.dom_labels.clone(),
                    prior.weights.clone(),
                )?);
            } else {
                let mut row_w = Vec::with_capacity(n_x);
                for x in 0..n_x {
                    let numer = prior.weights[x].mul(&self.rows[x].weights[y])?;
                    row_w.push(numer.div(qy)?);
                }
                rev_rows.push(RatFinDist::new(self.dom_labels.clone(), row_w)?);
            }
        }
        Self::new(self.cod_labels.clone(), self.dom_labels.clone(), rev_rows)
    }

    /// Verify exact rational supermartingale condition (`V(s) >= 0` and `∑ K(s, s') V(s') <= V(s)`).
    pub fn check_supermartingale(&self, potential: &[BigRat]) -> Result<bool, &'static str> {
        if self.dom_labels.len() != self.cod_labels.len()
            || potential.len() != self.dom_labels.len()
        {
            return Err("F5_SUPPORT_MISMATCH");
        }
        for (s, v_s) in potential.iter().enumerate() {
            if v_s.is_neg() {
                return Ok(false);
            }
            let expected_next = self.rows[s].expectation(potential)?;
            if expected_next > *v_s {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndependenceReport {
    pub is_independent: bool,
    pub tv_to_product: BigRat,
    pub rank1_defect: BigRat,
    pub marginal_fst: RatFinDist,
    pub marginal_snd: RatFinDist,
    pub product_of_marginals: RatFinDist,
    pub witness_cell: Option<(usize, usize, String, BigRat, BigRat)>,
}

impl IndependenceReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("is_independent", V::Bool(self.is_independent)),
            (
                "coupling_kind",
                V::from(if self.is_independent {
                    "IndepTensor(并)"
                } else {
                    "CorrelatedJoint(合)"
                }),
            ),
            ("tv_to_product", V::String(self.tv_to_product.to_display())),
            (
                "tv_to_product_wire",
                V::Array(
                    self.tv_to_product
                        .to_wire()
                        .into_iter()
                        .map(V::String)
                        .collect(),
                ),
            ),
            ("rank1_defect", V::String(self.rank1_defect.to_display())),
            ("marginal_fst", self.marginal_fst.to_json()),
            ("marginal_snd", self.marginal_snd.to_json()),
            ("product_of_marginals", self.product_of_marginals.to_json()),
            (
                "witness_cell",
                match &self.witness_cell {
                    Some((r, c, lbl, act, exp)) => V::object(&[
                        ("row", V::number(*r)),
                        ("col", V::number(*c)),
                        ("label", V::String(lbl.clone())),
                        ("actual", V::String(act.to_display())),
                        ("independent_expected", V::String(exp.to_display())),
                    ]),
                    None => V::Null,
                },
            ),
            ("commutative_diagonal_only", V::Bool(true)),
        ])
    }
}

/// Canonical C14 pair: fair coin `μ`, independent tensor `μ ⊗ μ` (`并`), and correlated coupling `合`
/// (`TV = 1/2`), parameterized by arbitrary α-renamed labels!
pub fn build_indep_vs_correlated_pair(
    label_a: &str,
    label_b: &str,
) -> Result<(RatFinDist, RatFinDist, RatFinDist, IndependenceReport), &'static str> {
    let half = BigRat::from_decimal_or_frac("1/2")?;
    let coin = RatFinDist::new(
        vec![label_a.to_string(), label_b.to_string()],
        vec![half.clone(), half.clone()],
    )?;
    let indep = coin.indep_tensor_product(&coin)?;
    let corr = RatFinDist::new(
        vec![
            format!("{}合{}", label_a, label_a),
            format!("{}合{}", label_a, label_b),
            format!("{}合{}", label_b, label_a),
            format!("{}合{}", label_b, label_b),
        ],
        vec![half.clone(), BigRat::zero(), BigRat::zero(), half],
    )?;
    let report = corr.analyze_independence(
        vec![label_a.to_string(), label_b.to_string()],
        vec![label_a.to_string(), label_b.to_string()],
    )?;
    Ok((coin, indep, corr, report))
}
