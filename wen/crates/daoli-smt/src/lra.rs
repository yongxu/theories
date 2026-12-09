//! Exact Rational Dual Simplex (Dutertre–de Moura) over `daoli_core::rat::Rat`
//! with infinitesimal `(val, eps)` for strict inequalities and Farkas infeasibility certificates.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use daoli_core::rat::Rat;

use crate::budget::{SmtError, SolverBudget};

/// Exact infinitesimal pair `val + eps * ε` (with `0 < ε ≪ 1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatEps {
    pub val: Rat,
    pub eps: Rat,
}

impl Ord for RatEps {
    fn cmp(&self, other: &Self) -> Ordering {
        self.val.cmp(&other.val).then_with(|| self.eps.cmp(&other.eps))
    }
}

impl PartialOrd for RatEps {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl RatEps {
    pub fn zero() -> Self {
        Self {
            val: Rat::zero(),
            eps: Rat::zero(),
        }
    }

    pub fn from_rat(val: Rat) -> Self {
        Self {
            val,
            eps: Rat::zero(),
        }
    }

    pub fn upper_bound(bound: Rat, strict: bool) -> Self {
        Self {
            val: bound,
            eps: if strict { Rat::integer(-1) } else { Rat::zero() },
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            val: self.val.add(&other.val),
            eps: self.eps.add(&other.eps),
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            val: self.val.sub(&other.val),
            eps: self.eps.sub(&other.eps),
        }
    }

    pub fn mul_rat(&self, k: &Rat) -> Self {
        Self {
            val: self.val.mul(k),
            eps: self.eps.mul(k),
        }
    }
}

/// Linear constraint: `Σ coeffs[var] * x[var] <= bound` (or `< bound` if `strict`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinConstraint {
    pub coeffs: BTreeMap<usize, Rat>,
    pub bound: Rat,
    pub strict: bool,
}

impl LinConstraint {
    pub fn new(raw_coeffs: BTreeMap<usize, Rat>, bound: Rat, strict: bool) -> Self {
        let mut coeffs = BTreeMap::new();
        for (v, c) in raw_coeffs {
            if c.sign() != 0 {
                coeffs.insert(v, c);
            }
        }
        Self {
            coeffs,
            bound,
            strict,
        }
    }

    pub fn negated(&self) -> Self {
        let coeffs = self
            .coeffs
            .iter()
            .map(|(&v, c)| (v, c.neg()))
            .collect();
        Self {
            coeffs,
            bound: self.bound.neg(),
            strict: !self.strict,
        }
    }

    pub fn eval_at(&self, assignment: &[Rat]) -> Rat {
        let mut acc = Rat::zero();
        for (&v, c) in &self.coeffs {
            if let Some(x) = assignment.get(v) {
                acc = acc.add(&c.mul(x));
            }
        }
        acc
    }

    pub fn satisfied_by(&self, assignment: &[Rat]) -> bool {
        let lhs = self.eval_at(assignment);
        if self.strict {
            lhs < self.bound
        } else {
            lhs <= self.bound
        }
    }
}

/// Exact Farkas certificate proving `constraints` is unsatisfiable over `ℚ^n`:
/// - `multipliers[r] >= 0` for all `r` (non-empty)
/// - `Σ_r multipliers[r] * coeffs[r] == 0` for all variables
/// - Either `Σ_r multipliers[r] * bound[r] < 0`, OR
///   (`Σ_r multipliers[r] * bound[r] == 0` AND `∃ r: multipliers[r] > 0 ∧ constraints[r].strict`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FarkasCert {
    pub multipliers: Vec<(usize, Rat)>, // (constraint_idx, lambda > 0)
}

impl FarkasCert {
    pub fn verify(&self, constraints: &[LinConstraint]) -> bool {
        if self.multipliers.is_empty() {
            return false;
        }
        let mut var_sums: BTreeMap<usize, Rat> = BTreeMap::new();
        let mut bound_sum = Rat::zero();
        let mut has_strict = false;
        let mut seen = BTreeSet::new();
        for &(idx, ref lam) in &self.multipliers {
            if idx >= constraints.len() || lam.sign() <= 0 || !seen.insert(idx) {
                return false;
            }
            let c = &constraints[idx];
            for (&v, a) in &c.coeffs {
                let entry = var_sums.entry(v).or_insert_with(Rat::zero);
                *entry = entry.add(&lam.mul(a));
            }
            bound_sum = bound_sum.add(&lam.mul(&c.bound));
            if c.strict {
                has_strict = true;
            }
        }
        if var_sums.values().any(|s| s.sign() != 0) {
            return false;
        }
        bound_sum.sign() < 0 || (bound_sum.sign() == 0 && has_strict)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LraResult {
    Sat(Vec<Rat>),
    Unsat(FarkasCert),
}

/// Solve a conjunction of `LinConstraint`s over `num_vars` unbounded rational variables.
pub fn solve_lra(
    num_vars: usize,
    constraints: &[LinConstraint],
    budget: &mut SolverBudget,
) -> Result<LraResult, SmtError> {
    if constraints.is_empty() {
        return Ok(LraResult::Sat(vec![Rat::zero(); num_vars]));
    }

    // Quick check for trivially contradictory 0-variable constraint `0 <= b` (b < 0) or `0 < 0`.
    for (r_idx, c) in constraints.iter().enumerate() {
        if c.coeffs.is_empty() && (c.bound.sign() < 0 || (c.bound.sign() == 0 && c.strict)) {
            let cert = FarkasCert {
                multipliers: vec![(r_idx, Rat::integer(1))],
            };
            debug_assert!(cert.verify(constraints));
            return Ok(LraResult::Unsat(cert));
        }
    }

    let num_cons = constraints.len();
    let total_vars = num_vars + num_cons;
    // Variables `0..num_vars` are original unbounded variables.
    // Variables `num_vars..total_vars` are slacks `s_r = a_r · x` with `s_r <= u_r`.
    let mut vals = vec![RatEps::zero(); total_vars];
    let mut upper: Vec<Option<RatEps>> = vec![None; total_vars];
    for (r, c) in constraints.iter().enumerate() {
        upper[num_vars + r] = Some(RatEps::upper_bound(c.bound.clone(), c.strict));
    }

    let mut is_basic = vec![false; total_vars];
    let mut basic_vars = Vec::with_capacity(num_cons);
    let mut rows: Vec<BTreeMap<usize, Rat>> = Vec::with_capacity(num_cons);
    let mut var_to_row: Vec<Option<usize>> = vec![None; total_vars];
    let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); total_vars];

    for (r, c) in constraints.iter().enumerate() {
        let slack = num_vars + r;
        is_basic[slack] = true;
        var_to_row[slack] = Some(r);
        basic_vars.push(slack);
        let mut row = BTreeMap::new();
        for (&v, coeff) in &c.coeffs {
            row.insert(v, coeff.clone());
            col_rows[v].insert(r);
        }
        rows.push(row);
    }

    loop {
        // Bland's rule: pick smallest basic variable ID violating its upper bound.
        let mut leaving: Option<(usize, usize)> = None; // (var_id, row_idx)
        for v in num_vars..total_vars {
            if !is_basic[v] {
                continue;
            }
            if let Some(ref u) = upper[v] {
                if &vals[v] > u {
                    leaving = Some((v, var_to_row[v].unwrap()));
                    break;
                }
            }
        }

        let Some((b_var, b_row)) = leaving else {
            // SAT: compute exact δ > 0 to eliminate infinitesimals.
            let model = extract_rational_model(num_vars, constraints, &vals)?;
            return Ok(LraResult::Sat(model));
        };

        // Bland's rule: pick smallest non-basic variable ID in `rows[b_row]` that can decrease `b_var`.
        let mut entering: Option<(usize, Rat)> = None;
        for (&n_var, coeff) in &rows[b_row] {
            if n_var < num_vars {
                // Original variable is unbounded both ways.
                entering = Some((n_var, coeff.clone()));
                break;
            }
            let eligible = if coeff.sign() > 0 {
                // Lower bound of slack is -∞, so decreasing n_var decreases b_var.
                true
            } else {
                // coeff < 0: increasing n_var decreases b_var, possible iff val[n_var] < u[n_var].
                match &upper[n_var] {
                    Some(u) => &vals[n_var] < u,
                    None => true,
                }
            };
            if eligible {
                entering = Some((n_var, coeff.clone()));
                break;
            }
        }

        let Some((n_var, a_bn)) = entering else {
            // UNSAT: extract exact Farkas certificate directly from `rows[b_row]`.
            // Since `b_var = Σ a_{bj} n_j` and every `n_j` in `rows[b_row]` is a slack
            // with `a_{bj} < 0` and `val[n_j] == u[n_j]` while `val[b_var] > u[b_var]`,
            // `1 * s_{b} + Σ (-a_{bj}) * s_{n_j} == 0` identically in `x`.
            let mut multipliers = Vec::with_capacity(rows[b_row].len() + 1);
            multipliers.push((b_var - num_vars, Rat::integer(1)));
            for (&n_j, a_bj) in &rows[b_row] {
                if n_j >= num_vars && a_bj.sign() < 0 {
                    multipliers.push((n_j - num_vars, a_bj.neg()));
                }
            }
            multipliers.sort_by_key(|&(idx, _)| idx);
            let cert = FarkasCert { multipliers };
            if !cert.verify(constraints) {
                return Err(SmtError::CertError("E-SMT:FARKAS-VERIFY"));
            }
            return Ok(LraResult::Unsat(cert));
        };

        budget.charge_pivot()?;

        // Update values: move `b_var` to `u[b_var]` by moving `n_var` by `delta_n = (u[b_var] - val[b_var]) / a_bn`.
        let u_b = upper[b_var].as_ref().unwrap().clone();
        let delta_b = u_b.sub(&vals[b_var]);
        let inv_a_bn = Rat::integer(1).div(&a_bn).map_err(|_| SmtError::DivByZero)?;
        let delta_n = delta_b.mul_rat(&inv_a_bn);

        vals[n_var] = vals[n_var].add(&delta_n);
        let affected: Vec<usize> = col_rows[n_var].iter().copied().collect();
        for r in affected {
            let bv = basic_vars[r];
            let c = &rows[r][&n_var];
            vals[bv] = vals[bv].add(&delta_n.mul_rat(c));
        }

        // Pivot `b_var` out of basis and `n_var` into basis on `b_row`.
        // Old `b_row`: b_var = a_bn * n_var + Σ_{k != n_var} a_bk * k
        // New `b_row`: n_var = (1/a_bn) * b_var + Σ_{k != n_var} (-a_bk / a_bn) * k
        col_rows[n_var].remove(&b_row);
        let old_b_row = core::mem::take(&mut rows[b_row]);
        let mut new_b_row = BTreeMap::new();
        new_b_row.insert(b_var, inv_a_bn.clone());
        col_rows[b_var].insert(b_row);

        for (k, a_bk) in old_b_row {
            if k == n_var {
                continue;
            }
            col_rows[k].remove(&b_row);
            let new_c = a_bk.neg().mul(&inv_a_bn);
            if new_c.sign() != 0 {
                new_b_row.insert(k, new_c);
                col_rows[k].insert(b_row);
            }
        }
        rows[b_row] = new_b_row;

        // Substitute `n_var`'s new row into every other row containing `n_var`.
        let subst_rows: Vec<usize> = col_rows[n_var].iter().copied().collect();
        let b_row_entries: Vec<(usize, Rat)> =
            rows[b_row].iter().map(|(&k, v)| (k, v.clone())).collect();
        for r in subst_rows {
            let c_rn = rows[r].remove(&n_var).unwrap();
            col_rows[n_var].remove(&r);
            for (k, c_nk) in &b_row_entries {
                let delta_c = c_rn.mul(c_nk);
                let new_val = match rows[r].get(k) {
                    Some(prev) => prev.add(&delta_c),
                    None => delta_c,
                };
                if new_val.sign() == 0 {
                    rows[r].remove(k);
                    col_rows[*k].remove(&r);
                } else {
                    rows[r].insert(*k, new_val);
                    col_rows[*k].insert(r);
                }
            }
        }

        is_basic[b_var] = false;
        is_basic[n_var] = true;
        var_to_row[b_var] = None;
        var_to_row[n_var] = Some(b_row);
        basic_vars[b_row] = n_var;
    }
}

fn extract_rational_model(
    num_vars: usize,
    constraints: &[LinConstraint],
    vals: &[RatEps],
) -> Result<Vec<Rat>, SmtError> {
    let mut delta = Rat::integer(1);
    let half = Rat::from_strings_normalized("1", "2").unwrap();
    for (r, c) in constraints.iter().enumerate() {
        let s = &vals[num_vars + r];
        if s.val < c.bound && s.eps.sign() > 0 {
            let gap = c.bound.sub(&s.val);
            let limit = gap.div(&s.eps).map_err(|_| SmtError::DivByZero)?;
            let cand = limit.mul(&half);
            if cand < delta {
                delta = cand;
            }
        }
    }
    let model: Vec<Rat> = (0..num_vars)
        .map(|v| vals[v].val.add(&delta.mul(&vals[v].eps)))
        .collect();

    for c in constraints {
        if !c.satisfied_by(&model) {
            return Err(SmtError::CertError("E-SMT:MODEL-VERIFY"));
        }
    }
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lin(terms: &[(usize, i64)], bound: i64, strict: bool) -> LinConstraint {
        let coeffs = terms.iter().map(|&(v, c)| (v, Rat::integer(c))).collect();
        LinConstraint::new(coeffs, Rat::integer(bound), strict)
    }

    #[test]
    fn sat_strict_and_nonstrict() {
        // x > 1, x < 2, y >= 2*x + 1, y <= 4
        // 0: -x < -1; 1: x < 2; 2: 2x - y <= -1; 3: y <= 4
        let cons = vec![
            lin(&[(0, -1)], -1, true),
            lin(&[(0, 1)], 2, true),
            lin(&[(0, 2), (1, -1)], -1, false),
            lin(&[(1, 1)], 4, false),
        ];
        let mut b = SolverBudget::default();
        match solve_lra(2, &cons, &mut b).unwrap() {
            LraResult::Sat(m) => {
                for c in &cons {
                    assert!(c.satisfied_by(&m));
                }
            }
            LraResult::Unsat(_) => panic!("expected SAT"),
        }
    }

    #[test]
    fn unsat_farkas_strict() {
        // x <= 1, x > 1
        let cons = vec![lin(&[(0, 1)], 1, false), lin(&[(0, -1)], -1, true)];
        let mut b = SolverBudget::default();
        match solve_lra(1, &cons, &mut b).unwrap() {
            LraResult::Unsat(cert) => assert!(cert.verify(&cons)),
            LraResult::Sat(_) => panic!("expected UNSAT"),
        }
    }

    #[test]
    fn unsat_farkas_coupled_system() {
        // x + y <= 1, -x <= -2, -y <= 0  (=> x >= 2, y >= 0, x+y <= 1)
        let cons = vec![
            lin(&[(0, 1), (1, 1)], 1, false),
            lin(&[(0, -1)], -2, false),
            lin(&[(1, -1)], 0, false),
        ];
        let mut b = SolverBudget::default();
        match solve_lra(2, &cons, &mut b).unwrap() {
            LraResult::Unsat(cert) => assert!(cert.verify(&cons)),
            LraResult::Sat(_) => panic!("expected UNSAT"),
        }
    }

    #[test]
    fn sat_irrational_scale_rationals() {
        // 3x - 2y = 1, x + y = 1 => x = 3/5, y = 2/5
        let cons = vec![
            lin(&[(0, 3), (1, -2)], 1, false),
            lin(&[(0, -3), (1, 2)], -1, false),
            lin(&[(0, 1), (1, 1)], 1, false),
            lin(&[(0, -1), (1, -1)], -1, false),
        ];
        let mut b = SolverBudget::default();
        match solve_lra(2, &cons, &mut b).unwrap() {
            LraResult::Sat(m) => {
                assert_eq!(m[0], Rat::from_strings_normalized("3", "5").unwrap());
                assert_eq!(m[1], Rat::from_strings_normalized("2", "5").unwrap());
            }
            LraResult::Unsat(_) => panic!("expected SAT"),
        }
    }
}
