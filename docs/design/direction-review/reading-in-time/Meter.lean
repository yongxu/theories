import LateRead

/-!
A three-outcome equatorial POVM aligned with the three port phases or
their opposites, together with its Born readout law and exclusion table.
-/

set_option autoImplicit false

namespace InTime

open LateRead ContactEcho ContactRepair RepairVisit AfterLoss QuantumOperatorLayer
open scoped Matrix

noncomputable section

/-- The three equatorial phases corresponding to ports 0, 2, and 3. -/
def phase (i : Fin 3) : Phase := port (![0, 2, 3] i)

/-- POVM weights balancing the three port phases into a resolution of the identity. -/
def weight (i : Fin 3) : ℝ := ![3/8, 5/16, 5/16] i

private theorem phase0 : phase 0 = ⟨1, 0, by norm_num⟩ := rfl
private theorem phase1 : phase 1 = ⟨-3/5, 4/5, by norm_num⟩ := rfl
private theorem phase2 : phase 2 = ⟨-3/5, -4/5, by norm_num⟩ := rfl

private theorem weight0 : weight 0 = 3/8 := rfl
private theorem weight1 : weight 1 = 5/16 := rfl
private theorem weight2 : weight 2 = 5/16 := rfl

private theorem three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem weight_nonneg (i : Fin 3) : 0 ≤ weight i := by
  rcases three i with rfl | rfl | rfl <;> norm_num [weight0, weight1, weight2]

private theorem scaledSource (r : ℝ) (v : Phase) :
    ((2 * r : ℝ) : ℂ) • (source v).mat =
      !![(r : ℂ), (r : ℂ) * star (z v); (r : ℂ) * z v, (r : ℂ)] := by
  rw [sourceMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Three-outcome POVM aligned with either the phases (`pick = true`) or their opposites. -/
def meter (pick : Bool) : Fixed (Fin 3) where
  E i := ((2 * weight i : ℝ) : ℂ) • (source (if pick then phase i else opp (phase i))).mat
  psd i :=
    IsPosSemidef.smul_nonneg (by linarith [weight_nonneg i])
      (source (if pick then phase i else opp (phase i))).psd
  total := by
    rw [Fin.sum_univ_three]
    simp only [scaledSource]
    ext r c
    cases pick <;> fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;>
      norm_num [Matrix.one_apply, opp, z, weight0, weight1, weight2, phase0, phase1, phase2]

private theorem scaleMass (r : ℝ) (E : Effect) (s : BitState) :
    mass ((r : ℂ) • E) s = r * mass E s := by
  simp only [mass, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem scaleProb (r k : ℝ) (E : Effect) (v : Phase) :
    prob k ((r : ℂ) • E) v = r * prob k E v := by
  simp only [prob, scaleMass]
  ring

/-- Outcome probability of `meter pick` on `phase j`, reusing the two-contact law. -/
theorem readMeter (pick : Bool) (k : ℝ) (i j : Fin 3) :
    prob k ((meter pick).E i) (phase j) =
      weight i * (1 + (if pick then k else -k) *
        ((phase i).x * (phase j).x + (phase i).y * (phase j).y)) := by
  change prob k (((2 * weight i : ℝ) : ℂ) •
    (source (if pick then phase i else opp (phase i))).mat) (phase j) = _
  rw [scaleProb]
  change 2 * weight i * probability k (if pick then phase i else opp (phase i)) (phase j) = _
  rw [ContactEcho.law]
  cases pick
  · simp [opp]
    ring
  · simp
    ring

/-- Diagonal outcome probability when the input phase matches the effect index. -/
theorem diagonal (pick : Bool) (k : ℝ) (i : Fin 3) :
    prob k ((meter pick).E i) (phase i) = weight i * (1 + (if pick then k else -k)) := by
  rw [readMeter, (phase i).circle, mul_one]

/-- The three POVM weights sum to one. -/
theorem weights : ∑ i, weight i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [weight0, weight1, weight2]

/-- At full retention, the opposite-phase meter yields the exclusion transition table. -/
theorem excludeTable (j i : Fin 3) :
    prob 1 ((meter false).E i) (phase j) =
      (!![0, 1/2, 1/2; 3/5, 0, 2/5; 3/5, 2/5, 0] : Matrix (Fin 3) (Fin 3) ℝ) j i := by
  rw [readMeter]
  rcases three j with rfl | rfl | rfl <;> rcases three i with rfl | rfl | rfl <;>
    norm_num [weight0, weight1, weight2, phase0, phase1, phase2, Matrix.cons_val_two]

end

end InTime
