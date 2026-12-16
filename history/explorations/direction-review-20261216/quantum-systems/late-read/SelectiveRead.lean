import RoomToCorrect
import LateRead

/-!
The recipient must keep the next admission open, in the 28/18 experiment.
Change only the measurement. It can depend on the full pair of candidates,
with any finite number of outcomes. No second copy and no flag for retention.
-/
namespace SelectiveRead
open ContactEcho ContactRepair AfterLoss RepairVisit QuantumOperatorLayer
open LateRead RoomToCorrect
open scoped Matrix
noncomputable section

variable {Y : Type} [Fintype Y]

/-- The exercise of the old controller uses the source prepared before
the loss. The measurement can be chosen after seeing both bills. -/
def channel (meter : Pair → Fixed Y) (k : ℝ) : Channel Y :=
  fun p h o => prob k ((meter p).E o) (written p h)

/-- For this model the answer can be optimized after measurement by using
only the support table. The same plan attains every one of these bounds. -/
theorem implement (meter : Pair → Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (tgt : EncounterEntry.Submission) (p : Pair) (h : Bool) :
    (∑ o, channel meter k p h o) = 1 ∧
    IsGreatest {v : ℝ | ∃ plan, Safe (channel meter k) tgt plan ∧
      value (channel meter k) plan p h = v} (exclusive (channel meter k) p h) :=
  ⟨totalProb _ _ _, optimal _ (fun q b o => LateRead.nonneg _ ((meter q).psd o)
    (written q b) lo hi) tgt p h⟩

private theorem posIff (E : Effect) (pos : IsPosSemidef E) (s : Phase)
    {k : ℝ} (lo : 0 ≤ k) (lt : k < 1) : 0 < prob k E s ↔ 0 < a E := by
  rw [probForm]
  have bounds := abs_le.mp (support E pos s)
  have l := mul_le_mul_of_nonneg_left bounds.1 lo
  have r := mul_le_mul_of_nonneg_left bounds.2 lo
  constructor
  · intro h
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos lo hn]
  · intro h
    linarith [mul_lt_mul_of_pos_right lt h]

theorem replaced (meter : Pair → Fixed Y) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (p : Pair) (h : Bool) : exclusive (channel meter k) p h = 0 := by
  apply Finset.sum_eq_zero
  intro o _
  split
  · rfl
  · next none =>
      have pos := (meter p).psd o
      apply le_antisymm _ (LateRead.nonneg _ pos _ lo lt.le)
      by_contra! yes
      exact none ((posIff _ pos _ lo lt).mpr ((posIff _ pos _ lo lt).mp yes))

/-- Unit bisectors of the three pairs and their common projections. -/
def mid : Pair → Phase
  | .zeroTwo => ⟨t, 2*t, by nlinarith [tsq]⟩
  | .zeroThree => ⟨t, -2*t, by nlinarith [tsq]⟩
  | .twoThree => ⟨-1, 0, by norm_num⟩

def c : Pair → ℝ
  | .twoThree => 3/5
  | _ => t

theorem between (p : Pair) : 0 < c p ∧ c p < 1 := by
  cases p <;> simp only [c] <;> constructor <;> nlinarith [tsq, tpos]

private theorem geometry (p : Pair) :
    (written p false).x + (written p true).x = 2*c p*(mid p).x ∧
    (written p false).y + (written p true).y = 2*c p*(mid p).y := by
  cases p <;> norm_num [beforeLoss, cause, Pair.left, Pair.right, mark, alone, c, mid] <;>
    constructor <;> nlinarith [tsq]

private theorem projection (p : Pair) (h : Bool) :
    (written p h).x*(mid p).x + (written p h).y*(mid p).y = c p := by
  cases p <;> cases h <;>
    norm_num [beforeLoss, cause, Pair.left, Pair.right, mark, alone, c, mid] <;> ring

/-- If the effect gives zero probability to an input, its planar part is
forced to point exactly away from that input. Includes the zero effect. -/
private theorem excludes (E : Effect) (pos : IsPosSemidef E) (v : Phase)
    (zero : prob 1 E v = 0) :
    x E = -a E*v.x ∧ y E = -a E*v.y := by
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (radial E pos) 2
  rw [Real.sq_sqrt (by positivity)] at sq
  rw [probForm, one_mul, dot] at zero
  have bound : (x E + a E*v.x)^2 + (y E + a E*v.y)^2 ≤ 0 := by
    linarith only [sq, congrArg (fun u => 2*a E*u) zero,
      congrArg (fun u => a E^2*u) v.circle]
  have u := sq_nonneg (x E + a E*v.x)
  have v' := sq_nonneg (y E + a E*v.y)
  have xx : x E + a E*v.x = 0 := sq_eq_zero_iff.mp (by linarith)
  have yy : y E + a E*v.y = 0 := sq_eq_zero_iff.mp (by linarith)
  constructor <;> linarith

/-- An outcome can keep a single rule only when it excludes a candidate.
Charge that gain to the outcome's probability on the opposite bisector.
Those probabilities sum to one, regardless of the number of effects. -/
private theorem charge (p : Pair) (E : Effect) (pos : IsPosSemidef E) :
    let u := prob 1 E (written p false)
    let v := prob 1 E (written p true)
    (if 0 < v then 0 else u) + (if 0 < u then 0 else v) ≤
      2 * (1 - c p) * prob 1 E (opp (mid p)) := by
  intro u v
  have nn (s : Phase) := LateRead.nonneg E pos s (k:=1) zero_le_one le_rfl
  have price (h : Bool) (z : prob 1 E (written p h) = 0) :
      u+v = 2 * (1 - c p) * prob 1 E (opp (mid p)) := by
    obtain ⟨xx,yy⟩ := excludes E pos _ z
    have proj : dot E (mid p) = -a E*c p := by
      rw [dot, xx, yy, ← projection p h]; ring
    have oppEq : dot E (opp (mid p)) = -dot E (mid p) := by
      simp [dot, opp]
      ring
    have pair : dot E (written p false) + dot E (written p true) =
        2*c p*dot E (mid p) := by
      unfold dot
      linarith only [congrArg (fun r => x E*r) (geometry p).1,
        congrArg (fun r => y E*r) (geometry p).2]
    unfold u v
    simp only [probForm, one_mul, oppEq, proj]
    rw [proj] at pair
    linarith only [pair]
  have hu : 0 ≤ u := nn _
  have hv : 0 ≤ v := nn _
  have cost := mul_nonneg (show 0 ≤ 2*(1-c p) by linarith [(between p).2])
    (nn (opp (mid p)))
  split
  · split
    · simpa only [zero_add] using cost
    · next no =>
        have e := price false (le_antisymm (not_lt.mp no) hu)
        linarith
  · next no =>
      have e := price true (le_antisymm (not_lt.mp no) hv)
      split <;> linarith

theorem pairUpper (meter : Pair → Fixed Y) (p : Pair) :
    exclusive (channel meter 1) p false + exclusive (channel meter 1) p true ≤
      2 * (1-c p) := by
  unfold exclusive
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, 2*(1-c p)*prob 1 ((meter p).E o) (opp (mid p)) :=
      Finset.sum_le_sum fun o _ => charge p _ ((meter p).psd o)
    _ = _ := by rw [← Finset.mul_sum, totalProb, mul_one]

def ceiling := (4:ℝ)/5 - 2*Real.sqrt 5/15

theorem upper (meter : Pair → Fixed Y) :
    meanSix (exclusive (channel meter 1)) ≤ ceiling ∧ ceiling < 2/3 := by
  have l := pairUpper meter .zeroTwo
  have m := pairUpper meter .zeroThree
  have r := pairUpper meter .twoThree
  simp only [c] at l m r
  unfold meanSix ceiling
  have gt : (1:ℝ) / 3 < t := by nlinarith [tsq,tpos]
  unfold t at l m gt
  constructor <;> linarith

/-- Two outcomes rule out one input each. The third is left unresolved
and is handled by the existing two-signal protection. -/
def scaled (r : ℝ) (v : Phase) : Effect := (r : ℂ) • (source v).mat

def effects (p : Pair) : Fin 3 → Effect :=
  ![scaled (1/(1+c p)) (opp (written p true)),
    scaled (1/(1+c p)) (opp (written p false)),
    scaled (2*c p/(1+c p)) (mid p)]

private theorem balanced (p : Pair) : ∑ o, effects p o = 1 := by
  have re : z (written p false) + z (written p true) = 2*(c p : ℂ)*z (mid p) := by
    apply Complex.ext <;> simp [z, (geometry p).1, (geometry p).2]
  have im := congrArg star re
  simp only [star_add, star_mul, star_ofNat, Complex.star_def, Complex.conj_ofReal] at im
  have ne : 1 + (c p : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + c p ≠ 0 by linarith [(between p).1])
  have opposite (v : Phase) : z (opp v) = -z v := rfl
  rw [Fin.sum_univ_three]
  simp only [effects, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    scaled, sourceMat, opposite]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply, Matrix.one_apply, Complex.star_def] <;> field_simp
  · ring
  · linear_combination -im
  · linear_combination -re
  · ring

def three (p : Pair) : Fixed (Fin 3) where
  E := effects p
  psd o := by
    have h := (between p).1
    have scale (b : ℝ) (v : Phase) (pos : 0 ≤ b) :
        IsPosSemidef (scaled b v) := (source v).psd.smul_nonneg pos
    fin_cases o <;> simp [effects] <;> apply scale <;> positivity
  total := balanced p

private theorem scaledProb (b : ℝ) (u v : Phase) :
    prob 1 (scaled b u) v = b * ((1 + u.x*v.x + u.y*v.y) / 2) := by
  rw [prob, recovered, ← readSource]
  simp [scaled, mass, born, Matrix.trace_smul]

private theorem cross (p : Pair) (h : Bool) :
    (written p (!h)).x*(written p h).x + (written p (!h)).y*(written p h).y =
      2*c p*c p - 1 := by
  cases p <;> cases h <;>
    norm_num [beforeLoss, mark, alone, cause, Pair.left, Pair.right, c] <;>
    nlinarith [tsq]

private theorem rates (p : Pair) (h : Bool) :
    channel three 1 p h 0 = (if h then 0 else 1-c p) ∧
    channel three 1 p h 1 = (if h then 1-c p else 0) ∧
    channel three 1 p h 2 = c p := by
  have ne : 1+c p ≠ 0 := by linarith [(between p).1]
  have same (b : Bool) :
      prob 1 (scaled (1/(1+c p)) (opp (written p b))) (written p b) = 0 := by
    rw [scaledProb]
    simp only [opp]
    have zero : 1 + -(written p b).x*(written p b).x +
        -(written p b).y*(written p b).y = 0 := by linarith [(written p b).circle]
    rw [zero]; ring
  have other (b : Bool) :
      prob 1 (scaled (1/(1+c p)) (opp (written p (!b)))) (written p b) = 1-c p := by
    rw [scaledProb]
    simp only [opp]
    field_simp
    linarith [cross p b]
  have third : prob 1 (scaled (2*c p/(1+c p)) (mid p)) (written p h) = c p := by
    rw [scaledProb]
    have proj : 1 + (mid p).x*(written p h).x + (mid p).y*(written p h).y = 1+c p :=
      by linarith [projection p h]
    rw [proj]
    field_simp
  refine ⟨?_,?_,third⟩
  · cases h
    · exact other false
    · exact same true
  · cases h
    · exact same false
    · exact other true

theorem attained : meanSix (exclusive (channel three 1)) = ceiling := by
  have best (p : Pair) (h : Bool) : exclusive (channel three 1) p h = 1-c p := by
    unfold exclusive
    rw [Fin.sum_univ_three]
    have lt := sub_pos.mpr (between p).2
    cases h <;> simp [(rates p false).1, (rates p false).2.1, (rates p false).2.2,
      (rates p true).1, (rates p true).2.1, (rates p true).2.2, lt, (between p).1]
  simp only [meanSix, best, c, t, ceiling]
  ring

/-- Allow every finite alphabet and all admissible preparations. -/
def scores (tgt : EncounterEntry.Submission) (k : ℝ) : Set ℝ :=
  {s | ∃ (Z : Type) (_ : Fintype Z) (meter : Pair → Fixed Z) (plan : Plan Z),
    Safe (channel meter k) tgt plan ∧ meanSix (value (channel meter k) plan) = s}

private theorem monotoneMean {u v : Pair → Bool → ℝ} (h : ∀ p b, u p b ≤ v p b) :
    meanSix u ≤ meanSix v := by
  unfold meanSix
  linarith only [h .zeroTwo false, h .zeroTwo true, h .zeroThree false,
    h .zeroThree true, h .twoThree false, h .twoThree true]

/-- The optimum concerns actual preparations and the original next-entry gate.
A single response rule works on every candidate pair and its two sources. -/
theorem guarded (tgt : EncounterEntry.Submission) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1) :
    IsGreatest (scores tgt k) (if k = 1 then ceiling else 0) := by
  constructor
  · let w := channel three k
    have acc := response w tgt
    refine ⟨Fin 3, inferInstance, three, respond w, acc.1, ?_⟩
    have v : value w (respond w) = exclusive w := by
      funext p h
      apply Finset.sum_congr rfl
      intro m _
      have nn : 0 ≤ w p h m := LateRead.nonneg _ ((three p).psd m) _ lo hi
      rcases nn.eq_or_lt with z | pos
      · simp [← z]
      rw [acc.2 p h m pos]
      by_cases yes : 0 < w p (!h) m <;> simp [yes]
    rw [v]
    unfold w
    split
    · next e => subst k; exact attained
    · next ne => simp [meanSix, replaced three lo (lt_of_le_of_ne hi ne)]
  · rintro s ⟨Z, inst, meter, plan, ok, rfl⟩
    refine (monotoneMean (v := exclusive (channel meter k))
      (fun p h => (implement meter lo hi tgt p h).2.2 ⟨plan, ok, rfl⟩)).trans ?_
    split
    · next e => subst k; exact (upper meter).1
    · next ne => simp [meanSix, replaced meter lo (lt_of_le_of_ne hi ne)]

end
#print axioms implement
#print axioms replaced
#print axioms pairUpper
#print axioms upper
#print axioms attained
#print axioms guarded
end SelectiveRead
