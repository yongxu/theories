import LayerJoins.ClosedCones

/-!
# The cone over a disc: dual-closed, bounded states, not finitely generated, not classical

Row SX, 30 November 2026, lane H-disc. The cone `{v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ v 2 ^ 2,
0 ≤ v 2}` with the third coordinate as unit (`discBaseNormSpace`; its states form a disc) meets the
premises of `all_pairs_joint_iff_classical_of_dualClosed` (`disc_dualClosed`,
`disc_boundedStates`) and is not finitely generated (`disc_not_finitelyGenerated`), so the
general theorem applies to a cone outside the finitely generated case. Proved here:

* `disc_dualClosed`, `disc_boundedStates`: the two premises, without square roots;
* `disc_coordinates_incompatible`: the effects `(v 2 + v 0) / 2` and `(v 2 + v 1) / 2` have no joint
  table (the corner `g (true, true)` of a table is forced to `(v 0 + v 1 + v 2) / 4` along three
  boundary points and is negative at the boundary point `(-3/5, -4/5, 1)`);
* `disc_not_classical_equiv`: no linear equivalence carries the disc cone and its unit onto a
  finite classical model;
* `disc_not_finitelyGenerated`: every boundary point is extreme in the sense of
  `disc_boundary_face`, so a generating family needs a vector on each of the infinitely many boundary
  rays `(1 - k ^ 2, 2 k, 1 + k ^ 2)`;
* `disc_has_incompatible_pair`: from `exists_independent_presentation` and
  `disc_not_finitelyGenerated`.
-/

namespace LayerJoins

open OperationalSpace
open scoped BigOperators

/-- For `a = (a0, a1, a2)` and `b = (b0, b1, b2)` with `a0 ^ 2 + a1 ^ 2 ≤ a2 ^ 2`, `0 ≤ a2`, and the
same for `b`: `a0 * b0 + a1 * b1 ≤ a2 * b2` (Cauchy–Schwarz in squared form). -/
theorem disc_inner_le {a0 a1 a2 b0 b1 b2 : ℝ} (ha : a0 ^ 2 + a1 ^ 2 ≤ a2 ^ 2) (ha2 : 0 ≤ a2)
    (hb : b0 ^ 2 + b1 ^ 2 ≤ b2 ^ 2) (hb2 : 0 ≤ b2) : a0 * b0 + a1 * b1 ≤ a2 * b2 := by
  have hprod : (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) ≤ a2 ^ 2 * b2 ^ 2 :=
    mul_le_mul ha hb (by positivity) (sq_nonneg a2)
  have h1 : (a0 * b0 + a1 * b1) ^ 2 ≤ (a2 * b2) ^ 2 := by
    nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
  have h2 : 0 ≤ a2 * b2 := mul_nonneg ha2 hb2
  by_contra h
  push Not at h
  nlinarith

/-- The cone over a disc in `Fin 3 → ℝ`: `v 0 ^ 2 + v 1 ^ 2 ≤ v 2 ^ 2` and `0 ≤ v 2`, with the third
coordinate as unit. -/
def discBaseNormSpace : BaseNormSpace (Fin 3 → ℝ) where
  Pos v := v 0 ^ 2 + v 1 ^ 2 ≤ v 2 ^ 2 ∧ 0 ≤ v 2
  pos_zero := by simp
  pos_add := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    have hi := disc_inner_le ha ha2 hb hb2
    simp only [Pi.add_apply]
    constructor
    · nlinarith
    · linarith
  pos_smul := by
    rintro c a hc ⟨ha, ha2⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · have := mul_le_mul_of_nonneg_left ha (sq_nonneg c)
      nlinarith
    · exact mul_nonneg hc ha2
  generating := by
    intro x
    refine ⟨x + ![0, 0, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1], ![0, 0, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1],
      ?_, ?_, by funext j; fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]⟩
    · simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero]
      constructor
      · nlinarith [sq_nonneg (x 2 + 1 / 2), sq_nonneg (x 0), sq_nonneg (x 1),
          sq_nonneg (x 0 ^ 2 + x 1 ^ 2)]
      · nlinarith [sq_nonneg (x 2 + 1 / 2), sq_nonneg (x 0), sq_nonneg (x 1)]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      constructor
      · nlinarith [sq_nonneg (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1)]
      · positivity
  unit := LinearMap.proj 2
  unit_nonneg := by
    rintro v ⟨-, hv⟩
    exact hv

/-- A recognition: membership in the disc cone. -/
theorem disc_pos_iff (v : Fin 3 → ℝ) :
    discBaseNormSpace.Pos v ↔ v 0 ^ 2 + v 1 ^ 2 ≤ v 2 ^ 2 ∧ 0 ≤ v 2 := Iff.rfl

/-- A recognition: the third entry of `![a, b, c]` is `c`. -/
theorem vec3_apply_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- A recognition: the unit of the disc cone is the third coordinate. -/
theorem disc_unit_apply (v : Fin 3 → ℝ) : discBaseNormSpace.unit v = v 2 := rfl

/-- On the disc cone, `|v 0| ≤ v 2` and `|v 1| ≤ v 2`. -/
theorem disc_abs_le {v : Fin 3 → ℝ} (hv : discBaseNormSpace.Pos v) :
    |v 0| ≤ v 2 ∧ |v 1| ≤ v 2 := by
  obtain ⟨h, h2⟩ := hv
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- For `0 ≤ t` and `a ^ 2 + b ^ 2 ≤ t ^ 2`, the functional `v ↦ t * v 2 - (a * v 0 + b * v 1)`
(`squareForm (-a) (-b) t`) is nonnegative on the disc cone. -/
theorem disc_pos_functional (t a b : ℝ) (ht : 0 ≤ t) (h : a ^ 2 + b ^ 2 ≤ t ^ 2) :
    PosFunctional discBaseNormSpace (squareForm (-a) (-b) t) := by
  rintro v ⟨hv, hv2⟩
  rw [squareForm_apply]
  have := disc_inner_le h ht hv hv2
  linarith

/-- Every linear functional on `Fin 3 → ℝ` is bounded on the disc cone by a multiple of the third
coordinate: with `a, b, c` its values at the unit vectors, by `|a| + |b| + |c|`. -/
theorem disc_boundedStates : BoundedStates discBaseNormSpace := by
  intro φ
  set a := φ (fun j => if (0 : Fin 3) = j then 1 else 0)
  set b := φ (fun j => if (1 : Fin 3) = j then 1 else 0)
  set c := φ (fun j => if (2 : Fin 3) = j then 1 else 0)
  refine ⟨|a| + |b| + |c|, fun v hv => ?_⟩
  have hφ : φ v = v 0 * a + v 1 * b + v 2 * c := by
    rw [LinearMap.pi_apply_eq_sum_univ φ v, Fin.sum_univ_three]
    simp only [smul_eq_mul, a, b, c]
  obtain ⟨h0, h1⟩ := disc_abs_le hv
  have hv2 : 0 ≤ v 2 := hv.2
  rw [hφ, disc_unit_apply]
  have e0 : v 0 * a ≤ |a| * v 2 := by
    calc v 0 * a ≤ |v 0 * a| := le_abs_self _
      _ = |v 0| * |a| := abs_mul _ _
      _ ≤ v 2 * |a| := mul_le_mul_of_nonneg_right h0 (abs_nonneg a)
      _ = |a| * v 2 := mul_comm _ _
  have e1 : v 1 * b ≤ |b| * v 2 := by
    calc v 1 * b ≤ |v 1 * b| := le_abs_self _
      _ = |v 1| * |b| := abs_mul _ _
      _ ≤ v 2 * |b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
      _ = |b| * v 2 := mul_comm _ _
  have e2 : v 2 * c ≤ |c| * v 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) hv2
  linarith

/-- The disc cone is its own double dual: a vector at which every positive functional is
nonnegative lies in the cone. The third coordinate gives `0 ≤ w 2`; if
`w 2 ^ 2 < s := w 0 ^ 2 + w 1 ^ 2`, the positive functional
`v ↦ t * v 2 - (w 0 * v 0 + w 1 * v 1)` (`disc_pos_functional`) with `t = s + 1` when `w 2 = 0`, and
`t = (s + w 2 ^ 2) / (2 * w 2)` when `w 2 > 0`, is negative at `w`. -/
theorem disc_dualClosed : DualClosed discBaseNormSpace := by
  intro w hw
  have hw2 : 0 ≤ w 2 := by
    have := hw (squareForm 0 0 1) (fun v hv => by rw [squareForm_apply]; simpa using hv.2)
    simpa [squareForm_apply] using this
  refine ⟨?_, hw2⟩
  by_contra hlt
  push Not at hlt
  set s := w 0 ^ 2 + w 1 ^ 2 with hs
  rcases hw2.lt_or_eq with hpos | hzero
  · set t := (s + w 2 ^ 2) / (2 * w 2) with ht
    have ht0 : 0 ≤ t := by positivity
    have htw : t * w 2 = (s + w 2 ^ 2) / 2 := by
      rw [ht]; field_simp
    have hts : s ≤ t ^ 2 := by
      have : t ^ 2 - s = (s - w 2 ^ 2) ^ 2 / (4 * w 2 ^ 2) := by
        rw [ht]; field_simp; ring
      have : 0 ≤ t ^ 2 - s := by rw [this]; positivity
      linarith
    have := hw _ (disc_pos_functional t (w 0) (w 1) ht0 hts)
    rw [squareForm_apply, htw] at this
    nlinarith
  · have hs0 : 0 < s := by rw [← hzero] at hlt; simpa using hlt
    have hts : s ≤ (s + 1) ^ 2 := by nlinarith
    have := hw _ (disc_pos_functional (s + 1) (w 0) (w 1) (by positivity) hts)
    rw [squareForm_apply, ← hzero] at this
    nlinarith

/-- The effect `v ↦ (v 2 + v 0) / 2` of the disc cone (`squareForm (1/2) 0 (1/2)`). -/
noncomputable def discFirst : Effect discBaseNormSpace where
  form := squareForm (1 / 2) 0 (1 / 2)
  nonneg_on_pos := by
    intro v hv
    have := (disc_abs_le hv).1
    rw [squareForm_apply]
    linarith [neg_abs_le (v 0)]
  le_unit_on_pos := by
    intro v hv
    have := (disc_abs_le hv).1
    rw [squareForm_apply, disc_unit_apply]
    linarith [le_abs_self (v 0)]

/-- The effect `v ↦ (v 2 + v 1) / 2` of the disc cone (`squareForm 0 (1/2) (1/2)`). -/
noncomputable def discSecond : Effect discBaseNormSpace where
  form := squareForm 0 (1 / 2) (1 / 2)
  nonneg_on_pos := by
    intro v hv
    have := (disc_abs_le hv).2
    rw [squareForm_apply]
    linarith [neg_abs_le (v 1)]
  le_unit_on_pos := by
    intro v hv
    have := (disc_abs_le hv).2
    rw [squareForm_apply, disc_unit_apply]
    linarith [le_abs_self (v 1)]

/-- The effects `(v 2 + v 0) / 2` and `(v 2 + v 1) / 2` of the disc cone have no joint table. The
corner `h = g (true, true)` of a table is `0` at `(-1, 0, 1)` (where the first effect is `0`), `0` at
`(0, -1, 1)` (where the second is `0`), and `1 / 2` at `(1, 0, 1)` (where the first effect equals
the unit, so `h` equals the second effect); the cone point
`(-3/5, -4/5, 1) = -1/5 • (1, 0, 1) + 2/5 • (-1, 0, 1) + 4/5 • (0, -1, 1)` then has `h = -1/10`. -/
theorem disc_coordinates_incompatible :
    ¬ JointEffectCompatible discBaseNormSpace discFirst discSecond := by
  rintro ⟨g, hpos, he1, he0, hf1, -⟩
  have hP1 : discBaseNormSpace.Pos ![1, 0, 1] := by
    rw [disc_pos_iff, vec3_apply_two]; norm_num
  have hP2 : discBaseNormSpace.Pos ![-1, 0, 1] := by
    rw [disc_pos_iff, vec3_apply_two]; norm_num
  have hP4 : discBaseNormSpace.Pos ![0, -1, 1] := by
    rw [disc_pos_iff, vec3_apply_two]; norm_num
  have hQ : discBaseNormSpace.Pos ![-3 / 5, -4 / 5, 1] := by
    rw [disc_pos_iff, vec3_apply_two]; norm_num
  -- `h = 0` at `(-1, 0, 1)`
  have a1 := he1 ![-1, 0, 1]
  have a2 := hpos (true, true) _ hP2
  have a3 := hpos (true, false) _ hP2
  simp only [discFirst, squareForm_apply, vec3_apply_two] at a1
  norm_num at a1
  have z2 : g (true, true) ![-1, 0, 1] = 0 := by linarith
  -- `h = 0` at `(0, -1, 1)`
  have b1 := hf1 ![0, -1, 1]
  have b2 := hpos (true, true) _ hP4
  have b3 := hpos (false, true) _ hP4
  simp only [discSecond, squareForm_apply, vec3_apply_two] at b1
  norm_num at b1
  have z4 : g (true, true) ![0, -1, 1] = 0 := by linarith
  -- `h = 1 / 2` at `(1, 0, 1)`
  have c1 := he0 ![1, 0, 1]
  have c2 := hpos (false, true) _ hP1
  have c3 := hpos (false, false) _ hP1
  have c4 := hf1 ![1, 0, 1]
  simp only [discFirst, discSecond, squareForm_apply, disc_unit_apply, vec3_apply_two] at c1 c4
  norm_num at c1 c4
  have z1 : g (true, true) ![1, 0, 1] = 1 / 2 := by linarith
  -- linearity at `(-3/5, -4/5, 1)`
  have hcomb : (![-3 / 5, -4 / 5, 1] : Fin 3 → ℝ) =
      (-1 / 5 : ℝ) • ![1, 0, 1] + (2 / 5 : ℝ) • ![-1, 0, 1] + (4 / 5 : ℝ) • ![0, -1, 1] := by
    funext j
    fin_cases j <;> norm_num
  have hneg := hpos (true, true) _ hQ
  rw [hcomb, map_add, map_add, map_smul, map_smul, map_smul, z1, z2, z4] at hneg
  norm_num at hneg

/-- No linear equivalence carries the disc cone and its unit onto a finite classical model. A call
of `all_pairs_joint_of_classical_equiv` (which has no premise), against
`disc_coordinates_incompatible`. -/
theorem disc_not_classical_equiv :
    ¬ ∃ (m : ℕ) (φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)),
      (∀ v, discBaseNormSpace.Pos v ↔
        (Models.ClassicalL2.classicalBaseNormSpace (Fin m)).Pos (φ v)) ∧
      (∀ v, discBaseNormSpace.unit v =
        (Models.ClassicalL2.classicalBaseNormSpace (Fin m)).unit (φ v)) := by
  rintro ⟨m, φ, h1, h2⟩
  exact disc_coordinates_incompatible
    (all_pairs_joint_of_classical_equiv φ h1 h2 discFirst discSecond)

/-- Boundary points are extreme: for `a, b` with `a0 ^ 2 + a1 ^ 2 ≤ a2 ^ 2`, `0 ≤ a2`, the same for
`b`, and `(a0 + b0) ^ 2 + (a1 + b1) ^ 2 = (a2 + b2) ^ 2`, the vector `a` is proportional to `a + b`:
`a0 * (a2 + b2) = a2 * (a0 + b0)` and `a1 * (a2 + b2) = a2 * (a1 + b1)`. -/
theorem disc_boundary_face {a0 a1 a2 b0 b1 b2 : ℝ} (ha : a0 ^ 2 + a1 ^ 2 ≤ a2 ^ 2) (ha2 : 0 ≤ a2)
    (hb : b0 ^ 2 + b1 ^ 2 ≤ b2 ^ 2) (hb2 : 0 ≤ b2)
    (hp : (a0 + b0) ^ 2 + (a1 + b1) ^ 2 = (a2 + b2) ^ 2) :
    a0 * (a2 + b2) = a2 * (a0 + b0) ∧ a1 * (a2 + b2) = a2 * (a1 + b1) := by
  have hi := disc_inner_le ha ha2 hb hb2
  have hX : a0 ^ 2 + a1 ^ 2 = a2 ^ 2 := by nlinarith
  have hY : b0 ^ 2 + b1 ^ 2 = b2 ^ 2 := by nlinarith
  have hD : a0 * b0 + a1 * b1 = a2 * b2 := by nlinarith
  have hsq : (a0 * b2 - b0 * a2) ^ 2 + (a1 * b2 - b1 * a2) ^ 2 = 0 := by
    linear_combination b2 ^ 2 * hX + a2 ^ 2 * hY - 2 * a2 * b2 * hD
  have e0 : a0 * b2 - b0 * a2 = 0 := by
    nlinarith [sq_nonneg (a0 * b2 - b0 * a2), sq_nonneg (a1 * b2 - b1 * a2)]
  have e1 : a1 * b2 - b1 * a2 = 0 := by
    nlinarith [sq_nonneg (a0 * b2 - b0 * a2), sq_nonneg (a1 * b2 - b1 * a2)]
  constructor
  · linear_combination e0
  · linear_combination e1

/-- The boundary point `(1 - k ^ 2, 2 k, 1 + k ^ 2)` of the disc cone. -/
noncomputable def discRay (k : ℝ) : Fin 3 → ℝ := ![1 - k ^ 2, 2 * k, 1 + k ^ 2]

/-- In a generating family of the disc cone, for every `k`, some vector `u` has `0 < u 2` and is
proportional to `discRay k`: `u 0 * (1 + k ^ 2) = u 2 * (1 - k ^ 2)` and
`u 1 * (1 + k ^ 2) = u 2 * (2 * k)`. -/
theorem disc_generator_on_ray {n : ℕ} {v : Fin n → Fin 3 → ℝ}
    (hv : ∀ w, discBaseNormSpace.Pos w ↔ ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ w = ∑ i, c i • v i)
    (k : ℝ) : ∃ i, 0 < v i 2 ∧ v i 0 * (1 + k ^ 2) = v i 2 * (1 - k ^ 2) ∧
      v i 1 * (1 + k ^ 2) = v i 2 * (2 * k) := by
  classical
  have hvpos : ∀ i, discBaseNormSpace.Pos (v i) := fun i =>
    (hv (v i)).2 ⟨Pi.single i 1, fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h], by simp [Pi.single_apply, ite_smul]⟩
  have hray : discBaseNormSpace.Pos (discRay k) := by
    rw [disc_pos_iff]
    simp only [discRay, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor
    · nlinarith
    · positivity
  obtain ⟨c, hc, hsum⟩ := (hv _).1 hray
  have h2 : (1 + k ^ 2 : ℝ) = ∑ i, c i * v i 2 := by
    have := congrFun hsum 2
    simpa [discRay, Finset.sum_apply] using this
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < c i * v i 2 := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, c i * v i 2 ≤ 0 := Finset.sum_nonpos hcon
    nlinarith [sq_nonneg k]
  have hci : 0 < c i := by
    rcases (hc i).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hi; exact absurd hi (lt_irrefl 0)
  have hvi2 : 0 < v i 2 := by
    rcases (hvpos i).2.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hi; exact absurd hi (lt_irrefl 0)
  -- the rest `discRay k - c i • v i` is in the cone
  have hrest : discBaseNormSpace.Pos (discRay k - c i • v i) := by
    refine (hv _).2 ⟨c - Pi.single i (c i), fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h, hc j]
    · rw [hsum]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      congr 1
      simp [Pi.single_apply, ite_smul]
  have ha := discBaseNormSpace.pos_smul hci.le (hvpos i)
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hrest
  have hp : ((c i • v i) 0 + (discRay k - c i • v i) 0) ^ 2 +
      ((c i • v i) 1 + (discRay k - c i • v i) 1) ^ 2 =
      ((c i • v i) 2 + (discRay k - c i • v i) 2) ^ 2 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, discRay, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec3_apply_two]
    ring
  obtain ⟨f0, f1⟩ := disc_boundary_face ha1 ha2 hb1 hb2 hp
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, discRay, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec3_apply_two] at f0 f1
  refine ⟨i, hvi2, ?_, ?_⟩
  · have : c i * (v i 0 * (1 + k ^ 2) - v i 2 * (1 - k ^ 2)) = 0 := by linear_combination f0
    have := (mul_eq_zero.1 this).resolve_left hci.ne'
    linarith
  · have : c i * (v i 1 * (1 + k ^ 2) - v i 2 * (2 * k)) = 0 := by linear_combination f1
    have := (mul_eq_zero.1 this).resolve_left hci.ne'
    linarith

/-- The disc cone is not finitely generated. Every vector of a generating family `v : Fin n → _`
lies on at most one of the boundary rays through `discRay k`, `k = 0, 1, …, n`, and each of these
`n + 1` rays carries one (`disc_generator_on_ray`); pigeonhole. -/
theorem disc_not_finitelyGenerated : ¬ FinitelyGenerated discBaseNormSpace := by
  rintro ⟨n, v, hv⟩
  choose f hf0 hf1 hf2 using fun k : Fin (n + 1) => disc_generator_on_ray hv ((k : ℕ) : ℝ)
  have hinj : Function.Injective f := by
    intro k k' hkk
    have e1 := hf1 k
    have e2 := hf1 k'
    rw [hkk] at e1
    set u := v (f k')
    set x : ℝ := ((k : ℕ) : ℝ)
    set y : ℝ := ((k' : ℕ) : ℝ)
    have hu : 0 < u 2 := hf0 k'
    have h : u 2 * (2 * (y ^ 2 - x ^ 2)) = 0 := by
      linear_combination (-(1 + y ^ 2)) * e1 + (1 + x ^ 2) * e2
    have hxy : x ^ 2 = y ^ 2 := by
      have := (mul_eq_zero.1 h).resolve_left hu.ne'
      linarith
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have : x = y := by nlinarith
    exact Fin.ext (Nat.cast_injective this)
  have := Fintype.card_le_of_injective f hinj
  simp at this

/-- The disc cone has a pair of effects with no joint table, obtained from the general theorem: a
call of `exists_incompatible_pair_of_not_finitelyGenerated` with `disc_dualClosed`,
`disc_boundedStates` and `disc_not_finitelyGenerated` (finite dimension is an instance). The pair
`discFirst`, `discSecond` of `disc_coordinates_incompatible` is one such pair, proved directly. -/
theorem disc_has_incompatible_pair :
    ∃ e f : Effect discBaseNormSpace, ¬ JointEffectCompatible discBaseNormSpace e f :=
  exists_incompatible_pair_of_not_finitelyGenerated disc_dualClosed disc_boundedStates
    disc_not_finitelyGenerated

end LayerJoins

#print axioms LayerJoins.disc_boundedStates
#print axioms LayerJoins.disc_dualClosed
#print axioms LayerJoins.disc_coordinates_incompatible
#print axioms LayerJoins.disc_not_classical_equiv
#print axioms LayerJoins.disc_not_finitelyGenerated
#print axioms LayerJoins.disc_has_incompatible_pair
