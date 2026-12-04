import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Local Orthogonality (`LO`), Two-Copy PR-Box Refutation, Quantum Satisfaction, and the Almost-Quantum Boundary Firewall

This module formalizes the Local Orthogonality (`LO`) principle (Fritz et al. 2013) in Lean 4
and establishes its compositional structure, quantum satisfaction, and static boundary:

1. **Events & Local Orthogonality (`LOEvent`, `LocallyOrthogonal`, `PairwiseLO`):**
   Two `m`-party events `e₁, e₂ : LOEvent m` are locally orthogonal if some party `i : Fin m`
   receives the same setting (`e₁.x i = e₂.x i`) and produces distinct outcomes (`e₁.a i ≠ e₂.a i`).
2. **Single-Copy Blindness (`prBox_satisfies_lo1`):**
   The Popescu–Rohrlich (`PR`) box satisfies `LO₁`: every pairwise locally orthogonal list of
   events `L : List (LOEvent 2)` has total PR-box probability at most `1` (in fact at most `2`
   valid events can be pairwise locally orthogonal).
3. **Two-Copy Compositional Kill (`prBox_two_copies_violates_lo2`):**
   Two independent copies `PR ⊗ PR` violate `LO₂`: the 5-event clique `lo2Clique` is
   pairwise locally orthogonal and sums to `5 / 4 > 1`.
4. **Quantitative Isotropic `LO₂` Threshold (`lo2Clique_iso_sum`, `isotropic_lo2_threshold`,
   `tsirelson_satisfies_lo2_clique`):**
   On isotropic boxes with bias `E`, the specific 5-event (10-pair) clique `lo2Clique` sums to
   `5 * ((1 + E) / 4) ^ 2`, exceeding `1` for `0 ≤ E` iff `4 / √5 - 1 < E` (the exact threshold
   for this clique on the isotropic family, not all two-copy `LO` inequalities on general
   no-signaling boxes), while at the Tsirelson bias `E = 1 / √2` the sum is `≤ 1`.
5. **Quantum Projective `LO` Satisfaction (`quantum_projective_satisfies_lo`):**
   For arbitrary finite party counts `m` and arbitrary finite local Hilbert dimensions
   `d : Fin m → Type*`, restricted to binary inputs (`x_i : Bool`) and binary outcomes
   (`a_i : Bool`), local orthogonal projection families and any global `DensityState (∀ i, d i)`
   yield mutually orthogonal tensor-product projectors `P(e₁) * P(e₂) = 0` whose sum is a star
   projection and whose Born probabilities satisfy `∑_{e ∈ L} Re Tr(P(e) ρ) ≤ 1`.
6. **Almost-Quantum ($\tilde{Q}$) `ParamIndep` Boundary Schema (`almost_quantum_lo_boundary_firewall`,
   `almost_quantum_static_law_cannot_separate`):**
   Via `Becoming.Kernel.Modal.ParamIndep`, formalizes the logical boundary schema showing that
   static device-independent conditions (`NS + LO₁ + LO₂ + TsirelsonCeiling`) on `BipartiteTable`
   probability tables do not constrain an external realization-model tag `tag : Bool` (witnessed
   by `isoBoxProb1 0`, the uniform quantum-realizable box). This does not construct an actual
   `\tilde{Q} \setminus Q` correlation table inside Lean; external physical `\tilde{Q} \setminus Q`
   correlations satisfying `LO` and the Tsirelson bound come from Navascués et al. (2015).
-/

namespace QuantumUniqueness

open scoped BigOperators Matrix
open QuantumOperatorLayer

/-! ## Section 1: Events and Local Orthogonality -/

/-- A bipartite/multipartite measurement event with `m` parties, binary outcomes `a`,
and binary settings `x`. -/
structure LOEvent (m : ℕ) where
  a : Fin m → Bool
  x : Fin m → Bool

/-- Two `m`-party events are locally orthogonal if at least one party `i : Fin m`
receives the same input setting and outputs different results. -/
def LocallyOrthogonal {m : ℕ} (e₁ e₂ : LOEvent m) : Prop :=
  ∃ i : Fin m, e₁.x i = e₂.x i ∧ e₁.a i ≠ e₂.a i

/-- Local orthogonality is symmetric. -/
theorem locallyOrthogonal_symm {m : ℕ} {e₁ e₂ : LOEvent m}
    (h : LocallyOrthogonal e₁ e₂) : LocallyOrthogonal e₂ e₁ := by
  rcases h with ⟨i, hx, ha⟩
  exact ⟨i, hx.symm, ha.symm⟩

/-- A list of events is pairwise locally orthogonal (`LO`). -/
def PairwiseLO {m : ℕ} (L : List (LOEvent m)) : Prop :=
  L.Pairwise LocallyOrthogonal

/-! ## Section 2: PR-Box and Isotropic Box Probabilities -/

/-- Single-copy Popescu–Rohrlich (`PR`) box probability `p(a, b | x, y)`. -/
noncomputable def prBoxProb1 (a b x y : Bool) : ℝ :=
  if (xor a b = (x && y)) then (1 / 2 : ℝ) else 0

/-- Single-copy `PR`-box probability of a 2-party event `e : LOEvent 2`. -/
noncomputable def prBoxEventProb1 (e : LOEvent 2) : ℝ :=
  prBoxProb1 (e.a 0) (e.a 1) (e.x 0) (e.x 1)

/-- Two-copy independent `PR ⊗ PR` probability of a 4-party event `e : LOEvent 4`,
where indices `0, 1` are copy 1 and indices `2, 3` are copy 2. -/
noncomputable def prBoxEventProb2 (e : LOEvent 4) : ℝ :=
  prBoxProb1 (e.a 0) (e.a 1) (e.x 0) (e.x 1) *
    prBoxProb1 (e.a 2) (e.a 3) (e.x 2) (e.x 3)

/-- Single-copy isotropic box probability with CHSH-correlator bias `E : ℝ`. -/
noncomputable def isoBoxProb1 (E : ℝ) (a b x y : Bool) : ℝ :=
  (1 + (if xor a b = (x && y) then E else -E)) / 4

/-- Two-copy independent isotropic box probability of a 4-party event `e : LOEvent 4`. -/
noncomputable def isoBoxEventProb2 (E : ℝ) (e : LOEvent 4) : ℝ :=
  isoBoxProb1 E (e.a 0) (e.a 1) (e.x 0) (e.x 1) *
    isoBoxProb1 E (e.a 2) (e.a 3) (e.x 2) (e.x 3)

/-! ## Section 3: Single-Copy Blindness (`prBox_satisfies_lo1`) -/

/-- Boolean support predicate for a single-copy `PR`-box event. -/
def prBoxValid1 (e : LOEvent 2) : Bool :=
  decide (xor (e.a 0) (e.a 1) = (e.x 0 && e.x 1))

theorem prBoxEventProb1_eq_of_valid {e : LOEvent 2} (h : prBoxValid1 e = true) :
    prBoxEventProb1 e = 1 / 2 := by
  simp only [prBoxEventProb1, prBoxProb1]
  have hEq : xor (e.a 0) (e.a 1) = (e.x 0 && e.x 1) := by
    simpa [prBoxValid1] using h
  simp [hEq]

theorem prBoxEventProb1_eq_of_invalid {e : LOEvent 2} (h : prBoxValid1 e = false) :
    prBoxEventProb1 e = 0 := by
  simp only [prBoxEventProb1, prBoxProb1]
  have hNe : xor (e.a 0) (e.a 1) ≠ (e.x 0 && e.x 1) := by
    simpa [prBoxValid1] using h
  simp [hNe]

theorem prBoxEventProb1_sum_eq_filter_length (L : List (LOEvent 2)) :
    (L.map prBoxEventProb1).sum = ((L.filter prBoxValid1).length : ℝ) * (1 / 2 : ℝ) := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    cases hv : prBoxValid1 e
    · simp [hv, prBoxEventProb1_eq_of_invalid hv, ih]
    · simp [hv, prBoxEventProb1_eq_of_valid hv, ih]
      ring

theorem bool_triple_ne_impossible {b₁ b₂ b₃ : Bool}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) : False := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all

theorem bool_eq_of_ne_left {b₁ b₂ b₃ : Bool}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) : b₂ = b₃ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all

theorem xor_eq_ne_impossible {a₁ b₁ a₂ b₂ : Bool}
    (hxor : xor a₁ b₁ = xor a₂ b₂) (ha : a₁ = a₂) (hb : b₁ ≠ b₂) : False := by
  subst ha
  cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- No three valid single-copy `PR`-box events can be pairwise locally orthogonal. -/
theorem prBox1_lo_triple_impossible (e₁ e₂ e₃ : LOEvent 2)
    (hv1 : prBoxValid1 e₁ = true) (hv2 : prBoxValid1 e₂ = true) (hv3 : prBoxValid1 e₃ = true)
    (h12 : LocallyOrthogonal e₁ e₂)
    (h13 : LocallyOrthogonal e₁ e₃)
    (h23 : LocallyOrthogonal e₂ e₃) : False := by
  have heq1 : xor (e₁.a 0) (e₁.a 1) = (e₁.x 0 && e₁.x 1) := by simpa [prBoxValid1] using hv1
  have heq2 : xor (e₂.a 0) (e₂.a 1) = (e₂.x 0 && e₂.x 1) := by simpa [prBoxValid1] using hv2
  have heq3 : xor (e₃.a 0) (e₃.a 1) = (e₃.x 0 && e₃.x 1) := by simpa [prBoxValid1] using hv3
  rcases h12 with ⟨i12, hx12, ha12⟩
  rcases h13 with ⟨i13, hx13, ha13⟩
  rcases h23 with ⟨i23, hx23, ha23⟩
  rcases (by fin_cases i12 <;> simp : i12 = 0 ∨ i12 = 1) with rfl | rfl <;>
  rcases (by fin_cases i13 <;> simp : i13 = 0 ∨ i13 = 1) with rfl | rfl <;>
  rcases (by fin_cases i23 <;> simp : i23 = 0 ∨ i23 = 1) with rfl | rfl
  · exact bool_triple_ne_impossible ha12 ha13 ha23
  · have ha23' : e₂.a 0 = e₃.a 0 := bool_eq_of_ne_left ha12 ha13
    have hxor : xor (e₂.a 0) (e₂.a 1) = xor (e₃.a 0) (e₃.a 1) := by
      rw [heq2, heq3, hx12.symm.trans hx13, hx23]
    exact xor_eq_ne_impossible hxor ha23' ha23
  · have ha13' : e₁.a 0 = e₃.a 0 := bool_eq_of_ne_left (Ne.symm ha12) ha23
    have hxor : xor (e₁.a 0) (e₁.a 1) = xor (e₃.a 0) (e₃.a 1) := by
      rw [heq1, heq3, hx12.trans hx23, hx13]
    exact xor_eq_ne_impossible hxor ha13' ha13
  · have hb12' : e₁.a 1 = e₂.a 1 := bool_eq_of_ne_left (Ne.symm ha13) (Ne.symm ha23)
    have hxor : xor (e₁.a 0) (e₁.a 1) = xor (e₂.a 0) (e₂.a 1) := by
      rw [heq1, heq2, hx12, hx13.trans hx23.symm]
    exact xor_eq_ne_impossible (by simpa [Bool.xor_comm] using hxor) hb12' ha12
  · have ha12' : e₁.a 0 = e₂.a 0 := bool_eq_of_ne_left (Ne.symm ha13) (Ne.symm ha23)
    have hxor : xor (e₁.a 0) (e₁.a 1) = xor (e₂.a 0) (e₂.a 1) := by
      rw [heq1, heq2, hx13.trans hx23.symm, hx12]
    exact xor_eq_ne_impossible hxor ha12' ha12
  · have ha13' : e₁.a 1 = e₃.a 1 := bool_eq_of_ne_left (Ne.symm ha12) ha23
    have hxor : xor (e₁.a 0) (e₁.a 1) = xor (e₃.a 0) (e₃.a 1) := by
      rw [heq1, heq3, hx13, hx12.trans hx23]
    exact xor_eq_ne_impossible (by simpa [Bool.xor_comm] using hxor) ha13' ha13
  · have hb23' : e₂.a 1 = e₃.a 1 := bool_eq_of_ne_left ha12 ha13
    have hxor : xor (e₂.a 0) (e₂.a 1) = xor (e₃.a 0) (e₃.a 1) := by
      rw [heq2, heq3, hx23, hx12.symm.trans hx13]
    exact xor_eq_ne_impossible (by simpa [Bool.xor_comm] using hxor) hb23' ha23
  · exact bool_triple_ne_impossible ha12 ha13 ha23

theorem prBox1_valid_pairwise_length_le_two (L : List (LOEvent 2))
    (hLO : PairwiseLO L) (hVal : ∀ e ∈ L, prBoxValid1 e = true) :
    L.length ≤ 2 := by
  match L with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | e₁ :: e₂ :: e₃ :: rest =>
    exfalso
    have hLO1 := List.pairwise_cons.mp hLO
    have hLO2 := List.pairwise_cons.mp hLO1.2
    have h12 : LocallyOrthogonal e₁ e₂ := hLO1.1 e₂ (by simp)
    have h13 : LocallyOrthogonal e₁ e₃ := hLO1.1 e₃ (by simp)
    have h23 : LocallyOrthogonal e₂ e₃ := hLO2.1 e₃ (by simp)
    have hv1 : prBoxValid1 e₁ = true := hVal e₁ (by simp)
    have hv2 : prBoxValid1 e₂ = true := hVal e₂ (by simp)
    have hv3 : prBoxValid1 e₃ = true := hVal e₃ (by simp)
    exact prBox1_lo_triple_impossible e₁ e₂ e₃ hv1 hv2 hv3 h12 h13 h23

/-- **Single-Copy Blindness (`prBox_satisfies_lo1`):**
Every pairwise locally orthogonal list of 2-party events has total `PR`-box probability
at most `1`. Thus `LO₁` alone cannot rule out the `PR` box. -/
theorem prBox_satisfies_lo1 (L : List (LOEvent 2)) (hLO : PairwiseLO L) :
    (L.map prBoxEventProb1).sum ≤ 1 := by
  rw [prBoxEventProb1_sum_eq_filter_length]
  have hFiltLO : PairwiseLO (L.filter prBoxValid1) :=
    hLO.sublist (List.filter_sublist)
  have hFiltVal : ∀ e ∈ L.filter prBoxValid1, prBoxValid1 e = true := by
    intro e he
    exact (List.mem_filter.mp he).2
  have hLen : (L.filter prBoxValid1).length ≤ 2 :=
    prBox1_valid_pairwise_length_le_two (L.filter prBoxValid1) hFiltLO hFiltVal
  have hReal : ((L.filter prBoxValid1).length : ℝ) ≤ 2 := by exact_mod_cast hLen
  linarith

/-! ## Section 4: Two-Copy Compositional Kill (`prBox_two_copies_violates_lo2`) -/

/-- Helper constructor for `Fin 4 → Bool`. -/
def vec4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

/-- Helper constructor for a 4-party event `(a₀, a₁, a₂, a₃ | x₀, x₁, x₂, x₃)`. -/
def mkLOEvent4 (a0 a1 a2 a3 x0 x1 x2 x3 : Bool) : LOEvent 4 where
  a := vec4 a0 a1 a2 a3
  x := vec4 x0 x1 x2 x3

/-- The specific 5-event (10-pair) locally orthogonal clique witnessing `LO₂` violation by two
`PR`-box copies (and yielding the threshold `4 / √5 - 1` on the isotropic box family). -/
def lo2Clique : List (LOEvent 4) :=
  [ mkLOEvent4 false false false false false false false false
  , mkLOEvent4 true  true  false false false false false true
  , mkLOEvent4 false false true  true  false true  true  false
  , mkLOEvent4 true  true  false true  true  false true  true
  , mkLOEvent4 false true  true  true  true  true  false false ]

/-- The 5-event clique `lo2Clique` is pairwise locally orthogonal. -/
theorem lo2Clique_pairwise_lo : PairwiseLO lo2Clique := by
  dsimp only [PairwiseLO, lo2Clique]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil))))
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by decide⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨3, by decide⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨1, by decide⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨2, by decide⟩
          · exact nomatch hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by decide⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨3, by decide⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨2, by decide⟩
        · exact nomatch hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨2, by decide⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨1, by decide⟩
      · exact nomatch hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by decide⟩
    · exact nomatch hb

/-- The `PR ⊗ PR` probability sum over `lo2Clique` equals `5 / 4`. -/
theorem lo2Clique_prBox_sum : (lo2Clique.map prBoxEventProb2).sum = 5 / 4 := by
  simp [lo2Clique, prBoxEventProb2, prBoxProb1, mkLOEvent4, vec4]
  norm_num

/-- **Two-Copy Compositional Kill (`prBox_two_copies_violates_lo2`):**
Two independent copies of the `PR` box violate `LO₂` via the 5-event clique `lo2Clique`. -/
theorem prBox_two_copies_violates_lo2 :
    ∃ L : List (LOEvent 4), PairwiseLO L ∧ 1 < (L.map prBoxEventProb2).sum := by
  refine ⟨lo2Clique, lo2Clique_pairwise_lo, ?_⟩
  rw [lo2Clique_prBox_sum]
  norm_num

/-! ## Section 5: Quantitative Isotropic `LO₂` Threshold -/

/-- For any isotropic bias `E : ℝ`, `lo2Clique` sums to `5 * ((1 + E) / 4) ^ 2`. -/
theorem lo2Clique_iso_sum (E : ℝ) :
    (lo2Clique.map (isoBoxEventProb2 E)).sum = 5 * ((1 + E) / 4) ^ 2 := by
  simp [lo2Clique, isoBoxEventProb2, isoBoxProb1, mkLOEvent4, vec4]
  ring

/-- For `0 ≤ E`, the isotropic box violates `LO₂` on the specific 5-event (10-pair) clique
`lo2Clique` iff `4 / √5 - 1 < E`. This is the exact threshold for `lo2Clique` on the isotropic
box family (not a characterization of all two-copy `LO` inequalities on general no-signaling
boxes). -/
theorem isotropic_lo2_threshold (E : ℝ) (hE : 0 ≤ E) :
    1 < (lo2Clique.map (isoBoxEventProb2 E)).sum ↔ 4 / Real.sqrt 5 - 1 < E := by
  rw [lo2Clique_iso_sum]
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have htarget_pos : 0 < 4 / Real.sqrt 5 := div_pos (by norm_num) hsqrt5_pos
  have htarget_sq : (4 / Real.sqrt 5) ^ 2 = 16 / 5 := by
    rw [div_pow, hsqrt5_sq]
    norm_num
  have hE1_pos : 0 < 1 + E := by linarith
  have hrewrite : 5 * ((1 + E) / 4) ^ 2 = 5 * (1 + E) ^ 2 / 16 := by ring
  rw [hrewrite]
  constructor
  · intro hlt
    have hsq : (4 / Real.sqrt 5) ^ 2 < (1 + E) ^ 2 := by
      rw [htarget_sq]
      linarith
    have hlt_abs : 4 / Real.sqrt 5 < 1 + E := by
      nlinarith
    linarith
  · intro hgt
    have hlt1 : 4 / Real.sqrt 5 < 1 + E := by linarith
    have hsq : (4 / Real.sqrt 5) ^ 2 < (1 + E) ^ 2 := by
      nlinarith
    rw [htarget_sq] at hsq
    linarith

/-- At the Tsirelson bias `E = 1 / √2`, the isotropic box satisfies `LO₂` on the specific 5-event
(10-pair) clique `lo2Clique` (since `1 / √2 ≤ 4 / √5 - 1`). -/
theorem tsirelson_satisfies_lo2_clique :
    (lo2Clique.map (isoBoxEventProb2 (1 / Real.sqrt 2))).sum ≤ 1 := by
  rw [lo2Clique_iso_sum]
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs_pos
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_le : (10 * Real.sqrt 2) ^ 2 ≤ 17 ^ 2 := by
    rw [mul_pow, hs_sq]
    norm_num
  have h10s : 10 * Real.sqrt 2 ≤ 17 := by
    nlinarith [hsq_le, hs_pos]
  have hfrac : ((1 + 1 / Real.sqrt 2) / 4) ^ 2 = (3 + 2 * Real.sqrt 2) / 32 := by
    field_simp [hs_ne]
    nlinarith [hs_sq]
  rw [hfrac]
  linarith

/-! ## Section 6: Quantum Projective `LO` Satisfaction -/

/-- `m`-fold tensor product of local matrices `A i : Matrix (d i) (d i) ℂ` on the product
basis `∀ i : Fin m, d i`. -/
def tensorProdMatrix {m : ℕ} {d : Fin m → Type*}
    (A : (i : Fin m) → Matrix (d i) (d i) ℂ) :
    Matrix (∀ i, d i) (∀ i, d i) ℂ :=
  Matrix.of fun u v => ∏ i : Fin m, A i (u i) (v i)

/-- Matrix multiplication distributes componentwise across `tensorProdMatrix`. -/
theorem tensorProdMatrix_mul {m : ℕ} {d : Fin m → Type*}
    [∀ i, Fintype (d i)]
    (A B : (i : Fin m) → Matrix (d i) (d i) ℂ) :
    tensorProdMatrix A * tensorProdMatrix B = tensorProdMatrix (fun i => A i * B i) := by
  ext u w
  simp only [tensorProdMatrix, Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ v : ∀ i, d i, (∏ i, A i (u i) (v i)) * (∏ i, B i (v i) (w i))
        = ∑ v : ∀ i, d i, ∏ i, A i (u i) (v i) * B i (v i) (w i) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin m, ∑ x : d i, A i (u i) x * B i x (w i) := by
      exact (Fintype.prod_sum fun i x => A i (u i) x * B i x (w i)).symm

/-- Conjugate transpose distributes componentwise across `tensorProdMatrix`. -/
theorem tensorProdMatrix_conjTranspose {m : ℕ} {d : Fin m → Type*}
    (A : (i : Fin m) → Matrix (d i) (d i) ℂ) :
    (tensorProdMatrix A)ᴴ = tensorProdMatrix (fun i => (A i)ᴴ) := by
  ext u v
  simp only [tensorProdMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- If any factor of `tensorProdMatrix` is `0`, the tensor product matrix is `0`. -/
theorem tensorProdMatrix_eq_zero_of_factor {m : ℕ} {d : Fin m → Type*}
    (A : (i : Fin m) → Matrix (d i) (d i) ℂ) (i₀ : Fin m) (h0 : A i₀ = 0) :
    tensorProdMatrix A = 0 := by
  ext u v
  simp only [tensorProdMatrix, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [h0]
  simp

/-- The tensor product of local star projections is a star projection. -/
theorem tensorProdMatrix_isStarProjection {m : ℕ} {d : Fin m → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (A : (i : Fin m) → Matrix (d i) (d i) ℂ)
    (hA : ∀ i, IsStarProjection (A i)) :
    IsStarProjection (tensorProdMatrix A) := by
  refine ⟨?_, ?_⟩
  · change tensorProdMatrix A * tensorProdMatrix A = tensorProdMatrix A
    rw [tensorProdMatrix_mul]
    congr 1
    funext i
    exact (hA i).isIdempotentElem
  · change (tensorProdMatrix A)ᴴ = tensorProdMatrix A
    rw [tensorProdMatrix_conjTranspose]
    congr 1
    funext i
    exact (isHermitian_of_starProjection (hA i)).eq

/-- Tensor-product projector associated with an `m`-party event `e : LOEvent m` and local
orthogonal projection families `proj i x`. -/
def loTensorProj {m : ℕ} {d : Fin m → Type*}
    (proj : (i : Fin m) → Bool → Bool → Matrix (d i) (d i) ℂ)
    (e : LOEvent m) : Matrix (∀ i, d i) (∀ i, d i) ℂ :=
  tensorProdMatrix (fun i => proj i (e.x i) (e.a i))

/-- Each `loTensorProj e` is a star projection when local families are orthogonal projection families. -/
theorem loTensorProj_isStarProjection {m : ℕ} {d : Fin m → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (proj : (i : Fin m) → Bool → Bool → Matrix (d i) (d i) ℂ)
    (hproj : ∀ i x, IsOrthoProjFamily (proj i x))
    (e : LOEvent m) :
    IsStarProjection (loTensorProj proj e) :=
  tensorProdMatrix_isStarProjection _ (fun i => (hproj i (e.x i)).1 (e.a i))

/-- Locally orthogonal events yield mutually orthogonal tensor-product projectors. -/
theorem loTensorProj_mul_eq_zero {m : ℕ} {d : Fin m → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (proj : (i : Fin m) → Bool → Bool → Matrix (d i) (d i) ℂ)
    (hproj : ∀ i x, IsOrthoProjFamily (proj i x))
    {e₁ e₂ : LOEvent m} (hLO : LocallyOrthogonal e₁ e₂) :
    loTensorProj proj e₁ * loTensorProj proj e₂ = 0 := by
  rcases hLO with ⟨i, hx, ha⟩
  simp only [loTensorProj, tensorProdMatrix_mul]
  refine tensorProdMatrix_eq_zero_of_factor _ i ?_
  rw [← hx]
  exact (hproj i (e₁.x i)).2.2 (e₁.a i) (e₂.a i) ha

theorem mul_list_sum_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (L : List (Matrix N N ℂ)) (h : ∀ M ∈ L, A * M = 0) :
    A * L.sum = 0 := by
  induction L with
  | nil => simp
  | cons M rest ih =>
    simp only [List.sum_cons, Matrix.mul_add]
    rw [h M (by simp), ih (fun M' hM' => h M' (by simp [hM'])), add_zero]

theorem list_sum_mul_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    (L : List (Matrix N N ℂ)) (A : Matrix N N ℂ) (h : ∀ M ∈ L, M * A = 0) :
    L.sum * A = 0 := by
  induction L with
  | nil => simp
  | cons M rest ih =>
    simp only [List.sum_cons, Matrix.add_mul]
    rw [h M (by simp), ih (fun M' hM' => h M' (by simp [hM'])), add_zero]

theorem trace_map_sum_mul_re {N α : Type*} [Fintype N] [DecidableEq N]
    (L : List α) (P : α → Matrix N N ℂ) (R : Matrix N N ℂ) :
    ((L.map P).sum * R).trace.re = (L.map (fun e => (P e * R).trace.re)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, Complex.add_re, ih]

/-- The sum of a list of pairwise orthogonal star projections is a star projection. -/
theorem sum_pairwise_ortho_starProj {N : Type*} [Fintype N] [DecidableEq N]
    {α : Type*} (L : List α) (P : α → Matrix N N ℂ)
    (hProj : ∀ a, IsStarProjection (P a))
    (hOrtho : L.Pairwise (fun a b => P a * P b = 0 ∧ P b * P a = 0)) :
    IsStarProjection (L.map P).sum := by
  induction L with
  | nil =>
    refine ⟨?_, ?_⟩
    · change (0 : Matrix N N ℂ) * 0 = 0; simp
    · change (0 : Matrix N N ℂ)ᴴ = 0; simp
  | cons a rest ih =>
    have hCons := List.pairwise_cons.mp hOrtho
    have hRest : IsStarProjection (rest.map P).sum := ih hCons.2
    have hLeft : P a * (rest.map P).sum = 0 := by
      refine mul_list_sum_eq_zero (P a) (rest.map P) fun M hM => ?_
      rcases List.mem_map.mp hM with ⟨b, hb, rfl⟩
      exact (hCons.1 b hb).1
    have hRight : (rest.map P).sum * P a = 0 := by
      refine list_sum_mul_eq_zero (rest.map P) (P a) fun M hM => ?_
      rcases List.mem_map.mp hM with ⟨b, hb, rfl⟩
      exact (hCons.1 b hb).2
    simp only [List.map_cons, List.sum_cons]
    refine ⟨?_, ?_⟩
    · change (P a + (rest.map P).sum) * (P a + (rest.map P).sum) = P a + (rest.map P).sum
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        (hProj a).isIdempotentElem, hLeft, hRight, hRest.isIdempotentElem]
      abel
    · change (P a + (rest.map P).sum)ᴴ = P a + (rest.map P).sum
      rw [Matrix.conjTranspose_add, (isHermitian_of_starProjection (hProj a)).eq,
        (isHermitian_of_starProjection hRest).eq]

/-- **Quantum Projective `LO` Satisfaction (`quantum_projective_satisfies_lo`):**
Establishes Local Orthogonality for arbitrary finite party counts `m` and arbitrary finite local
Hilbert dimensions `d : Fin m → Type*`, restricted to **binary inputs (`x_i : Bool`) and binary
outcomes (`a_i : Bool`)**. Given local orthogonal projection families `proj i x`, any global
quantum state `ρ : DensityState (∀ i, d i)`, and any pairwise locally orthogonal list
`L : List (LOEvent m)`:
1. The tensor-product projectors `P(e) = loTensorProj proj e` are pairwise orthogonal (`P(e₁) * P(e₂) = 0`).
2. Their sum `(L.map P).sum` is a star projection.
3. The sum of Born probabilities satisfies `∑_{e ∈ L} Re Tr(P(e) ρ) ≤ 1`. -/
theorem quantum_projective_satisfies_lo {m : ℕ} {d : Fin m → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (proj : (i : Fin m) → Bool → Bool → Matrix (d i) (d i) ℂ)
    (hproj : ∀ i x, IsOrthoProjFamily (proj i x))
    (ρ : DensityState (∀ i, d i))
    (L : List (LOEvent m)) (hLO : PairwiseLO L) :
    L.Pairwise (fun e₁ e₂ => loTensorProj proj e₁ * loTensorProj proj e₂ = 0) ∧
    IsStarProjection (L.map (loTensorProj proj)).sum ∧
    (L.map (fun e => (loTensorProj proj e * ρ.mat).trace.re)).sum ≤ 1 := by
  have hMulZero : L.Pairwise (fun e₁ e₂ => loTensorProj proj e₁ * loTensorProj proj e₂ = 0) :=
    hLO.imp (fun {e₁ e₂} h => loTensorProj_mul_eq_zero proj hproj h)
  have hOrthoBoth :
      L.Pairwise (fun e₁ e₂ =>
        loTensorProj proj e₁ * loTensorProj proj e₂ = 0 ∧
        loTensorProj proj e₂ * loTensorProj proj e₁ = 0) :=
    hLO.imp (fun {e₁ e₂} h =>
      ⟨loTensorProj_mul_eq_zero proj hproj h,
       loTensorProj_mul_eq_zero proj hproj (locallyOrthogonal_symm h)⟩)
  have hSumProj : IsStarProjection (L.map (loTensorProj proj)).sum :=
    sum_pairwise_ortho_starProj L (loTensorProj proj)
      (loTensorProj_isStarProjection proj hproj) hOrthoBoth
  have hOneSubPSD : IsPosSemidef (1 - (L.map (loTensorProj proj)).sum) :=
    isPosSemidef_of_starProjection hSumProj.one_sub
  have hNonneg : 0 ≤ ((1 - (L.map (loTensorProj proj)).sum) * ρ.mat).trace.re :=
    hOneSubPSD.trace_mul_nonneg ρ.psd
  have hTraceEq :
      ((1 - (L.map (loTensorProj proj)).sum) * ρ.mat).trace.re =
        1 - (L.map (fun e => (loTensorProj proj e * ρ.mat).trace.re)).sum := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρ.trace_re]
    rw [trace_map_sum_mul_re]
  rw [hTraceEq] at hNonneg
  exact ⟨hMulZero, hSumProj, by linarith⟩

/-! ## Section 7: Honest Almost-Quantum ($\tilde{Q}$) Boundary Firewall -/

/-- A bipartite correlation table `p a b x y = P(a, b | x, y)` over binary settings and outcomes. -/
abbrev BipartiteTable := Bool → Bool → Bool → Bool → ℝ

/-- Normalization and nonnegativity of a bipartite correlation table. -/
def IsNormalizedNonneg (p : BipartiteTable) : Prop :=
  (∀ a b x y, 0 ≤ p a b x y) ∧ (∀ x y, ∑ a : Bool, ∑ b : Bool, p a b x y = 1)

/-- No-signaling (`NS`) conditions on a bipartite correlation table. -/
def IsNoSignaling (p : BipartiteTable) : Prop :=
  (∀ a x y₁ y₂, (∑ b : Bool, p a b x y₁) = (∑ b : Bool, p a b x y₂)) ∧
  (∀ b x₁ x₂ y, (∑ a : Bool, p a b x₁ y) = (∑ a : Bool, p a b x₂ y))

/-- Single-copy Local Orthogonality (`LO₁`) for a bipartite correlation table. -/
def SatisfiesLO1 (p : BipartiteTable) : Prop :=
  ∀ L : List (LOEvent 2), PairwiseLO L →
    (L.map (fun e => p (e.a 0) (e.a 1) (e.x 0) (e.x 1))).sum ≤ 1

/-- Two-copy Local Orthogonality (`LO₂`) for a bipartite correlation table. -/
def SatisfiesLO2 (p : BipartiteTable) : Prop :=
  ∀ L : List (LOEvent 4), PairwiseLO L →
    (L.map (fun e =>
      p (e.a 0) (e.a 1) (e.x 0) (e.x 1) * p (e.a 2) (e.a 3) (e.x 2) (e.x 3))).sum ≤ 1

/-- CHSH correlator at inputs `(x, y)`. -/
def tableChshCorr (p : BipartiteTable) (x y : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else -1) * p a b x y

/-- CHSH Bell functional `E(0,0) + E(0,1) + E(1,0) - E(1,1)`. -/
def chshValue (p : BipartiteTable) : ℝ :=
  tableChshCorr p false false + tableChshCorr p false true +
    tableChshCorr p true false - tableChshCorr p true true

/-- Tsirelson ceiling `|CHSH(p)| ≤ 2√2`. -/
def SatisfiesTsirelsonCeiling (p : BipartiteTable) : Prop :=
  |chshValue p| ≤ 2 * Real.sqrt 2

/-- Static device-independent conditions on `BipartiteTable` (`NSBox`) probability tables:
normalization/nonnegativity, no-signaling (`NS`), `LO₁`, `LO₂`, and the Tsirelson ceiling. -/
def StaticLOAndTsirelson (p : BipartiteTable) : Prop :=
  IsNormalizedNonneg p ∧ IsNoSignaling p ∧ SatisfiesLO1 p ∧ SatisfiesLO2 p ∧
    SatisfiesTsirelsonCeiling p

/-- Static device-independent condition `StaticLOAndTsirelson` paired with an external
realization-model tag `tag : Bool` (representing e.g. `Quantum` vs. `AlmostQuantumNotQuantum`).
Because the predicate ignores `tag`, it models static properties on `BipartiteTable` (`NSBox`)
tables that do not inspect realization membership. -/
def staticLawWithModelTag : BipartiteTable → Bool → Prop :=
  fun p _ => StaticLOAndTsirelson p

/-- `staticLawWithModelTag` is parameter-independent of the model-membership tag `tag : Bool`. -/
theorem staticLawWithModelTag_paramIndep :
    Becoming.Kernel.Modal.ParamIndep staticLawWithModelTag :=
  Becoming.Kernel.Modal.paramIndep_of_dynamics StaticLOAndTsirelson

/-- Local qubit computational-basis projector `|a⟩⟨a|` on `Fin 2`. -/
def compBasisProj (a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun k => if k = (if a then 1 else 0) then 1 else 0

/-- Setting-independent computational-basis measurement family on `Fin 2`. -/
def compBasisFamily (_i : Fin m) (_x a : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  compBasisProj a

theorem compBasisFamily_isOrthoProjFamily (m : ℕ) (i : Fin m) (x : Bool) :
    IsOrthoProjFamily (compBasisFamily i x) := by
  refine ⟨fun a => ?_, ?_, fun a b hab => ?_⟩
  · refine ⟨?_, ?_⟩
    · change compBasisProj a * compBasisProj a = compBasisProj a
      ext u v
      cases a <;> fin_cases u <;> fin_cases v <;> simp [compBasisProj]
    · change (compBasisProj a)ᴴ = compBasisProj a
      ext u v
      cases a <;> fin_cases u <;> fin_cases v <;> simp [compBasisProj]
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [compBasisFamily, compBasisProj]
  · ext u v
    cases a <;> cases b <;> fin_cases u <;> fin_cases v <;> simp_all [compBasisFamily, compBasisProj]

theorem tensorProdMatrix_compBasis_trace_maxMixed {m : ℕ}
    (a : Fin m → Bool) :
    (loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨a, fun _ => false⟩ *
      (DensityState.maxMixed (Fin m → Fin 2)).mat).trace.re =
      (1 / (2 ^ m : ℝ)) := by
  let k₀ : Fin m → Fin 2 := fun i => if a i then 1 else 0
  have hdiag : ∀ u v : Fin m → Fin 2,
      loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨a, fun _ => false⟩ u v =
        if u = k₀ ∧ v = k₀ then 1 else 0 := by
    intro u v
    simp only [loTensorProj, tensorProdMatrix, Matrix.of_apply, compBasisFamily, compBasisProj,
      Matrix.diagonal_apply]
    by_cases huv : u = k₀ ∧ v = k₀
    · rw [if_pos huv]
      refine Finset.prod_eq_one fun i _ => ?_
      have hui : u i = k₀ i := congrFun huv.1 i
      have hvi : v i = k₀ i := congrFun huv.2 i
      rw [hui, hvi]
      simp [k₀]
    · rw [if_neg huv]
      have hne : ∃ i, u i ≠ k₀ i ∨ v i ≠ k₀ i := by
        by_contra hAll
        push Not at hAll
        exact huv ⟨funext fun i => (hAll i).1, funext fun i => (hAll i).2⟩
      rcases hne with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases huv_i : u i = v i
      · have hv_ne : v i ≠ (if a i then 1 else 0) := by
          rcases hi with hu | hv
          · rw [← huv_i]; exact hu
          · exact hv
        simp [huv_i, hv_ne]
      · simp [huv_i]
  have htr : (loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨a, fun _ => false⟩).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single k₀]
    · rw [hdiag k₀ k₀, if_pos ⟨rfl, rfl⟩]
    · intro u _ hu
      rw [hdiag u u]
      simp [hu]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  have hmul :
      (loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨a, fun _ => false⟩ *
        (DensityState.maxMixed (Fin m → Fin 2)).mat).trace =
        ((1 / (Fintype.card (Fin m → Fin 2) : ℝ) : ℝ) : ℂ) *
          (loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨a, fun _ => false⟩).trace := by
    dsimp [DensityState.maxMixed]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.real_smul]
  rw [hmul, htr, mul_one, Complex.ofReal_re]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem compBasis_prob_independent_of_settings {m : ℕ} (e : LOEvent m) :
    (loTensorProj (d := fun _ => Fin 2) compBasisFamily e *
      (DensityState.maxMixed (Fin m → Fin 2)).mat).trace.re =
      (1 / (2 ^ m : ℝ)) := by
  have heq : loTensorProj (d := fun _ => Fin 2) compBasisFamily e =
      loTensorProj (d := fun _ => Fin 2) compBasisFamily ⟨e.a, fun _ => false⟩ := by
    ext u v
    simp [loTensorProj, tensorProdMatrix, compBasisFamily]
  rw [heq]
  exact tensorProdMatrix_compBasis_trace_maxMixed e.a

/-- Witness that `StaticLOAndTsirelson` is satisfiable: the uniform quantum-realizable box
`isoBoxProb1 0` (equal to `1 / 4` everywhere) satisfies all static conditions in
`StaticLOAndTsirelson`, with `LO₁` and `LO₂` proved via `quantum_projective_satisfies_lo`.
Note: this witnesses satisfiability via a uniform quantum-realizable box rather than
constructing a `\tilde{Q} \setminus Q` non-quantum correlation table inside Lean. -/
theorem uniformBox_satisfies_staticLOAndTsirelson :
    StaticLOAndTsirelson (isoBoxProb1 0) := by
  have hVal : ∀ a b x y : Bool, isoBoxProb1 0 a b x y = 1 / 4 := by
    intro a b x y
    simp [isoBoxProb1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b x y
    rw [hVal]
    norm_num
  · intro x y
    simp [hVal]
    norm_num
  · intro a x y₁ y₂
    simp [hVal]
  · intro b x₁ x₂ y
    simp [hVal]
  · intro L hLO
    have hq := (quantum_projective_satisfies_lo (m := 2) (d := fun _ => Fin 2)
      compBasisFamily (compBasisFamily_isOrthoProjFamily 2)
      (DensityState.maxMixed (Fin 2 → Fin 2)) L hLO).2.2
    have hMap :
        L.map (fun e => isoBoxProb1 0 (e.a 0) (e.a 1) (e.x 0) (e.x 1)) =
          L.map (fun e =>
            (loTensorProj (d := fun _ => Fin 2) compBasisFamily e *
              (DensityState.maxMixed (Fin 2 → Fin 2)).mat).trace.re) := by
      refine List.map_congr_left fun e _ => ?_
      rw [hVal, compBasis_prob_independent_of_settings e]
      norm_num
    rw [hMap]
    exact hq
  · intro L hLO
    have hq := (quantum_projective_satisfies_lo (m := 4) (d := fun _ => Fin 2)
      compBasisFamily (compBasisFamily_isOrthoProjFamily 4)
      (DensityState.maxMixed (Fin 4 → Fin 2)) L hLO).2.2
    have hMap :
        L.map (fun e =>
          isoBoxProb1 0 (e.a 0) (e.a 1) (e.x 0) (e.x 1) *
            isoBoxProb1 0 (e.a 2) (e.a 3) (e.x 2) (e.x 3)) =
          L.map (fun e =>
            (loTensorProj (d := fun _ => Fin 2) compBasisFamily e *
              (DensityState.maxMixed (Fin 4 → Fin 2)).mat).trace.re) := by
      refine List.map_congr_left fun e _ => ?_
      rw [hVal, hVal, compBasis_prob_independent_of_settings e]
      norm_num
    rw [hMap]
    exact hq
  · dsimp only [SatisfiesTsirelsonCeiling]
    have hchsh : chshValue (isoBoxProb1 0) = 0 := by
      simp [chshValue, tableChshCorr, hVal]
    rw [hchsh, abs_zero]
    positivity

/-- **Honest Almost-Quantum ($\tilde{Q}$) `ParamIndep` Boundary Schema (`almost_quantum_lo_boundary_firewall`):**
Formalizes a **logical `ParamIndep` boundary schema** showing that static device-independent
conditions (`StaticLOAndTsirelson`: `NS + LO₁ + LO₂ + TsirelsonCeiling`) on `BipartiteTable`
(`NSBox`) probability tables do not constrain an external realization-model tag `tag : Bool`,
witnessed by `isoBoxProb1 0` (the uniform quantum-realizable box).
This theorem does **not** construct an actual `\tilde{Q} \setminus Q` non-quantum correlation
table inside Lean; external physical `\tilde{Q} \setminus Q` correlations satisfying `LO` (and the
Tsirelson bound) come from Navascués et al. (2015). -/
theorem almost_quantum_lo_boundary_firewall :
    ¬ (∀ p tag, staticLawWithModelTag p tag → tag = true) := by
  exact staticLawWithModelTag_paramIndep.cannot_entail
    (d := isoBoxProb1 0) (v := true)
    uniformBox_satisfies_staticLOAndTsirelson
    (v₀ := false) (by decide : ¬ (false = true))

/-- **Parametric `ParamIndep` Static-Law Boundary Schema (`almost_quantum_static_law_cannot_separate`):**
Formalizes the general **logical `ParamIndep` boundary schema**: any satisfiable static law
`staticLaw : D → Bool → Prop` on `NSBox` / `BipartiteTable` probability tables that is
parameter-independent of an external realization-model tag `tag : Bool` cannot constrain `tag` to
be `true` (admitting the rival tag `tag = false`). Like `almost_quantum_lo_boundary_firewall`,
this is a logical non-entailment schema and does **not** construct an actual
`\tilde{Q} \setminus Q` non-quantum correlation table inside Lean; external physical
`\tilde{Q} \setminus Q` correlations satisfying `LO` (and Tsirelson) come from Navascués et al. (2015). -/
theorem almost_quantum_static_law_cannot_separate {D : Type*}
    (staticLaw : D → Bool → Prop)
    (hInd : Becoming.Kernel.Modal.ParamIndep staticLaw)
    {d : D} {tag : Bool} (hHolds : staticLaw d tag) :
    (staticLaw d false ∧ ¬ (false = true)) ∧
      ¬ (∀ d' tag', staticLaw d' tag' → tag' = true) := by
  refine ⟨hInd.admits_rival (Target := fun b => b = true) hHolds (v₀ := false)
    (by decide : ¬ (false = true)), ?_⟩
  exact hInd.cannot_entail (Target := fun b => b = true) hHolds (v₀ := false)
    (by decide : ¬ (false = true))

end QuantumUniqueness
