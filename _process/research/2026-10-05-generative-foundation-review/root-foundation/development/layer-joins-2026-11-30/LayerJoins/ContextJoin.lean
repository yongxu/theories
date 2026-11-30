import Becoming.Context
import Becoming.Quantum
import OperationalSpace.Models.QuantumL3
import ObservationalFidelity
import LayerJoins.SharpCompatibility

/-!
# Row LJ, lane C: the Mermin–Peres square on the classical and the quantum model

The `Init`-only core states the Mermin–Peres square relationally (`Becoming.Square.support`: a line's
three values have the line's parity; `Square.noGlobal`: no assignment to the nine cells has every
line's parity) and with integer 4×4 observables (`Square.obs`, `obs_sq`, `line_commute`,
`off_line_anticommute`, `line_product`). This file joins them to the Mathlib-side layers.

* **Classical side: deterministic, context-free readouts.** A readout family `read : C → U → V` gives
  the contextual world in which every context shows the same readouts (`readoutWorld`). Where the
  possibilities allow no global reading (`NoGlobal`), no point respects them
  (`classical_respects_none`, a recognition), and for every distribution over finitely many points
  some context's possibilities hold with probability strictly below `1`
  (`classical_some_context_unsure`).
* **Quantum side: the joint measurement of a line.** The core's observables cast to complex
  matrices (`cobs`; `toComplex_mul`), with their spectral projectors (`cproj`). On each line the
  products of the three cells' projectors (`lineProj l v`, eight outcomes `v : Fin 3 → Bool`) form
  an orthogonal projection family (`lineProj_isOrthoProjFamily`) whose marginals are the cells'
  projectors (`lineProj_marginal`), and vanish on every outcome whose parity is not the line's
  (`lineProj_eq_zero_of_not_support`, from the core's `line_product`). The Born weights of a density
  state (`lineDist`, equal to the operator layer's `orthoProjDist`) put mass `1` on the line's
  parity (`quantum_line_sure`), and two lines' marginals agree at a shared cell (`lineDist_agree`).
* **Joint measurability.** The projectors of two cells, for any values, have a joint table in the
  operational sense (`JointEffectCompatible`) iff the cells' observables commute
  (`square_joint_iff_commute_obs`, a call of lane B's `sharp_joint_iff_commute`), iff some line
  holds both cells (`square_joint_iff_same_line`, from the core's `line_commute` and
  `off_line_anticommute`).
* **The separation** (`square_not_classical`): no density state's line statistics are the
  statistics of a distribution over deterministic, context-free readouts of the nine cells. Its two
  steps are stated together in `square_separates`.
-/

namespace LayerJoins

open Becoming
open OperationalSpace OperationalSpace.Models.QuantumL3

universe u v w u'

/-! ## The classical side: deterministic, context-free readouts -/

/-- The contextual world of a family of deterministic, context-free readouts: in every context,
at the point `u`, claim `c` shows `read c u`. -/
def readoutWorld {U : Type u} {K : Type v} {C : Type w} {V : Type u'}
    (read : C → U → V) (within : K → C → Prop) : Contextual U K C V :=
  ⟨within, fun u _ c => read c u⟩

/-- A readout world glues at every point: the reading `fun c => read c u` agrees with every
context. -/
theorem readoutWorld_glues {U : Type u} {K : Type v} {C : Type w} {V : Type u'}
    (read : C → U → V) (within : K → C → Prop) (u : U) : (readoutWorld read within).Glues u :=
  ⟨fun c => read c u, fun _ _ _ => rfl⟩

/-- No point of a readout world respects possibilities that allow no global reading. Premise:
`NoGlobal support`. A recognition: for a readout world, respecting the possibilities at a point is
a global reading. -/
theorem classical_respects_none {U : Type u} {K : Type v} {C : Type w} {V : Type u'}
    {within : K → C → Prop} {support : K → (C → V) → Prop}
    (none : NoGlobal support) (read : C → U → V) (u : U) :
    ¬ (readoutWorld read within).Respects support u :=
  fun respects => none ⟨fun c => read c u, respects⟩

/-- For deterministic, context-free readouts on finitely many points and finitely many contexts,
with `support` decidable and `NoGlobal support`: for every `p : FinDist U`, the masses of "context
`k`'s possibilities fail at the readouts" summed over `k` are at least `1`. -/
theorem classical_not_sure {U : Type*} [Fintype U] {K : Type*} [Fintype K] {C V : Type*}
    {support : K → (C → V) → Prop} [∀ k f, Decidable (support k f)]
    (none : NoGlobal support) (read : C → U → V) (p : ObservationalFidelity.FinDist U) :
    1 ≤ ∑ k, ∑ u, (if support k (fun c => read c u) then 0 else p.w u) := by
  have hu : ∀ u, p.w u ≤ ∑ k, (if support k (fun c => read c u) then 0 else p.w u) := by
    intro u
    obtain ⟨k, hk⟩ : ∃ k, ¬ support k (fun c => read c u) := by
      by_contra h
      exact none ⟨fun c => read c u, fun k => not_not.mp fun hk => h ⟨k, hk⟩⟩
    have e : (if support k (fun c => read c u) then 0 else p.w u) = p.w u := if_neg hk
    calc p.w u = (if support k (fun c => read c u) then 0 else p.w u) := e.symm
      _ ≤ ∑ k', (if support k' (fun c => read c u) then 0 else p.w u) :=
        Finset.single_le_sum
          (f := fun k' => if support k' (fun c => read c u) then 0 else p.w u)
          (fun k' _ => by
            dsimp only
            split_ifs
            · exact le_rfl
            · exact p.nonneg u)
          (Finset.mem_univ k)
  calc (1 : ℝ) = ∑ u, p.w u := p.sum_eq_one.symm
    _ ≤ ∑ u, ∑ k, (if support k (fun c => read c u) then 0 else p.w u) :=
      Finset.sum_le_sum fun u _ => hu u
    _ = ∑ k, ∑ u, (if support k (fun c => read c u) then 0 else p.w u) := Finset.sum_comm

/-- Hence, for deterministic, context-free readouts, some context's possibilities hold with
probability strictly below `1`. Premises as in `classical_not_sure`. -/
theorem classical_some_context_unsure {U : Type*} [Fintype U] {K : Type*} [Fintype K] {C V : Type*}
    {support : K → (C → V) → Prop} [∀ k f, Decidable (support k f)]
    (none : NoGlobal support) (read : C → U → V) (p : ObservationalFidelity.FinDist U) :
    ∃ k, ∑ u, (if support k (fun c => read c u) then p.w u else 0) < 1 := by
  have split : ∀ k, ∑ u, (if support k (fun c => read c u) then p.w u else 0) +
      ∑ u, (if support k (fun c => read c u) then 0 else p.w u) = 1 := by
    intro k
    rw [← Finset.sum_add_distrib, ← p.sum_eq_one]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  obtain ⟨k, hk⟩ : ∃ k, 0 < ∑ u, (if support k (fun c => read c u) then 0 else p.w u) := by
    by_contra h
    have h1 := classical_not_sure none read p
    have h2 : ∑ k, ∑ u, (if support k (fun c => read c u) then 0 else p.w u) ≤ 0 :=
      Finset.sum_nonpos fun k _ => not_lt.mp fun hk => h ⟨k, hk⟩
    linarith
  exact ⟨k, by linarith [split k]⟩

/-- No readout family on the square's nine cells respects the six lines at any point. A call of
the core's `Square.noGlobal`. -/
theorem classical_no_square {U : Type u} (read : Square.Cell → U → Bool) (u : U) :
    ¬ (readoutWorld read Square.within).Respects Square.support u :=
  classical_respects_none Square.noGlobal read u

/-- The six lines are finitely many (scoped to `LayerJoins`). -/
scoped instance squareLineFintype : Fintype Square.Line :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 3)
    { toFun := fun s => Sum.elim Square.Line.row Square.Line.column s
      invFun := fun l => match l with
        | .row i => Sum.inl i
        | .column j => Sum.inr j
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun l => by cases l <;> rfl }

/-- A line's parity condition is decidable (scoped to `LayerJoins`). -/
scoped instance squareSupportDecidable (l : Square.Line) (f : Square.Cell → Bool) :
    Decidable (Square.support l f) :=
  inferInstanceAs (Decidable (Square.parity _ _ _ = Square.odd l))

/-! ## The core's integer observables, cast -/

open Square

/-- The entrywise cast of a core integer 4×4 matrix to a complex matrix. -/
def toComplex (A : Square.Mat4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (A i j : ℂ)

/-- The cast of the core's product `Mat4.mul` is the matrix product. -/
theorem toComplex_mul (A B : Square.Mat4) :
    toComplex (Square.Mat4.mul A B) = toComplex A * toComplex B := by
  ext i j
  simp only [toComplex, Square.Mat4.mul, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four,
    show Square.q₀ = (0 : Fin 4) from rfl, show Square.q₁ = (1 : Fin 4) from rfl,
    show Square.q₂ = (2 : Fin 4) from rfl, show Square.q₃ = (3 : Fin 4) from rfl]
  push_cast
  rfl

/-- Entrywise-same core matrices have the same cast. -/
theorem toComplex_same {A B : Square.Mat4} (h : Square.Mat4.Same A B) :
    toComplex A = toComplex B := by
  ext i j
  simp only [toComplex, Matrix.of_apply, h i j]

/-- The cast of the core's identity is the identity. -/
theorem toComplex_one : toComplex Square.Mat4.one = 1 := by
  ext i j
  simp only [toComplex, Square.Mat4.one, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The cast of the core's negative is the negative. -/
theorem toComplex_neg (A : Square.Mat4) : toComplex (Square.Mat4.neg A) = - toComplex A := by
  ext i j
  simp [toComplex, Square.Mat4.neg]

/-- The complex observable at a cell. -/
def cobs (c : Cell) : Matrix (Fin 4) (Fin 4) ℂ := toComplex (Square.obs c)

/-- The complex product of a line's three observables, in order along the line. -/
noncomputable def clineProduct (l : Line) : Matrix (Fin 4) (Fin 4) ℂ :=
  cobs (at_ l i0) * cobs (at_ l i1) * cobs (at_ l i2)

/-- Each line's complex product is `-1` where the line is odd and `1` elsewhere. By
`toComplex_mul` and a call of the core's `line_product` (whose cases are `row_product` and
`column_product`). -/
theorem quantum_square_lines (l : Line) :
    clineProduct l = if odd l then -1 else 1 := by
  unfold clineProduct cobs
  rw [← toComplex_mul, ← toComplex_mul]
  show toComplex (lineProduct l) = _
  rw [toComplex_same (line_product l)]
  split_ifs
  · rw [toComplex_neg, toComplex_one]
  · exact toComplex_one

/-- Each complex observable squares to `1`: a call of the core's `obs_sq`. -/
theorem cobs_sq (c : Cell) : cobs c * cobs c = 1 := by
  unfold cobs
  rw [← toComplex_mul, toComplex_same (obs_sq c.1 c.2), toComplex_one]

/-- The observables of a line commute: a call of the core's `line_commute` (whose cases are
`row_commute` and `column_commute`). -/
theorem cobs_line_commute (l : Line) (q q' : Fin 3) :
    cobs (at_ l q) * cobs (at_ l q') = cobs (at_ l q') * cobs (at_ l q) := by
  unfold cobs
  rw [← toComplex_mul, ← toComplex_mul, toComplex_same (line_commute l q q')]

/-- Observables at cells sharing no row and no column anticommute: a call of the core's
`off_line_anticommute`. -/
theorem cobs_off_line_anticommute {i j i' j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') :
    cobs (i, j) * cobs (i', j') = -(cobs (i', j') * cobs (i, j)) := by
  unfold cobs
  rw [← toComplex_mul, ← toComplex_mul, ← toComplex_neg,
    toComplex_same (off_line_anticommute i j i' j' hi hj)]

/-- The core's integer observables are symmetric. Checked here by evaluation on the integer
matrices (the core states no symmetry theorem). -/
theorem obs_symm : ∀ i j : Fin 3, ∀ k m : Fin 4, Square.obs (i, j) k m = Square.obs (i, j) m k := by
  decide

/-- Each complex observable is Hermitian: its integer entries are symmetric (`obs_symm`) and
real. -/
theorem cobs_hermitian (c : Cell) : QuantumOperatorLayer.IsHermitian (cobs c) := by
  unfold QuantumOperatorLayer.IsHermitian
  ext k m
  simp only [cobs, toComplex, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [obs_symm c.1 c.2 m k]
  simp

/-! ## Spectral projectors -/

/-- The core's sign as a complex number: `true` is `-1`, `false` is `1` (`Square.sign`, the
convention of `Square.Shows`). -/
theorem sign_false_complex : ((Square.sign false : ℤ) : ℂ) = 1 := by simp [Square.sign]

theorem sign_true_complex : ((Square.sign true : ℤ) : ℂ) = -1 := by simp [Square.sign]

/-- The projector onto the eigenvalue `sign b` of a matrix `A` with `A * A = 1`:
`(1/2) • (1 + sign b • A)`. -/
noncomputable def specProj (b : Bool) (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + ((Square.sign b : ℤ) : ℂ) • A)

theorem specProj_hermitian {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : QuantumOperatorLayer.IsHermitian A)
    (b : Bool) : QuantumOperatorLayer.IsHermitian (specProj b A) := by
  unfold QuantumOperatorLayer.IsHermitian specProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hA.eq]
  cases b <;> simp [Square.sign]

theorem specProj_idem {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A * A = 1) (b : Bool) :
    specProj b A * specProj b A = specProj b A := by
  unfold specProj
  cases b <;>
    simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, hA] <;>
    module

theorem specProj_add (A : Matrix (Fin 4) (Fin 4) ℂ) : specProj false A + specProj true A = 1 := by
  unfold specProj
  simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul]
  module

theorem specProj_mul {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A * A = 1) (b : Bool) :
    A * specProj b A = ((Square.sign b : ℤ) : ℂ) • specProj b A := by
  unfold specProj
  cases b <;>
    simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul, mul_smul_comm, mul_add,
      mul_one, mul_neg, hA] <;>
    module

theorem commute_specProj_right {A B : Matrix (Fin 4) (Fin 4) ℂ} (h : Commute A B) (b : Bool) :
    Commute A (specProj b B) :=
  (((Commute.one_right A).add_right (h.smul_right _))).smul_right _

theorem commute_specProj {A B : Matrix (Fin 4) (Fin 4) ℂ} (h : Commute A B) (b b' : Bool) :
    Commute (specProj b A) (specProj b' B) :=
  ((Commute.one_left _).add_left ((commute_specProj_right h b').smul_left _)).smul_left _

theorem specProj_orth {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A * A = 1) {a b : Bool} (h : a ≠ b) :
    specProj a A * specProj b A = 0 := by
  unfold specProj
  cases a <;> cases b
  · exact absurd rfl h
  · simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_neg, hA]
    module
  · simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, one_mul, mul_one, neg_mul, hA]
    module
  · exact absurd rfl h

/-- The spectral projector of the cell's observable for the value `b` (`true` meaning `-1`):
`(1/2) • (1 + sign b • cobs c)`. -/
noncomputable def cproj (c : Cell) (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ := specProj b (cobs c)

theorem cproj_hermitian (c : Cell) (b : Bool) : QuantumOperatorLayer.IsHermitian (cproj c b) :=
  specProj_hermitian (cobs_hermitian c) b

theorem cproj_idem (c : Cell) (b : Bool) : cproj c b * cproj c b = cproj c b :=
  specProj_idem (cobs_sq c) b

theorem cproj_add (c : Cell) : cproj c false + cproj c true = 1 := specProj_add (cobs c)

theorem cproj_true (c : Cell) : cproj c true = 1 - cproj c false := by
  rw [← cproj_add c]; abel

theorem cobs_mul_cproj (c : Cell) (b : Bool) :
    cobs c * cproj c b = ((Square.sign b : ℤ) : ℂ) • cproj c b :=
  specProj_mul (cobs_sq c) b

/-- On a line, the observables commute with each other's projectors. -/
theorem cobs_cproj_line_commute (l : Line) (q q' : Fin 3) (b : Bool) :
    Commute (cobs (at_ l q)) (cproj (at_ l q') b) :=
  commute_specProj_right (cobs_line_commute l q q') b

/-- On a line, the projectors of the cells commute (from `cobs_line_commute`). -/
theorem cproj_line_commute (l : Line) (q q' : Fin 3) (b b' : Bool) :
    Commute (cproj (at_ l q) b) (cproj (at_ l q') b') :=
  commute_specProj (cobs_line_commute l q q') b b'

/-- A cell's two spectral projectors are orthogonal (from `cobs_sq`). -/
theorem cproj_orth (c : Cell) {a b : Bool} (h : a ≠ b) : cproj c a * cproj c b = 0 :=
  specProj_orth (cobs_sq c) h

/-! ## The joint table of a line -/

/-- The joint outcome `v` of a line's three cells: the product of their projectors. -/
noncomputable def lineProj (l : Line) (v : Fin 3 → Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  cproj (at_ l i0) (v i0) * cproj (at_ l i1) (v i1) * cproj (at_ l i2) (v i2)

theorem lineProj_hermitian (l : Line) (v : Fin 3 → Bool) :
    QuantumOperatorLayer.IsHermitian (lineProj l v) := by
  unfold QuantumOperatorLayer.IsHermitian lineProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (cproj_hermitian _ _).eq,
    (cproj_hermitian _ _).eq, (cproj_hermitian _ _).eq,
    ← (cproj_line_commute l i0 i1 (v i0) (v i1)).eq]
  exact ((cproj_line_commute l i0 i2 (v i0) (v i2)).mul_left
    (cproj_line_commute l i1 i2 (v i1) (v i2))).eq.symm

theorem lineProj_idem (l : Line) (v : Fin 3 → Bool) : lineProj l v * lineProj l v = lineProj l v :=
  (IsIdempotentElem.mul_of_commute
    ((cproj_line_commute l i0 i2 (v i0) (v i2)).mul_left (cproj_line_commute l i1 i2 (v i1) (v i2)))
    (IsIdempotentElem.mul_of_commute (cproj_line_commute l i0 i1 (v i0) (v i1))
      (cproj_idem _ _) (cproj_idem _ _))
    (cproj_idem _ _)).eq

/-- Each joint outcome's projector is positive semidefinite: a call of lane B's
`sharp_isPosSemidef`. -/
theorem lineProj_isPosSemidef (l : Line) (v : Fin 3 → Bool) :
    QuantumOperatorLayer.IsPosSemidef (lineProj l v) :=
  sharp_isPosSemidef (lineProj_hermitian l v) (lineProj_idem l v)

/-- Three Booleans as a function on `Fin 3`. -/
def boolTripleEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

theorem sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ v, f v = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← Fintype.sum_equiv boolTripleEquiv (fun t => f ![t.1, t.2.1, t.2.2]) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

theorem lineProj_vec (l : Line) (a b c : Bool) :
    lineProj l ![a, b, c] = cproj (at_ l i0) a * cproj (at_ l i1) b * cproj (at_ l i2) c := rfl

theorem vec_i0 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) i0 = a := rfl
theorem vec_i1 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) i1 = b := rfl
theorem vec_i2 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) i2 = c := rfl

/-- The eight joint outcomes of a line sum to `1`. -/
theorem lineProj_sum (l : Line) : ∑ v, lineProj l v = 1 := by
  rw [sum_fin3_bool]
  simp only [lineProj_vec, Fintype.sum_bool, cproj_true]
  noncomm_ring

/-- The marginal of a line's joint table at position `q` is the projector of the cell there. -/
theorem lineProj_marginal (l : Line) (q : Fin 3) (b : Bool) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → Bool => v q = b), lineProj l v = cproj (at_ l q) b := by
  rw [Finset.sum_filter, sum_fin3_bool]
  rcases Square.three q with rfl | rfl | rfl <;>
    simp only [vec_i0, vec_i1, vec_i2, lineProj_vec, Fintype.sum_bool] <;>
    cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, add_zero,
      zero_add, cproj_true] <;> noncomm_ring

/-- Six factors, the second triple moved into place past the first. -/
theorem mul_rearrange3 {M : Type*} [Monoid M] {A0 A1 A2 B0 B1 B2 : M} (h10 : Commute A1 B0)
    (h20 : Commute A2 B0) (h21 : Commute A2 B1) :
    A0 * A1 * A2 * (B0 * B1 * B2) = A0 * B0 * (A1 * B1) * (A2 * B2) := by
  simp only [mul_assoc]
  rw [← mul_assoc A2 B0, h20.eq, mul_assoc B0 A2, ← mul_assoc A1 B0, h10.eq, mul_assoc B0 A1,
    ← mul_assoc A2 B1, h21.eq, mul_assoc B1 A2]

/-- **Distinct joint outcomes of a line have orthogonal projectors.** From `cproj_orth` at a
position where the outcomes differ and `cproj_line_commute`. -/
theorem lineProj_orth (l : Line) {v w : Fin 3 → Bool} (h : v ≠ w) :
    lineProj l v * lineProj l w = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, v q ≠ w q := by
    by_contra hn
    exact h (funext fun q => not_not.mp fun hq => hn ⟨q, hq⟩)
  unfold lineProj
  rw [mul_rearrange3 (cproj_line_commute l i1 i0 _ _) (cproj_line_commute l i2 i0 _ _)
    (cproj_line_commute l i2 i1 _ _)]
  rcases Square.three q with rfl | rfl | rfl
  · rw [cproj_orth _ hq]; simp
  · rw [cproj_orth _ hq]; simp
  · rw [cproj_orth _ hq]; simp

/-- **A line's eight joint outcomes form an orthogonal projection family**
(`QuantumOperatorLayer.IsOrthoProjFamily`): star projections (`lineProj_idem`,
`lineProj_hermitian`), summing to `1` (`lineProj_sum`), mutually orthogonal (`lineProj_orth`). -/
theorem lineProj_isOrthoProjFamily (l : Line) : QuantumOperatorLayer.IsOrthoProjFamily (lineProj l) :=
  ⟨fun v => ⟨lineProj_idem l v, lineProj_hermitian l v⟩, lineProj_sum l,
    fun _ _ h => lineProj_orth l h⟩

/-- A line's product acts on each joint outcome by the product of the outcome's signs. From
`cobs_mul_cproj` and the commutation along the line. -/
theorem clineProduct_mul_lineProj (l : Line) (v : Fin 3 → Bool) :
    clineProduct l * lineProj l v =
      (((Square.sign (v i2) : ℤ) : ℂ) * (((Square.sign (v i1) : ℤ) : ℂ) *
        ((Square.sign (v i0) : ℤ) : ℂ))) • lineProj l v := by
  set P0 := cproj (at_ l i0) (v i0)
  set P1 := cproj (at_ l i1) (v i1)
  set P2 := cproj (at_ l i2) (v i2)
  have m0 : cobs (at_ l i0) * (P0 * P1 * P2) = ((Square.sign (v i0) : ℤ) : ℂ) • (P0 * P1 * P2) := by
    rw [← mul_assoc, ← mul_assoc, cobs_mul_cproj, smul_mul_assoc, smul_mul_assoc]
  have m1 : cobs (at_ l i1) * (P0 * P1 * P2) = ((Square.sign (v i1) : ℤ) : ℂ) • (P0 * P1 * P2) := by
    calc cobs (at_ l i1) * (P0 * P1 * P2) = (cobs (at_ l i1) * P0) * P1 * P2 := by
          simp only [mul_assoc]
      _ = (P0 * cobs (at_ l i1)) * P1 * P2 := by
          rw [(cobs_cproj_line_commute l i1 i0 (v i0)).eq]
      _ = P0 * (cobs (at_ l i1) * P1) * P2 := by simp only [mul_assoc]
      _ = _ := by rw [cobs_mul_cproj, mul_smul_comm, smul_mul_assoc]
  have m2 : cobs (at_ l i2) * (P0 * P1 * P2) = ((Square.sign (v i2) : ℤ) : ℂ) • (P0 * P1 * P2) := by
    have c : Commute (cobs (at_ l i2)) (P0 * P1) :=
      (cobs_cproj_line_commute l i2 i0 (v i0)).mul_right (cobs_cproj_line_commute l i2 i1 (v i1))
    calc cobs (at_ l i2) * (P0 * P1 * P2) = (cobs (at_ l i2) * (P0 * P1)) * P2 := by
          simp only [mul_assoc]
      _ = ((P0 * P1) * cobs (at_ l i2)) * P2 := by rw [c.eq]
      _ = (P0 * P1) * (cobs (at_ l i2) * P2) := by simp only [mul_assoc]
      _ = _ := by rw [cobs_mul_cproj, mul_smul_comm]
  show cobs (at_ l i0) * cobs (at_ l i1) * cobs (at_ l i2) * (P0 * P1 * P2) = _ • (P0 * P1 * P2)
  rw [mul_assoc, mul_assoc, m2, mul_smul_comm, m1, mul_smul_comm, mul_smul_comm, m0, smul_smul,
    smul_smul, mul_assoc]

theorem sign_three (a b c : Bool) :
    ((Square.sign c : ℤ) : ℂ) * (((Square.sign b : ℤ) : ℂ) * ((Square.sign a : ℤ) : ℂ)) =
      ((Square.sign (Square.parity a b c) : ℤ) : ℂ) := by
  cases a <;> cases b <;> cases c <;> simp [Square.sign, Square.parity]

theorem eq_zero_of_sign_smul_eq {L : Matrix (Fin 4) (Fin 4) ℂ} {a b : Bool} (hab : a ≠ b)
    (h : ((Square.sign a : ℤ) : ℂ) • L = ((Square.sign b : ℤ) : ℂ) • L) : L = 0 := by
  have h' : L = -L := by
    cases a <;> cases b
    · exact absurd rfl hab
    · simpa [sign_false_complex, sign_true_complex] using h
    · simpa [sign_false_complex, sign_true_complex] using h.symm
    · exact absurd rfl hab
  have h2 : (2 : ℂ) • L = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h']
    exact add_neg_cancel L
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Every outcome off the line's parity has projector zero.** If the parity of `v` is not the
line's (`Square.odd l`), then `lineProj l v = 0`. From `clineProduct_mul_lineProj` and
`quantum_square_lines` (a call of the core's `line_product`). -/
theorem lineProj_eq_zero_of_parity (l : Line) (v : Fin 3 → Bool)
    (h : Square.parity (v i0) (v i1) (v i2) ≠ odd l) : lineProj l v = 0 := by
  have e := clineProduct_mul_lineProj l v
  rw [quantum_square_lines, sign_three] at e
  apply eq_zero_of_sign_smul_eq (Ne.symm h)
  rw [← e]
  cases hl : odd l
  · simp [sign_false_complex]
  · simp [sign_true_complex]

/-- The same in the core's form: if the reading that puts `v` on the line's cells
(`fun p => v (pos l p)`) is not a support of the line (`Square.support`), then `lineProj l v = 0`. -/
theorem lineProj_eq_zero_of_not_support (l : Line) (v : Fin 3 → Bool)
    (h : ¬ Square.support l (fun p => v (pos l p))) : lineProj l v = 0 := by
  apply lineProj_eq_zero_of_parity
  intro hp
  apply h
  show Square.parity (v (pos l (at_ l i0))) (v (pos l (at_ l i1))) (v (pos l (at_ l i2))) = odd l
  rw [pos_at, pos_at, pos_at]
  exact hp

/-! ## Born weights of a line's joint measurement -/

/-- The Born weights of a density state on a line's eight joint outcomes:
`v ↦ Re Tr (lineProj l v * ρ)`. Nonnegative by `IsPosSemidef.trace_mul_nonneg` (positivity of
`lineProj l v` and of `ρ`); sums to `1` by `lineProj_sum` and `ρ.trace_one`. -/
noncomputable def lineDist (l : Line) (ρ : QuantumOperatorLayer.DensityState (Fin 4)) :
    ObservationalFidelity.FinDist (Fin 3 → Bool) where
  w v := ((lineProj l v * ρ.mat).trace).re
  nonneg v := (lineProj_isPosSemidef l v).trace_mul_nonneg ρ.psd
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, lineProj_sum, Matrix.one_mul,
      ρ.trace_one, Complex.one_re]

/-- Every joint outcome off the line's parity has Born weight `0`, for every matrix `ρ.mat` (no
positivity used). -/
theorem lineDist_eq_zero_of_not_support (l : Line) (ρ : QuantumOperatorLayer.DensityState (Fin 4))
    (v : Fin 3 → Bool) (h : ¬ Square.support l (fun p => v (pos l p))) : (lineDist l ρ).w v = 0 := by
  show ((lineProj l v * ρ.mat).trace).re = 0
  rw [lineProj_eq_zero_of_not_support l v h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

/-- **Every density state's joint measurement of a line is sure of the line's parity.** For every
`ρ : DensityState (Fin 4)` and every line `l`, the Born weights `lineDist l ρ` of the eight joint
outcomes put mass `1` on the outcomes `v` whose reading `fun p => v (pos l p)` is a support of `l`
(`Square.support`: parity equal to `Square.odd l`). -/
theorem quantum_line_sure (ρ : QuantumOperatorLayer.DensityState (Fin 4)) (l : Line) :
    ∑ v, (if Square.support l (fun p => v (pos l p)) then (lineDist l ρ).w v else 0) = 1 := by
  rw [← (lineDist l ρ).sum_eq_one]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rfl
  · exact (lineDist_eq_zero_of_not_support l ρ v h).symm

/-- `lineDist l ρ` is the operator layer's Born distribution `orthoProjDist` of the family
`lineProj l` (the two differ only by `Tr (P ρ) = Tr (ρ P)`). -/
theorem lineDist_eq_orthoProjDist (l : Line) (ρ : QuantumOperatorLayer.DensityState (Fin 4)) :
    lineDist l ρ = QuantumOperatorLayer.orthoProjDist (lineProj l) (lineProj_isOrthoProjFamily l) ρ :=
  ObservationalFidelity.FinDist.ext fun v => by
    show ((lineProj l v * ρ.mat).trace).re = ((ρ.mat * lineProj l v).trace).re
    rw [Matrix.trace_mul_comm]

/-- The `lineDist l ρ` mass of the outcomes with value `b` at position `q` is the Born weight of
the cell's projector, `Re Tr (cproj (at_ l q) b * ρ)` (from `lineProj_marginal`). -/
theorem lineDist_marginal (l : Line) (ρ : QuantumOperatorLayer.DensityState (Fin 4)) (q : Fin 3)
    (b : Bool) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → Bool => v q = b), (lineDist l ρ).w v =
      ((cproj (at_ l q) b * ρ.mat).trace).re := by
  show ∑ v ∈ _, ((lineProj l v * ρ.mat).trace).re = _
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, lineProj_marginal]

/-- **Contexts agree where they meet.** For a cell lying on two lines (`at_ l q = at_ l' q'`),
the two lines' `lineDist` marginals at that cell are equal, for every state and value. -/
theorem lineDist_agree (ρ : QuantumOperatorLayer.DensityState (Fin 4)) {l l' : Line} {q q' : Fin 3}
    (h : at_ l q = at_ l' q') (b : Bool) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → Bool => v q = b), (lineDist l ρ).w v =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → Bool => v q' = b), (lineDist l' ρ).w v := by
  rw [lineDist_marginal, lineDist_marginal, h]

/-! ## Joint measurability: exactly the lines -/

/-- The binary effect of a cell's projector for the value `b` on `quantumBaseNormSpace (Fin 4)`. -/
noncomputable def cprojEffect (c : Cell) (b : Bool) : Effect (quantumBaseNormSpace (Fin 4)) :=
  effectOfMatrix (cproj c b)
    (sharp_isPosSemidef (cproj_hermitian c b) (cproj_idem c b))
    (sharp_one_sub_isPosSemidef (cproj_hermitian c b) (cproj_idem c b))

/-- The observable from either of its projectors: `cobs c = sign b • (2 • cproj c b - 1)`. -/
theorem cobs_eq_of_cproj (c : Cell) (b : Bool) :
    cobs c = ((Square.sign b : ℤ) : ℂ) • ((2 : ℂ) • cproj c b - 1) := by
  unfold cproj specProj
  cases b <;> simp only [sign_false_complex, sign_true_complex, one_smul, neg_smul, smul_smul] <;>
    module

/-- **Two cells' effects, for any values `b`, `b'`, have a joint table iff the cells' observables
commute.** A call of lane B's `sharp_joint_iff_commute`, with `cobs_eq_of_cproj` one way and
`commute_specProj` the other. -/
theorem square_joint_iff_commute_obs (c : Cell) (b : Bool) (c' : Cell) (b' : Bool) :
    JointEffectCompatible (quantumBaseNormSpace (Fin 4)) (cprojEffect c b) (cprojEffect c' b') ↔
      cobs c * cobs c' = cobs c' * cobs c := by
  rw [cprojEffect, cprojEffect, sharp_joint_iff_commute (cproj_hermitian c b) (cproj_idem c b)
    (cproj_hermitian c' b') (cproj_idem c' b')]
  constructor
  · intro h
    have hc : Commute (cproj c b) (cproj c' b') := h
    rw [cobs_eq_of_cproj c b, cobs_eq_of_cproj c' b']
    have h1 : Commute ((2 : ℂ) • cproj c b - 1) (cproj c' b') :=
      (hc.smul_left (2 : ℂ)).sub_left (Commute.one_left _)
    have h2 : Commute ((2 : ℂ) • cproj c b - 1) ((2 : ℂ) • cproj c' b' - 1) :=
      (h1.smul_right (2 : ℂ)).sub_right (Commute.one_right _)
    exact ((h2.smul_left _).smul_right _).eq
  · intro h
    exact commute_specProj h b b'

/-- Two cells within one line have a joint table, for any values: by the core's `line_commute`. -/
theorem square_on_line_joint (l : Line) (q q' : Fin 3) (b b' : Bool) :
    JointEffectCompatible (quantumBaseNormSpace (Fin 4)) (cprojEffect (at_ l q) b)
      (cprojEffect (at_ l q') b') :=
  (square_joint_iff_commute_obs _ _ _ _).mpr (cobs_line_commute l q q')

/-- Anticommuting matrices that square to `1` do not commute. -/
theorem not_commute_of_anticommute {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A * A = 1)
    (hB : B * B = 1) (anti : A * B = -(B * A)) : A * B ≠ B * A := by
  intro hc
  have h0 : B * A = 0 := by
    have h2 : (2 : ℂ) • (B * A) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [anti, neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hB0 : B = 0 := by
    calc B = B * (A * A) := by rw [hA, Matrix.mul_one]
      _ = (B * A) * A := by rw [mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have : (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by rw [← hB, hB0, Matrix.zero_mul]
  exact one_ne_zero this

/-- Two cells sharing no row and no column have no joint table, for any values: by the core's
`off_line_anticommute` (cast through `toComplex_mul`) and `obs_sq`. -/
theorem square_off_line_not_joint {i j i' j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') (b b' : Bool) :
    ¬ JointEffectCompatible (quantumBaseNormSpace (Fin 4)) (cprojEffect (i, j) b)
      (cprojEffect (i', j') b') :=
  fun h => not_commute_of_anticommute (cobs_sq _) (cobs_sq _) (cobs_off_line_anticommute hi hj)
    ((square_joint_iff_commute_obs _ _ _ _).mp h)

/-- **Two cells' effects, for any values, have a joint table exactly where some line holds both
cells.** -/
theorem square_joint_iff_same_line (c : Cell) (b : Bool) (c' : Cell) (b' : Bool) :
    JointEffectCompatible (quantumBaseNormSpace (Fin 4)) (cprojEffect c b) (cprojEffect c' b') ↔
      ∃ l, Square.within l c ∧ Square.within l c' := by
  constructor
  · intro h
    by_contra hn
    have hi : c.1 ≠ c'.1 := fun e => hn ⟨.row c.1, rfl, e.symm⟩
    have hj : c.2 ≠ c'.2 := fun e => hn ⟨.column c.2, rfl, e.symm⟩
    exact square_off_line_not_joint hi hj b b' h
  · rintro ⟨l, hc, hc'⟩
    have h := square_on_line_joint l (pos l c) (pos l c') b b'
    rwa [at_pos l c hc, at_pos l c' hc'] at h

/-! ## The separation -/

/-- The two properties the separation uses. (1) For every density state on
`Fin 4` and every line, the Born weights of the line's joint measurement put mass `1` on the
outcomes with the line's parity (`quantum_line_sure`). (2) For every finite type of points, every
deterministic, context-free readout of the nine cells and every distribution over points, some line
holds with probability strictly below `1` (`classical_some_context_unsure` at `Square.noGlobal`). -/
theorem square_separates :
    (∀ (ρ : QuantumOperatorLayer.DensityState (Fin 4)) (l : Line),
        ∑ v, (if Square.support l (fun p => v (pos l p)) then (lineDist l ρ).w v else 0) = 1) ∧
    (∀ (U : Type) [Fintype U] (read : Square.Cell → U → Bool) (p : ObservationalFidelity.FinDist U),
        ∃ l : Line, ∑ u, (if Square.support l (fun c => read c u) then p.w u else 0) < 1) :=
  ⟨quantum_line_sure, fun _ _ read p => classical_some_context_unsure Square.noGlobal read p⟩

/-- **No density state's line statistics come from deterministic, context-free readouts.** For
every `ρ : DensityState (Fin 4)` there are no finite type `U`, readout `read : Cell → U → Bool` and
distribution `p : FinDist U` such that, for every line `l` and every joint outcome `v`, the
`p`-mass of the points reading `v` on `l`'s cells equals the Born weight `(lineDist l ρ).w v`.
From the two halves of `square_separates`. -/
theorem square_not_classical (ρ : QuantumOperatorLayer.DensityState (Fin 4)) :
    ¬ ∃ (U : Type) (_ : Fintype U) (read : Square.Cell → U → Bool)
        (p : ObservationalFidelity.FinDist U),
      ∀ (l : Line) (v : Fin 3 → Bool),
        ∑ u, (if ∀ q, read (at_ l q) u = v q then p.w u else 0) = (lineDist l ρ).w v := by
  rintro ⟨U, hU, read, p, H⟩
  obtain ⟨l, hl⟩ := square_separates.2 U read p
  have per : ∀ u, ∑ v : Fin 3 → Bool, (if Square.support l (fun x => v (pos l x)) then
      (if ∀ q, read (at_ l q) u = v q then p.w u else 0) else 0) =
      if Square.support l (fun c => read c u) then p.w u else 0 := by
    intro u
    rw [Finset.sum_eq_single (fun q => read (at_ l q) u)]
    · dsimp only
      rw [if_pos (show ∀ q, read (at_ l q) u = read (at_ l q) u from fun _ => rfl)]
      have hiff : Square.support l (fun x => read (at_ l (pos l x)) u) ↔
          Square.support l (fun c => read c u) :=
        ⟨Square.local_ l _ _ (fun c hc => congrArg (fun z => read z u) (at_pos l c hc)),
         Square.local_ l _ _ (fun c hc => (congrArg (fun z => read z u) (at_pos l c hc)).symm)⟩
      by_cases hs : Square.support l (fun c => read c u)
      · rw [if_pos (hiff.mpr hs), if_pos hs]
      · rw [if_neg (mt hiff.mp hs), if_neg hs]
    · intro v _ hv
      dsimp only
      have hn : ¬ ∀ q, read (at_ l q) u = v q := fun hr => hv (funext fun q => (hr q).symm)
      rw [if_neg hn, ite_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have key : ∑ u, (if Square.support l (fun c => read c u) then p.w u else 0) = 1 := by
    rw [← square_separates.1 ρ l]
    calc ∑ u, (if Square.support l (fun c => read c u) then p.w u else 0)
        = ∑ u, ∑ v : Fin 3 → Bool, (if Square.support l (fun x => v (pos l x)) then
            (if ∀ q, read (at_ l q) u = v q then p.w u else 0) else 0) :=
          Finset.sum_congr rfl fun u _ => (per u).symm
      _ = ∑ v : Fin 3 → Bool, ∑ u, (if Square.support l (fun x => v (pos l x)) then
            (if ∀ q, read (at_ l q) u = v q then p.w u else 0) else 0) := Finset.sum_comm
      _ = ∑ v, (if Square.support l (fun x => v (pos l x)) then (lineDist l ρ).w v else 0) :=
          Finset.sum_congr rfl fun v _ => by
            rw [← H l v]
            by_cases hs : Square.support l (fun x => v (pos l x)) <;> simp [hs]
  linarith

end LayerJoins

#print axioms LayerJoins.classical_respects_none
#print axioms LayerJoins.classical_not_sure
#print axioms LayerJoins.classical_some_context_unsure
#print axioms LayerJoins.classical_no_square
#print axioms LayerJoins.toComplex_mul
#print axioms LayerJoins.quantum_square_lines
#print axioms LayerJoins.cproj_hermitian
#print axioms LayerJoins.cproj_idem
#print axioms LayerJoins.cproj_add
#print axioms LayerJoins.cobs_mul_cproj
#print axioms LayerJoins.cproj_line_commute
#print axioms LayerJoins.lineProj_isPosSemidef
#print axioms LayerJoins.lineProj_sum
#print axioms LayerJoins.lineProj_marginal
#print axioms LayerJoins.lineProj_eq_zero_of_parity
#print axioms LayerJoins.lineProj_eq_zero_of_not_support
#print axioms LayerJoins.quantum_line_sure
#print axioms LayerJoins.square_joint_iff_commute_obs
#print axioms LayerJoins.square_on_line_joint
#print axioms LayerJoins.square_off_line_not_joint
#print axioms LayerJoins.square_joint_iff_same_line
#print axioms LayerJoins.square_separates
#print axioms LayerJoins.cproj_orth
#print axioms LayerJoins.lineProj_orth
#print axioms LayerJoins.lineProj_isOrthoProjFamily
#print axioms LayerJoins.lineDist_eq_orthoProjDist
#print axioms LayerJoins.lineDist_marginal
#print axioms LayerJoins.lineDist_agree
#print axioms LayerJoins.square_not_classical
