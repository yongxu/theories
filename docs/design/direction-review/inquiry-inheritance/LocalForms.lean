import Ternary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Recovering orthogonal blocks from unlabelled inputs

From the observations alone, keep all symmetric quadratic forms constant
across the rows. Within this linear space take the minimal nonzero
idempotents, using the two-sided order on idempotents. Neither operation
takes a hidden block or a response label as an argument.

A family of genuine blocks serves as a witness for the recovery theorem.
Its members must be nonzero and pairwise orthogonal. The observed space
must have the specified dimension. This is an exact finite-data condition.
The proofs do not assume a random sample has that dimension or analyse
an approximate eigensolver.
-/
namespace LocalForms
noncomputable section

section Algebra
variable {A J : Type} [Ring A] [Algebra ℝ A]

/-- The ambient multiplication can be noncommutative. -/
structure Blocks (P : J → A) : Prop where
  nonzero : ∀ j, P j ≠ 0
  idem : ∀ j, P j * P j = P j
  orth : ∀ i j, i ≠ j → P i * P j = 0

def atom (K : Submodule ℝ A) (e : A) : Prop :=
  e ∈ K ∧ e ≠ 0 ∧ e * e = e ∧
    ∀ f ∈ K, f ≠ 0 → f * f = f → f * e = f → e * f = f → f = e

variable [Fintype J] {P : J → A}

def combine (P : J → A) (c : J → ℝ) := ∑ j, c j • P j

private theorem right (h : Blocks P) (c : J → ℝ) (j : J) :
    combine P c * P j = c j • P j := by
  rw [combine, Finset.sum_mul, Fintype.sum_eq_single j,
    smul_mul_assoc, h.idem]
  intro i hi
  rw [smul_mul_assoc, h.orth i j hi, smul_zero]

private theorem left (h : Blocks P) (c : J → ℝ) (j : J) :
    P j * combine P c = c j • P j := by
  rw [combine, Finset.mul_sum, Fintype.sum_eq_single j,
    mul_smul_comm, h.idem]
  intro i hi
  rw [mul_smul_comm, h.orth j i hi.symm, smul_zero]

theorem independent (h : Blocks P) : LinearIndependent ℝ P := by
  rw [Fintype.linearIndependent_iff]
  intro c zero j
  change combine P c = 0 at zero
  have eq := right h c j
  rw [zero, zero_mul] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_right (h.nonzero j)

private theorem product (h : Blocks P) (c d : J → ℝ) :
    combine P c * combine P d = combine P (c * d) := by
  change combine P c * (∑ j, d j • P j) = ∑ j, (c * d) j • P j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, right h, smul_smul, mul_comm, Pi.mul_apply]

/-- A real combination is idempotent precisely when it keeps or discards
each whole block. This restriction is a consequence of idempotence. -/
theorem coefficients (h : Blocks P) (c : J → ℝ) :
    combine P c * combine P c = combine P c ↔ ∀ j, c j = 0 ∨ c j = 1 := by
  rw [product h]
  constructor
  · intro eq j
    have d : c j * c j = c j :=
      (Fintype.linearIndependent_iffₛ.mp (independent h)) _ _ eq j
    have z : c j * (c j - 1) = 0 := by rw [mul_sub, d, mul_one, sub_self]
    exact (mul_eq_zero.mp z).imp_right sub_eq_zero.mp
  · intro all
    have eq : c * c = c := by
      funext j
      rcases all j with a | a <;> simp [a]
    rw [eq]

variable {K : Submodule ℝ A}

theorem dimension_iff [FiniteDimensional ℝ K]
    (h : Blocks P) (included : ∀ j, P j ∈ K) :
    K = Submodule.span ℝ (Set.range P) ↔ Module.finrank ℝ K = Fintype.card J := by
  have sub : Submodule.span ℝ (Set.range P) ≤ K := Submodule.span_le.mpr <| by
    rintro _ ⟨j,rfl⟩
    exact included j
  have dim := finrank_span_eq_card (independent h)
  constructor
  · intro eq
    rw [eq, dim]
  · intro eq
    exact (Submodule.eq_of_le_of_finrank_eq sub (dim.trans eq.symm)).symm

private theorem represent (span : K = Submodule.span ℝ (Set.range P)) {e : A} (he : e ∈ K) :
    ∃ c, combine P c = e := by
  rw [span] at he
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp he

theorem whole (h : Blocks P) (span : K = Submodule.span ℝ (Set.range P)) (e : A) :
    e ∈ K ∧ e * e = e ↔ ∃ S : Finset J, e = ∑ j ∈ S, P j := by
  classical
  constructor
  · rintro ⟨he,id⟩
    obtain ⟨c,hc⟩ := represent span he
    rw [← hc] at id ⊢
    refine ⟨Finset.univ.filter (fun j => c j = 1),?_⟩
    rw [combine, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases (coefficients h c).mp id j with hj | hj <;> simp [hj]
  · rintro ⟨S,rfl⟩
    let c (j : J) : ℝ := if j ∈ S then 1 else 0
    have eq : combine P c = ∑ j ∈ S, P j := by
      simp only [combine, c, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [← eq, span]
    refine ⟨(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,rfl⟩,
      (coefficients h c).mpr ?_⟩
    intro j
    unfold c
    split <;> simp

theorem atom_iff (h : Blocks P) (span : K = Submodule.span ℝ (Set.range P)) (e : A) :
    atom K e ↔ ∃ j, e = P j := by
  have inside (j : J) : P j ∈ K := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self j)
  constructor
  · rintro ⟨he,ne,id,small⟩
    obtain ⟨c,hc⟩ := represent span he
    rw [← hc] at ne id
    obtain ⟨j,one⟩ : ∃ j, c j = 1 := by
      by_contra! none
      have all (j : J) : c j = 0 := ((coefficients h c).mp id j).resolve_right (none j)
      exact ne (by simp [combine,all])
    refine ⟨j,(small _ (inside j) (h.nonzero j) (h.idem j) ?_ ?_).symm⟩
    · rw [← hc, left h, one, one_smul]
    · rw [← hc, right h, one, one_smul]
  · rintro ⟨j,rfl⟩
    refine ⟨inside j,h.nonzero j,h.idem j,?_⟩
    intro f hf ne id below _
    obtain ⟨c,hc⟩ := represent span hf
    rw [← hc] at id
    rw [← hc, right h] at below
    rcases (coefficients h c).mp id j with zero | one
    · rw [zero,zero_smul] at below
      exact (ne (hc.symm.trans below.symm)).elim
    · rw [one,one_smul] at below
      exact hc.symm.trans below.symm

end Algebra

section Observations
open Matrix
variable {D I J : Type} [Fintype D]

abbrev Mat (D : Type) := Matrix D D ℝ

def quad (B : Mat D) (x : D → ℝ) := x ⬝ᵥ (B *ᵥ x)

/-- Kernel of all pairwise row differences on symmetric forms. In
particular, skew-symmetric matrices cannot be mistaken for evidence. -/
def forms (x : I → D → ℝ) : Submodule ℝ (Mat D) where
  carrier := {B | Bᵀ = B ∧ ∀ i k, quad B (x i) = quad B (x k)}
  zero_mem' := by simp [quad]
  add_mem' := by
    rintro A B ⟨ha,ca⟩ ⟨hb,cb⟩
    refine ⟨by rw [transpose_add, ha, hb],?_⟩
    intro i k
    simp only [quad, add_mulVec, dotProduct_add]
    exact congrArg₂ (· + ·) (ca i k) (cb i k)
  smul_mem' := by
    rintro r A ⟨ha,ca⟩
    refine ⟨by rw [transpose_smul, ha],?_⟩
    intro i k
    simp only [quad, smul_mulVec, dotProduct_smul]
    exact congrArg (r • ·) (ca i k)

/-- Equivalently, center the quadratic values by their empirical mean
and test for zero. No reference row is privileged. -/
theorem centered [Fintype I] (x : I → D → ℝ) (B : Mat D) :
    B ∈ forms x ↔ Bᵀ = B ∧
      ∀ i, quad B (x i) - (∑ k, quad B (x k)) / Fintype.card I = 0 := by
  constructor
  · rintro ⟨sym,constant⟩
    refine ⟨sym,?_⟩
    intro i
    letI : Nonempty I := ⟨i⟩
    have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have total : (∑ k, quad B (x k)) = (Fintype.card I : ℝ) * quad B (x i) := by
      calc
        _ = ∑ _ : I, quad B (x i) := Finset.sum_congr rfl fun j _ => constant j i
        _ = _ := by simp
    rw [total, mul_div_cancel_left₀ _ pos.ne', sub_self]
  · rintro ⟨sym,zero⟩
    exact ⟨sym, fun i j => (sub_eq_zero.mp (zero i)).trans (sub_eq_zero.mp (zero j)).symm⟩

def mix (U : Mat D) (z : I → D → ℝ) (i : I) := U *ᵥ z i

def move (U A : Mat D) := U * A * Uᵀ

private theorem pullback (U B : Mat D) (z : D → ℝ) :
    quad B (U *ᵥ z) = quad (Uᵀ * B * U) z := by
  rw [quad, quad, ← vecMul_transpose U z, ← dotProduct_mulVec,
    vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc]

variable [DecidableEq D]

private theorem undo (U A : Mat D) (isometry : Uᵀ * U = 1) :
    Uᵀ * move U A * U = A := by
  rw [move, ← mul_assoc, ← mul_assoc, isometry, one_mul, mul_assoc, isometry, mul_one]

private theorem movedBlocks (U : Mat D) (isometry : Uᵀ * U = 1)
    {P : J → Mat D} (h : Blocks P) : Blocks (fun j => move U (P j)) := by
  have mult (A B : Mat D) : move U A * move U B = move U (A * B) := by
    simp only [move]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (U * A) Uᵀ U,
      isometry, mul_one, mul_assoc U A B]
  constructor
  · intro j zero
    have eq := undo U (P j) isometry
    rw [zero, mul_zero, zero_mul] at eq
    exact h.nonzero j eq.symm
  · intro j
    exact (mult _ _).trans (congrArg (move U) (h.idem j))
  · intro i j ne
    rw [mult, h.orth i j ne, move, mul_zero, zero_mul]

/-- Each hidden unit circle imposes a constant form after the same
unknown orthogonal mixing of all rows. Only unit projected lengths
are required here. No distributional assumptions are used. -/
theorem detected (z : I → D → ℝ) (U A : Mat D)
    (isometry : Uᵀ * U = 1) (sym : Aᵀ = A) (idem : A * A = A)
    (unit : ∀ i, (A *ᵥ z i) ⬝ᵥ (A *ᵥ z i) = 1) :
    move U A ∈ forms (mix U z) := by
  have point (i : I) : quad (move U A) (mix U z i) = 1 := by
    rw [mix, pullback, undo U A isometry]
    have h := pullback A 1 (z i)
    rw [sym, mul_one, idem] at h
    rw [← h, quad, one_mulVec]
    exact unit i
  refine ⟨?_,fun i k => (point i).trans (point k).symm⟩
  rw [move, transpose_mul, transpose_mul, transpose_transpose, sym, mul_assoc]

/-- Recovery uses only the observed sample on the left. A full dimension
certificate is needed in addition to the unit-length identities. The
order of the indices never enters the test. -/
theorem recover [Fintype J] (z : I → D → ℝ) (U : Mat D) (isometry : Uᵀ * U = 1)
    {P : J → Mat D} (h : Blocks P) (sym : ∀ j, (P j)ᵀ = P j)
    (unit : ∀ j i, (P j *ᵥ z i) ⬝ᵥ (P j *ᵥ z i) = 1)
    (dim : Module.finrank ℝ (forms (mix U z)) = Fintype.card J) (e : Mat D) :
    atom (forms (mix U z)) e ↔ ∃ j, e = move U (P j) := by
  have family := movedBlocks U isometry h
  have inc (j : J) : move U (P j) ∈ forms (mix U z) :=
    detected z U (P j) isometry (sym j) (h.idem j) (unit j)
  exact atom_iff family ((dimension_iff family inc).mpr dim) e

/-- Reorienting the hidden axes inside blocks can leave *every* input
and recovered projector unchanged. A reader with just these rows then
has the same information for either parametrization. -/
theorem reorient (z : I → D → ℝ) (U R : Mat D) (P : J → Mat D)
    (inv : R * Rᵀ = 1) (fixed : ∀ j, move R (P j) = P j) :
    mix (U * R) (mix Rᵀ z) = mix U z ∧
    ∀ j, move (U * R) (P j) = move U (P j) ∧
      ∀ i, quad (P j) (mix Rᵀ z i) = quad (P j) (z i) := by
  constructor
  · funext i
    simp only [mix, mulVec_mulVec, mul_assoc, inv, mul_one]
  intro j
  constructor
  · change U * R * P j * (U * R)ᵀ = _
    rw [transpose_mul, ← mul_assoc, mul_assoc U R (P j), mul_assoc U _ Rᵀ]
    exact congrArg (fun B => U * B * Uᵀ) (fixed j)
  · intro i
    rw [mix, pullback, transpose_transpose]
    exact congrArg (fun B => quad B (z i)) (fixed j)

end Observations

section Rank
open Matrix
variable {D I : Type}

def symmetric (D : Type) : Submodule ℝ (Mat D) where
  carrier := {B | Bᵀ = B}
  zero_mem' := transpose_zero
  add_mem' := fun {_ _} h k => by
    simp only [Set.mem_setOf_eq] at h k ⊢
    rw [transpose_add, h, k]
  smul_mem' := fun r _ h => by
    simp only [Set.mem_setOf_eq] at h ⊢
    rw [transpose_smul, h]

/-- The upper triangle is a coordinate chart, so each off-diagonal
coefficient is counted once. -/
private def upper (D : Type) [LinearOrder D] :
    symmetric D ≃ₗ[ℝ] ({u : D × D // u.1 ≤ u.2} → ℝ) where
  toFun B u := B.val u.val.1 u.val.2
  invFun v := ⟨Matrix.of fun i j =>
      v ⟨(min i j, max i j),(min_le_left i j).trans (le_max_left i j)⟩, by
    ext i j
    simp only [transpose_apply, of_apply, min_comm j i, max_comm j i]⟩
  left_inv B := by
    apply Subtype.ext
    ext i j
    change B.val (min i j) (max i j) = B.val i j
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (fun M : Mat D => M i j) (show B.valᵀ = B.val from B.property)
  right_inv v := by
    funext u
    apply congrArg v
    apply Subtype.ext
    exact Prod.ext (min_eq_left u.property) (max_eq_right u.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype D]

/-- Take one observed row as reference. The remaining rows supply
at most one independent constraint each. -/
def differences (x : Option I → D → ℝ) : symmetric D →ₗ[ℝ] (I → ℝ) where
  toFun B i := quad B.val (x (some i)) - quad B.val (x none)
  map_add' A B := by
    funext i
    simp only [Submodule.coe_add, quad, add_mulVec, dotProduct_add, Pi.add_apply]
    ring
  map_smul' c B := by
    funext i
    simp only [Submodule.coe_smul_of_tower, quad, smul_mulVec, dotProduct_smul,
      RingHom.id_apply, Pi.smul_apply, smul_sub]

private theorem kerEq (x : Option I → D → ℝ) :
    LinearMap.ker (differences x) = (forms x).comap (symmetric D).subtype := by
  ext B
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  constructor
  · intro h
    have same (i : Option I) : quad B.val (x i) = quad B.val (x none) := by
      cases i with
      | none => rfl
      | some k => exact sub_eq_zero.mp (congrFun h k)
    exact ⟨B.property,fun i j => (same i).trans (same j).symm⟩
  · intro h
    funext i
    exact sub_eq_zero.mpr (h.2 (some i) none)

theorem rank_identity [LinearOrder D] (x : Option I → D → ℝ) :
    Module.finrank ℝ (LinearMap.range (differences x)) + Module.finrank ℝ (forms x) =
      Fintype.card {u : D × D // u.1 ≤ u.2} := by
  have incl : forms x ≤ symmetric D := fun _ h => h.1
  have nr := LinearMap.finrank_range_add_finrank_ker (differences x)
  rw [kerEq, (Submodule.comapSubtypeEquivOfLe incl).finrank_eq,
    (upper D).finrank_eq, Module.finrank_fintype_fun_eq_card] at nr
  exact nr

/-- Six local inputs. The first case models three hidden circles, the
second models two circles and two remaining unrestricted coordinates. -/
theorem six (x : Option I → Fin 6 → ℝ) :
    (Module.finrank ℝ (forms x) = 3 ↔
      Module.finrank ℝ (LinearMap.range (differences x)) = 18) ∧
    (Module.finrank ℝ (forms x) = 2 ↔
      Module.finrank ℝ (LinearMap.range (differences x)) = 19) := by
  have h := rank_identity x
  rw [show Fintype.card {u : Fin 6 × Fin 6 // u.1 ≤ u.2} = 21 by decide] at h
  omega

/-- The sample counts are necessary. Repeated identical rows can leave the
dimension too large even at much higher counts. -/
theorem leastRows [Fintype I] (x : Option I → Fin 6 → ℝ) :
    (Module.finrank ℝ (forms x) = 3 → 19 ≤ Fintype.card (Option I)) ∧
    (Module.finrank ℝ (forms x) = 2 → 20 ≤ Fintype.card (Option I)) := by
  have rows := (LinearMap.range (differences x)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at rows
  rw [Fintype.card_option]
  have h := six x
  omega

end Rank
end
#print axioms independent
#print axioms coefficients
#print axioms dimension_iff
#print axioms whole
#print axioms atom_iff
#print axioms centered
#print axioms detected
#print axioms recover
#print axioms reorient
#print axioms rank_identity
#print axioms six
#print axioms leastRows
end LocalForms
