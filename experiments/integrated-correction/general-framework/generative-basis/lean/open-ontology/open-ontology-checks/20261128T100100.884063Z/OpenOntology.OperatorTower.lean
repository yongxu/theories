import OpenOntology.ContinuousCondensation
import UniversalKernel
import QuantumOperatorLayer.SubalgebraBoundary
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.QuantumCommutativeBridge
import QuantumOperatorLayer.EvaluativeFirewallBridge
import GenerativeViability.DynamicSubalgebraBoundary
import ScaleIrreducibility.OperatorBoundary
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Inductive Type I Subalgebra Towers, Commutant Escapes, & Non-Commutative Extension Walls (`OpenOntology.OperatorTower`)

AI-written (Track A `#23 OpenOntology`, 28 November 2026). Layer 3 (`L3`) Mathlib extension
formalizing open ontology growth over non-commutative finite-dimensional operator algebras:

1. **Inductive Type I Subalgebra Tower (`A₀ ↪ A₁ ↪ A₂ ↪ ...`) & Endogenous Edge-Mode Condensation:**
   - Stage carriers `StageSector k := Fin k → Bool` with genuine non-commutative `Fin 2` local &
     commutant factors (`StageAlg k`, `StageCommutant k`, `StageCenter k`).
   - Explicit unital injective `⋆`-algebra homomorphisms `towerEmbedStep k : StageAlg k →⋆ₐ[ℂ] StageAlg (k + 1)`
     and multi-stage `towerEmbedShift k d : StageAlg k →⋆ₐ[ℂ] StageAlg (k + d)` splitting every
     central edge-mode projector `P_α ↦ P_{α·0} + P_{α·1}`.
   - `tower_center_strict_growth`: `Z(A_k) = StageCenter k`, `finrank ℂ (StageCenter k) = 2 ^ k < 2 ^ (k + 1)`,
     and refined edge-mode projector `P_{α·0} ∈ Z(A_{k+1}) \ im(towerEmbedStep k)`.
   - `l3_inductive_typeI_center_growth` & `l3_branching_zero_center_flat_witness`: parametric
     `(m + 1) ^ k < (m + 1) ^ (k + 1)` center scale jump for `1 ≤ m` vs flat `1 = 1` collapse at `m = 0`.
   - `tower_edgeLaw_condensation_compatibility`: expectations of lifted stage-`k` central observables
     agree identically with classical pushforward `pushforward dropLast (edgeLaw ρ)`.
2. **Commutant-Blindness Escape & Tower-Native Non-Commuting Disturbance inside `StageAlg k`:**
   - `tower_stage_commutant_blindness_and_widening`: unifies all three L3 engines (`UniversalKernel`
     Tier 0a `Becoming.Frame` blindness/widening, `QuantumOperatorLayer.widening_subalgebra_heals_blindness`,
     and `GenerativeViability.operational_subalgebra_widening_lowers_burden`) at every stage `k`.
   - `towerLocalPauliZProj`, `towerLocalPauliX`, `towerLocalPauliZ`, `towerPlusState`,
     `towerEmbedStep_maps_localPauliX`, and `tower_stage_noncommuting_disturbance_wall`: embeds
     incompatible local Pauli `(Z, X)` directly inside `StageAlg k` compatibly with `towerEmbedStep k`
     and proves exact `1 → 0` Lüders disturbance and `0 < scale ≤ maxDisturbDraw` at EVERY tower stage `k`.
3. **Qubit / Bell Non-Commutative Extension Walls (Tier +1) & Commutative Recovery:**
   - `l2_classical_extension_nondisturbing` vs. qubit (`Fin 2`) walls
     `l3_noncommuting_tower_step_incurs_disturbance` and `l3_noncommutative_ontology_extension_wall`
     (joint POVM failure, Lüders disturbance entering `maxDisturbDraw` / `ifaceDraw_L3` /
     `projMeasTotalBurden`, Robertson floor `1`, no quantum cloning).
   - `bellXXOp`, `bellXXProj`, and bipartite qubit (`Fin 2 × Fin 2`) `l3_entangled_cross_stage_obstruction`:
     `bellPhiPlus` vs `bellPhiMinus` invisible to local+Z-basis extensions, CHSH `2√2 > 2`, separated
     maximally (`tvDist = 1`) by `bellXXProj` which commutes with `Z ⊗ Z` yet fails to commute with `Z ⊗ I`.
   - `tower_commutative_recovers_classical`: exact `L3 → L2` commutative collapse at `I = J = Unit`.

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace OpenOntology.OperatorTower

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open ObservationalFidelity
open UniversalKernel

/-! ## Section 1: Inductive Type I Subalgebra Tower & Endogenous Edge-Mode Condensation -/

abbrev StageSector (k : ℕ) : Type := Fin k → Bool

abbrev StageI (k : ℕ) : StageSector k → Type := fun _ => Fin 2

abbrev StageJ (k : ℕ) : StageSector k → Type := fun _ => Fin 2

abbrev StageIdx (k : ℕ) : Type := SectorIdx (StageI k) (StageJ k)

def StageAlg (k : ℕ) : StarSubalgebra ℂ (Matrix (StageIdx k) (StageIdx k) ℂ) :=
  localSubalgebra (StageI k) (StageJ k)

def StageCommutant (k : ℕ) : StarSubalgebra ℂ (Matrix (StageIdx k) (StageIdx k) ℂ) :=
  commutantSubalgebra (StageI k) (StageJ k)

noncomputable def StageCenter (k : ℕ) : StarSubalgebra ℂ (Matrix (StageIdx k) (StageIdx k) ℂ) :=
  centerAlgebra (StageI k) (StageJ k)

/-- Prefix-coarsening projection dropping the newest edge-mode bit `k`. -/
def dropLast {k : ℕ} (w : StageSector (k + 1)) : StageSector k :=
  fun i => w i.castSucc

/-- Extending a stage-`k` edge-mode word by one new bit `b : Bool` at position `k`. -/
def extendWord {k : ℕ} (α : StageSector k) (b : Bool) : StageSector (k + 1) :=
  fun i => if h : i.val < k then α ⟨i.val, h⟩ else b

theorem dropLast_extendWord {k : ℕ} (α : StageSector k) (b : Bool) :
    dropLast (extendWord α b) = α := by
  funext i
  simp [dropLast, extendWord, i.isLt]

theorem extendWord_last {k : ℕ} (α : StageSector k) (b : Bool) :
    extendWord α b (Fin.last k) = b := by
  dsimp only [extendWord, Fin.last]
  rw [dif_neg (Nat.lt_irrefl k)]

theorem extendWord_false_ne_true {k : ℕ} (α : StageSector k) :
    extendWord α false ≠ extendWord α true := by
  intro h
  have hl := congrFun h (Fin.last k)
  rw [extendWord_last, extendWord_last] at hl
  exact Bool.noConfusion hl

theorem dropLast_eq_iff {k : ℕ} (w : StageSector (k + 1)) (α : StageSector k) :
    dropLast w = α ↔ w = extendWord α false ∨ w = extendWord α true := by
  constructor
  · intro hDrop
    cases hLast : w (Fin.last k) with
    | false =>
      left
      funext i
      dsimp only [extendWord]
      by_cases hi : i.val < k
      · rw [dif_pos hi, ← hDrop]
        rfl
      · rw [dif_neg hi]
        have hEq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [hEq, hLast]
    | true =>
      right
      funext i
      dsimp only [extendWord]
      by_cases hi : i.val < k
      · rw [dif_pos hi, ← hDrop]
        rfl
      · rw [dif_neg hi]
        have hEq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [hEq, hLast]
  · rintro (rfl | rfl)
    · exact dropLast_extendWord α false
    · exact dropLast_extendWord α true

/-- Multiplication law for sector-indexed local operators `localOp`. -/
theorem localOp_mul {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (A B : (α : Λ) → Matrix (I α) (I α) ℂ) :
    localOp I J A * localOp I J B = localOp I J (fun α => A α * B α) := by
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hαβ : α = β
  · subst hαβ
    rw [Finset.sum_eq_single α]
    · simp only [Fintype.sum_prod_type, localOp_apply_same]
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [if_neg hjj]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => ?_
        by_cases hjl : j = l
        · subst hjl; simp [hjj]
        · simp [hjl]
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [localOp_apply_ne I J A (Ne.symm hγ), zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h
  · rw [localOp_apply_ne I J _ hαβ]
    refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hαγ : α = γ
    · subst hαγ
      rw [localOp_apply_ne I J B hαβ, mul_zero]
    · rw [localOp_apply_ne I J A hαγ, zero_mul]

/-- Underlying matrix lift replicating each stage-`k` local sector block across its two
stage-`(k + 1)` sub-sectors along `dropLast`. -/
def liftLocalMat {k : ℕ} (M : Matrix (StageIdx k) (StageIdx k) ℂ) :
    Matrix (StageIdx (k + 1)) (StageIdx (k + 1)) ℂ :=
  localOp (StageI (k + 1)) (StageJ (k + 1))
    (fun w => Matrix.of fun i i' => M ⟨dropLast w, (i, (0 : Fin 2))⟩ ⟨dropLast w, (i', (0 : Fin 2))⟩)

/-- **Unital `⋆`-Algebra Tower Inclusion `A_k →⋆ₐ[ℂ] A_{k+1}` (`towerEmbedStep`):**
Embeds `StageAlg k` into `StageAlg (k + 1)` by replicating each `α`-sector local block identically
onto sub-sectors `α · 0` and `α · 1`. -/
def towerEmbedStep (k : ℕ) : StageAlg k →⋆ₐ[ℂ] StageAlg (k + 1) where
  toFun x := ⟨liftLocalMat x.1, localOp_mem (StageI (k + 1)) (StageJ (k + 1)) _⟩
  map_one' := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    change liftLocalMat (1 : Matrix (StageIdx k) (StageIdx k) ℂ) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ =
      (1 : Matrix (StageIdx (k + 1)) (StageIdx (k + 1)) ℂ) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [liftLocalMat, localOp_apply_same, Matrix.of_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [if_pos rfl]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · have hne1 : (⟨dropLast w₁, (i₁, (0 : Fin 2))⟩ : StageIdx k) ≠ ⟨dropLast w₁, (i₂, 0)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₁)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          rw [Matrix.one_apply_ne hne1, Matrix.one_apply_ne hne2]
      · rw [if_neg hj]
        have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₂)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hj (congrArg Prod.snd hp)
        rw [Matrix.one_apply_ne hne2]
    · simp only [liftLocalMat, localOp_apply_ne _ _ _ hw]
      have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₂, (i₂, j₂)⟩ :=
        fun h => hw (congrArg Sigma.fst h)
      rw [Matrix.one_apply_ne hne2]
  map_mul' x y := by
    apply Subtype.ext
    change liftLocalMat (x.1 * y.1) = liftLocalMat x.1 * liftLocalMat y.1
    dsimp only [liftLocalMat]
    rw [localOp_mul]
    congr 1
    funext w
    ext i i'
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (dropLast w)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (0 : Fin 2)]
      · intro j _ hj
        rw [x.2.2.1 (dropLast w) i r (0 : Fin 2) j (Ne.symm hj), zero_mul]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin 2)) h
    · intro β _ hβ
      refine Finset.sum_eq_zero fun rj _ => ?_
      rw [x.2.1 (dropLast w) β i (0 : Fin 2) rj.1 rj.2 (Ne.symm hβ), zero_mul]
    · intro h; exact absurd (Finset.mem_univ (dropLast w)) h
  map_zero' := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    change liftLocalMat (0 : Matrix (StageIdx k) (StageIdx k) ℂ) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ = 0
    by_cases hw : w₁ = w₂
    · subst hw; simp [liftLocalMat, localOp_apply_same]
    · exact localOp_apply_ne _ _ _ hw _ _ _ _
  map_add' x y := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    change liftLocalMat (x.1 + y.1) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ =
      liftLocalMat x.1 ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ + liftLocalMat y.1 ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [liftLocalMat, localOp_apply_same, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> simp
    · simp [liftLocalMat, localOp_apply_ne _ _ _ hw]
  commutes' c := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    change liftLocalMat (algebraMap ℂ (Matrix (StageIdx k) (StageIdx k) ℂ) c)
        ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ =
      (algebraMap ℂ (Matrix (StageIdx (k + 1)) (StageIdx (k + 1)) ℂ) c)
        ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [liftLocalMat, localOp_apply_same, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [if_pos rfl]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · have hne1 : (⟨dropLast w₁, (i₁, (0 : Fin 2))⟩ : StageIdx k) ≠ ⟨dropLast w₁, (i₂, 0)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₁)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          rw [Matrix.one_apply_ne hne1, Matrix.one_apply_ne hne2]
      · rw [if_neg hj]
        have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₂)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hj (congrArg Prod.snd hp)
        rw [Matrix.one_apply_ne hne2, mul_zero]
    · simp only [liftLocalMat, localOp_apply_ne _ _ _ hw, Matrix.smul_apply, smul_eq_mul]
      have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₂, (i₂, j₂)⟩ :=
        fun h => hw (congrArg Sigma.fst h)
      rw [Matrix.one_apply_ne hne2, mul_zero]
  map_star' x := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    change liftLocalMat (x.1ᴴ) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ =
      (liftLocalMat x.1)ᴴ ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [liftLocalMat, Matrix.conjTranspose_apply, localOp_apply_same, Matrix.of_apply]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · simp [liftLocalMat, Matrix.conjTranspose_apply, localOp_apply_ne _ _ _ hw,
        localOp_apply_ne _ _ _ (Ne.symm hw)]

theorem towerEmbedStep_injective (k : ℕ) : Function.Injective (towerEmbedStep k) := by
  intro x y hEq
  have hMat : liftLocalMat x.1 = liftLocalMat y.1 := congrArg Subtype.val hEq
  apply Subtype.ext
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hjj : j = j'
    · subst hjj
      have hEntry := congrFun (congrFun hMat ⟨extendWord α false, (i, (0 : Fin 2))⟩)
        ⟨extendWord α false, (i', (0 : Fin 2))⟩
      simp only [liftLocalMat, localOp_apply_same, ↓reduceIte, Matrix.of_apply] at hEntry
      have hSig1 : (⟨dropLast (extendWord α false), (i, (0 : Fin 2))⟩ : StageIdx k) = ⟨α, (i, 0)⟩ :=
        Sigma.ext (dropLast_extendWord α false) HEq.rfl
      have hSig2 : (⟨dropLast (extendWord α false), (i', (0 : Fin 2))⟩ : StageIdx k) = ⟨α, (i', 0)⟩ :=
        Sigma.ext (dropLast_extendWord α false) HEq.rfl
      rw [hSig1, hSig2] at hEntry
      rw [x.2.2.2 α i i' j 0, y.2.2.2 α i i' j 0]
      exact hEntry
    · rw [x.2.2.1 α i i' j j' hjj, y.2.2.1 α i i' j j' hjj]
  · rw [x.2.1 α β i j i' j' hαβ, y.2.1 α β i j i' j' hαβ]

/-- Multi-stage composed tower inclusion `A_k →⋆ₐ[ℂ] A_{k + d}` for arbitrary depth `d : ℕ`. -/
noncomputable def towerEmbedShift (k : ℕ) : (d : ℕ) → StageAlg k →⋆ₐ[ℂ] StageAlg (k + d)
  | 0 => StarAlgHom.id ℂ (StageAlg k)
  | d + 1 => (towerEmbedStep (k + d)).comp (towerEmbedShift k d)

theorem towerEmbedShift_injective (k : ℕ) :
    ∀ d : ℕ, Function.Injective (towerEmbedShift k d)
  | 0 => Function.injective_id
  | d + 1 => (towerEmbedStep_injective (k + d)).comp (towerEmbedShift_injective k d)

/-- `towerEmbedStep k` splits every stage-`k` central edge-mode projector `P_α` into the exact
sum `P_{α·0} + P_{α·1}` of its two stage-`(k + 1)` sub-sector central projectors. -/
theorem towerEmbedStep_maps_centralProj (k : ℕ) (α : StageSector k) :
    (towerEmbedStep k ⟨centralProj (StageI k) (StageJ k) α,
      centralProj_mem_local (StageI k) (StageJ k) α⟩).1 =
      centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) +
      centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α true) := by
  ext p q
  rcases p with ⟨w₁, i₁, j₁⟩
  rcases q with ⟨w₂, i₂, j₂⟩
  change liftLocalMat (centralProj (StageI k) (StageJ k) α) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ =
    centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩ +
    centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α true) ⟨w₁, (i₁, j₁)⟩ ⟨w₂, (i₂, j₂)⟩
  by_cases hw : w₁ = w₂
  · subst hw
    simp only [liftLocalMat, localOp_apply_same, Matrix.of_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [if_pos rfl]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [centralProj, Matrix.diagonal_apply_eq]
        by_cases hd : dropLast w₁ = α
        · rw [if_pos hd]
          rcases (dropLast_eq_iff w₁ α).mp hd with rfl | rfl
          · rw [if_pos rfl, if_neg (extendWord_false_ne_true α), add_zero]
          · rw [if_neg (extendWord_false_ne_true α).symm, if_pos rfl, zero_add]
        · rw [if_neg hd]
          have hnf : w₁ ≠ extendWord α false := fun h => hd ((dropLast_eq_iff w₁ α).mpr (.inl h))
          have hnt : w₁ ≠ extendWord α true := fun h => hd ((dropLast_eq_iff w₁ α).mpr (.inr h))
          rw [if_neg hnf, if_neg hnt, add_zero]
      · have hne1 : (⟨dropLast w₁, (i₁, (0 : Fin 2))⟩ : StageIdx k) ≠ ⟨dropLast w₁, (i₂, 0)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hi (congrArg Prod.fst hp)
        have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₁)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hi (congrArg Prod.fst hp)
        simp [centralProj, Matrix.diagonal_apply_ne _ hne1, Matrix.diagonal_apply_ne _ hne2]
    · rw [if_neg hj]
      have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₂)⟩ := by
        intro h
        have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
        exact hj (congrArg Prod.snd hp)
      simp [centralProj, Matrix.diagonal_apply_ne _ hne2]
  · rw [liftLocalMat, localOp_apply_ne _ _ _ hw]
    have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₂, (i₂, j₂)⟩ :=
      fun h => hw (congrArg Sigma.fst h)
    simp [centralProj, Matrix.diagonal_apply_ne _ hne2]

/-- **Endogenous Edge-Mode Condensation & Strict Center Growth (`tower_center_strict_growth`):**
Each stage `A_k` induces `Z(A_k) = A_k ⊓ A_k' = StageCenter k` with
`dim_ℂ Z(A_k) = 2 ^ k < 2 ^ (k + 1) = dim_ℂ Z(A_{k+1})`, and every refined projector
`P_{α·0} ∈ Z(A_{k+1})` lies strictly outside the image of `towerEmbedStep k`. -/
theorem tower_center_strict_growth (k : ℕ) :
    (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k ∧
    Module.finrank ℂ (StageCenter k) = 2 ^ k ∧
    Module.finrank ℂ (StageCenter (k + 1)) = 2 ^ (k + 1) ∧
    Module.finrank ℂ (StageCenter k) < Module.finrank ℂ (StageCenter (k + 1)) ∧
    (∀ α : StageSector k,
      centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) ∈ StageCenter (k + 1) ∧
      ¬ ∃ x : StageAlg k,
        (towerEmbedStep k x).1 =
          centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false)) := by
  have hCtr : (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k :=
    typeI_center_eq_span_centralProj (StageI k) (StageJ k)
  have hDimK : Module.finrank ℂ (StageCenter k) = 2 ^ k := by
    rw [StageCenter, center_finrank_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hDimK1 : Module.finrank ℂ (StageCenter (k + 1)) = 2 ^ (k + 1) := by
    rw [StageCenter, center_finrank_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hStrict : Module.finrank ℂ (StageCenter k) < Module.finrank ℂ (StageCenter (k + 1)) := by
    rw [hDimK, hDimK1, Nat.pow_succ]
    have hPos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    omega
  refine ⟨hCtr, hDimK, hDimK1, hStrict, fun α => ⟨?_, ?_⟩⟩
  · refine ⟨fun w => if w = extendWord α false then 1 else 0, ?_⟩
    rw [centerOp_eq_diagonal]
    rfl
  · rintro ⟨x, hx⟩
    have hF := congrFun (congrFun hx ⟨extendWord α false, ((0 : Fin 2), (0 : Fin 2))⟩)
      ⟨extendWord α false, ((0 : Fin 2), (0 : Fin 2))⟩
    have hT := congrFun (congrFun hx ⟨extendWord α true, ((0 : Fin 2), (0 : Fin 2))⟩)
      ⟨extendWord α true, ((0 : Fin 2), (0 : Fin 2))⟩
    simp only [towerEmbedStep, liftLocalMat, StarAlgHom.coe_mk, localOp_apply_same, ↓reduceIte,
      Matrix.of_apply, centralProj, Matrix.diagonal_apply_eq,
      (extendWord_false_ne_true α).symm] at hF hT
    have hSF : (⟨dropLast (extendWord α false), ((0 : Fin 2), (0 : Fin 2))⟩ : StageIdx k) =
        ⟨α, (0, 0)⟩ := Sigma.ext (dropLast_extendWord α false) HEq.rfl
    have hST : (⟨dropLast (extendWord α true), ((0 : Fin 2), (0 : Fin 2))⟩ : StageIdx k) =
        ⟨α, (0, 0)⟩ := Sigma.ext (dropLast_extendWord α true) HEq.rfl
    rw [hSF] at hF
    rw [hST] at hT
    rw [hF] at hT
    exact one_ne_zero hT

/-- Parametric Type I edge-mode center growth across arbitrary branching `(m + 1) ^ k < (m + 1) ^ (k + 1)`
whenever `1 ≤ m` (reusing `ScaleIrreducibility.OperatorBoundary.l3_subalgebra_center_scale_jump`). -/
theorem l3_inductive_typeI_center_growth (m k : ℕ) (hm : 1 ≤ m) :
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ k ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ (k + 1) ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) := by
  have hJump := Becoming.ScaleIrreducibility.OperatorBoundary.l3_subalgebra_center_scale_jump k m hm
  exact ⟨hJump.1, hJump.2.1, hJump.2.2.1⟩

/-- **Sharpness Witness (`l3_branching_zero_center_flat_witness`, backing `1 ≤ m`):**
When branching is trivial (`m = 0`), the Type I edge-mode center remains flat (`finrank = 1`)
across every stage `k → k + 1`, refuting strict center growth. -/
theorem l3_branching_zero_center_flat_witness (k : ℕ) :
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
    Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) =
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) ∧
    ¬ (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) := by
  have hK : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 := by
    rw [center_finrank_eq, Fintype.card_fin, zero_add, one_pow]
  have hK1 : Module.finrank ℂ
      (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 := by
    rw [center_finrank_eq, Fintype.card_fin, zero_add, one_pow]
  exact ⟨hK, hK1, hK.trans hK1.symm, by rw [hK, hK1]; exact Nat.lt_irrefl 1⟩

/-- **Operator-to-Classical Edge-Law Condensation Duality (`tower_edgeLaw_condensation_compatibility`):**
Expectations of lifted stage-`k` central observables in any stage-`(k + 1)` density state `ρ`
equal integration against the classical pushforward `pushforward dropLast (edgeLaw ρ)`. -/
theorem tower_edgeLaw_condensation_compatibility (k : ℕ)
    (c : StageSector k → ℂ) (ρ : DensityState (StageIdx (k + 1))) :
    (liftLocalMat (centerOp (StageI k) (StageJ k) c) * ρ.mat).trace =
      ∑ α : StageSector k,
        c α * ((pushforward dropLast
          (edgeLaw (StageI (k + 1)) (StageJ (k + 1)) ρ)).w α : ℂ) := by
  have hLiftCenter : liftLocalMat (centerOp (StageI k) (StageJ k) c) =
      centerOp (StageI (k + 1)) (StageJ (k + 1)) (fun w => c (dropLast w)) := by
    rw [centerOp_eq_diagonal, centerOp_eq_diagonal]
    ext p q
    rcases p with ⟨w₁, i₁, j₁⟩
    rcases q with ⟨w₂, i₂, j₂⟩
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [liftLocalMat, localOp_apply_same, Matrix.of_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [if_pos rfl]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · have hne1 : (⟨dropLast w₁, (i₁, (0 : Fin 2))⟩ : StageIdx k) ≠ ⟨dropLast w₁, (i₂, 0)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₁)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hi (congrArg Prod.fst hp)
          rw [Matrix.diagonal_apply_ne _ hne1, Matrix.diagonal_apply_ne _ hne2]
      · rw [if_neg hj]
        have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₁, (i₂, j₂)⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hj (congrArg Prod.snd hp)
        rw [Matrix.diagonal_apply_ne _ hne2]
    · rw [liftLocalMat, localOp_apply_ne _ _ _ hw]
      have hne2 : (⟨w₁, (i₁, j₁)⟩ : StageIdx (k + 1)) ≠ ⟨w₂, (i₂, j₂)⟩ :=
        fun h => hw (congrArg Sigma.fst h)
      rw [Matrix.diagonal_apply_ne _ hne2]
  rw [hLiftCenter, center_expectation_eq_edgeLaw]
  have hPush : ∀ α : StageSector k,
      ((pushforward dropLast
        (edgeLaw (StageI (k + 1)) (StageJ (k + 1)) ρ)).w α : ℂ) =
        ∑ w : StageSector (k + 1),
          if dropLast w = α then ((edgeLaw (StageI (k + 1)) (StageJ (k + 1)) ρ).w w : ℂ) else 0 := by
    intro α
    dsimp only [pushforward, FiniteProb.pushforward]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  simp_rw [hPush, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (dropLast w)]
  · simp
  · intro α _ hα; simp [Ne.symm hα]
  · intro h; exact absurd (Finset.mem_univ (dropLast w)) h

/-! ## Section 2: Commutant-Blindness Escape via Subalgebra Extension -/

def stageWitnessSector (k : ℕ) : StageSector k := fun _ => false

def stageWitnessOp (k : ℕ) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  drainWitnessOp (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2)

def stageWidenedAlg (k : ℕ) : StarSubalgebra ℂ (Matrix (StageIdx k) (StageIdx k) ℂ) :=
  StageAlg k ⊔ StarAlgebra.adjoin ℂ ({stageWitnessOp k} : Set _)

theorem stageWidened_strict_gt (k : ℕ) :
    StageAlg k ≤ stageWidenedAlg k ∧
    stageWitnessOp k ∈ StageCommutant k ∧
    stageWitnessOp k ∉ StageAlg k ∧
    stageWitnessOp k ∈ stageWidenedAlg k := by
  refine ⟨le_sup_left, drainWitnessOp_mem_commutant _ _ _ _ _, ?_,
    StarSubalgebra.mem_sup_right (StarAlgebra.self_mem_adjoin_singleton ℂ _)⟩
  intro hLoc
  have hZero := hLoc.2.1 (stageWitnessSector k) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)
    Fin.zero_ne_one
  have hOne : stageWitnessOp k
      ⟨stageWitnessSector k, ((0 : Fin 2), (0 : Fin 2))⟩
      ⟨stageWitnessSector k, ((0 : Fin 2), (1 : Fin 2))⟩ = 1 := by
    simp [stageWitnessOp, drainWitnessOp, commutantElem_apply_same]
  rw [hOne] at hZero
  exact one_ne_zero hZero

/-- **Commutant-Blindness Escape & Operational Burden Drop at Every Tower Stage `k`
(`tower_stage_commutant_blindness_and_widening`):**
Unifies all three L3 widening engines directly at every tower stage `k : ℕ`, scale `1 ≤ scale`,
and debit `d : ℕ`:
1. (`UniversalKernel` / Tier 0a `Becoming.Frame`) `StageAlg k` is blind to the `A_k'` commutant
   drain, refuting any sound+complete `LocalSubalgebraAgree`-respecting certificate, while widening
   to `WidenedSubalgebraAgree` exposes the witness and restores an exact certificate;
2. (`QuantumOperatorLayer.widening_subalgebra_heals_blindness`) `stageWidenedAlg k` expels the
   pinch Kraus operator from its centralizer, restores selective alarm (`false` on healthy `ρ`,
   `true` on drained `Ψ ρ`), and builds an `OpenComposition.InterfaceContract`;
3. (`GenerativeViability.operational_subalgebra_widening_lowers_burden`) `subalgebraHeadroom` drops
   strictly from `.fin d` on `StageAlg k` to `.fin 0` on `stageWidenedAlg k`. -/
theorem tower_stage_commutant_blindness_and_widening (k scale d : ℕ) (hScale : 1 ≤ scale) :
    (∃ (B : Matrix (StageIdx k) (StageIdx k) ℂ)
       (ρSafe ρDrained : DensityState (StageIdx k)),
       LocalSubalgebraAgree (StageI k) (StageJ k) ρSafe ρDrained ∧
       quantumExpectGuard B ρSafe ∧
       ¬ quantumExpectGuard B ρDrained ∧
       (∀ cert : DensityState (StageIdx k) → Prop,
         Becoming.Respects (LocalSubalgebraAgree (StageI k) (StageJ k)) cert →
         ¬ ((∀ ρ, quantumExpectGuard B ρ → cert ρ) ∧
            (∀ ρ, cert ρ → quantumExpectGuard B ρ))) ∧
       Becoming.Respects (WidenedSubalgebraAgree (StageI k) (StageJ k) B)
         (quantumExpectGuard B) ∧
       ¬ WidenedSubalgebraAgree (StageI k) (StageJ k) B ρSafe ρDrained) ∧
    (let B := stageWitnessOp k
     let A₂ := stageWidenedAlg k
     let Ψ := commutantPinchChannel (StageI k) (StageJ k)
     let ρ := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let safeState := Ψ.val.applyDensity ρ
     StageAlg k ≤ A₂ ∧ B ∈ A₂ ∧
     Ψ.val.kraus ⟨stageWitnessSector k, (0 : Fin 2)⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
     (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).emitAlarm (ρ, 0)
       ((widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).drawInt (ρ, 0)) = false ∧
     (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).emitAlarm (safeState, 0)
       ((widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).drawInt (safeState, 0)) = true ∧
     Nonempty (Becoming.OpenComposition.InterfaceContract
       (Becoming.OpenComposition.OpenComponent.compose
         (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState)
         (inducedCommutantComponent (StageI k) (StageJ k) Unit scale 0 0 1))
       ((ρ, 0), (ρ, 0)))) ∧
    (let rhoP := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
     GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin d ∧
     GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, ρSafe, ρDrained, hAgree, hYes, hNo, hRefute⟩ :=
      l3_commutant_drain_viability_split (StageI k) (StageJ k) Unit scale
        (centralProj_mem_local (StageI k) (StageJ k) (stageWitnessSector k))
        0 0 (stageWitnessSector k) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
    have hHeal := l3_commutant_widening_heals (StageI k) (StageJ k) B
    exact ⟨B, ρSafe, ρDrained, hAgree, hYes, hNo,
      fun cert hResp => (hRefute cert hResp).2.2,
      hHeal.2.2.1, hHeal.2.2.2 ρSafe ρDrained hYes hNo⟩
  · have hAlarm := Becoming.ScaleIrreducibility.OperatorBoundary.l3_commutant_blindness_and_widening.2
      (StageI k) (StageJ k) Unit Unit scale hScale (stageWitnessSector k) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
    have hWide := (widening_subalgebra_heals_blindness (StageI k) (StageJ k) Unit Unit scale 0
      (stageWitnessSector k) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)).2
    exact ⟨hAlarm.1, hAlarm.2.1, hAlarm.2.2.1, hAlarm.2.2.2.1, hAlarm.2.2.2.2, hWide.2.2.2.2.2⟩
  · have hOp := GenerativeViability.operational_subalgebra_widening_lowers_burden
      (StageI k) (StageJ k) (stageWitnessSector k) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) d
    exact ⟨hOp.2.1, hOp.2.2.1⟩

/-! ### Tower-Native Local Pauli Observables & Stage-`k` Non-Commuting Disturbance Wall -/

/-- Conjugate transpose commutes with sector-indexed local embedding `localOp`. -/
theorem localOp_conjTranspose {Λ : Type*} [DecidableEq Λ]
    (I J : Λ → Type*) [∀ α, DecidableEq (J α)]
    (A : (α : Λ) → Matrix (I α) (I α) ℂ) :
    (localOp I J A)ᴴ = localOp I J (fun α => (A α)ᴴ) := by
  ext p q
  rcases p with ⟨α, i, j⟩
  rcases q with ⟨β, i', j'⟩
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.conjTranspose_apply, localOp_apply_same]
    by_cases hjj : j = j'
    · subst hjj; simp
    · simp [hjj, Ne.symm hjj]
  · rw [Matrix.conjTranspose_apply, localOp_apply_ne I J A (Ne.symm hαβ),
      localOp_apply_ne I J (fun α => (A α)ᴴ) hαβ, star_zero]

/-- Uniform sector-constant local observables lift identically across `towerEmbedStep k`. -/
theorem liftLocalMat_const (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    liftLocalMat (localOp (StageI k) (StageJ k) (fun _ => M)) =
      localOp (StageI (k + 1)) (StageJ (k + 1)) (fun _ => M) := by
  unfold liftLocalMat
  congr 1
  funext w
  ext i i'
  simp [localOp_apply_same]

/-- Tower-native local Pauli-`Z` projective family embedded inside `StageAlg k`. -/
def towerLocalPauliZProj (k : ℕ) (b : Bool) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  localOp (StageI k) (StageJ k) (fun _ => pauliZProj b)

/-- Tower-native local Pauli-`X` observable embedded inside `StageAlg k`. -/
def towerLocalPauliX (k : ℕ) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  localOp (StageI k) (StageJ k) (fun _ => pauliX)

/-- Tower-native local Pauli-`Z` observable embedded inside `StageAlg k`. -/
def towerLocalPauliZ (k : ℕ) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  localOp (StageI k) (StageJ k) (fun _ => pauliZ)

theorem towerLocalPauliZProj_mem_stageAlg (k : ℕ) (b : Bool) :
    towerLocalPauliZProj k b ∈ StageAlg k :=
  localOp_mem (StageI k) (StageJ k) (fun _ => pauliZProj b)

theorem towerLocalPauliX_mem_stageAlg (k : ℕ) :
    towerLocalPauliX k ∈ StageAlg k :=
  localOp_mem (StageI k) (StageJ k) (fun _ => pauliX)

theorem towerLocalPauliZ_mem_stageAlg (k : ℕ) :
    towerLocalPauliZ k ∈ StageAlg k :=
  localOp_mem (StageI k) (StageJ k) (fun _ => pauliZ)

theorem towerEmbedStep_maps_localPauliX (k : ℕ) :
    (towerEmbedStep k ⟨towerLocalPauliX k, towerLocalPauliX_mem_stageAlg k⟩).1 =
      towerLocalPauliX (k + 1) :=
  liftLocalMat_const k pauliX

theorem towerEmbedStep_maps_localPauliZ (k : ℕ) :
    (towerEmbedStep k ⟨towerLocalPauliZ k, towerLocalPauliZ_mem_stageAlg k⟩).1 =
      towerLocalPauliZ (k + 1) :=
  liftLocalMat_const k pauliZ

theorem towerEmbedStep_maps_localPauliZProj (k : ℕ) (b : Bool) :
    (towerEmbedStep k ⟨towerLocalPauliZProj k b, towerLocalPauliZProj_mem_stageAlg k b⟩).1 =
      towerLocalPauliZProj (k + 1) b :=
  liftLocalMat_const k (pauliZProj b)

theorem towerLocalPauliZProj_isOrthoProjFamily (k : ℕ) :
    IsOrthoProjFamily (towerLocalPauliZProj k) := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, fun b₁ b₂ hne => ?_⟩
  · change towerLocalPauliZProj k b * towerLocalPauliZProj k b = towerLocalPauliZProj k b
    unfold towerLocalPauliZProj
    rw [localOp_mul]
    congr 1
    funext _
    exact (pauliZProj_isOrthoProjFamily.1 b).1
  · change (towerLocalPauliZProj k b)ᴴ = towerLocalPauliZProj k b
    unfold towerLocalPauliZProj
    rw [localOp_conjTranspose]
    congr 1
    funext _
    exact (pauliZProj_isOrthoProjFamily.1 b).2
  · rw [Fintype.sum_bool]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [Matrix.add_apply, towerLocalPauliZProj, localOp_apply_same]
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl, if_pos rfl]
        have hSum : pauliZProj true + pauliZProj false = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          simpa [Fintype.sum_bool] using pauliZProj_isOrthoProjFamily.2.1
        have hEntry := congrFun (congrFun hSum i) i'
        rw [Matrix.add_apply] at hEntry
        rw [hEntry]
        by_cases hii : i = i'
        · subst hii; simp
        · have hne : (⟨α, (i, j)⟩ : StageIdx k) ≠ ⟨α, (i', j)⟩ := by
            intro h
            have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
            exact hii (congrArg Prod.fst hp)
          rw [Matrix.one_apply_ne hii, Matrix.one_apply_ne hne]
      · rw [if_neg hjj, if_neg hjj, add_zero]
        have hne : (⟨α, (i, j)⟩ : StageIdx k) ≠ ⟨α, (i', j')⟩ := by
          intro h
          have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
          exact hjj (congrArg Prod.snd hp)
        rw [Matrix.one_apply_ne hne]
    · simp only [Matrix.add_apply, towerLocalPauliZProj, localOp_apply_ne _ _ _ hαβ, add_zero]
      have hne : (⟨α, (i, j)⟩ : StageIdx k) ≠ ⟨β, (i', j')⟩ :=
        fun h => hαβ (congrArg Sigma.fst h)
      rw [Matrix.one_apply_ne hne]
  · unfold towerLocalPauliZProj
    rw [localOp_mul]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [localOp_apply_same, pauliZProj_isOrthoProjFamily.2.2 b₁ b₂ hne,
        Matrix.zero_apply, ite_self]
    · rw [localOp_apply_ne _ _ _ hαβ, Matrix.zero_apply]

/-- Normalized `|+⟩` local pure vector supported on sector `stageWitnessSector k` and
commutant index `0 : Fin 2`. -/
noncomputable def towerPlusVec (k : ℕ) : StageIdx k → ℂ :=
  fun p =>
    if p = ⟨stageWitnessSector k, ((0 : Fin 2), (0 : Fin 2))⟩ ∨
       p = ⟨stageWitnessSector k, ((1 : Fin 2), (0 : Fin 2))⟩
    then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

theorem towerPlusVec_norm (k : ℕ) : star (towerPlusVec k) ⬝ᵥ towerPlusVec k = 1 := by
  let p0 : StageIdx k := ⟨stageWitnessSector k, ((0 : Fin 2), (0 : Fin 2))⟩
  let p1 : StageIdx k := ⟨stageWitnessSector k, ((1 : Fin 2), (0 : Fin 2))⟩
  have hne : p0 ≠ p1 := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact Fin.zero_ne_one (congrArg Prod.fst hp)
  simp only [dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)]
  have hp1 : p1 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p1⟩
  rw [← Finset.add_sum_erase _ _ hp1]
  have hRest : ∑ p ∈ (Finset.univ.erase p0).erase p1,
      star (towerPlusVec k) p * towerPlusVec k p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : p ≠ p1 := (Finset.mem_erase.mp hp).1
    have h0 : p ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    simp [towerPlusVec, p0, p1, h0, h1]
  rw [hRest, add_zero]
  simp only [Pi.star_apply, towerPlusVec, p0, p1, true_or, or_true, ↓reduceIte,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Concrete stage-`k` density state supported on sector `stageWitnessSector k` with local
factor `|+⟩⟨+|` and commutant factor `|0⟩⟨0|`. -/
noncomputable def towerPlusState (k : ℕ) : DensityState (StageIdx k) :=
  DensityState.pure (towerPlusVec k) (towerPlusVec_norm k)

/-- **Tower-Native Non-Commuting Disturbance Wall (`tower_stage_noncommuting_disturbance_wall`):**
Directly inside `StageAlg k` at EVERY stage `k : ℕ` (and lifted compatibly by `towerEmbedStep k`):
1. `towerLocalPauliZProj k b ∈ StageAlg k`, `towerLocalPauliX k ∈ StageAlg k`,
   `towerLocalPauliZ k ∈ StageAlg k`, and `towerEmbedStep k` maps `towerLocalPauliX k ↦ towerLocalPauliX (k + 1)`;
2. `QuantumOperatorLayer.comm (towerLocalPauliX k) (towerLocalPauliZ k) ≠ 0`;
3. On `towerPlusState k`, `towerLocalPauliX k` has pre-measurement expectation `1` and post-Lüders
   expectation `0` under `towerLocalPauliZProj k`;
4. Commuting `towerLocalPauliZ k` incurs `maxDisturbDraw = 0`, whereas non-commuting
   `towerLocalPauliX k` injects `0 < scale ≤ maxDisturbDraw` whenever `1 ≤ scale`. -/
theorem tower_stage_noncommuting_disturbance_wall (k scale : ℕ) (hScale : 1 ≤ scale) :
    (∀ b : Bool, towerLocalPauliZProj k b ∈ StageAlg k) ∧
    towerLocalPauliX k ∈ StageAlg k ∧
    towerLocalPauliZ k ∈ StageAlg k ∧
    (towerEmbedStep k ⟨towerLocalPauliX k, towerLocalPauliX_mem_stageAlg k⟩).1 =
      towerLocalPauliX (k + 1) ∧
    QuantumOperatorLayer.comm (towerLocalPauliX k) (towerLocalPauliZ k) ≠ 0 ∧
    (towerLocalPauliX k * (towerPlusState k).mat).trace = 1 ∧
    (towerLocalPauliX k *
      (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
        (towerPlusState k).mat).trace = 0 ∧
    GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) [towerPlusState k] scale = 0 ∧
    scale ≤ GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale ∧
    0 < GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale := by
  let p0 : StageIdx k := ⟨stageWitnessSector k, ((0 : Fin 2), (0 : Fin 2))⟩
  let p1 : StageIdx k := ⟨stageWitnessSector k, ((1 : Fin 2), (0 : Fin 2))⟩
  have hne : p0 ≠ p1 := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact Fin.zero_ne_one (congrArg Prod.fst hp)
  have hNoncomm : QuantumOperatorLayer.comm (towerLocalPauliX k) (towerLocalPauliZ k) ≠ 0 := by
    intro hZero
    have hEntry := congrFun (congrFun hZero p0) p1
    have hMul : QuantumOperatorLayer.comm (towerLocalPauliX k) (towerLocalPauliZ k) =
        localOp (StageI k) (StageJ k) (fun _ => QuantumOperatorLayer.comm pauliX pauliZ) := by
      unfold QuantumOperatorLayer.comm towerLocalPauliX towerLocalPauliZ
      rw [localOp_mul, localOp_mul]
      ext p q
      rcases p with ⟨α, i, j⟩
      rcases q with ⟨β, i', j'⟩
      by_cases hαβ : α = β
      · subst hαβ
        simp only [Matrix.sub_apply, localOp_apply_same]
        split_ifs <;> simp
      · simp [Matrix.sub_apply, localOp_apply_ne _ _ _ hαβ]
    rw [hMul] at hEntry
    simp [p0, p1, localOp_apply_same, QuantumOperatorLayer.comm, pauliX, pauliZ] at hEntry
    norm_num at hEntry
  have hSplitSum : ∀ f : StageIdx k → ℂ,
      (∀ p, p ≠ p0 → p ≠ p1 → f p = 0) →
      ∑ p : StageIdx k, f p = f p0 + f p1 := by
    intro f hf
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p0)]
    have hp1 : p1 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p1⟩
    rw [← Finset.add_sum_erase _ f hp1]
    have hRest : ∑ p ∈ (Finset.univ.erase p0).erase p1, f p = 0 :=
      Finset.sum_eq_zero fun p hp =>
        hf p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
    rw [hRest, add_zero]
  have hPreTrace : (towerLocalPauliX k * (towerPlusState k).mat).trace = 1 := by
    rw [towerPlusState, DensityState.pure_mul_trace]
    simp only [dotProduct, Matrix.mulVec]
    rw [hSplitSum]
    · have hInner0 : ∑ q : StageIdx k, towerLocalPauliX k p0 q * towerPlusVec k q =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [hSplitSum]
        · simp [p0, p1, towerLocalPauliX, localOp_apply_same, pauliX, towerPlusVec]
        · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
      have hInner1 : ∑ q : StageIdx k, towerLocalPauliX k p1 q * towerPlusVec k q =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [hSplitSum]
        · simp [p0, p1, towerLocalPauliX, localOp_apply_same, pauliX, towerPlusVec]
        · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
      rw [hInner0, hInner1]
      simp only [Pi.star_apply, towerPlusVec, p0, p1, true_or, or_true, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro p hp0 hp1; simp [towerPlusVec, p0, p1, hp0, hp1]
  have hPinchZero : ∀ b : Bool,
      towerLocalPauliZProj k b * towerLocalPauliX k * towerLocalPauliZProj k b = 0 := by
    intro b
    unfold towerLocalPauliZProj towerLocalPauliX
    rw [localOp_mul, localOp_mul]
    have h2 : pauliZProj b * pauliX * pauliZProj b = 0 := by
      cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliZProj, projZ0, projZ1, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ; simp [localOp_apply_same, h2]
    · rw [localOp_apply_ne _ _ _ hαβ, Matrix.zero_apply]
  have hPostTrace : (towerLocalPauliX k *
      (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
        (towerPlusState k).mat).trace = 0 := by
    change (towerLocalPauliX k *
      ∑ b : Bool, towerLocalPauliZProj k b * (towerPlusState k).mat * (towerLocalPauliZProj k b)ᴴ).trace = 0
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hHerm : (towerLocalPauliZProj k b)ᴴ = towerLocalPauliZProj k b :=
      (towerLocalPauliZProj_isOrthoProjFamily k).1 b |>.2
    rw [hHerm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPinchZero b, Matrix.zero_mul, Matrix.trace_zero]
  have hZDistZero : GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) [towerPlusState k] scale = 0 := by
    refine GenerativeViability.maxDisturbDraw_eq_zero_of_commute
      (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) ?_ ?_ _ _
    · change (towerLocalPauliZ k)ᴴ = towerLocalPauliZ k
      unfold towerLocalPauliZ
      rw [localOp_conjTranspose]
      congr 1; funext _; exact pauliZ_isHermitian
    · intro b
      unfold towerLocalPauliZProj towerLocalPauliZ
      rw [localOp_mul, localOp_mul]
      congr 1; funext _
      cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliZProj, projZ0, projZ1, pauliZ]
  have hXDistGe : scale ≤ GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale := by
    classical
    have hEval : Nat.ceil ((scale : ℝ) *
        |(towerLocalPauliX k *
            (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
              (towerPlusState k).mat -
          towerLocalPauliX k * (towerPlusState k).mat).trace.re|) = scale := by
      rw [Matrix.trace_sub, hPostTrace, hPreTrace]
      norm_num
    have hLe : Nat.ceil ((scale : ℝ) *
        |(towerLocalPauliX k *
            (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
              (towerPlusState k).mat -
          towerLocalPauliX k * (towerPlusState k).mat).trace.re|) ≤
        GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
          (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale := by
      unfold GenerativeViability.maxDisturbDraw
      exact Finset.le_sup (f := fun ρ : DensityState (StageIdx k) =>
        Nat.ceil ((scale : ℝ) *
          |(towerLocalPauliX k *
              (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply ρ.mat -
            towerLocalPauliX k * ρ.mat).trace.re|))
        (List.mem_toFinset.mpr (List.mem_singleton_self (towerPlusState k)))
    exact le_trans (le_of_eq hEval.symm) hLe
  have hXDistPos : 0 < GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hScale) hXDistGe
  exact ⟨towerLocalPauliZProj_mem_stageAlg k, towerLocalPauliX_mem_stageAlg k,
    towerLocalPauliZ_mem_stageAlg k, towerEmbedStep_maps_localPauliX k, hNoncomm,
    hPreTrace, hPostTrace, hZDistZero, hXDistGe, hXDistPos⟩

/-! ## Section 3: Qubit / Bell Non-Commutative Extension Walls (Tier +1) & Commutative Recovery -/

/-- **Classical `L2` Extension Is Disturbance-Free (`l2_classical_extension_nondisturbing`):**
Appending ANY new classical observable `q₂ : V → O₂` onto `q₁ : V → O₁` commutes identically,
admits exact joint Born distribution `pushforward (fun v => (q₁ v, q₂ v)) μ`, leaves `diagDensity μ`
invariant under both Lüders channels, incurs zero `maxDisturbDraw`, and allows universal classical
state broadcasting. -/
theorem l2_classical_extension_nondisturbing
    {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
    [Fintype O₂] [DecidableEq O₂]
    (q₁ : V → O₁) (q₂ : V → O₂) (μ : FinDist V)
    (compat : List (DensityState V)) (scale : ℕ) :
    (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
      classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
    commutingJointDist
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
      (classicalProj_comm q₁ q₂) (diagDensity μ) =
      pushforward (fun v => (q₁ v, q₂ v)) μ ∧
    (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (ludersChannel (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (∀ o₂, GenerativeViability.maxDisturbDraw
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂ o₂) compat scale = 0) ∧
    UniversalBroadcastable (finDistMarginalFst V) (finDistMarginalSnd V)
      (classicalDiagBroadcast V) := by
  have hCls := classical_vs_quantum_incompatibility_contrast.1 q₁ q₂ μ
  refine ⟨hCls.1, hCls.2.1, hCls.2.2, luders_classicalProj_diagDensity q₂ μ, ?_,
    l2_classical_universal_broadcastable V⟩
  intro o₂
  exact GenerativeViability.maxDisturbDraw_eq_zero_of_commute
    (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
    (classicalProj q₂ o₂)
    (isHermitian_of_starProjection ((classicalProj_isOrthoProjFamily q₂).1 o₂))
    (fun o₁ => classicalProj_comm q₁ q₂ o₁ o₂) compat scale

/-- Standalone qubit (`Fin 2`) non-commuting disturbance witness (`0 < maxDisturbDraw`) whenever
`1 ≤ scale` and `plusState ∈ compat` (for the arbitrary stage-`k` `StageAlg k` tower version,
see `tower_stage_noncommuting_disturbance_wall`). -/
theorem l3_noncommuting_tower_step_incurs_disturbance
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat)
    (scale : ℕ) (hScale : 1 ≤ scale) :
    0 < GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily
      pauliX compat scale := by
  have hGe := (GenerativeViability.luders_disturbance_enters_ifaceDraw
    (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale).2
    (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) compat hPlus
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hScale) hGe.1

/-- **Qubit (`Fin 2`) Non-Commutative Ontology Extension Wall (`l3_noncommutative_ontology_extension_wall`):**
On a qubit (`Fin 2`), extending a `Z`-basis ontology with incompatible observable `pauliX`
(for the full inductive `StageAlg k` tower disturbance wall, see `tower_stage_noncommuting_disturbance_wall`):
(1) violates commutation (`comm pauliX pauliZ ≠ 0`),
(2) forbids any joint 4-outcome PSD POVM (`¬ JointPOVMCompatiblePair`),
(3) strictly disturbs `pauliX` on `plusState` (`1 → 0`, `¬ ProjectiveNonDisturbing`),
(4) injects `≥ scale` into `maxDisturbDraw` & `ifaceDraw_L3` and strictly raises `projMeasTotalBurden`
    for `0 < scale` relative to commuting `(pauliZProj, pauliZ)`,
(5) obeys strict Robertson floor `1 > 0` on `(pauliX, pauliY)` and forbids universal quantum cloning. -/
theorem l3_noncommutative_ontology_extension_wall
    (A : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (compat : List (DensityState (Fin 2)))
    (hPlus : plusState ∈ compat) (scale : ℕ) :
    comm pauliX pauliZ ≠ 0 ∧
    ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus ∧
    ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily ∧
    (pauliX * plusState.mat).trace = 1 ∧
    (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 ∧
    GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scale = 0 ∧
    scale ≤ GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    Module.finrank ℂ A + scale ≤
      GenerativeViability.ifaceDraw_L3 A pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
    (0 < scale → ∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (Fin 2)))
        (remDebit : DensityState (Fin 2) → Rem → ℕ),
      GenerativeViability.ExtLt
        (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
          resp states remDebit pauliZ compat scale)
        (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
          resp states remDebit pauliX compat scale)) ∧
    obsVar ket0State pauliX * obsVar ket0State pauliY = 1 ∧
    (∀ {ι : Type} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
      ¬ (Φ.applyDensity zeroQubitState = prodDensity zeroQubitState zeroQubitState ∧
         Φ.applyDensity plusState = prodDensity plusState plusState)) := by
  have hIncUnit := GenerativeViability.incompatible_probe_raises_l3_burden
    A (fun _ => ()) [] (fun _ _ => 0) compat hPlus scale
  have hRob := pauli_xy_robertson_attained
  refine ⟨pauli_xz_noncommuting, l3_pauli_not_joint_povm_compatible, l3_pauliZ_not_nondisturbing,
    pauli_luders_disturbs_x.1, pauli_luders_disturbs_x.2.1,
    hIncUnit.1, hIncUnit.2.2.1, hIncUnit.2.2.2.1, ?_, ?_, fun Φ => l3_no_universal_quantum_cloning Φ⟩
  · intro hPos Rem resp states remDebit
    exact (GenerativeViability.incompatible_probe_raises_l3_burden
      A resp states remDebit compat hPlus scale).2.2.2.2.2 hPos
  · rw [hRob.1, hRob.2.1, one_mul]

/-- Global entangled stabilizer observable `X ⊗ X`. -/
noncomputable def bellXXOp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellPauliX ⊗ₖ bellPauliX

/-- Binary spectral projection family `(1 ± X ⊗ X) / 2` for the entangled stabilizer `X ⊗ X`. -/
noncomputable def bellXXProj (b : Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
    (if b then (1 : ℂ) else (-1 : ℂ)) • bellXXOp)

theorem bellXXOp_isHermitian : IsHermitian bellXXOp := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellXXOp, bellPauliX, Matrix.conjTranspose_apply]

theorem bellXXOp_sq : bellXXOp * bellXXOp = 1 := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellXXOp, bellPauliX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem bellXXProj_isOrthoProjFamily : IsOrthoProjFamily bellXXProj := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, fun b₁ b₂ hne => ?_⟩
  · change bellXXProj b * bellXXProj b = bellXXProj b
    cases b with
    | false =>
      simp only [bellXXProj, Bool.false_eq_true, ite_false, neg_smul, one_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    | true =>
      simp only [bellXXProj, ite_true, one_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
  · change (bellXXProj b)ᴴ = bellXXProj b
    cases b <;>
      · ext a c
        rcases a with ⟨a₁, a₂⟩
        rcases c with ⟨c₁, c₂⟩
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
          simp [bellXXProj, bellXXOp, bellPauliX, Matrix.conjTranspose_apply]
  · rw [Fintype.sum_bool]
    ext a c
    simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    · simp only [bellXXProj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, bellXXOp_sq]
      ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    · exact absurd rfl hne

theorem bellXXOp_comm_ZZ :
    QuantumOperatorLayer.comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 := by
  ext a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [QuantumOperatorLayer.comm, bellXXOp, bellPauliX, bellPauliZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem bellXXOp_noncomm_Z_local :
    QuantumOperatorLayer.comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  intro hZero
  have hEntry := congrFun (congrFun hZero ((0 : Fin 2), (0 : Fin 2))) ((1 : Fin 2), (1 : Fin 2))
  simp [QuantumOperatorLayer.comm, bellXXOp, bellPauliX, bellPauliZ, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hEntry
  norm_num at hEntry

/-- **Bipartite Qubit (`Fin 2 × Fin 2`) Entangled Cross-Stage Obstruction & Non-Local Stabilizer Escape
(`l3_entangled_cross_stage_obstruction`):**
On two qubits (`Fin 2 × Fin 2`), `bellPhiPlus` and `bellPhiMinus` are completely invisible to ALL
local-subsystem + computational-basis extensions (`localAndBasisSummary` agrees, `< 1` `ApproxSummary`
fails), violate CHSH `≤ 2` (`2√2`, `¬ UniversalBellLocality`, `¬ IsSeparable`), yet are maximally
separated (`tvDist = 1`) by the global entangled extension `bellXXProj` — which commutes with global
`Z ⊗ Z` yet fails to commute with single-party `Z ⊗ I`. -/
theorem l3_entangled_cross_stage_obstruction :
    Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiPlus =
      Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiMinus ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
      ¬ Becoming.ScaleIrreducibility.ContinuousMargin.ApproxSummary
          (fun (_ : Unit) ρ => Becoming.ScaleIrreducibility.OperatorBoundary.qMargin (fun _ : Unit => bellXXOp) () ρ)
          Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary ε) ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ UniversalBellLocality (fun _ => True) ∧
    ¬ IsSeparable bellPhiPlus ∧
    ¬ IsSeparable bellPhiMinus ∧
    tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  have hSep := Becoming.ScaleIrreducibility.OperatorBoundary.l3_entangled_scale_lift_strict_separation
  have hDistPlus : orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus = diracDist true := by
    refine FinDist.ext fun b => ?_
    cases b
    · change (bellPhiPlus.mat * bellXXProj false).trace.re = (diracDist true).w false
      simp only [bellXXProj, ite_false, neg_smul, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg,
        bellPhiPlus.trace_one, bellXXOp, bellPhiPlus_trace_XX, smul_eq_mul, add_neg_cancel, mul_zero,
        Complex.zero_re, diracDist, FiniteProb.diracDist, Bool.false_eq_true, ite_false]
    · change (bellPhiPlus.mat * bellXXProj true).trace.re = (diracDist true).w true
      simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, bellPhiPlus.trace_one, bellXXOp,
        bellPhiPlus_trace_XX, smul_eq_mul, diracDist, FiniteProb.diracDist]
      norm_num
  have hDistMinus : orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus = diracDist false := by
    refine FinDist.ext fun b => ?_
    cases b
    · change (bellPhiMinus.mat * bellXXProj false).trace.re = (diracDist false).w false
      simp only [bellXXProj, Bool.false_eq_true, ite_false, neg_smul, one_smul, Matrix.mul_smul,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_neg, bellPhiMinus.trace_one, bellXXOp, bellPhiMinus_trace_XX, smul_eq_mul,
        diracDist, FiniteProb.diracDist]
      norm_num
    · change (bellPhiMinus.mat * bellXXProj true).trace.re = (diracDist false).w true
      simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, bellPhiMinus.trace_one, bellXXOp,
        bellPhiMinus_trace_XX, smul_eq_mul, add_neg_cancel, mul_zero, Complex.zero_re, diracDist,
        FiniteProb.diracDist, Bool.true_eq_false, ite_false]
  have hTvOne : tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 := by
    rw [hDistPlus, hDistMinus, tvDist_diracDist_eq]
    simp [diracDist, FiniteProb.diracDist]
  exact ⟨hSep.1, hSep.2.1, hSep.2.2.1, hSep.2.2.2.1, hSep.2.2.2.2.1,
    l3_full_quantum_violates_bell_local, bell_not_separable, bellPhiMinus_not_separable,
    hTvOne, bellXXOp_comm_ZZ, bellXXOp_noncomm_Z_local⟩

/-- **Exact `L3 → L2` Commutative Recovery Along the Tower (`tower_commutative_recovers_classical`):**
Specializing `I = J = Unit` on `StageSector k` collapses `A = A' = Z(A)` and `condExpChannel` to
diagonal `edgeLaw`; diagonal states recover exact `tvDist` and `CHSH ≤ 2`. -/
theorem tower_commutative_recovers_classical (k : ℕ)
    (ρ : DensityState (SectorIdx (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit))) :
    localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      commutantSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    centerAlgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    (condExpChannel (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit)).apply ρ.mat =
      Matrix.diagonal (fun p =>
        ((edgeLaw (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ρ).w p.1 : ℂ)) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] (p q : FinDist U),
      traceDist (diagState p) (diagState q) = tvDist p q) ∧
    UniversalBellLocality IsSeparable := by
  have hUnit := unitUnit_full_classical ρ
  exact ⟨hUnit.1, unitLocal_center_eq_local (fun _ => Unit), hUnit.2,
    fun p q => diagState_traceDist_eq_tvDist p q, l3_separable_bell_local⟩

end OpenOntology.OperatorTower
