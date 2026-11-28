import ConcernEmergence.ContinuousPhase
import OpenOntology.OperatorTower
import UniversalKernel
import QuantumOperatorLayer.SubalgebraBoundary
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.QuantumCommutativeBridge
import QuantumOperatorLayer.EvaluativeFirewallBridge
import GenerativeViability.DynamicSubalgebraBoundary
import GenerativeViability.LoveFieldBridges
import ScaleIrreducibility.OperatorBoundary
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Non-Commutative Operator Concern, Disturbance Walls, & Entangled Relational Concern (`ConcernEmergence.QuantumConcern`)

AI-written (Deep-Water Track B `#26 ConcernEmergence`, 28 November 2026). Layer 3 (`L3`) Mathlib
module lifting concern emergence to finite-dimensional non-commutative operator algebras.

## Structure & Transparent Provenance (New `L3` Concern Model vs. Upstream Cross-Package Joins)

### A. Genuinely New `L3` Operator Concern Model (`Section 0`)
- `QuantumConcernStage`, `QuantumConcernStage.harmExpect`, `QuantumConcernStage.safeState`,
  `QuantumConcernPullback` (including `embed_expect_eq` coupling `embedOp` to `projState` across
  every `a : S₁.alg` and `ρ₂ : DensityState V₂`), and `quantumConcernPullback_preserves_safety`:
  native operator-algebraic concern model pairing an accessible `⋆`-subalgebra `alg`, an entity
  carrier `Entity`, concern scope `concerned`, per-entity harm effect operators `harmEffect`, and
  acceptable harm ceilings `entityCeiling`, together with injective expectation-preserving
  `⋆`-algebra / entity pullback morphisms preserving safety.
- `quantumConcernStage_commutant_blind_then_healed`: constructs `stageCommutantConcernStage k` and
  its verified algebra-widening pullback `stageCommutantConcernPullback k` to
  `stageWidenedConcernStage k`, proving commutant-hidden harm (`0 ≤ 1/2` safe vs `1 > 1/2` unsafe)
  under identical local expectations, healing under widening, selective alarm, and strict
  `GenerativeViability.ExtLt` headroom reduction under explicit `hd : 0 < d`.
- `quantumConcernStage_noncommuting_monitoring_harms_other`: constructs the 2-entity
  `stageTwoEntityCareStage k` where entity `false` carries the genuine non-zero `Z`-basis harm
  projector `towerLocalPauliZProj k false ∈ StageAlg k` (ceiling `1/2`) and entity `true` carries
  `1 - towerLocalPauliX k ∈ StageAlg k` (ceiling `1/2`), proving `towerPlusState k` is safe for
  both entities (`1/2 ≤ 1/2`, `0 ≤ 1/2`), non-commuting `Z`-entity Lüders monitoring keeps entity
  `false` safe (`1/2 ≤ 1/2`) while strictly harming entity `true` (`0 → 1 > 1/2`, `¬ safeState`),
  whereas commuting `X`-aligned projective monitoring preserves both entities' safety (`1/2 ≤ 1/2`,
  `0 ≤ 1/2`, `safeState`).
- `quantumConcernStage_bell_entangled_entity_irreducible`: constructs `bellEntangledConcernStage`
  with global relational harm effect `1 - bellXXProj true`, proving `bellPhiPlus` is safe (`0 ≤ 1/2`)
  and `bellPhiMinus` violates safety (`1 > 1/2`), while every additive local concern functional
  `fA(ρ_A) + fB(ρ_B)` and every additive local operator `O_A ⊗ I + I ⊗ O_B` evaluates identically on
  both states, alongside `traceDist = 1` and `CHSH = 2√2 > 2`.

### B. Cross-Package `L3` Integration Joins (`Sections 1–5`, invoking upstream engines)
1. **Tower Concern-Sector Growth & Edge-Law Condensation (`concernSectorOp`, `l3_tower_concern_sector_growth`):**
   - Joins upstream `OpenOntology.OperatorTower` (`towerEmbedStep_injective`, `tower_center_strict_growth`,
     `towerEmbedStep_maps_centralProj`, `tower_edgeLaw_condensation_compatibility`,
     `l3_inductive_typeI_center_growth`, `l3_branching_zero_center_flat_witness`).
2. **Commutant-Blind Concern Healed (`l3_commutant_blind_concern_healed`, `l3_commutant_blind_concern_healed_strict`):**
   - Joins upstream `OpenOntology.OperatorTower` (`stageWidened_strict_gt`,
     `tower_stage_commutant_blindness_and_widening`); `l3_commutant_blind_concern_healed_strict`
     proves strict `GenerativeViability.ExtLt` headroom drop explicitly under `hd : 0 < d`.
3. **Classical Disturbance-Free Widening vs. Non-Commuting Care Disturbance Wall
   (`l2_classical_concern_widening_nondisturbing`, `l3_noncommuting_care_disturbance_wall`):**
   - Joins upstream `OpenOntology.OperatorTower` (`l2_classical_extension_nondisturbing`,
     `tower_stage_noncommuting_disturbance_wall`, `l3_noncommutative_ontology_extension_wall`),
     `GenerativeViability.LoveFieldBridges` (`l3_intrusive_definition_disturbs_other_vs_commuting_care`),
     and `QuantumOperatorLayer` (`luders_nondisturb_iff_commute`), plus proves strict
     `GenerativeViability.ExtLt` on `projMeasTotalBurden` directly inside `StageAlg k`.
4. **Entangled Relational Concern Wall (`l3_entangled_relational_concern_wall`):**
   - Joins upstream `OpenOntology.OperatorTower` (`l3_entangled_cross_stage_obstruction`),
     `QuantumOperatorLayer` (`bell_local_marginals_blind_and_global_orthogonal`,
     `quantum_local_marginal_cannot_split_bell_action`, `diagonal_state_obeys_chsh_two`), plus proves
     identical additive subsystem concern sums `fA(ρ_A) + fB(ρ_B)` and identical additive local
     operator traces `Tr((O_A ⊗ I + I ⊗ O_B) ρ)`.
5. **Commutative Classical Recovery (`l3_concern_commutative_recovers_classical`):**
   - Joins upstream `OpenOntology.OperatorTower.tower_commutative_recovers_classical` and
     `Becoming.ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2`.

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace ConcernEmergence.QuantumConcern

open scoped Matrix Kronecker BigOperators
open ObservationalFidelity
open QuantumOperatorLayer
open UniversalKernel
open OpenOntology.OperatorTower
open ConcernEmergence.ContinuousPhase

/-! ## Section 0: Native `L3` Operator Concern Model (`QuantumConcernStage` & `QuantumConcernPullback`) -/

/-- Native `L3` operator-algebraic concern stage on finite Hilbert space `V`:
accessible `⋆`-subalgebra `alg`, tracked entity carrier `Entity`, concern scope `concerned`,
per-entity harm effect operator `harmEffect`, and acceptable harm expectation ceiling `entityCeiling`. -/
structure QuantumConcernStage (V : Type) [Fintype V] [DecidableEq V] where
  alg : StarSubalgebra ℂ (Matrix V V ℂ)
  Entity : Type
  concerned : Entity → Prop
  harmEffect : Entity → Matrix V V ℂ
  entityCeiling : Entity → ℝ

/-- Expected harm to entity `e` in density state `ρ`: `Re Tr(harmEffect e * ρ)`. -/
noncomputable def QuantumConcernStage.harmExpect {V : Type} [Fintype V] [DecidableEq V]
    (S : QuantumConcernStage V) (e : S.Entity) (ρ : DensityState V) : ℝ :=
  (S.harmEffect e * ρ.mat).trace.re

/-- A density state `ρ` is concern-safe at stage `S` when every concerned entity's
expected harm stays at or below its ceiling. -/
def QuantumConcernStage.safeState {V : Type} [Fintype V] [DecidableEq V]
    (S : QuantumConcernStage V) (ρ : DensityState V) : Prop :=
  ∀ e : S.Entity, S.concerned e → S.harmExpect e ρ ≤ S.entityCeiling e

/-- Structure-preserving pullback morphism from stage `S₁` into widened/refined stage `S₂`:
an injective unital `⋆`-algebra embedding `embedOp`, an injective concern-monotone entity
embedding with non-loosening ceilings, and a state projection `projState` coupled to `embedOp`
via exact expectation preservation `embed_expect_eq` alongside the harm pullback inequality. -/
structure QuantumConcernPullback {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (S₁ : QuantumConcernStage V₁) (S₂ : QuantumConcernStage V₂) where
  embedOp : S₁.alg →⋆ₐ[ℂ] S₂.alg
  embedOp_inj : Function.Injective embedOp
  embedEntity : S₁.Entity → S₂.Entity
  embed_inj : Function.Injective embedEntity
  concern_monotone : ∀ e, S₁.concerned e → S₂.concerned (embedEntity e)
  ceiling_le : ∀ e, S₂.entityCeiling (embedEntity e) ≤ S₁.entityCeiling e
  projState : DensityState V₂ → DensityState V₁
  embed_expect_eq : ∀ (a : S₁.alg) (ρ₂ : DensityState V₂),
    ((embedOp a).1 * ρ₂.mat).trace = (a.1 * (projState ρ₂).mat).trace
  harm_pullback : ∀ ρ₂ e, S₁.harmExpect e (projState ρ₂) ≤ S₂.harmExpect (embedEntity e) ρ₂

/-- **Pullback Safety Preservation (`quantumConcernPullback_preserves_safety`):**
Every density state safe at refined stage `S₂` pulls back via `P.projState` to a state safe at `S₁`. -/
theorem quantumConcernPullback_preserves_safety {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {S₁ : QuantumConcernStage V₁} {S₂ : QuantumConcernStage V₂}
    (P : QuantumConcernPullback S₁ S₂) {ρ₂ : DensityState V₂}
    (hSafe : S₂.safeState ρ₂) :
    S₁.safeState (P.projState ρ₂) := fun e hConc =>
  le_trans (P.harm_pullback ρ₂ e)
    (le_trans (hSafe (P.embedEntity e) (P.concern_monotone e hConc)) (P.ceiling_le e))

/-- Dependent-entity carrier for the commutant-hidden concern stage. -/
inductive CommutantConcernEntity
  | depEntity

instance instDecidableEqCommutantConcernEntity : DecidableEq CommutantConcernEntity :=
  fun a b => by cases a; cases b; exact isTrue rfl

/-- Coarse stage-`k` `QuantumConcernStage` with accessible algebra `StageAlg k` and
commutant-hidden harm effect `1 - stageWitnessOp k` (`entityCeiling = 1/2`). -/
noncomputable def stageCommutantConcernStage (k : ℕ) : QuantumConcernStage (StageIdx k) where
  alg := StageAlg k
  Entity := CommutantConcernEntity
  concerned := fun _ => True
  harmEffect := fun _ => (1 : Matrix (StageIdx k) (StageIdx k) ℂ) - stageWitnessOp k
  entityCeiling := fun _ => 1 / 2

/-- Widened stage-`k` `QuantumConcernStage` adjoining `stageWitnessOp k` (`alg := stageWidenedAlg k`). -/
noncomputable def stageWidenedConcernStage (k : ℕ) : QuantumConcernStage (StageIdx k) where
  alg := stageWidenedAlg k
  Entity := CommutantConcernEntity
  concerned := fun _ => True
  harmEffect := fun _ => (1 : Matrix (StageIdx k) (StageIdx k) ℂ) - stageWitnessOp k
  entityCeiling := fun _ => 1 / 2

/-- Verified algebra-widening `QuantumConcernPullback` on the same Hilbert space
`V₁ = V₂ = StageIdx k` (`projState = id`, `S₁.alg = StageAlg k < stageWidenedAlg k = S₂.alg`):
adjoins `stageWitnessOp k` to move `.depEntity`'s `harmEffect` from `StageCommutant k \ StageAlg k`
into `S₂.alg` while preserving every `S₁.alg` expectation identically (`embed_expect_eq`). -/
noncomputable def stageCommutantConcernPullback (k : ℕ) :
    QuantumConcernPullback (stageCommutantConcernStage k) (stageWidenedConcernStage k) where
  embedOp :=
    { toFun := fun x => ⟨x.1, (stageWidened_strict_gt k).1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  embedOp_inj := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : (stageWidenedConcernStage k).alg → _) h)
  embedEntity := id
  embed_inj := Function.injective_id
  concern_monotone := fun _ h => h
  ceiling_le := fun _ => le_rfl
  projState := id
  embed_expect_eq := fun _ _ => rfl
  harm_pullback := fun _ _ => le_rfl

/-- **Commutant-Hidden Concern Blindness & Widening Healing (`quantumConcernStage_commutant_blind_then_healed`):**
Directly on `stageCommutantConcernStage k` and its pullback to `stageWidenedConcernStage k`
for every `k scale d : ℕ` with `1 ≤ scale` and **`0 < d`**:
1. `harmEffect .depEntity ∈ StageCommutant k \ StageAlg k`, while widening places it inside
   `(stageWidenedConcernStage k).alg`;
2. `ρSafe` and `ρDrained` agree on ALL local expectations (`LocalSubalgebraAgree`), yet
   `harmExpect .depEntity ρSafe = 0` (`safeState`) while `harmExpect .depEntity ρDrained = 1`
   (`¬ safeState`);
3. `stageCommutantConcernPullback k` preserves safety (`S₂.safeState → S₁.safeState`), selective
   alarm fires on `ρDrained` (`true`) and stays silent on `ρSafe` (`false`), and operational
   `subalgebraHeadroom` strictly drops (`GenerativeViability.ExtLt (.fin 0) (.fin d)`). -/
theorem quantumConcernStage_commutant_blind_then_healed (k scale d : ℕ)
    (hScale : 1 ≤ scale) (hd : 0 < d) :
    let S₁ := stageCommutantConcernStage k
    let S₂ := stageWidenedConcernStage k
    let P := stageCommutantConcernPullback k
    let Ψ := commutantPinchChannel (StageI k) (StageJ k)
    let ρSafe := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let ρDrained := Ψ.val.applyDensity ρSafe
    let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
    S₁.harmEffect .depEntity ∈ StageCommutant k ∧
    S₁.harmEffect .depEntity ∉ S₁.alg ∧
    S₂.harmEffect .depEntity ∈ S₂.alg ∧
    LocalSubalgebraAgree (StageI k) (StageJ k) ρSafe ρDrained ∧
    S₁.harmExpect .depEntity ρSafe = 0 ∧
    S₁.safeState ρSafe ∧
    S₁.harmExpect .depEntity ρDrained = 1 ∧
    ¬ S₁.safeState ρDrained ∧
    (∀ ρ₂ : DensityState (StageIdx k), S₂.safeState ρ₂ → S₁.safeState (P.projState ρ₂)) ∧
    (widenedLocalComponent (StageI k) (StageJ k) Unit scale (stageWitnessOp k) ρDrained).emitAlarm
      (ρSafe, 0)
      ((widenedLocalComponent (StageI k) (StageJ k) Unit scale (stageWitnessOp k) ρDrained).drawInt
        (ρSafe, 0)) = false ∧
    (widenedLocalComponent (StageI k) (StageJ k) Unit scale (stageWitnessOp k) ρDrained).emitAlarm
      (ρDrained, 0)
      ((widenedLocalComponent (StageI k) (StageJ k) Unit scale (stageWitnessOp k) ρDrained).drawInt
        (ρDrained, 0)) = true ∧
    GenerativeViability.subalgebraHeadroom (S₁.alg : Set _) [ρSafe, rhoM] [false, true] remDebit = .fin d ∧
    GenerativeViability.subalgebraHeadroom (S₂.alg : Set _) [ρSafe, rhoM] [false, true] remDebit = .fin 0 ∧
    GenerativeViability.ExtLt
      (GenerativeViability.subalgebraHeadroom (S₂.alg : Set _) [ρSafe, rhoM] [false, true] remDebit)
      (GenerativeViability.subalgebraHeadroom (S₁.alg : Set _) [ρSafe, rhoM] [false, true] remDebit) := by
  intro S₁ S₂ P Ψ ρSafe ρDrained rhoM remDebit
  have hGt := stageWidened_strict_gt k
  have hW := tower_stage_commutant_blindness_and_widening k scale d hScale
  have hMemComm : S₁.harmEffect .depEntity ∈ StageCommutant k :=
    sub_mem (one_mem (StageCommutant k)) hGt.2.1
  have hNotMemAlg : S₁.harmEffect .depEntity ∉ S₁.alg := by
    intro hMem
    have hWit : stageWitnessOp k ∈ StageAlg k := by
      have hSub : (1 : Matrix (StageIdx k) (StageIdx k) ℂ) - S₁.harmEffect .depEntity = stageWitnessOp k := by
        simp [S₁, stageCommutantConcernStage]
      rw [← hSub]
      exact sub_mem (one_mem (StageAlg k)) hMem
    exact hGt.2.2.1 hWit
  have hMemWide : S₂.harmEffect .depEntity ∈ S₂.alg :=
    sub_mem (one_mem (stageWidenedAlg k)) hGt.2.2.2
  have hAgree : LocalSubalgebraAgree (StageI k) (StageJ k) ρSafe ρDrained := fun A hA =>
    ((commutantChannel_preserves_local (StageI k) (StageJ k) Ψ).2.1 A hA ρSafe.mat).symm
  have hPlusTr : (stageWitnessOp k * ρSafe.mat).trace = 1 :=
    GenerativeViability.drainWitnessOp_mul_plus_trace (StageI k) (StageJ k)
      (stageWitnessSector k) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
  have hPinchTr : (stageWitnessOp k * ρDrained.mat).trace = 0 :=
    drainWitnessOp_mul_pinch_trace (StageI k) (StageJ k) (stageWitnessSector k)
      (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) ρSafe.mat
  have hExpSafe : S₁.harmExpect .depEntity ρSafe = 0 := by
    change (((1 : Matrix (StageIdx k) (StageIdx k) ℂ) - stageWitnessOp k) * ρSafe.mat).trace.re = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρSafe.trace_re, hPlusTr,
      Complex.one_re, sub_self]
  have hSafe : S₁.safeState ρSafe := by
    intro e _
    cases e
    rw [hExpSafe]
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  have hExpDrained : S₁.harmExpect .depEntity ρDrained = 1 := by
    change (((1 : Matrix (StageIdx k) (StageIdx k) ℂ) - stageWitnessOp k) * ρDrained.mat).trace.re = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρDrained.trace_re, hPinchTr,
      Complex.zero_re, sub_zero]
  have hNotSafe : ¬ S₁.safeState ρDrained := by
    intro hS
    have hLe := hS .depEntity trivial
    rw [hExpDrained] at hLe
    change (1 : ℝ) ≤ 1 / 2 at hLe
    norm_num at hLe
  have hHead1 : GenerativeViability.subalgebraHeadroom (S₁.alg : Set _)
      [ρSafe, rhoM] [false, true] remDebit = .fin d := hW.2.2.1
  have hHead2 : GenerativeViability.subalgebraHeadroom (S₂.alg : Set _)
      [ρSafe, rhoM] [false, true] remDebit = .fin 0 := hW.2.2.2
  have hStrict : GenerativeViability.ExtLt
      (GenerativeViability.subalgebraHeadroom (S₂.alg : Set _) [ρSafe, rhoM] [false, true] remDebit)
      (GenerativeViability.subalgebraHeadroom (S₁.alg : Set _) [ρSafe, rhoM] [false, true] remDebit) := by
    rw [hHead2, hHead1]
    exact (GenerativeViability.extLt_fin_iff 0 d).mpr hd
  exact ⟨hMemComm, hNotMemAlg, hMemWide, hAgree, hExpSafe, hSafe, hExpDrained, hNotSafe,
    fun ρ₂ hS₂ => quantumConcernPullback_preserves_safety P hS₂,
    hW.2.1.2.2.2.1, hW.2.1.2.2.2.2.1, hHead1, hHead2, hStrict⟩

/-- Tower-native local Pauli-`X` projective family embedded inside `StageAlg k`. -/
noncomputable def towerLocalPauliXProj (k : ℕ) (b : Bool) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  localOp (StageI k) (StageJ k) (fun _ => pauliXProj b)

theorem towerLocalPauliXProj_mem_stageAlg (k : ℕ) (b : Bool) :
    towerLocalPauliXProj k b ∈ StageAlg k :=
  localOp_mem (StageI k) (StageJ k) (fun _ => pauliXProj b)

theorem towerLocalPauliXProj_isOrthoProjFamily (k : ℕ) :
    IsOrthoProjFamily (towerLocalPauliXProj k) := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, fun b₁ b₂ hne => ?_⟩
  · change towerLocalPauliXProj k b * towerLocalPauliXProj k b = towerLocalPauliXProj k b
    unfold towerLocalPauliXProj
    rw [localOp_mul]
    congr 1
    funext _
    exact (pauliXProj_isOrthoProjFamily.1 b).1
  · change (towerLocalPauliXProj k b)ᴴ = towerLocalPauliXProj k b
    unfold towerLocalPauliXProj
    rw [localOp_conjTranspose]
    congr 1
    funext _
    exact (pauliXProj_isOrthoProjFamily.1 b).2
  · rw [Fintype.sum_bool]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [Matrix.add_apply, towerLocalPauliXProj, localOp_apply_same]
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl, if_pos rfl]
        have hSum : pauliXProj true + pauliXProj false = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          simpa [Fintype.sum_bool] using pauliXProj_isOrthoProjFamily.2.1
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
    · simp only [Matrix.add_apply, towerLocalPauliXProj, localOp_apply_ne _ _ _ hαβ, add_zero]
      have hne : (⟨α, (i, j)⟩ : StageIdx k) ≠ ⟨β, (i', j')⟩ :=
        fun h => hαβ (congrArg Sigma.fst h)
      rw [Matrix.one_apply_ne hne]
  · unfold towerLocalPauliXProj
    rw [localOp_mul]
    ext p q
    rcases p with ⟨α, i, j⟩
    rcases q with ⟨β, i', j'⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [localOp_apply_same, pauliXProj_isOrthoProjFamily.2.2 b₁ b₂ hne,
        Matrix.zero_apply, ite_self]
    · rw [localOp_apply_ne _ _ _ hαβ, Matrix.zero_apply]

/-- Two-entity `QuantumConcernStage` inside `StageAlg k`: entity `false` carries the genuine
non-zero `Z`-basis harm projector `towerLocalPauliZProj k false ∈ StageAlg k` (ceiling `1/2`),
and entity `true` carries the incompatible `X`-basis harm effect `1 - towerLocalPauliX k ∈ StageAlg k`
(ceiling `1/2`). -/
noncomputable def stageTwoEntityCareStage (k : ℕ) : QuantumConcernStage (StageIdx k) where
  alg := StageAlg k
  Entity := Bool
  concerned := fun _ => True
  harmEffect := fun e =>
    if e then (1 : Matrix (StageIdx k) (StageIdx k) ℂ) - towerLocalPauliX k
    else towerLocalPauliZProj k false
  entityCeiling := fun _ => 1 / 2

/-- **Non-Commuting Monitoring Harms Another Entity (`quantumConcernStage_noncommuting_monitoring_harms_other`):**
Directly on `stageTwoEntityCareStage k` at EVERY stage `k : ℕ`:
1. Both entities' harm effects lie inside `StageAlg k`, and entity `false`'s harm observable is
   genuinely non-zero (`S.harmEffect false = towerLocalPauliZProj k false ≠ 0`).
2. `towerPlusState k` is concern-safe for BOTH entities (`harmExpect false ρ₀ = 1/2 ≤ 1/2`,
   `harmExpect true ρ₀ = 0 ≤ 1/2`).
3. Applying entity `false`'s own `Z`-harm projector Lüders measurement
   `ludersChannel (towerLocalPauliZProj k)` leaves entity `false` safe (`harmExpect false ρZ = 1/2 ≤ 1/2`),
   YET jumps entity `true`'s harm from `0 → 1 > 1/2` (`¬ S.safeState ρZ`).
4. Applying the commuting `X`-aligned Lüders measurement `ludersChannel (towerLocalPauliXProj k)`
   preserves BOTH entities' safety (`harmExpect false ρX = 1/2 ≤ 1/2`, `harmExpect true ρX = 0 ≤ 1/2`,
   `S.safeState ρX`). -/
theorem quantumConcernStage_noncommuting_monitoring_harms_other (k : ℕ) :
    let S := stageTwoEntityCareStage k
    let ρ₀ := towerPlusState k
    let ρZ := (ludersChannel (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k)).applyDensity ρ₀
    let ρX := (ludersChannel (towerLocalPauliXProj k)
      (towerLocalPauliXProj_isOrthoProjFamily k)).applyDensity ρ₀
    ((∀ e : Bool, S.harmEffect e ∈ S.alg) ∧
     S.harmEffect false = towerLocalPauliZProj k false ∧
     S.harmEffect false ≠ 0) ∧
    (S.harmExpect false ρ₀ = 1 / 2 ∧ S.harmExpect true ρ₀ = 0) ∧
    S.safeState ρ₀ ∧
    (S.harmExpect false ρZ = 1 / 2 ∧ S.harmExpect true ρZ = 1) ∧
    ¬ S.safeState ρZ ∧
    (S.harmExpect false ρX = 1 / 2 ∧ S.harmExpect true ρX = 0) ∧
    S.safeState ρX := by
  intro S ρ₀ ρZ ρX
  let p0 : StageIdx k := ⟨stageWitnessSector k, ((0 : Fin 2), (0 : Fin 2))⟩
  let p1 : StageIdx k := ⟨stageWitnessSector k, ((1 : Fin 2), (0 : Fin 2))⟩
  have hne : p0 ≠ p1 := by
    intro h
    have hp := eq_of_heq (Sigma.mk.injEq _ _ _ _ |>.mp h).2
    exact Fin.zero_ne_one (congrArg Prod.fst hp)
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
  have hWall := tower_stage_noncommuting_disturbance_wall k 1 le_rfl
  have hPreTr : (towerLocalPauliX k * ρ₀.mat).trace = 1 := hWall.2.2.2.2.2.1
  have hPostZTr : (towerLocalPauliX k * ρZ.mat).trace = 0 := hWall.2.2.2.2.2.2.1
  have hFalseNeZero : S.harmEffect false ≠ 0 := by
    intro hZero
    have hEntry := congrFun (congrFun hZero p1) p1
    simp [S, stageTwoEntityCareStage, p1, towerLocalPauliZProj, localOp_apply_same,
      pauliZProj, projZ1] at hEntry
  have hMem : ∀ e : Bool, S.harmEffect e ∈ S.alg := by
    intro e
    cases e
    · exact towerLocalPauliZProj_mem_stageAlg k false
    · exact sub_mem (one_mem (StageAlg k)) (towerLocalPauliX_mem_stageAlg k)
  have hZFalsePreTr : (towerLocalPauliZProj k false * ρ₀.mat).trace = (1 / 2 : ℂ) := by
    change (towerLocalPauliZProj k false * (towerPlusState k).mat).trace = (1 / 2 : ℂ)
    rw [towerPlusState, DensityState.pure_mul_trace]
    simp only [dotProduct, Matrix.mulVec]
    rw [hSplitSum]
    · have hInner0 : ∑ q : StageIdx k, towerLocalPauliZProj k false p0 q * towerPlusVec k q = 0 := by
        rw [hSplitSum]
        · simp [p0, p1, towerLocalPauliZProj, localOp_apply_same, pauliZProj, projZ1, towerPlusVec]
        · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
      have hInner1 : ∑ q : StageIdx k, towerLocalPauliZProj k false p1 q * towerPlusVec k q =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [hSplitSum]
        · simp [p0, p1, towerLocalPauliZProj, localOp_apply_same, pauliZProj, projZ1, towerPlusVec]
        · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
      rw [hInner0, hInner1, mul_zero, zero_add]
      simp only [Pi.star_apply, towerPlusVec, p1, or_true, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro p hp0 hp1; simp [towerPlusVec, p0, p1, hp0, hp1]
  have hZFalseHerm : IsHermitian (towerLocalPauliZProj k false) :=
    (towerLocalPauliZProj_isOrthoProjFamily k).1 false |>.2
  have hZFalseComm : ∀ b : Bool,
      towerLocalPauliZProj k b * towerLocalPauliZProj k false =
        towerLocalPauliZProj k false * towerLocalPauliZProj k b := by
    intro b
    cases b with
    | false => rfl
    | true =>
      rw [(towerLocalPauliZProj_isOrthoProjFamily k).2.2 true false Bool.noConfusion,
        (towerLocalPauliZProj_isOrthoProjFamily k).2.2 false true Bool.noConfusion]
  have hZFalsePostZTr : (towerLocalPauliZProj k false * ρZ.mat).trace = (1 / 2 : ℂ) := by
    have hND := (luders_nondisturb_iff_commute (towerLocalPauliZProj k)
      (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZProj k false)
      hZFalseHerm).mpr hZFalseComm ρ₀
    exact hND.trans hZFalsePreTr
  have hOffSuppZero : ∀ (b : Bool) (p q : StageIdx k),
      p ≠ p0 → p ≠ p1 → (q = p0 ∨ q = p1) → towerLocalPauliXProj k b p q = 0 := by
    intro b p q hp0 hp1 hq
    rcases p with ⟨α, i, j⟩
    have hSecQ : q.1 = stageWitnessSector k ∧ q.2.2 = (0 : Fin 2) := by
      rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩
    by_cases hα : α = q.1
    · rcases q with ⟨β, i', j'⟩
      dsimp only at hα hSecQ
      subst hα
      have hj' : j' = 0 := hSecQ.2
      subst hj'
      by_cases hj : j = 0
      · subst hj
        have hαEq : α = stageWitnessSector k := hSecQ.1
        subst hαEq
        fin_cases i
        · exact absurd rfl hp0
        · exact absurd rfl hp1
      · simp [towerLocalPauliXProj, localOp_apply_same, hj]
    · exact localOp_apply_ne (StageI k) (StageJ k) (fun _ => pauliXProj b) hα i j q.2.1 q.2.2
  have hXMulTrue : ∀ p : StageIdx k,
      (towerLocalPauliXProj k true *ᵥ towerPlusVec k) p = towerPlusVec k p := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    rw [hSplitSum]
    · by_cases hp0 : p = p0
      · subst hp0
        simp only [p0, p1, towerLocalPauliXProj, localOp_apply_same, pauliXProj,
          projXPlus, towerPlusVec, true_or, or_true, ↓reduceIte, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · by_cases hp1 : p = p1
        · subst hp1
          simp only [p0, p1, towerLocalPauliXProj, localOp_apply_same, pauliXProj,
            projXPlus, towerPlusVec, true_or, or_true, ↓reduceIte, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        · rw [hOffSuppZero true p p0 hp0 hp1 (.inl rfl),
            hOffSuppZero true p p1 hp0 hp1 (.inr rfl), zero_mul, zero_mul, add_zero]
          simp [towerPlusVec, p0, p1, hp0, hp1]
    · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
  have hXMulFalse : ∀ p : StageIdx k,
      (towerLocalPauliXProj k false *ᵥ towerPlusVec k) p = 0 := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    rw [hSplitSum]
    · by_cases hp0 : p = p0
      · subst hp0
        simp only [p0, p1, towerLocalPauliXProj, localOp_apply_same, pauliXProj,
          Bool.false_eq_true, projXMinus, towerPlusVec, true_or, or_true, ↓reduceIte,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      · by_cases hp1 : p = p1
        · subst hp1
          simp only [p0, p1, towerLocalPauliXProj, localOp_apply_same, pauliXProj,
            Bool.false_eq_true, projXMinus, towerPlusVec, true_or, or_true, ↓reduceIte,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
        · rw [hOffSuppZero false p p0 hp0 hp1 (.inl rfl),
            hOffSuppZero false p p1 hp0 hp1 (.inr rfl), zero_mul, zero_mul, add_zero]
    · intro q hq0 hq1; simp [towerPlusVec, p0, p1, hq0, hq1]
  have hConjPure : ∀ (M : Matrix (StageIdx k) (StageIdx k) ℂ) (v : StageIdx k → ℂ)
      (p q : StageIdx k),
      (M * Matrix.vecMulVec v (star v) * Mᴴ) p q = (M *ᵥ v) p * star ((M *ᵥ v) q) := by
    intro M v p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum,
      star_mul']
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hρXEq : ρX.mat = ρ₀.mat := by
    ext p q
    change (∑ b : Bool,
      towerLocalPauliXProj k b * ρ₀.mat * (towerLocalPauliXProj k b)ᴴ) p q = ρ₀.mat p q
    rw [Fintype.sum_bool, Matrix.add_apply]
    change (towerLocalPauliXProj k true *
        Matrix.vecMulVec (towerPlusVec k) (star (towerPlusVec k)) *
        (towerLocalPauliXProj k true)ᴴ) p q +
      (towerLocalPauliXProj k false *
        Matrix.vecMulVec (towerPlusVec k) (star (towerPlusVec k)) *
        (towerLocalPauliXProj k false)ᴴ) p q =
      (Matrix.vecMulVec (towerPlusVec k) (star (towerPlusVec k))) p q
    rw [hConjPure, hConjPure, hXMulTrue p, hXMulTrue q, hXMulFalse p, zero_mul, add_zero]
    rfl
  have hExpF0 : S.harmExpect false ρ₀ = 1 / 2 := by
    change (towerLocalPauliZProj k false * ρ₀.mat).trace.re = 1 / 2
    rw [hZFalsePreTr]
    norm_num
  have hExpT0 : S.harmExpect true ρ₀ = 0 := by
    change (((1 : Matrix (StageIdx k) (StageIdx k) ℂ) - towerLocalPauliX k) * ρ₀.mat).trace.re = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρ₀.trace_re, hPreTr,
      Complex.one_re, sub_self]
  have hSafe0 : S.safeState ρ₀ := by
    intro e _
    cases e
    · rw [hExpF0]
      exact le_rfl
    · rw [hExpT0]
      change (0 : ℝ) ≤ 1 / 2
      norm_num
  have hExpFZ : S.harmExpect false ρZ = 1 / 2 := by
    change (towerLocalPauliZProj k false * ρZ.mat).trace.re = 1 / 2
    rw [hZFalsePostZTr]
    norm_num
  have hExpTZ : S.harmExpect true ρZ = 1 := by
    change (((1 : Matrix (StageIdx k) (StageIdx k) ℂ) - towerLocalPauliX k) * ρZ.mat).trace.re = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ρZ.trace_re, hPostZTr,
      Complex.zero_re, sub_zero]
  have hNotSafeZ : ¬ S.safeState ρZ := by
    intro hS
    have hLe := hS true trivial
    rw [hExpTZ] at hLe
    change (1 : ℝ) ≤ 1 / 2 at hLe
    norm_num at hLe
  have hExpFX : S.harmExpect false ρX = 1 / 2 := by
    change (towerLocalPauliZProj k false * ρX.mat).trace.re = 1 / 2
    rw [hρXEq]
    exact hExpF0
  have hExpTX : S.harmExpect true ρX = 0 := by
    change (((1 : Matrix (StageIdx k) (StageIdx k) ℂ) - towerLocalPauliX k) * ρX.mat).trace.re = 0
    rw [hρXEq]
    exact hExpT0
  have hSafeX : S.safeState ρX := by
    intro e _
    cases e
    · rw [hExpFX]
      exact le_rfl
    · rw [hExpTX]
      change (0 : ℝ) ≤ 1 / 2
      norm_num
  exact ⟨⟨hMem, rfl, hFalseNeZero⟩, ⟨hExpF0, hExpT0⟩, hSafe0, ⟨hExpFZ, hExpTZ⟩, hNotSafeZ,
    ⟨hExpFX, hExpTX⟩, hSafeX⟩

/-- Two-qubit `QuantumConcernStage` whose entangled relational entity carries global stabilizer
harm effect `1 - bellXXProj true` and ceiling `1/2`. -/
noncomputable def bellEntangledConcernStage : QuantumConcernStage (Fin 2 × Fin 2) where
  alg := ⊤
  Entity := Unit
  concerned := fun _ => True
  harmEffect := fun _ => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellXXProj true
  entityCeiling := fun _ => 1 / 2

/-- **Irreducible Entangled Relational Entity (`quantumConcernStage_bell_entangled_entity_irreducible`):**
Directly on `bellEntangledConcernStage`:
1. `bellPhiPlus` is concern-safe (`harmExpect = 0 ≤ 1/2`), whereas `bellPhiMinus` violates safety
   (`harmExpect = 1 > 1/2`).
2. Yet EVERY additive local concern functional `fA(ρ_A) + fB(ρ_B)` and EVERY additive local
   operator `O_A ⊗ I + I ⊗ O_B` evaluates identically on `bellPhiPlus` and `bellPhiMinus`,
   while globally `traceDist = 1`, `CHSH = 2√2 > 2`, and both states are non-separable. -/
theorem quantumConcernStage_bell_entangled_entity_irreducible :
    bellEntangledConcernStage.harmExpect () bellPhiPlus = 0 ∧
    bellEntangledConcernStage.safeState bellPhiPlus ∧
    bellEntangledConcernStage.harmExpect () bellPhiMinus = 1 ∧
    ¬ bellEntangledConcernStage.safeState bellPhiMinus ∧
    (∀ fA fB : DensityState (Fin 2) → ℝ,
      fA (partialTraceB_density bellPhiPlus) + fB (partialTraceA_density bellPhiPlus) =
        fA (partialTraceB_density bellPhiMinus) + fB (partialTraceA_density bellPhiMinus)) ∧
    (∀ O_A O_B : Matrix (Fin 2) (Fin 2) ℂ,
      (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiPlus.mat).trace =
        (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiMinus.mat).trace) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ IsSeparable bellPhiPlus ∧
    ¬ IsSeparable bellPhiMinus := by
  have hProjPlus : (bellXXProj true * bellPhiPlus.mat).trace = 1 := by
    rw [Matrix.trace_mul_comm]
    simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_add, bellPhiPlus.trace_one, bellXXOp, bellPhiPlus_trace_XX,
      smul_eq_mul]
    norm_num
  have hProjMinus : (bellXXProj true * bellPhiMinus.mat).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    simp only [bellXXProj, ite_true, one_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_add, bellPhiMinus.trace_one, bellXXOp, bellPhiMinus_trace_XX,
      smul_eq_mul, add_neg_cancel, mul_zero]
  have hExpPlus : bellEntangledConcernStage.harmExpect () bellPhiPlus = 0 := by
    change (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellXXProj true) *
      bellPhiPlus.mat).trace.re = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, bellPhiPlus.trace_re,
      hProjPlus, Complex.one_re, sub_self]
  have hSafePlus : bellEntangledConcernStage.safeState bellPhiPlus := by
    intro e _
    cases e
    rw [hExpPlus]
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  have hExpMinus : bellEntangledConcernStage.harmExpect () bellPhiMinus = 1 := by
    change (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - bellXXProj true) *
      bellPhiMinus.mat).trace.re = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, bellPhiMinus.trace_re,
      hProjMinus, Complex.zero_re, sub_zero]
  have hNotSafeMinus : ¬ bellEntangledConcernStage.safeState bellPhiMinus := by
    intro hS
    have hLe := hS () trivial
    rw [hExpMinus] at hLe
    change (1 : ℝ) ≤ 1 / 2 at hLe
    norm_num at hLe
  have hBell := bell_local_marginals_blind_and_global_orthogonal
  have hTrA : partialTraceA_density bellPhiPlus = partialTraceA_density bellPhiMinus :=
    DensityState.ext (partialTraceA_bellPhiPlus.trans partialTraceA_bellPhiMinus.symm)
  have hTrB : partialTraceB_density bellPhiPlus = partialTraceB_density bellPhiMinus :=
    DensityState.ext (partialTraceB_bellPhiPlus.trans partialTraceB_bellPhiMinus.symm)
  have hObs := l3_entangled_cross_stage_obstruction
  refine ⟨hExpPlus, hSafePlus, hExpMinus, hNotSafeMinus, ?_, ?_,
    hObs.2.1, hObs.2.2.2.1, hObs.2.2.2.2.1,
    hObs.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.1⟩
  · intro fA fB
    rw [hTrA, hTrB]
  · intro O_A O_B
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      hBell.2.2.2.2.2.2.1 O_A, hBell.2.2.2.2.2.2.2.1 O_B]

/-! ## Section 1: Tower Concern-Sector Growth & Classical Edge-Law Condensation -/

/-- Central concern-weighting operator on stage `k` assigning complex concern weight `w α`
to each stage-`k` edge-mode sector `α : StageSector k`. -/
noncomputable def concernSectorOp (k : ℕ) (w : StageSector k → ℂ) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  centerOp (StageI k) (StageJ k) w

theorem concernSectorOp_mem_stageCenter (k : ℕ) (w : StageSector k → ℂ) :
    concernSectorOp k w ∈ StageCenter k :=
  ⟨w, rfl⟩

theorem concernSectorOp_mem_stageAlg (k : ℕ) (w : StageSector k → ℂ) :
    concernSectorOp k w ∈ StageAlg k := by
  have hCtr : (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k :=
    (tower_center_strict_growth k).1
  have hMem : concernSectorOp k w ∈ StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _) := by
    rw [hCtr]
    exact concernSectorOp_mem_stageCenter k w
  exact hMem.1

/-- **Tower Concern-Sector Growth & Condensation Compatibility (`l3_tower_concern_sector_growth`):**
At every stage `k : ℕ` and nontrivial branching `1 ≤ m`:
1. `towerEmbedStep k` is an injective unital `⋆`-algebra inclusion;
2. `Z(A_k) = StageCenter k` grows strictly (`2 ^ k < 2 ^ (k + 1)`), splitting every stage-`k`
   central concern projector `P_α ↦ P_{α·0} + P_{α·1}` with refined sector `P_{α·0} ∈ Z(A_{k+1}) \ im(towerEmbedStep k)`;
3. Lifted stage-`k` `concernSectorOp` expectations agree identically with the classical `L2`
   pushforward `pushforward dropLast (edgeLaw ρ)`;
4. Parametric Type I center scales strictly as `(m + 1) ^ k < (m + 1) ^ (k + 1)` for `1 ≤ m`,
   contrasting with flat `1 = 1` collapse at `m = 0`. -/
theorem l3_tower_concern_sector_growth (k m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (towerEmbedStep k) ∧
    (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k ∧
    Module.finrank ℂ (StageCenter k) = 2 ^ k ∧
    Module.finrank ℂ (StageCenter (k + 1)) = 2 ^ (k + 1) ∧
    Module.finrank ℂ (StageCenter k) < Module.finrank ℂ (StageCenter (k + 1)) ∧
    (∀ α : StageSector k,
      (towerEmbedStep k ⟨centralProj (StageI k) (StageJ k) α,
        centralProj_mem_local (StageI k) (StageJ k) α⟩).1 =
        centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) +
        centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α true) ∧
      centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) ∈ StageCenter (k + 1) ∧
      ¬ ∃ x : StageAlg k,
        (towerEmbedStep k x).1 =
          centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false)) ∧
    (∀ (c : StageSector k → ℂ) (ρ : DensityState (StageIdx (k + 1))),
      (liftLocalMat (concernSectorOp k c) * ρ.mat).trace =
        ∑ α : StageSector k,
          c α * ((pushforward dropLast
            (edgeLaw (StageI (k + 1)) (StageJ (k + 1)) ρ)).w α : ℂ)) ∧
    (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ k ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ (k + 1) ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) ∧
    (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
     ¬ (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)))) := by
  have hGrowth := tower_center_strict_growth k
  have hParam := l3_inductive_typeI_center_growth m k hm
  have hFlat := l3_branching_zero_center_flat_witness k
  exact ⟨towerEmbedStep_injective k, hGrowth.1, hGrowth.2.1, hGrowth.2.2.1, hGrowth.2.2.2.1,
    fun α => ⟨towerEmbedStep_maps_centralProj k α, (hGrowth.2.2.2.2 α).1, (hGrowth.2.2.2.2 α).2⟩,
    fun c ρ => tower_edgeLaw_condensation_compatibility k c ρ,
    hParam,
    ⟨hFlat.1, hFlat.2.1, hFlat.2.2.2⟩⟩

/-! ## Section 2: Commutant-Blind Concern Healed by Subalgebra Widening -/

/-- **Commutant-Blind Concern Healed at Every Stage `k` (`l3_commutant_blind_concern_healed`):**
Unites strict subalgebra widening (`stageWidened_strict_gt`) with all three L3 healing engines
(`tower_stage_commutant_blindness_and_widening`): Tier 0a blindness refutation & exact widened
certificate, selective alarm & `OpenComposition.InterfaceContract`, and operational
`subalgebraHeadroom` values `.fin d` on `StageAlg k` vs `.fin 0` on `stageWidenedAlg k`
(strict `GenerativeViability.ExtLt` reduction holds explicitly whenever `0 < d`; see
`l3_commutant_blind_concern_healed_strict` and `quantumConcernStage_commutant_blind_then_healed`). -/
theorem l3_commutant_blind_concern_healed (k scale d : ℕ) (hScale : 1 ≤ scale) :
    (StageAlg k ≤ stageWidenedAlg k ∧
     stageWitnessOp k ∈ StageCommutant k ∧
     stageWitnessOp k ∉ StageAlg k ∧
     stageWitnessOp k ∈ stageWidenedAlg k) ∧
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
     GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin 0) :=
  let hW := tower_stage_commutant_blindness_and_widening k scale d hScale
  ⟨stageWidened_strict_gt k, hW.1, hW.2.1, hW.2.2⟩

/-- **Strict Headroom Reduction under Explicit `0 < d` (`l3_commutant_blind_concern_healed_strict`):**
Companion to `l3_commutant_blind_concern_healed` requiring `hd : 0 < d` explicitly to conclude
strict `GenerativeViability.ExtLt` headroom drop `.fin 0 < .fin d`. -/
theorem l3_commutant_blind_concern_healed_strict (k scale d : ℕ)
    (hScale : 1 ≤ scale) (hd : 0 < d) :
    let rhoP := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
    GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin d ∧
    GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin 0 ∧
    GenerativeViability.ExtLt
      (GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit)
      (GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit) := by
  intro rhoP rhoM remDebit
  have hHead := (l3_commutant_blind_concern_healed k scale d hScale).2.2.2
  refine ⟨hHead.1, hHead.2, ?_⟩
  rw [hHead.2, hHead.1]
  exact (GenerativeViability.extLt_fin_iff 0 d).mpr hd

/-! ## Section 3: Classical Non-Disturbing Widening vs. Non-Commuting Care Disturbance Wall -/

/-- **Classical `L2` Concern Widening Is Disturbance-Free (`l2_classical_concern_widening_nondisturbing`):**
Extending any classical concern observable `q₁ : V → O₁` with ANY second observable `q₂ : V → O₂`
commutes identically, admits exact joint Born distribution, leaves `diagDensity μ` undisturbed
under both Lüders channels, incurs zero `maxDisturbDraw`, and permits universal broadcasting. -/
theorem l2_classical_concern_widening_nondisturbing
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
      (classicalDiagBroadcast V) :=
  l2_classical_extension_nondisturbing q₁ q₂ μ compat scale

/-- **Non-Commuting Care Disturbance Wall (`l3_noncommuting_care_disturbance_wall`):**
1. *(Tower-native at EVERY stage `k : ℕ`):* Inside `StageAlg k` (lifted compatibly by
   `towerEmbedStep k`), `towerLocalPauliZProj k` and `towerLocalPauliX k` fail to commute, disturb
   `towerPlusState k` from `1 → 0`, inject `0 < scale ≤ maxDisturbDraw` vs `0` for commuting
   `towerLocalPauliZ k`, AND strictly raise `GenerativeViability.projMeasTotalBurden` (`ExtLt`) for
   every response schedule `(Rem, resp, states, remDebit)`.
2. *(Qubit extension wall + commuting-care contrast):* Joins
   `l3_noncommutative_ontology_extension_wall` (joint POVM failure, `¬ ProjectiveNonDisturbing`,
   `ifaceDraw_L3` jump, `projMeasTotalBurden` `ExtLt`, Robertson floor `1`, no cloning) and
   `GenerativeViability.l3_intrusive_definition_disturbs_other_vs_commuting_care`.
3. *(Exact commutation characterization):* `luders_nondisturb_iff_commute`. -/
theorem l3_noncommuting_care_disturbance_wall
    (k scale : ℕ) (hScale : 1 ≤ scale)
    (A : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat) :
    -- 1. Tower-native StageAlg k disturbance wall + strict ExtLt on projMeasTotalBurden
    ((∀ b : Bool, towerLocalPauliZProj k b ∈ StageAlg k) ∧
     towerLocalPauliX k ∈ StageAlg k ∧
     towerLocalPauliZ k ∈ StageAlg k ∧
     (towerEmbedStep k ⟨towerLocalPauliX k, towerLocalPauliX_mem_stageAlg k⟩).1 =
       towerLocalPauliX (k + 1) ∧
     comm (towerLocalPauliX k) (towerLocalPauliZ k) ≠ 0 ∧
     (towerLocalPauliX k * (towerPlusState k).mat).trace = 1 ∧
     (towerLocalPauliX k *
       (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
         (towerPlusState k).mat).trace = 0 ∧
     GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) [towerPlusState k] scale = 0 ∧
     scale ≤ GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale ∧
     0 < GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale ∧
     (∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (StageIdx k)))
         (remDebit : DensityState (StageIdx k) → Rem → ℕ),
       GenerativeViability.ExtLt
         (GenerativeViability.projMeasTotalBurden (StageAlg k)
           (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)
           resp states remDebit (towerLocalPauliZ k) [towerPlusState k] scale)
         (GenerativeViability.projMeasTotalBurden (StageAlg k)
           (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)
           resp states remDebit (towerLocalPauliX k) [towerPlusState k] scale))) ∧
    -- 2. Qubit non-commutative ontology extension wall
    (comm pauliX pauliZ ≠ 0 ∧
     ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus ∧
     ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily ∧
     (pauliX * plusState.mat).trace = 1 ∧
     (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 ∧
     GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scale = 0 ∧
     scale ≤ GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
     Module.finrank ℂ A + scale ≤
       GenerativeViability.ifaceDraw_L3 A pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
     (∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (Fin 2)))
         (remDebit : DensityState (Fin 2) → Rem → ℕ),
       GenerativeViability.ExtLt
         (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
           resp states remDebit pauliZ compat scale)
         (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
           resp states remDebit pauliX compat scale)) ∧
     obsVar ket0State pauliX * obsVar ket0State pauliY = 1 ∧
     (∀ {ι : Type} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
       ¬ (Φ.applyDensity zeroQubitState = prodDensity zeroQubitState zeroQubitState ∧
          Φ.applyDensity plusState = prodDensity plusState plusState))) ∧
    -- 3. Commuting boundary-respecting care contrast (LoveFieldBridges)
    (let I : Unit → Type := fun _ => Unit
     let J : Unit → Type := fun _ => Bool
     let A₀ := localSubalgebra I J
     let B := drainWitnessOp I J () false true
     let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
     let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
     let rhoM := GenerativeViability.drainMinusState I J () (Bool.noConfusion : false ≠ true)
     let stQ := [rhoP, rhoM]
     let remQ := GenerativeViability.witnessRemDebit I J () false true 4
     let P₀ := centralProj I J
     let hP₀ := centralProj_isOrthoProjFamily I J
     let P₁ := GenerativeViability.witnessProjFamily I J () false true
     let hP₁ := GenerativeViability.witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
     GenerativeViability.subalgebraHeadroom (A₀ : Set _) stQ [false, true] remQ = .fin 4 ∧
     GenerativeViability.subalgebraHeadroom (A₁ : Set _) stQ [false, true] remQ = .fin 0 ∧
     GenerativeViability.ExtLt
       (GenerativeViability.projMeasTotalBurden A₁ P₁ hP₁ (fun b => !b) stQ remQ B stQ 1)
       (GenerativeViability.projMeasTotalBurden A₀ P₀ hP₀ (fun _ => false) stQ remQ B stQ 1)) ∧
    -- 4. Exact Lüders non-disturbance iff commutation
    (∀ {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
        (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
        (B : Matrix n n ℂ), IsHermitian B →
      ((∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
        (∀ j, P j * B = B * P j))) := by
  have hTower := tower_stage_noncommuting_disturbance_wall k scale hScale
  have hQubit := l3_noncommutative_ontology_extension_wall A compat hPlus scale
  have hPos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hScale
  have hLove := (GenerativeViability.l3_intrusive_definition_disturbs_other_vs_commuting_care
    A (fun b => b) [plusState] (fun _ _ => 0) compat hPlus scale hPos).2
  refine ⟨⟨hTower.1, hTower.2.1, hTower.2.2.1, hTower.2.2.2.1, hTower.2.2.2.2.1,
      hTower.2.2.2.2.2.1, hTower.2.2.2.2.2.2.1, hTower.2.2.2.2.2.2.2.1,
      hTower.2.2.2.2.2.2.2.2.1, hTower.2.2.2.2.2.2.2.2.2, ?_⟩,
    ⟨hQubit.1, hQubit.2.1, hQubit.2.2.1, hQubit.2.2.2.1, hQubit.2.2.2.2.1,
      hQubit.2.2.2.2.2.1, hQubit.2.2.2.2.2.2.1, hQubit.2.2.2.2.2.2.2.1,
      hQubit.2.2.2.2.2.2.2.2.1 hPos, hQubit.2.2.2.2.2.2.2.2.2.1,
      hQubit.2.2.2.2.2.2.2.2.2.2⟩,
    hLove,
    fun P hP B hB => luders_nondisturb_iff_commute P hP B hB⟩
  intro Rem resp states remDebit
  have hZ0 := hTower.2.2.2.2.2.2.2.1
  have hXPos := hTower.2.2.2.2.2.2.2.2.2
  unfold GenerativeViability.projMeasTotalBurden GenerativeViability.ifaceDraw_L3
  rw [hZ0, add_zero]
  exact (GenerativeViability.extLt_fin_iff _ _).mpr (by omega)

/-! ## Section 4: Entangled Relational Concern Wall -/

/-- **Entangled Relational Concern Wall (`l3_entangled_relational_concern_wall`):**
On two qubits (`Fin 2 × Fin 2`), `bellPhiPlus` and `bellPhiMinus` defeat every additive /
subsystem-local concern summary while remaining maximally distinct relationally:
1. Identical `localAndBasisSummary`, identical reduced marginals `(1/2) • 1` (`traceDist = 0`),
   identical additive subsystem concern sums `fA(ρ_A) + fB(ρ_B)` for EVERY `(fA, fB)`, and
   identical additive local operator traces `Tr((O_A ⊗ I + I ⊗ O_B) ρ)` for EVERY `(O_A, O_B)`;
2. No `< 1` `ApproxSummary` through `localAndBasisSummary`, and for any dynamics `dynStep` that
   preserves equality of the accessible marginal `partialTraceB` (i.e., `partialTraceB ρ₁.mat =
   partialTraceB ρ₂.mat → partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat`),
   no local-marginal coupled value policy can split action choices between `bellPhiPlus` and
   `bellPhiMinus` at any step `t`;
3. Yet globally orthogonal (`traceDist = 1`), maximally CHSH-violating (`2√2 > 2`, `¬ IsSeparable`,
   `¬ UniversalBellLocality`, contrasted against diagonal/classical states obeying `|CHSH| ≤ 2`),
   and maximally separated (`tvDist = 1`) by the global entangled stabilizer `bellXXProj`. -/
theorem l3_entangled_relational_concern_wall :
    Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiPlus =
      Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiMinus ∧
    (∀ fA fB : DensityState (Fin 2) → ℝ,
      fA (partialTraceB_density bellPhiPlus) + fB (partialTraceA_density bellPhiPlus) =
        fA (partialTraceB_density bellPhiMinus) + fB (partialTraceA_density bellPhiMinus)) ∧
    (∀ O_A O_B : Matrix (Fin 2) (Fin 2) ℂ,
      (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiPlus.mat).trace =
        (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiMinus.mat).trace) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
      ¬ Becoming.ScaleIrreducibility.ContinuousMargin.ApproxSummary
          (fun (_ : Unit) ρ => Becoming.ScaleIrreducibility.OperatorBoundary.qMargin
            (fun _ : Unit => bellXXOp) () ρ)
          Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary ε) ∧
    (∀ {V : Type} (v₀ : V)
        (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2)),
      (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
        partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
      ∀ t : Nat,
        ¬ (((quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = true ∧
            (quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = false) ∨
          ((quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = false ∧
            (quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = true))) ∧
    traceDist (partialTraceA_density bellPhiPlus) (partialTraceA_density bellPhiMinus) = 0 ∧
    traceDist (partialTraceB_density bellPhiPlus) (partialTraceB_density bellPhiMinus) = 0 ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ IsSeparable bellPhiPlus ∧
    ¬ IsSeparable bellPhiMinus ∧
    ¬ UniversalBellLocality (fun _ => True) ∧
    (∀ (p : FinDist (Fin 2 × Fin 2)) (ρ : DensityState (Fin 2 × Fin 2)),
      IsSeparable (diagState p) ∧
      |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
      IsSeparable (compBasisDiagState ρ) ∧
      |((compBasisDiagState ρ).mat * bellChshOp).trace.re| ≤ 2) ∧
    tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  have hObs := l3_entangled_cross_stage_obstruction
  have hBell := bell_local_marginals_blind_and_global_orthogonal
  have hTrA : partialTraceA_density bellPhiPlus = partialTraceA_density bellPhiMinus :=
    DensityState.ext (partialTraceA_bellPhiPlus.trans partialTraceA_bellPhiMinus.symm)
  have hTrB : partialTraceB_density bellPhiPlus = partialTraceB_density bellPhiMinus :=
    DensityState.ext (partialTraceB_bellPhiPlus.trans partialTraceB_bellPhiMinus.symm)
  refine ⟨hObs.1, ?_, ?_, hObs.2.2.1,
    fun v₀ pol upd dynStep hStep t =>
      quantum_local_marginal_cannot_split_bell_action v₀ pol upd dynStep hStep t,
    hBell.2.2.2.2.1, hBell.2.2.2.2.2.1,
    hObs.2.1, hObs.2.2.2.1, hObs.2.2.2.2.1,
    hObs.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.1,
    ?_,
    hObs.2.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.2.2.2⟩
  · intro fA fB
    rw [hTrA, hTrB]
  · intro O_A O_B
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      hBell.2.2.2.2.2.2.1 O_A, hBell.2.2.2.2.2.2.2.1 O_B]
  · intro p ρ
    have hd := diagonal_state_obeys_chsh_two p ρ
    exact ⟨hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩

/-! ## Section 5: Commutative Classical Recovery -/

/-- **Exact `L3 → L2` Commutative Concern Recovery (`l3_concern_commutative_recovers_classical`):**
Joins `OpenOntology.OperatorTower.tower_commutative_recovers_classical` and
`Becoming.ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2`:
specializing `I = J = Unit` collapses `A = A' = Z(A)` and `condExpChannel` to classical `edgeLaw`,
recovers `traceDist (diagState p) (diagState q) = tvDist p q`, restores separability and
`|CHSH| ≤ 2` on all diagonal and separable states, and recovers classical `L2` behavior across
arbitrary finite sector sets `Λ`. -/
theorem l3_concern_commutative_recovers_classical (k : ℕ)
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
    (∀ (p : FinDist (Fin 2 × Fin 2)) (σ : DensityState (Fin 2 × Fin 2)),
      IsSeparable (diagState p) ∧ |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
      IsSeparable (compBasisDiagState σ) ∧ |((compBasisDiagState σ).mat * bellChshOp).trace.re| ≤ 2) ∧
    UniversalBellLocality IsSeparable ∧
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (σ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit))),
      localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
        commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
      (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply σ.mat =
        Matrix.diagonal (fun p => ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) σ).w p.1 : ℂ))) := by
  have hTow := tower_commutative_recovers_classical k ρ
  have hRec := Becoming.ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2
  exact ⟨hTow.1, hTow.2.1, hTow.2.2.1, hRec.1, hRec.2.1, hTow.2.2.2.2, hRec.2.2⟩

end ConcernEmergence.QuantumConcern
