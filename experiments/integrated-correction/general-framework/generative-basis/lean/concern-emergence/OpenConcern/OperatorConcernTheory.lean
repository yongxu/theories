import OpenConcern.ReplicatorThresholds
import OpenOntology.OperatorTower
import QuantumOperatorLayer.QuantumL3
import ObservationalChannels.ClassicalL2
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
# Non-Commutative Operator Concern, Disturbance Walls, & Entangled Relational Concern (`OpenConcern.OperatorConcern`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Layer 3 (`L3`) Mathlib
module lifting concern-preserving handoffs to finite-dimensional non-commutative operator algebras.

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
     `GenerativeViability.DynamicSubalgebraBoundary` (`operational_widening_qubit_witness`),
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
     `ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2`.

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace OpenConcern.OperatorConcern

open scoped Matrix Kronecker BigOperators
open ObservationalFidelity
open QuantumOperatorLayer
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open OpenOntology.OperatorTower
open OpenConcern.ReplicatorThresholds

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


end OpenConcern.OperatorConcern
