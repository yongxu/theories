import GenerativeViability.Core
import GenerativeViability.NonPossessiveSupport
import GenerativeViability.ContinuousFEPBridge
import GenerativeViability.DynamicSubalgebraBoundary

/-!
# Non-Possessive Support: a Real Identity and Cross-Layer Witnesses (`GenerativeViability.NonPossessiveSupportWitnesses`)

28 November 2026 on branch `feat/love-field-frontier-20261128`.
Layer 2 (`L2`) and Layer 3 (`L3`) Mathlib bridge leaf beside `GenerativeViability.NonPossessiveSupport` (`L1`,
zero axioms), with two theorems:

1. **`three_class_mean_increment_identity_and_threshold`:** a real-number identity and threshold,
   with no hypothesis and no formal link to `careFieldGate`. For reals `sAct`, `pVuln`, `dVuln`,
   `pPred`, `dPred`, the mean increment
   `(1 - pVuln - pPred) * sAct - (pVuln * dVuln + pPred * dPred)`
   - equals `sAct - (pVuln * (sAct + dVuln) + pPred * (sAct + dPred))`;
   - is nonnegative iff `pVuln * (sAct + dVuln) + pPred * (sAct + dPred) ≤ sAct`;
   - at `pPred = 0` with `0 < sAct + dVuln`, is nonnegative iff `pVuln ≤ sAct / (sAct + dVuln)`;
   - when `0 < pPred` and `0 < sAct + dPred`, is strictly below its value at `pPred = 0`;
   - at three numerals (`sAct = 1, dVuln = 2, dPred = 3`) is positive at `pVuln = 1/4, pPred = 0`,
     negative at `pVuln = 1/4, pPred = 1/10`, and negative at `pVuln = 2/5, pPred = 0`.

2. **`nonPossessiveSupport_cross_layer_witnesses`:** one statement gathering `CareKeepsFloorsOnlyEnablingSurvivesExit` at
   `witnessNonPossessiveSupportParams`, the solo-carer wall, the gate values at fixed numerals, the
   assimilation fibre headrooms with `HandoffOptionEntry.safeTriplesCube 30 = 5456`, the three
   numerals above, the `1/8` coarse Markov defect wall
   (`refined_macro_kernel_certifies_viability`), the strict burden increase of the incompatible
   probe `pauliZProj` against `pauliX` on `plusState` (`incompatible_probe_raises_l3_burden`), and
   the `not_entails` evaluative firewall.
-/

namespace GenerativeViability

open Becoming
open Becoming.EndogenousHeadroomDP
open ObservationalFidelity
open Becoming.FreeEnergy
open QuantumOperatorLayer

/-- Real-number identity and threshold for the mean increment
`(1 - pVuln - pPred) * sAct - (pVuln * dVuln + pPred * dPred)`, with five conjuncts: the identity
with `sAct - (pVuln * (sAct + dVuln) + pPred * (sAct + dPred))`; nonnegativity iff
`pVuln * (sAct + dVuln) + pPred * (sAct + dPred) ≤ sAct`; at `pPred = 0` (with
`0 < sAct + dVuln`) the threshold `pVuln ≤ sAct / (sAct + dVuln)`; strict decrease below the
`pPred = 0` value when `0 < pPred` (with `0 < sAct + dPred`); and three numerals. It has no
hypothesis and no formal link to `careFieldGate`. -/
theorem three_class_mean_increment_identity_and_threshold
    (sAct pVuln dVuln pPred dPred : ℝ) :
    let netSurplus : ℝ := (1 - pVuln - pPred) * sAct - (pVuln * dVuln + pPred * dPred)
    (netSurplus = sAct - (pVuln * (sAct + dVuln) + pPred * (sAct + dPred))) ∧
    (0 ≤ netSurplus ↔ pVuln * (sAct + dVuln) + pPred * (sAct + dPred) ≤ sAct) ∧
    (pPred = 0 → 0 < sAct + dVuln →
      (0 ≤ netSurplus ↔ pVuln ≤ sAct / (sAct + dVuln))) ∧
    (0 < pPred → 0 < sAct + dPred →
      netSurplus < (1 - pVuln) * sAct - pVuln * dVuln) ∧
    ((0 : ℝ) < (1 - (1 / 4 : ℝ) - 0) * 1 - ((1 / 4 : ℝ) * 2 + 0 * 3) ∧
     (1 - (1 / 4 : ℝ) - (1 / 10 : ℝ)) * 1 - ((1 / 4 : ℝ) * 2 + (1 / 10 : ℝ) * 3) < (0 : ℝ) ∧
     (1 - (2 / 5 : ℝ) - 0) * 1 - ((2 / 5 : ℝ) * 2 + 0 * 3) < (0 : ℝ)) := by
  intro netSurplus
  have hId : netSurplus = sAct - (pVuln * (sAct + dVuln) + pPred * (sAct + dPred)) := by
    dsimp only [netSurplus]
    ring
  refine ⟨hId, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith [hId]
  · intro hPred0 hPos
    have hEq0 : netSurplus = sAct - pVuln * (sAct + dVuln) := by
      rw [hId, hPred0]; ring
    rw [hEq0, sub_nonneg, le_div_iff₀ hPos]
  · intro hPredPos hSumPos
    have hProdPos : 0 < pPred * (sAct + dPred) := mul_pos hPredPos hSumPos
    linarith [hId]
  · refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem nonPossessiveSupport_cross_layer_witnesses
    (A_probe : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    (CareKeepsFloorsOnlyEnablingSurvivesExit witnessNonPossessiveSupportParams ∧
      (∀ period give : Nat, 0 < period → ¬ (period * 2 ≤ give ∧ give ≤ period * 1)) ∧
      (strictNonDrainGate 4 2 5 2 2 0 = false ∧
       careFieldGate 4 2 5 2 2 2 0 true = true ∧
       careFieldGate 4 2 5 2 2 2 0 false = false)) ∧
    (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
       ((prodOnt xorPartnerA xorPartnerA).obs (false, false)) = .fin 4 ∧
     fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
       ((prodOnt xorPartnerA xorPartnerB).obs (false, false)) = .fin 0 ∧
     HandoffOptionEntry.safeTriplesCube 30 = 5456) ∧
    (((0 : ℝ) < (1 - (1 / 4 : ℝ) - 0) * 1 - ((1 / 4 : ℝ) * 2 + 0 * 3) ∧
      (1 - (1 / 4 : ℝ) - (1 / 10 : ℝ)) * 1 - ((1 / 4 : ℝ) * 2 + (1 / 10 : ℝ) * 3) < (0 : ℝ) ∧
      (1 - (2 / 5 : ℝ) - 0) * 1 - ((2 / 5 : ℝ) * 2 + 0 * 3) < (0 : ℝ)) ∧
     (∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
       ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u) ∧
     ExtLt
       (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily (fun b => b)
         [plusState] (fun _ _ => 0) pauliZ [plusState] 1)
       (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily (fun b => b)
         [plusState] (fun _ _ => 0) pauliX [plusState] 1)) ∧
    ¬ (∀ lp : NonPossessiveSupportWitnessParams,
        CareKeepsFloorsOnlyEnablingSurvivesExit lp → ∀ sig : Unit → Nat → Unit → Prop, Unrestricted sig) := by
  have hInh := careKeepsFloorsOnlyEnablingSurvivesExit_witness
  have hSoloWall := (solo_carer_deficit_impossibility_and_coalition_rescue
    1 3 2 1 1 3 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hStrictExcl := (strictNonDrainGate_excludes_vulnerable_member 4 2 5 2 2 0 (by decide) (by decide)).2
  let mW : EvaluativeIndependence.ScopeContinuationModel := ⟨5, 1, 2, by decide⟩
  have hGateVuln := (symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    2 4 5 2 2 2 0 true (by decide) (by decide) mW (by decide)).2.1 rfl (by decide) 4 (Nat.le_refl _)
  have hGatePred := ((symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    2 4 5 2 2 2 0 false (by decide) (by decide) mW (by decide)).2.2.1 rfl (by decide) 4).1
  have hAssim := assimilation_collapses_while_plurality_survives
  have hL2Cap := (three_class_mean_increment_identity_and_threshold 1 (1 / 4) 2 0 3).2.2.2.2
  have hL2Wall : ∀ (M : FinKernel (Fin 2) (Fin 2)) (α : ℝ), 0 ≤ α →
      ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u :=
    fun M α hα =>
      match refined_macro_kernel_certifies_viability.2.2.1 M α hα with
      | ⟨u, hu, _⟩ => ⟨u, hu⟩
  have hL3 := (incompatible_probe_raises_l3_burden A_probe (fun b => b) [plusState] (fun _ _ => 0) [plusState] (.head _) 1).2.2.2.2.2 (by decide)
  have hFw := (nonPossessiveSupport_evaluative_firewall () () (fun _ _ => False)
    ⟨(), (), fun h => h⟩ 0 1 1).2.1
  exact ⟨⟨hInh, hSoloWall, hStrictExcl, hGateVuln, hGatePred⟩,
    ⟨hAssim.2.1.1, hAssim.2.2.1.1, hAssim.2.2.2.2.1⟩,
    ⟨hL2Cap, hL2Wall, hL3⟩, hFw⟩

end GenerativeViability
