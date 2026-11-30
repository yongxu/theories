import GenerativeViability.ContinuousFEPBridge

/-!
# Non-Possessive Support: a Real Identity (`GenerativeViability.NonPossessiveSupportWitnesses`)

28 November 2026 on branch `feat/love-field-frontier-20261128`.
Layer 2 (`L2`) Mathlib leaf beside `GenerativeViability.NonPossessiveSupport` (`L1`, zero axioms),
with one theorem:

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
-/

namespace GenerativeViability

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

end GenerativeViability
