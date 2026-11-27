import Becoming.CausalConeDownstream
import Becoming.ScopeDynamics

/-!
# Causal-Cone to ScopeDynamics Bridges (`Becoming.CausalConeScopeBridge`)

AI-written (Explanatory Compression Wave 3 / ECW3, 28 November 2026). Pure `Init` + `Becoming`
core bridge module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Severs `Becoming.CausalConeDownstream -> Becoming.ScopeDynamics` by hosting the three explicit
`ScopeDynamics` join theorems (`commons_downstream_coupling`,
`uncoordCommonsWitness_downstream_collapses`, `mediated_gate_joins_reciprocal_stability`) inside
their exact original `Becoming.CausalConeDownstream` namespace.
-/

namespace Becoming

namespace CausalConeDownstream

/-- **Commons Coupled Downstream Extinction (`commons_downstream_coupling`):**
Joins `ScopeDynamics.uncoordinated_myopic_invasion` with any coupled downstream guard `guardD` that
fails whenever the shared substrate hits `0`, instantiated cleanly on `UncoordCommonsWitness`. -/
theorem commons_downstream_coupling {F C K D : Type}
    (U : ScopeDynamics.UncoordinatedCommons F C K)
    (dDep : Nat → D) (guardD : D → Prop)
    (hInit : guardD (dDep 0))
    (hCouple : ∀ t, U.substrate t = 0 → ¬ guardD (dDep t)) :
    guardD (dDep 0) ∧
    (∀ t, U.PreCollapse t → U.coopYield t < U.invYield t) ∧
    (∀ t, (∀ s, s ≤ t → U.PreCollapse s) → U.cumCoop (t + 1) < U.cumInv (t + 1)) ∧
    (∃ T_end, ∀ t, T_end ≤ t →
      U.substrate t = 0 ∧
      ¬ guardD (dDep t) ∧
      ∀ k, ¬ U.W_coop.MacroAdmits U.cap (U.W_coop.level t) t k) := by
  have hInv := ScopeDynamics.uncoordinated_myopic_invasion U
  obtain ⟨T_end, hEnd⟩ := hInv.2.2
  exact ⟨hInit, hInv.1, hInv.2.1, ⟨T_end, fun t ht =>
    let he := hEnd t ht
    ⟨he.1, hCouple t he.1, he.2.2.2.2⟩⟩⟩

theorem uncoordCommonsWitness_downstream_collapses :
    (1 ≤ ScopeDynamics.UncoordCommonsWitness.commons.substrate 0) ∧
    (ScopeDynamics.UncoordCommonsWitness.commons.coopYield 0 <
      ScopeDynamics.UncoordCommonsWitness.commons.invYield 0) ∧
    (ScopeDynamics.UncoordCommonsWitness.commons.cumCoop 3 <
      ScopeDynamics.UncoordCommonsWitness.commons.cumInv 3) ∧
    (∀ t, 3 ≤ t → ScopeDynamics.UncoordCommonsWitness.commons.substrate t = 0 ∧
      ¬ (1 ≤ ScopeDynamics.UncoordCommonsWitness.commons.substrate t)) := by
  have hW := ScopeDynamics.UncoordCommonsWitness.witness_holds
  refine ⟨by decide, hW.1, hW.2.2.2.1, fun t ht => ?_⟩
  have hz := (hW.2.2.2.2.1 t ht).1
  exact ⟨hz, fun h => by rw [hz] at h; exact Nat.not_succ_le_zero 0 h⟩

/-- Explicit join to `ScopeDynamics.reciprocal_coupling_stabilizes_scope`. -/
theorem mediated_gate_joins_reciprocal_stability :
    (∀ t, 1 ≤ t → ¬ (Law.run (Withholding.waitsAll ScopeDynamics.ReciprocalStabilityWitness.GateWaits)
        ScopeDynamics.ReciprocalStabilityWitness.gateInit).state t
        ScopeDynamics.ReciprocalStabilityWitness.PoolGateNode.defPool) ∧
    (∀ t, ScopeDynamics.ReciprocalStabilityWitness.pool.S_safe ≤
        ScopeDynamics.ReciprocalStabilityWitness.pool.substrate t) :=
  let h := ScopeDynamics.reciprocal_coupling_stabilizes_scope ScopeDynamics.ReciprocalStabilityWitness.pool
  ⟨h.1, h.2.1⟩

end CausalConeDownstream

end Becoming
