import Becoming.Significance
import Becoming.Standpoints

/-!
# Downstream-Exclusion Metaethical Firewall (`Becoming.DownstreamFirewall`)

AI-written (Explanatory Compression Wave 3 / ECW3, 28 November 2026). Pure `Init` + `Becoming`
core module (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`).

Provides the lightweight causal-cone downstream-exclusion witness (`ConeSite`,
`downstreamExcludedRegion`, `causal_cone_metaethical_firewall`) under `Becoming.CausalConeDownstream`
so downstream frontier modules (`Becoming.SharedEncounter`, `ScaleIrreducibility.Core`,
`Becoming.CausalConeDownstream`) preserve the exact downstream-exclusion lens without importing the
full causal-cone or scope-dynamics tower.
-/

namespace Becoming

namespace CausalConeDownstream

inductive ConeSite where
  | upstream
  | downstream

def downstreamExcludedRegion (_ : Clearing.Formation) : ConeSite → Prop
  | .upstream => True
  | .downstream => False

/-- **Metaethical Firewall (`causal_cone_metaethical_firewall`):**
Any causal-cone law over upstream dynamics (satisfied, e.g., by `careWitnessMech` keeping
`1 ≤ d_t` or any upstream viability predicate) admits rival bounded significance excluding
`.downstream` forever (`Rival (bounded downstreamExcludedRegion)`), pairs with
`Clearing.center_not_derived`, and NEVER entails `Unrestricted sig`
(`dynamicsLaw_not_entails`). -/
theorem causal_cone_metaethical_firewall {Pos F D : Type} (p : Pos) (f : F)
    (Law : D → Prop) {d : D} (hHolds : Law d) :
    (Rival (bounded (Pos := Clearing.Formation) downstreamExcludedRegion) ∧
     ¬ Unrestricted (bounded (Pos := Clearing.Formation) downstreamExcludedRegion)) ∧
    (Clearing.valuation.Held ∧ ¬ Clearing.valuation.Significant) ∧
    ¬ (∀ (d' : D) (sig : Pos → Nat → F → Prop), Law d' → Unrestricted sig) := by
  have hAdm := dynamicsLaw_admits_rival hHolds
    (region := downstreamExcludedRegion) ⟨.clearer, .downstream, fun h => h⟩
  have hNotEnt : ¬ (∀ (d' : D) (sig : Pos → Nat → F → Prop), Law d' → Unrestricted sig) :=
    fun entails => dynamicsLaw_not_entails (fun d' hd sig => entails d' sig hd) p f hHolds
  exact ⟨⟨hAdm.2.1, hAdm.2.2⟩,
    ⟨Clearing.center_not_derived.1, Clearing.center_not_derived.2.2.2.2.2.2.1⟩,
    hNotEnt⟩

end CausalConeDownstream

end Becoming
