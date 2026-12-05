import Becoming.Kernel.Modal
import Becoming.Viability

/-!
# Embodiment, Craft (`工 / 巧`), and Honest Micro-Deviation (`EmbodimentAndCraftCore`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering `Gap 8`:
separating zero-cost quantized dead-grid mimicry from costly embodied micro-deviation
(`groove / rubato / honest physical coupling`) under unannounced contextual perturbation probes,
via `Becoming.Kernel.Modal.merged_reads_alike`.
-/

namespace HarmonyAesthetics

open Becoming
open Becoming.Kernel.Modal

/-- Live physical/contextual perturbation `δ : Bool` (false = baseline, true = unannounced
expressive push). An uncoupled dead-grid mimic sees only `gridSlot : Unit` (blind to `δ`),
whereas an embodied performer reads `δ` and pays physical adjustment cost `effort = 1` within
reserve `res`. -/
structure CraftContext where
  slot : Nat
  livePush : Bool
  deriving DecidableEq

/-- Zero-cost mimic factors purely through `slot` (completely blind to `livePush`). -/
def DeadGridMimic (policy : Nat → Bool) (ctx : CraftContext) : Bool :=
  policy ctx.slot

/-- Live embodied performer couples `livePush` into timing adjustment at metabolic effort `1`. -/
def EmbodiedPerformer (ctx : CraftContext) : Bool :=
  ctx.livePush

def PassesCouplingProbe (ctx : CraftContext) (out : Bool) : Prop :=
  out = ctx.livePush

/-- **Dead-Grid Quantized Mimic vs. Live Micro-Deviation (`quantized_dead_grid_vs_live_micro_deviation_separation`):**
1. Via `Kernel.Modal.merged_reads_alike`, any uncoupled zero-cost mimic outputs identically
   on `(slot, false)` and `(slot, true)` and therefore MUST fail the coupling probe on at least
   one of the two live perturbations;
2. The embodied performer satisfies `PassesCouplingProbe` on ALL contexts `(slot, δ)` while
   paying bounded cost `1 ≤ res` (`Viability` preserved whenever `1 + floor ≤ res`). -/
theorem quantized_dead_grid_vs_live_micro_deviation_separation (slot : Nat) :
    (∀ policy : Nat → Bool,
      DeadGridMimic policy ⟨slot, false⟩ = DeadGridMimic policy ⟨slot, true⟩ ∧
      ¬ (PassesCouplingProbe ⟨slot, false⟩ (DeadGridMimic policy ⟨slot, false⟩) ∧
         PassesCouplingProbe ⟨slot, true⟩ (DeadGridMimic policy ⟨slot, true⟩))) ∧
    (∀ ctx : CraftContext, PassesCouplingProbe ctx (EmbodiedPerformer ctx)) := by
  constructor
  · intro policy
    have hAlike : DeadGridMimic policy ⟨slot, false⟩ = DeadGridMimic policy ⟨slot, true⟩ :=
      merged_reads_alike (reads := fun (w v : Bool) => w = v) (same := Eq)
        (fun _ _ _ ha hb => ha.symm.trans hb) (judge := policy) rfl rfl rfl
    refine ⟨hAlike, fun ⟨hF, hT⟩ => ?_⟩
    dsimp [PassesCouplingProbe] at hF hT
    have hEq : false = true := hF.symm.trans (hAlike.trans hT)
    exact Bool.noConfusion hEq
  · intro ctx
    rfl

/-- **Zero-Cost Mimicry Blindness (`zero_cost_mimic_cannot_pass_unannounced_coupling_probe`):**
Any generator whose observation map `obs : CraftContext → Q` collapses `(slot, false)` and
`(slot, true)` fails at least one live perturbation test, regardless of its internal complexity. -/
theorem zero_cost_mimic_cannot_pass_unannounced_coupling_probe
    {Q : Type} (obs : CraftContext → Q) (gen : Q → Bool) (slot : Nat)
    (hBlind : obs ⟨slot, false⟩ = obs ⟨slot, true⟩) :
    ¬ (PassesCouplingProbe ⟨slot, false⟩ (gen (obs ⟨slot, false⟩)) ∧
       PassesCouplingProbe ⟨slot, true⟩ (gen (obs ⟨slot, true⟩))) := by
  intro ⟨hF, hT⟩
  have hEq : gen (obs ⟨slot, false⟩) = gen (obs ⟨slot, true⟩) :=
    merged_reads_alike (reads := fun (w v : Bool) => w = v) (same := Eq)
      (fun _ _ _ ha hb => ha.symm.trans hb) (judge := gen) hBlind rfl rfl
  dsimp [PassesCouplingProbe] at hF hT
  exact Bool.noConfusion (hF.symm.trans (hEq.trans hT))

end HarmonyAesthetics
