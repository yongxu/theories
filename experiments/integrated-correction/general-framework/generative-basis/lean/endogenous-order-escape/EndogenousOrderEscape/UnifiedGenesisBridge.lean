import EndogenousOrderEscape.EmergentVetoGenesis
import EndogenousOrderEscape.WallTrapEscapeDynamics

/-!
# Unified Genesis Bridge: Combining Multiplicative Veto Emergence with `WALL_IT12_1` Escape

Row `EVCG1`, Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Proves:
1. `coupled_shock_and_multiplicative_ruin_selects_wide_veto_order`:
   Under bare local-feeder shock + multiplicative absorbing-ruin survival weight (`survWeight`),
   the walled-off defector drops to `survWeight = 0` while the coupled wide state survives with
   positive `survWeight` and enters strictly above the defector in `InducedDynOrder` (i.e., `VetoGuardedOrder`).
2. `unified_genesis_not_entails_unrestricted` (`独 ⊭`):
   Even when bare dynamics simultaneously produces `VetoGuardedOrder` AND escapes `WALL_IT12_1`
   via horizon/pipeline/shock-insurance coupling, counting genuinely uncoupled one-way bearers
   remains strictly `ParamIndep` (`Independent.cannot_entail`).
-/

namespace EndogenousOrderEscape.UnifiedGenesisBridge

open Becoming
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis
open EndogenousOrderEscape.WallTrapEscapeDynamics

/-- Bare state induced directly by post-shock surviving reserve (`coupled` vs `severed`). -/
def postShockState (chA chB res flr proxy : Nat) : BareState :=
  ⟨chA, chB, res, flr, proxy⟩

/-- **Joint Emergence Theorem (`coupled_shock_and_multiplicative_ruin_selects_wide_veto_order`):**
When localized shock collapses the severed defector (`initRes - cSever < floor`) while `.ext`
aid keeps the wide cooperator viable (`floor + cSustain ≤ initRes + bAid`), absorbing-ruin
`InducedDynOrder` (which equals `VetoGuardedOrder`) strictly places EVERY proxy flood on the
severed defector below the coupled cooperator. -/
theorem coupled_shock_and_multiplicative_ruin_selects_wide_veto_order
    (flr initRes cSever cSustain bAid chA chB pCoupled : Nat)
    (hWallDies : initRes - cSever < flr)
    (hCoupledLives : flr + cSustain ≤ initRes + bAid) :
    ∀ pDefector : Nat,
      InducedDynOrder
        (postShockState chA chB (postShockSevered initRes cSever) flr pDefector)
        (postShockState chA chB (postShockCoupled initRes bAid cSustain) flr pCoupled) ∧
      VetoGuardedOrder bareViable paretoAbove
        (postShockState chA chB (postShockSevered initRes cSever) flr pDefector)
        (postShockState chA chB (postShockCoupled initRes bAid cSustain) flr pCoupled) := by
  intro pDefector
  have hShock := local_feeder_shock_eliminates_wall_builder flr initRes cSever cSustain bAid hWallDies hCoupledLives
  have hNotV : ¬ bareViable (postShockState chA chB (postShockSevered initRes cSever) flr pDefector) :=
    fun hLe => Nat.lt_irrefl flr (Nat.lt_of_le_of_lt hLe hShock.1)
  have hV : bareViable (postShockState chA chB (postShockCoupled initRes bAid cSustain) flr pCoupled) :=
    hShock.2
  have hDyn := (multiplicative_ruin_resists_all_proxy_floods
    (postShockState chA chB (postShockCoupled initRes bAid cSustain) flr pCoupled)
    (postShockState chA chB (postShockSevered initRes cSever) flr pDefector)
    hV hNotV pDefector).1
  exact ⟨hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩

/-- Combined genesis predicate joining emergent veto order and `WALL_IT12_1` horizon escape. -/
def UnifiedGenesisLaw (s : BareState) (_countOneWay : Bool) : Prop :=
  bareViable s ∧ concreteEscapeModel.floor ≤ keepRes1 concreteEscapeModel

theorem unified_genesis_inhabited : UnifiedGenesisLaw safeSample false :=
  ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), concrete_escape_horizon_witness.1⟩

/-- **Final Firewall (`unified_genesis_not_entails_unrestricted`, `独 ⊭`):**
Simultaneously instantiating emergent `VetoGuardedOrder` AND escaping `WALL_IT12_1` entails
zero requirement to count uncoupled one-way bearers. -/
theorem unified_genesis_not_entails_unrestricted :
    Independent UnifiedGenesisLaw ∧
    ¬ (∀ s v, UnifiedGenesisLaw s v → v = true) := by
  have hIndep : Independent UnifiedGenesisLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail unified_genesis_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end EndogenousOrderEscape.UnifiedGenesisBridge
