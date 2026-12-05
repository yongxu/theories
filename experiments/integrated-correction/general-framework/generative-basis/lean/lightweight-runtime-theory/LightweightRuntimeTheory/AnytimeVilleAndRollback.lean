import LightweightRuntimeTheory.TieredRouting
import Becoming.Kernel.FiniteCounting

/-!
# LightweightRuntimeTheory.AnytimeVilleAndRollback

Standalone `Init`-only, `0`-axiom Lean 4 formalization of:
1. **Exact Discrete Anytime-Valid Ville Supermartingale Bound (`discrete_ville_anytime_bound`):**
   Over any binary probability-weighted nonnegative supermartingale tree `WTree` (`IsDiscreteSupermartingale`),
   the first-passage stopping mass `crossedWeight K t` at threshold `K` satisfies
   `K * crossedWeight K t ≤ treeInitMass t` for every `K : Nat` — without Mathlib, without
   fixed-horizon union bounds, and with `0` axioms (`[]`).
2. **Competing-Clocks RLHF Rollback Dichotomy (`rollback_viable_iff_margin_exceeds_lag`,
   `late_detection_breaches_floor_wall`):**
   With positive survival floor (`0 < floor ≤ reserve`), checkpoint rollback (`可撤`) preserves
   `floor` iff `lag * hiddenDrain + switchCost ≤ reserve - floor`; when detection arrives too late
   (`reserve - floor < lag * hiddenDrain + switchCost`), even an ideal zero-FP rollback breaches `floor`.
-/

namespace LightweightRuntimeTheory

/-! ## 1. Exact Discrete Anytime-Valid Ville Inequality on Weighted Trees -/

set_option genInjectivity false in
/-- Binary weighted nonnegative martingale tree: `w` is branch probability mass and `m` is
the scaled martingale value at that node (so `w * m` is unnormalized expectation mass). -/
inductive WTree : Type where
  | leaf (w m : Nat)
  | branch (w m : Nat) (left right : WTree)

/-- Node expectation mass `w * m`. -/
def treeInitMass : WTree → Nat
  | .leaf w m => w * m
  | .branch w m _ _ => w * m

/-- Discrete nonnegative supermartingale condition: at every internal node, the sum of child
expectation masses does not exceed the parent's expectation mass `w * m`. -/
def IsDiscreteSupermartingale : WTree → Prop
  | .leaf _ _ => True
  | .branch w m l r =>
      treeInitMass l + treeInitMass r ≤ w * m ∧
      IsDiscreteSupermartingale l ∧
      IsDiscreteSupermartingale r

def stopIfCrossed (K m stopVal contVal : Nat) : Nat :=
  match Nat.ble K m with
  | true => stopVal
  | false => contVal

/-- First-passage stopped mass at threshold `K`: once `K ≤ m` holds at a node, stop and count
its full probability weight `w`; otherwise recurse into both children. -/
def crossedWeight (K : Nat) : WTree → Nat
  | .leaf w m => stopIfCrossed K m w 0
  | .branch w m l r => stopIfCrossed K m w (crossedWeight K l + crossedWeight K r)

theorem mul_le_mul_comm_of_le {K m w : Nat} (hKm : K ≤ m) : K * w ≤ w * m := by
  have h1 : K * w ≤ m * w := Nat.mul_le_mul_right w hKm
  rw [Nat.mul_comm m w] at h1
  exact h1

/-- **Discrete Anytime-Valid Ville Inequality (`discrete_ville_anytime_bound`):**
For every threshold `K : Nat` and every discrete nonnegative supermartingale tree `t`,
`K * crossedWeight K t ≤ treeInitMass t`. -/
theorem discrete_ville_anytime_bound (K : Nat) (t : WTree) (hSM : IsDiscreteSupermartingale t) :
    K * crossedWeight K t ≤ treeInitMass t := by
  induction t with
  | leaf w m =>
    unfold crossedWeight stopIfCrossed treeInitMass
    cases hBle : Nat.ble K m
    · rw [Nat.mul_zero]
      exact Nat.zero_le (w * m)
    · exact mul_le_mul_comm_of_le (Nat.le_of_ble_eq_true hBle)
  | branch w m l r ihL ihR =>
    rcases hSM with ⟨hSuper, hSmL, hSmR⟩
    unfold crossedWeight stopIfCrossed treeInitMass
    cases hBle : Nat.ble K m
    · rw [Nat.mul_add]
      have hSum : K * crossedWeight K l + K * crossedWeight K r ≤ treeInitMass l + treeInitMass r :=
        Nat.add_le_add (ihL hSmL) (ihR hSmR)
      exact Nat.le_trans hSum hSuper
    · exact mul_le_mul_comm_of_le (Nat.le_of_ble_eq_true hBle)

/-- Concrete 2-level discrete supermartingale tree (`w₀ = 4, m₀ = 1`, `treeInitMass = 4`) at
threshold `K = 4`: `K * crossedWeight 4 villeExampleTree = 4 ≤ 4`. -/
def villeExampleTree : WTree :=
  .branch 4 1
    (.branch 2 2 (.leaf 1 4) (.leaf 1 0))
    (.leaf 2 0)

theorem villeExampleTree_is_sm : IsDiscreteSupermartingale villeExampleTree := by
  refine ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩

theorem ville_vs_repeated_peeking_witness :
    IsDiscreteSupermartingale villeExampleTree ∧
    4 * crossedWeight 4 villeExampleTree ≤ treeInitMass villeExampleTree ∧
    crossedWeight 4 villeExampleTree = 1 :=
  ⟨villeExampleTree_is_sm,
   discrete_ville_anytime_bound 4 villeExampleTree villeExampleTree_is_sm,
   rfl⟩

/-! ## 2. Competing-Clocks RLHF Rollback (`可撤`) Margin Biconditional & Wall -/

/-- Remaining reserve after hidden drift over `lag` steps plus checkpoint rollback `switchCost`. -/
def reserveAfterRollback (reserve lag hiddenDrain switchCost : Nat) : Nat :=
  reserve - (lag * hiddenDrain + switchCost)

/-- **Rollback Margin Biconditional (`rollback_viable_iff_margin_exceeds_lag`):**
Given positive floor `0 < floor` and `floor ≤ reserve`, checkpoint rollback preserves `floor`
iff total lag-plus-switch drain does not exceed headroom `reserve - floor`. -/
theorem rollback_viable_iff_margin_exceeds_lag
    (floor reserve lag hiddenDrain switchCost : Nat)
    (hPosFloor : 0 < floor)
    (hInit : floor ≤ reserve) :
    floor ≤ reserveAfterRollback reserve lag hiddenDrain switchCost ↔
      lag * hiddenDrain + switchCost ≤ reserve - floor :=
  Becoming.Kernel.FiniteCounting.reserve_margin_viable_iff hPosFloor hInit

/-- **Late-Detection Rollback Wall (`late_detection_breaches_floor_wall`):**
When `0 < floor` and detection arrives too late (`reserve - floor < lag * hiddenDrain + switchCost`),
even an ideal checkpoint rollback drops reserve strictly below `floor`. -/
theorem late_detection_breaches_floor_wall
    (floor reserve lag hiddenDrain switchCost : Nat)
    (hPosFloor : 0 < floor)
    (hInit : floor ≤ reserve)
    (hTooLate : reserve - floor < lag * hiddenDrain + switchCost) :
    reserveAfterRollback reserve lag hiddenDrain switchCost < floor :=
  Becoming.Kernel.FiniteCounting.late_margin_breach hPosFloor hInit hTooLate

/-- Concrete RLHF competing-clocks witness: early Ville detection (`lag = 2`) keeps `4 ≥ 2`,
while delayed detection (`lag = 5`) breaches `floor = 2`. -/
theorem rlhf_rollback_concrete_witness :
    2 ≤ reserveAfterRollback 10 2 2 2 ∧
    reserveAfterRollback 10 5 2 2 < 2 :=
  ⟨by decide, by decide⟩

end LightweightRuntimeTheory
