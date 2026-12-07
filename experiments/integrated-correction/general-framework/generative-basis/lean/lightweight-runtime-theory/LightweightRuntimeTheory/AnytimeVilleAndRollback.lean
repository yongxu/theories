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
      lag * hiddenDrain + switchCost ≤ reserve - floor := by
  unfold reserveAfterRollback
  constructor
  · intro hPost
    have hSub : lag * hiddenDrain + switchCost ≤ reserve := by
      cases hCmp : Nat.ble (lag * hiddenDrain + switchCost) reserve
      · have hGt : reserve < lag * hiddenDrain + switchCost := by
          cases Nat.lt_or_ge reserve (lag * hiddenDrain + switchCost) with
          | inl hLt => exact hLt
          | inr hGe =>
            have hT : Nat.ble (lag * hiddenDrain + switchCost) reserve = true :=
              Nat.ble_eq_true_of_le hGe
            rw [hCmp] at hT
            cases hT
        have hZero : reserve - (lag * hiddenDrain + switchCost) = 0 :=
          Becoming.sub_eq_zero_of_le (Nat.le_of_lt hGt)
        rw [hZero] at hPost
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hPosFloor hPost))
      · exact Nat.le_of_ble_eq_true hCmp
    have h1 : (lag * hiddenDrain + switchCost) + floor ≤ reserve :=
      Becoming.Naturals.add_le_of_le_sub hSub hPost
    rw [Nat.add_comm] at h1
    exact Becoming.Naturals.le_sub_of_add_le h1
  · intro hMargin
    have h1 : floor + (lag * hiddenDrain + switchCost) ≤ reserve :=
      Becoming.Naturals.add_le_of_le_sub hInit hMargin
    rw [Nat.add_comm] at h1
    exact Becoming.Naturals.le_sub_of_add_le h1

/-- **Late-Detection Rollback Wall (`late_detection_breaches_floor_wall`):**
When `0 < floor` and detection arrives too late (`reserve - floor < lag * hiddenDrain + switchCost`),
even an ideal checkpoint rollback drops reserve strictly below `floor`. -/
theorem late_detection_breaches_floor_wall
    (floor reserve lag hiddenDrain switchCost : Nat)
    (hPosFloor : 0 < floor)
    (hInit : floor ≤ reserve)
    (hTooLate : reserve - floor < lag * hiddenDrain + switchCost) :
    reserveAfterRollback reserve lag hiddenDrain switchCost < floor := by
  unfold reserveAfterRollback
  have hLt : reserve < floor + (lag * hiddenDrain + switchCost) := by
    have h1 : (reserve - floor) + floor < (lag * hiddenDrain + switchCost) + floor :=
      Nat.add_lt_add_right hTooLate floor
    rw [Becoming.Naturals.sub_add_cancel hInit, Nat.add_comm] at h1
    exact h1
  exact nat_sub_lt_of_lt_add_pos_floor hPosFloor hLt

/-- **Core Kernel I Point-of-No-Return Cut (`rollback_first_breach_cut`):**
Directly instantiates `Becoming.Kernel.FiniteCounting.first_of_decided`: whenever rollback
breaches `floor` by lag `n`, there exists a unique exact first breaching lag `N ≤ n` such that
rollback preserves `floor` for every earlier lag `k < N` and fails at every `k ≥ N`. -/
theorem rollback_first_breach_cut
    (floor reserve hiddenDrain switchCost n : Nat)
    (hPosFloor : 0 < floor)
    (hInit : floor ≤ reserve)
    (hBreach : reserveAfterRollback reserve n hiddenDrain switchCost < floor) :
    ∃ N, N ≤ n ∧
      (reserveAfterRollback reserve N hiddenDrain switchCost < floor) ∧
      (∀ k, k < N → floor ≤ reserveAfterRollback reserve k hiddenDrain switchCost) ∧
      (∀ k, N ≤ k → reserveAfterRollback reserve k hiddenDrain switchCost < floor) := by
  have hDec : ∀ t,
      floor ≤ reserveAfterRollback reserve t hiddenDrain switchCost ∨
      reserveAfterRollback reserve t hiddenDrain switchCost < floor :=
    fun t => match Nat.lt_or_ge (reserveAfterRollback reserve t hiddenDrain switchCost) floor with
      | .inl hLt => Or.inr hLt
      | .inr hGe => Or.inl hGe
  match Becoming.Kernel.FiniteCounting.first_of_decided hDec n with
  | .inl hAll =>
    exact False.elim (Nat.not_lt_of_ge (hAll n (Nat.le_refl n)) hBreach)
  | .inr ⟨N, hLe, hFailN, hBefore⟩ =>
    refine ⟨N, hLe, hFailN, hBefore, ?_⟩
    intro k hNk
    have hTooLateN : reserve - floor < N * hiddenDrain + switchCost :=
      match Nat.lt_or_ge (reserve - floor) (N * hiddenDrain + switchCost) with
      | .inl hLt => hLt
      | .inr hGe =>
        False.elim (Nat.not_lt_of_ge
          ((rollback_viable_iff_margin_exceeds_lag floor reserve N hiddenDrain switchCost hPosFloor hInit).mpr hGe)
          hFailN)
    have hMono : N * hiddenDrain + switchCost ≤ k * hiddenDrain + switchCost :=
      Nat.add_le_add_right (Nat.mul_le_mul_right hiddenDrain hNk) switchCost
    exact late_detection_breaches_floor_wall floor reserve k hiddenDrain switchCost
      hPosFloor hInit (Nat.lt_of_lt_of_le hTooLateN hMono)

/-- Concrete RLHF competing-clocks witness: early Ville detection (`lag = 2`) keeps `4 ≥ 2`,
while delayed detection (`lag = 5`) breaches `floor = 2`. -/
theorem rlhf_rollback_concrete_witness :
    2 ≤ reserveAfterRollback 10 2 2 2 ∧
    reserveAfterRollback 10 5 2 2 < 2 :=
  ⟨by decide, by decide⟩

end LightweightRuntimeTheory
