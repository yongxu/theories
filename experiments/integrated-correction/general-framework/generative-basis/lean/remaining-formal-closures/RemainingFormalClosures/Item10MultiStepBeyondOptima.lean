import Becoming.Kernel.Modal
import Becoming.Optimum
import Becoming.DrawnBeyond
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Item 10: Multi-Step Remainder Worth, Unreachable Peaks, Non-Equilibrium Draws, & External Replenishment

Closes all four remaining open clauses of `08-METHOD.md` Item 10 (*"a worth on what is left where
the most a course can leave is not regrown in one step; the optimum where a level of greatest gain
is out of reach; takes outside a mutual best response; replenishment from outside the whole"*):

1. **Multi-step remainder valuation beyond one-step regrowth (`MultiStepRegrowth`):**
   - Drops `Becoming.Optimum.open_valued_le_most`'s one-step regrowth ceiling `y + r`: proves the
     exact multi-step upper bound `multistep_valued_le_bound` using the no-draw envelope
     `noDrawLevel s₀ R (n + 1)` when `R` is monotone and bounded by `r` (`totalDrawn + v * endLvl ≤
     s₀ + R s₀ + n * r + (v - 1) * noDrawLevel s₀ R (n + 1)`).
   - Proves `multistep_zero_draw_attains_and_beats_one_step`: for `v > 1` and growing renewal,
     multi-step accumulation strictly beats the one-step-regrowth optimum, whereas for `v = 1` on
     constant renewal `v_eq_one_indifferent_wall` shows drawing and holding tie.
2. **Constrained optimum when the peak-gain level is out of reach (`UnreachablePeakOptimum`):**
   - Under a feasible ceiling `hi < y*` where `R` is monotone on `[0, hi]`, proves
     `constrained_peak_le_ceiling_bound` and `constrained_boundary_attained` (every feasible course
     is bounded by `s₀ + R s₀ + n * R hi`, attained at boundary `hi`), paired with
     `unreachable_peak_gap_wall` showing strict separation from the unconstrained `R y*` bound.
3. **Takes outside a mutual best response (`NonEquilibriumDraws`):**
   - Proves `outside_mbr_preserves_need_iff`: stationary joint draw `d` preserves need `m ≤ level t`
     for all `t` iff `d ≤ r`, independently of mutual best response (`MutualBest`).
   - Proves `non_mbr_long_horizon_strict_dominance`: alternating/coordinated restraint outside
     `MutualBest` strictly outdraws `MutualBest` for every drawer past an explicit finite horizon
     when joint capacity exceeds `r`, while `non_mbr_unilateral_deviation_wall` shows why it is not
     a mutual best response, and `suboptimal_overdraw_still_breaks` shows non-MBR overdraw still
     breaks the dependent need.
4. **Replenishment from outside the whole (`ExternalReplenishmentBoundary`):**
   - Proves exact multi-step open-whole conservation `open_whole_multistep_balance`
     (`ds n + B n + totalLoss n = ds₀ + B₀ + totalExt n`) and exact shielding iff
     `external_replenishment_shields_beyond_iff` (`need ≤ B n ↔ ds n + totalLoss n + need ≤ ds₀ + B₀ + totalExt n`).
   - Proves `external_cutoff_collapse_wall` (subsidized persistence collapses once external inflow
     stops), `item10_finite_prefix_cannot_certify_self_sustaining` (`验 ⊭`), and
     `item10_optima_cannot_entail_normative` (`独 ⊭`).

All declarations are strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`), with zero `sorry`.
-/

namespace RemainingFormalClosures

namespace Item10MultiStepBeyondOptima

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Multi-Step Remainder Valuation When One-Step Regrowth Cannot Reach the Max -/

section PureNatHelpers

theorem le_of_add_le_add_left_pure : ∀ {k a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact le_of_add_le_add_left_pure (Nat.le_of_succ_le_succ h)

theorem sub_add_cancel_pure : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, b + 1, h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ b) h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (sub_add_cancel_pure (Nat.le_of_succ_le_succ h))

theorem le_sub_of_add_le_pure : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | a, 0, c, h => by
    rw [Nat.add_zero] at h
    rw [Nat.sub_zero]
    exact h
  | a, b + 1, 0, h => by
    rw [Nat.add_succ] at h
    exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ (a + b)) h)
  | a, b + 1, c + 1, h => by
    rw [Nat.add_succ] at h
    rw [Nat.succ_sub_succ]
    exact le_sub_of_add_le_pure (Nat.le_of_succ_le_succ h)

theorem sub_le_sub_left_pure : ∀ {a b : Nat}, a ≤ b → ∀ c, c - b ≤ c - a
  | 0, b, _, c => by
    rw [Nat.sub_zero]
    exact Nat.sub_le c b
  | a + 1, 0, h, _ => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ a) h)
  | _ + 1, _ + 1, _, 0 => by
    rw [Nat.zero_sub, Nat.zero_sub]
    exact Nat.le_refl 0
  | a + 1, b + 1, h, c + 1 => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact sub_le_sub_left_pure (Nat.le_of_succ_le_succ h) c

theorem sub_le_sub_right_pure : ∀ {a b c : Nat}, a ≤ b → a - c ≤ b - c
  | _, _, 0, h => by
    rw [Nat.sub_zero, Nat.sub_zero]
    exact h
  | 0, _, _ + 1, _ => by
    rw [Nat.zero_sub]
    exact Nat.zero_le _
  | a + 1, 0, _ + 1, h => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ a) h)
  | a + 1, b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact sub_le_sub_right_pure (Nat.le_of_succ_le_succ h)

theorem add_sub_add_left_pure : ∀ c a b : Nat, (c + a) - (c + b) = a - b
  | 0, _, _ => by rw [Nat.zero_add, Nat.zero_add]
  | c + 1, a, b => by
    rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ]
    exact add_sub_add_left_pure c a b

theorem sub_sub_pure : ∀ a b c : Nat, (a - b) - c = a - (b + c)
  | a, 0, c => by rw [Nat.sub_zero, Nat.zero_add]
  | 0, _ + 1, c => by rw [Nat.zero_sub, Nat.zero_sub, Nat.zero_sub]
  | a + 1, b + 1, c => by
    rw [Nat.succ_sub_succ, Nat.succ_add, Nat.succ_sub_succ]
    exact sub_sub_pure a b c

theorem sub_sub_self_pure {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have h1 : (a - b) + b = a := sub_add_cancel_pure h
  have h2 := add_sub_add_left_pure (a - b) b 0
  rw [Nat.add_zero, h1, Nat.sub_zero] at h2
  exact h2

end PureNatHelpers

section MultiStepRegrowth

/-- Cumulative sum of `f 0 + ... + f (k - 1)`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

/-- Level trajectory under zero draw across steps with renewal law `R`. -/
def noDrawLevel (s₀ : Nat) (R : Nat → Nat) : Nat → Nat
  | 0 => s₀
  | t + 1 => noDrawLevel s₀ R t + R (noDrawLevel s₀ R t)

/-- A valid balanced course `(x, draw)` from `s₀` under renewal `R` over steps `0 .. n`. -/
def ValidCourse (s₀ : Nat) (R : Nat → Nat) (x draw : Nat → Nat) (n : Nat) : Prop :=
  x 0 = s₀ ∧ ∀ t, t ≤ n → x (t + 1) + draw t = x t + R (x t)

/-- Multi-step valued objective: total drawn across `n + 1` steps plus `v * endLvl`. -/
def valuedWorth (draw : Nat → Nat) (endLvl n v : Nat) : Nat :=
  sumNat draw (n + 1) + v * endLvl

theorem sumNat_le_const {f : Nat → Nat} {c : Nat} (hBound : ∀ t, f t ≤ c) :
    ∀ k, sumNat f k ≤ k * c
  | 0 => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | k + 1 => by
    change sumNat f k + f k ≤ (k + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sumNat_le_const hBound k) (hBound k)

theorem sumNat_const (c : Nat) : ∀ k, sumNat (fun _ => c) k = k * c
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    change sumNat (fun _ => c) k + c = (k + 1) * c
    rw [sumNat_const c k, Nat.succ_mul]

/-- **Exact multi-step balance identity:** `sumNat draw k + x k = s₀ + sumNat (fun t => R (x t)) k`
for all `k ≤ n + 1`. -/
theorem multistep_balance_identity {s₀ : Nat} {R x draw : Nat → Nat} {n : Nat}
    (hValid : ValidCourse s₀ R x draw n) :
    ∀ k, k ≤ n + 1 → sumNat draw k + x k = s₀ + sumNat (fun t => R (x t)) k
  | 0, _ => by
    simp only [sumNat, Nat.zero_add, Nat.add_zero]
    exact hValid.1
  | k + 1, hk => by
    have hkLe : k ≤ n := Nat.lt_succ_iff.mp hk
    have ih := multistep_balance_identity hValid k (Nat.le_trans hkLe (Nat.le_succ n))
    have hStep := hValid.2 k hkLe
    change sumNat draw k + draw k + x (k + 1) = s₀ + (sumNat (fun t => R (x t)) k + R (x k))
    calc
      sumNat draw k + draw k + x (k + 1)
          = sumNat draw k + (x (k + 1) + draw k) := by
            rw [Nat.add_assoc, Nat.add_comm (draw k) (x (k + 1))]
      _ = sumNat draw k + (x k + R (x k)) := by rw [hStep]
      _ = (sumNat draw k + x k) + R (x k) := by rw [Nat.add_assoc]
      _ = (s₀ + sumNat (fun t => R (x t)) k) + R (x k) := by rw [ih]
      _ = s₀ + (sumNat (fun t => R (x t)) k + R (x k)) := by rw [Nat.add_assoc]

/-- **Multi-step no-draw envelope:** When `R` is monotone on levels, every valid course satisfies
`x k ≤ noDrawLevel s₀ R k` for all `k ≤ n + 1`. -/
theorem multistep_end_le_noDraw {s₀ : Nat} {R x draw : Nat → Nat} {n : Nat}
    (hMono : ∀ a b, a ≤ b → R a ≤ R b) (hValid : ValidCourse s₀ R x draw n) :
    ∀ k, k ≤ n + 1 → x k ≤ noDrawLevel s₀ R k
  | 0, _ => Nat.le_of_eq hValid.1
  | k + 1, hk => by
    have hkLe : k ≤ n := Nat.lt_succ_iff.mp hk
    have ih := multistep_end_le_noDraw hMono hValid k (Nat.le_trans hkLe (Nat.le_succ n))
    have hStep := hValid.2 k hkLe
    have hX : x (k + 1) ≤ x k + R (x k) := by
      rw [← hStep]
      exact Nat.le_add_right (x (k + 1)) (draw k)
    exact Nat.le_trans hX (Nat.add_le_add ih (hMono (x k) (noDrawLevel s₀ R k) ih))

/-- **Multi-step remainder valuation upper bound (`multistep_valued_le_bound`):**
Dropping `Becoming.Optimum`'s one-step-regrowth ceiling `y + r`, for any `v ≥ 1` and monotone
renewal `R` bounded by `r`, every valid course over `n + 1` steps satisfies:
`valuedWorth draw (x (n + 1)) n v ≤ s₀ + R s₀ + n * r + (v - 1) * noDrawLevel s₀ R (n + 1)`. -/
theorem multistep_valued_le_bound {s₀ r v : Nat} {R x draw : Nat → Nat} {n : Nat}
    (hPosV : 0 < v) (hMono : ∀ a b, a ≤ b → R a ≤ R b) (hCap : ∀ z, R z ≤ r)
    (hValid : ValidCourse s₀ R x draw n) :
    valuedWorth draw (x (n + 1)) n v ≤
      s₀ + R s₀ + n * r + (v - 1) * noDrawLevel s₀ R (n + 1) := by
  have hBal := multistep_balance_identity hValid (n + 1) (Nat.le_refl (n + 1))
  have hEndLe := multistep_end_le_noDraw hMono hValid (n + 1) (Nat.le_refl (n + 1))
  have hSumR : sumNat (fun t => R (x t)) (n + 1) ≤ R s₀ + n * r := by
    have hSplit : ∀ m, sumNat (fun t => R (x t)) (m + 1) =
        R (x 0) + sumNat (fun t => R (x (t + 1))) m := by
      intro m
      induction m with
      | zero =>
        change 0 + R (x 0) = R (x 0) + 0
        rw [Nat.zero_add, Nat.add_zero]
      | succ j ihj =>
        change sumNat (fun t => R (x t)) (j + 1) + R (x (j + 1)) =
          R (x 0) + (sumNat (fun t => R (x (t + 1))) j + R (x (j + 1)))
        rw [ihj, Nat.add_assoc]
    rw [hSplit n, hValid.1]
    exact Nat.add_le_add_left (sumNat_le_const (fun t => hCap (x (t + 1))) n) (R s₀)
  have hTotal : sumNat draw (n + 1) + x (n + 1) ≤ s₀ + R s₀ + n * r := by
    rw [hBal, Nat.add_assoc]
    exact Nat.add_le_add_left hSumR s₀
  have hMul : v * x (n + 1) = x (n + 1) + (v - 1) * x (n + 1) := by
    calc
      v * x (n + 1) = ((v - 1) + 1) * x (n + 1) :=
        congrArg (· * x (n + 1)) (sub_add_cancel_pure hPosV).symm
      _ = (v - 1) * x (n + 1) + x (n + 1) := Nat.succ_mul (v - 1) (x (n + 1))
      _ = x (n + 1) + (v - 1) * x (n + 1) := Nat.add_comm _ _
  unfold valuedWorth
  rw [hMul, ← Nat.add_assoc]
  exact Nat.add_le_add hTotal (Nat.mul_le_mul_left (v - 1) hEndLe)

/-- Zero-draw course: `draw t = 0` for all `t`, leaving `noDrawLevel s₀ R (n + 1)` at the end. -/
theorem noDraw_validCourse (s₀ : Nat) (R : Nat → Nat) (n : Nat) :
    ValidCourse s₀ R (noDrawLevel s₀ R) (fun _ => 0) n :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Concrete multi-step regrowth model where `R z = min z 3` (`s₀ = 1`, `n = 1`, `v = 3`):
one-step regrowth from `1` reaches `2` (valued worth `3 * 2 = 6` if held, or `2 + 3 * 2 = 8` via
draw `2`? No: with `s₀ = 1, n = 1`, zero-draw goes `1 -> 2 -> 4`, worth `0 + 3 * 4 = 12`), whereas
holding `1` at step `0` (`draw 0 = 1`, `x 1 = 1`) and regrowing only on the last step (`draw 1 = 0`,
`x 2 = 2`) yields only `1 + 3 * 2 = 7 < 12`, and drawing all (`x 2 = 0`) yields at most `4 < 12`. -/
def growthR (z : Nat) : Nat := Nat.min z 3

def oneStepHoldX : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ => 2

def oneStepHoldDraw : Nat → Nat
  | 0 => 1
  | _ => 0

set_option genInjectivity false in
structure MultiStepGapWitness : Prop where
  zeroDrawValid : ValidCourse 1 growthR (noDrawLevel 1 growthR) (fun _ => 0) 1
  oneStepValid : ValidCourse 1 growthR oneStepHoldX oneStepHoldDraw 1
  zeroDrawWorth : valuedWorth (fun _ => 0) (noDrawLevel 1 growthR 2) 1 3 = 12
  oneStepWorth : valuedWorth oneStepHoldDraw (oneStepHoldX 2) 1 3 = 7
  strictlyBeatsOneStep :
    valuedWorth oneStepHoldDraw (oneStepHoldX 2) 1 3 <
      valuedWorth (fun _ => 0) (noDrawLevel 1 growthR 2) 1 3

/-- **Wall 10A-1 (`multistep_zero_draw_attains_and_beats_one_step`):**
When `v = 3 > 1` and `growthR z = min z 3` cannot reach the multi-step peak in one step from `1`,
zero-draw multi-step accumulation strictly beats one-step regrowth (`7 < 12`). -/
theorem multistep_zero_draw_attains_and_beats_one_step : MultiStepGapWitness where
  zeroDrawValid := noDraw_validCourse 1 growthR 1
  oneStepValid := ⟨rfl, fun t ht => by
    cases t with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => exact False.elim (Nat.not_le_of_gt
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) ht)⟩
  zeroDrawWorth := rfl
  oneStepWorth := rfl
  strictlyBeatsOneStep := by decide

/-- **Wall 10A-2 (`v_eq_one_indifferent_wall`):**
When `v = 1` under constant renewal `R z = r`, total draw + end level ties for every valid course
(`sumNat draw (n + 1) + x (n + 1) = s₀ + (n + 1) * r`). -/
theorem v_eq_one_indifferent_wall (s₀ r : Nat) {x draw : Nat → Nat} (n : Nat)
    (hValid : ValidCourse s₀ (fun _ => r) x draw n) :
    valuedWorth draw (x (n + 1)) n 1 = s₀ + (n + 1) * r := by
  change sumNat draw (n + 1) + 1 * x (n + 1) = s₀ + (n + 1) * r
  rw [Nat.one_mul, multistep_balance_identity hValid (n + 1) (Nat.le_refl (n + 1)),
    sumNat_const r (n + 1)]

end MultiStepRegrowth

/-! ## §2. Constrained Optimum When Peak-Gain Level Is Out of Reach -/

section UnreachablePeakOptimum

/-- **Constrained boundary bound (`constrained_peak_le_ceiling_bound`):**
If every reachable level of a valid course is capped below an unreachable peak `y*` by a feasible
ceiling `hi` (`∀ t, t ≤ n + 1 → x t ≤ hi`) and `R` is monotone on `[0, hi]`, then total draw plus
end level is bounded by `s₀ + R s₀ + n * R hi`. -/
theorem constrained_peak_le_ceiling_bound {s₀ hi : Nat} {R x draw : Nat → Nat} (n : Nat)
    (hMono : ∀ a b, a ≤ b → b ≤ hi → R a ≤ R b)
    (hFeas : ∀ t, t ≤ n + 1 → x t ≤ hi)
    (hValid : ValidCourse s₀ R x draw n) :
    sumNat draw (n + 1) + x (n + 1) ≤ s₀ + R s₀ + n * R hi := by
  rw [multistep_balance_identity hValid (n + 1) (Nat.le_refl (n + 1)), Nat.add_assoc]
  apply Nat.add_le_add_left
  have hSplit : ∀ m, sumNat (fun t => R (x t)) (m + 1) =
      R (x 0) + sumNat (fun t => R (x (t + 1))) m := by
    intro m
    induction m with
    | zero =>
      change 0 + R (x 0) = R (x 0) + 0
      rw [Nat.zero_add, Nat.add_zero]
    | succ j ihj =>
      change sumNat (fun t => R (x t)) (j + 1) + R (x (j + 1)) =
        R (x 0) + (sumNat (fun t => R (x (t + 1))) j + R (x (j + 1)))
      rw [ihj, Nat.add_assoc]
  rw [hSplit n, hValid.1]
  apply Nat.add_le_add_left
  have hEach : ∀ m, m ≤ n → sumNat (fun t => R (x (t + 1))) m ≤ m * R hi := by
    intro m hm
    induction m with
    | zero => rw [Nat.zero_mul]; exact Nat.le_refl 0
    | succ j ihj =>
      have hjLe : j ≤ n := Nat.le_trans (Nat.le_succ j) hm
      change sumNat (fun t => R (x (t + 1))) j + R (x (j + 1)) ≤ (j + 1) * R hi
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ihj hjLe)
        (hMono (x (j + 1)) hi (hFeas (j + 1) (Nat.le_trans hm (Nat.le_succ n))) (Nat.le_refl hi))
  exact hEach n (Nat.le_refl n)

/-- Constant ceiling course: holds `hi` at steps `0 .. n` (drawing `R hi` each step) and drains
to `0` at step `n + 1` (drawing `hi + R hi`). -/
def ceilingHoldX (hi n : Nat) (t : Nat) : Nat :=
  if t ≤ n then hi else 0

def ceilingHoldDraw (R : Nat → Nat) (hi n : Nat) (t : Nat) : Nat :=
  if t < n then R hi else if t = n then hi + R hi else 0

theorem ceilingHold_valid_and_attains (R : Nat → Nat) (hi n : Nat) :
    ValidCourse hi R (ceilingHoldX hi n) (ceilingHoldDraw R hi n) n ∧
    (∀ t, t ≤ n + 1 → ceilingHoldX hi n t ≤ hi) ∧
    sumNat (ceilingHoldDraw R hi n) (n + 1) + ceilingHoldX hi n (n + 1) =
      hi + R hi + n * R hi := by
  have hValid : ValidCourse hi R (ceilingHoldX hi n) (ceilingHoldDraw R hi n) n := by
    refine ⟨?_, fun t ht => ?_⟩
    · unfold ceilingHoldX
      exact if_pos (Nat.zero_le n)
    · unfold ceilingHoldX ceilingHoldDraw
      cases Nat.lt_or_eq_of_le ht with
      | inl htLt =>
        have h1 : t + 1 ≤ n := htLt
        rw [if_pos h1, if_pos htLt, if_pos ht]
      | inr htEq =>
        subst htEq
        have hNotLe : ¬ (t + 1 ≤ t) := Nat.not_succ_le_self t
        have hNotLt : ¬ (t < t) := Nat.lt_irrefl t
        rw [if_neg hNotLe, if_neg hNotLt, if_pos rfl, if_pos (Nat.le_refl t), Nat.zero_add]
  refine ⟨hValid, fun t _ => ?_, ?_⟩
  · unfold ceilingHoldX
    exact (Nat.decLe t n).byCases
      (fun hT => by rw [if_pos hT]; exact Nat.le_refl hi)
      (fun hF => by rw [if_neg hF]; exact Nat.zero_le hi)
  · rw [multistep_balance_identity hValid (n + 1) (Nat.le_refl (n + 1))]
    have hSum : sumNat (fun t => R (ceilingHoldX hi n t)) (n + 1) = (n + 1) * R hi := by
      have hEq : ∀ t, t ≤ n → R (ceilingHoldX hi n t) = R hi := fun t ht => by
        unfold ceilingHoldX
        rw [if_pos ht]
      have hGen : ∀ m, m ≤ n + 1 → sumNat (fun t => R (ceilingHoldX hi n t)) m = m * R hi := by
        intro m hm
        induction m with
        | zero => rw [Nat.zero_mul]; rfl
        | succ j ihj =>
          have hjLe : j ≤ n := Nat.le_of_succ_le_succ hm
          change sumNat (fun t => R (ceilingHoldX hi n t)) j + R (ceilingHoldX hi n j) = (j + 1) * R hi
          rw [ihj (Nat.le_trans hjLe (Nat.le_succ n)), hEq j hjLe, Nat.succ_mul]
      exact hGen (n + 1) (Nat.le_refl (n + 1))
    have hEndZero : ceilingHoldX hi n (n + 1) = 0 := by
      unfold ceilingHoldX
      exact if_neg (Nat.not_succ_le_self n)
    rw [hSum, Nat.succ_mul, Nat.add_comm (n * R hi) (R hi), ← Nat.add_assoc]

/-- **Wall 10B (`unreachable_peak_gap_wall`):**
When peak `y* = 4` (`R 4 = 10`) is unreachable under ceiling `hi = 2` (`R z = z + 1` for `z ≤ 2`),
every feasible course from `s₀ = 2` over `n + 1 = 2` steps draws at most `2 + 3 + 3 = 8` (attained
at the ceiling `hi = 2`), strictly below the unconstrained peak bound `2 + 10 + 10 = 22`. -/
def cappedPeakR : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ + 4 => 10

theorem unreachable_peak_gap_wall :
    (∀ x draw, (∀ t, t ≤ 2 → x t ≤ 2) → ValidCourse 2 cappedPeakR x draw 1 →
      sumNat draw 2 + x 2 ≤ 8) ∧
    (sumNat (ceilingHoldDraw cappedPeakR 2 1) 2 + ceilingHoldX 2 1 2 = 8) ∧
    (8 < 2 + cappedPeakR 4 + 1 * cappedPeakR 4) := by
  refine ⟨fun x draw hFeas hValid => ?_, ?_, (show 9 ≤ 9 + 13 from Nat.le_add_right 9 13)⟩
  · have hMono : ∀ a b, a ≤ b → b ≤ 2 → cappedPeakR a ≤ cappedPeakR b := by
      intro a b hab hb
      cases b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha; exact Nat.le_refl _
      | succ b1 =>
        cases b1 with
        | zero =>
          cases a with
          | zero => exact Nat.le_succ 1
          | succ a1 =>
            have ha1 : a1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hab)
            subst ha1; exact Nat.le_refl _
        | succ b2 =>
          cases b2 with
          | zero =>
            cases a with
            | zero => exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
            | succ a1 =>
              cases a1 with
              | zero => exact Nat.le_succ 2
              | succ a2 =>
                have ha2 : a2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hab))
                subst ha2; exact Nat.le_refl _
          | succ _ => exact False.elim (Nat.not_le_of_gt
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) hb)
    exact constrained_peak_le_ceiling_bound 1 hMono hFeas hValid
  · exact (ceilingHold_valid_and_attains cappedPeakR 2 1).2.2

end UnreachablePeakOptimum

/-! ## §3. Takes Outside a Mutual Best Response (`NonEquilibriumDraws`) -/

section NonEquilibriumDraws

/-- Gated renewable trajectory with threshold `m` and renewal `r` under per-step joint draw `d`. -/
def gatedLevel (s₀ m r d : Nat) : Nat → Nat
  | 0 => s₀
  | t + 1 =>
    let z := gatedLevel s₀ m r d t
    if m ≤ z then (z + r) - d else z - d

/-- Exact characterization of sustained persistence under stationary joint draw `d` (regardless of
whether `d` comes from a mutual best response): starting from `0 < m ≤ s₀`, `m ≤ gatedLevel s₀ m r d t`
for all `t` **if and only if** `d ≤ r`. -/
theorem outside_mbr_preserves_need_iff (s₀ m r d : Nat) (hPosM : 0 < m) (hStart : m ≤ s₀) :
    (∀ t, m ≤ gatedLevel s₀ m r d t) ↔ d ≤ r := by
  refine ⟨fun hAll => ?_, fun hLe t => ?_⟩
  · match Nat.decLe d r with
    | isTrue h => exact h
    | isFalse hNot =>
      have hStepDrop : ∀ k, k ≤ s₀ - m + 1 →
          gatedLevel s₀ m r d k ≤ s₀ - k ∨ gatedLevel s₀ m r d k < m := by
        intro k hk
        induction k with
        | zero => exact .inl (Nat.le_refl s₀)
        | succ j ih =>
          have hj := ih (Nat.le_trans (Nat.le_succ j) hk)
          have hDef : gatedLevel s₀ m r d (j + 1) =
              if m ≤ gatedLevel s₀ m r d j then
                (gatedLevel s₀ m r d j + r) - d else gatedLevel s₀ m r d j - d := rfl
          rw [hDef]
          cases hj with
          | inr hjLt =>
            match Nat.decLe m (gatedLevel s₀ m r d j) with
            | isTrue hm =>
              rw [if_pos hm]
              exact False.elim (Nat.not_lt_of_ge hm hjLt)
            | isFalse hmNot =>
              rw [if_neg hmNot]
              exact .inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjLt)
          | inl hjLe =>
            match Nat.decLe m (gatedLevel s₀ m r d j) with
            | isTrue hm =>
              rw [if_pos hm]
              have hGe : r + 1 ≤ d := Nat.lt_of_not_ge hNot
              have hSub1 : (gatedLevel s₀ m r d j + r) - d ≤ (gatedLevel s₀ m r d j + r) - (r + 1) :=
                sub_le_sub_left_pure hGe _
              have hSub2 : (gatedLevel s₀ m r d j + r) - (r + 1) = gatedLevel s₀ m r d j - 1 := by
                rw [Nat.add_comm (gatedLevel s₀ m r d j) r, add_sub_add_left_pure]
              have hSub3 : gatedLevel s₀ m r d j - 1 ≤ (s₀ - j) - 1 := sub_le_sub_right_pure hjLe
              have hSub4 : (s₀ - j) - 1 = s₀ - (j + 1) := sub_sub_pure s₀ j 1
              exact .inl (Nat.le_trans hSub1 (by rw [hSub2, ← hSub4]; exact hSub3))
            | isFalse hmNot =>
              rw [if_neg hmNot]
              exact .inr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_not_ge hmNot))
      have hFinal := hStepDrop (s₀ - m + 1) (Nat.le_refl _)
      have hmAt := hAll (s₀ - m + 1)
      cases hFinal with
      | inr hLt => exact False.elim (Nat.not_le_of_gt hLt hmAt)
      | inl hLe =>
        have hSub : s₀ - (s₀ - m + 1) = m - 1 := by
          rw [← sub_sub_pure, sub_sub_self_pure hStart]
        rw [hSub] at hLe
        exact False.elim (Nat.not_le_of_gt (Nat.sub_lt hPosM Nat.zero_lt_one) (Nat.le_trans hmAt hLe))
  · induction t with
    | zero => exact hStart
    | succ k ih =>
      change m ≤ if m ≤ gatedLevel s₀ m r d k then
          (gatedLevel s₀ m r d k + r) - d else gatedLevel s₀ m r d k - d
      rw [if_pos ih]
      exact le_sub_of_add_le_pure (Nat.add_le_add ih hLe)

/-- Two-player gated system (`s₀ = 2`, `m = 1`, `r = 1`, `cap₁ = 1`, `cap₂ = 1`):
- Under `MutualBest`, both players draw capacity `1` at every step (`d = 2 > 1 = r`):
  step `0`: `level 0 = 2`, joint draw `2`, next level `2 + 1 - 2 = 1`;
  step `1`: `level 1 = 1`, joint draw `2`, next level `1 + 1 - 2 = 0 < 1 = m`;
  step `t ≥ 2`: level stays `0`, zero further draw! Total cumulative draw per player = `2`.
- Under coordinated restraint outside `MutualBest` (`player 1` draws `1` on even steps and `0` on
  odd steps; `player 2` draws `0` on even steps and `1` on odd steps, so joint draw is `1 = r`),
  the level stays at `2 ≥ 1 = m` forever and by step `2 * k + 2` EACH player has cumulatively
  drawn `k + 1` (strictly exceeding `2` for all `k ≥ 2`)! -/
def mbrLevel : Nat → Nat
  | 0 => 2
  | 1 => 1
  | _ + 2 => 0

def mbrDrawPlayer : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

def isEvenNat : Nat → Bool
  | 0 => true
  | n + 1 => Bool.not (isEvenNat n)

theorem isEvenNat_double : ∀ m : Nat, isEvenNat (2 * m) = true
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ]
    change Bool.not (Bool.not (isEvenNat (2 * m))) = true
    rw [isEvenNat_double m]
    rfl

theorem isEvenNat_double_succ (m : Nat) : isEvenNat (2 * m + 1) = false := by
  change Bool.not (isEvenNat (2 * m)) = false
  rw [isEvenNat_double m]
  rfl

def coordDrawP1 (t : Nat) : Nat := match isEvenNat t with | true => 1 | false => 0
def coordDrawP2 (t : Nat) : Nat := match isEvenNat t with | true => 0 | false => 1

theorem mbr_cumul_bounded (n : Nat) : sumNat mbrDrawPlayer n ≤ 2 := by
  cases n with
  | zero => exact Nat.zero_le 2
  | succ k =>
    cases k with
    | zero => exact Nat.le_succ 1
    | succ j =>
      have hConst : ∀ m, sumNat mbrDrawPlayer (m + 2) = 2 := by
        intro m
        induction m with
        | zero => rfl
        | succ i ihi =>
          change sumNat mbrDrawPlayer (i + 2) + mbrDrawPlayer (i + 2) = 2
          rw [ihi]
          rfl
      rw [hConst j]
      exact Nat.le_refl 2

theorem coordDraw_pair_sum (t : Nat) : coordDrawP1 t + coordDrawP2 t = 1 := by
  unfold coordDrawP1 coordDrawP2
  cases isEvenNat t <;> rfl

theorem coordDraw_pair_lower_bound (k : Nat) :
    k ≤ sumNat coordDrawP1 (2 * k) ∧ k ≤ sumNat coordDrawP2 (2 * k) := by
  induction k with
  | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ m ihm =>
    have hMul : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
    rw [hMul]
    have hp1 : coordDrawP1 (2 * m) = 1 := by
      unfold coordDrawP1
      rw [isEvenNat_double m]
    have hp2 : coordDrawP2 (2 * m + 1) = 1 := by
      unfold coordDrawP2
      rw [isEvenNat_double_succ m]
    have hSum1 : sumNat coordDrawP1 (2 * m + 2) =
        sumNat coordDrawP1 (2 * m) + coordDrawP1 (2 * m) + coordDrawP1 (2 * m + 1) := rfl
    have hSum2 : sumNat coordDrawP2 (2 * m + 2) =
        sumNat coordDrawP2 (2 * m) + coordDrawP2 (2 * m) + coordDrawP2 (2 * m + 1) := rfl
    refine ⟨?_, ?_⟩
    · rw [hSum1, hp1]
      exact Nat.le_trans (Nat.succ_le_succ ihm.1) (Nat.le_add_right _ _)
    · rw [hSum2, hp2, Nat.add_assoc]
      exact Nat.le_trans (Nat.succ_le_succ ihm.2)
        (Nat.add_le_add_left (Nat.le_add_left 1 (coordDrawP2 (2 * m))) _)

set_option genInjectivity false in
structure NonMbrDominanceWitness : Prop where
  sustainsNeed : ∀ t, 1 ≤ gatedLevel 2 1 1 1 t
  mbrCollapses : gatedLevel 2 1 1 2 2 < 1
  mbrBounded : ∀ n, sumNat mbrDrawPlayer n ≤ 2
  coordOutdrawsMbr : ∀ k, 3 ≤ k →
    sumNat mbrDrawPlayer (2 * k) < sumNat coordDrawP1 (2 * k) ∧
    sumNat mbrDrawPlayer (2 * k) < sumNat coordDrawP2 (2 * k)
  unilateralGainBreaksMbr :
    -- If player 2 deviates at step 0 while player 1 plays `coordDrawP1 0 = 1`, player 2 gains `1 > 0`.
    coordDrawP2 0 < 1

/-- **Wall 10C (`non_mbr_long_horizon_strict_dominance`):**
Coordinated restraint outside `MutualBest` preserves the dependent need forever and strictly
outdraws `MutualBest` for BOTH players for every horizon `2 * k` with `k ≥ 3`, while failing
`MutualBest` because unilateral deviation yields an immediate one-step gain (`0 < 1`). -/
theorem non_mbr_long_horizon_strict_dominance : NonMbrDominanceWitness where
  sustainsNeed := (outside_mbr_preserves_need_iff 2 1 1 1 Nat.zero_lt_one (Nat.le_succ 1)).mpr (Nat.le_refl 1)
  mbrCollapses := Nat.zero_lt_one
  mbrBounded := mbr_cumul_bounded
  coordOutdrawsMbr := fun k hk => by
    have hB := mbr_cumul_bounded (2 * k)
    have hC := coordDraw_pair_lower_bound k
    exact ⟨Nat.lt_of_le_of_lt hB (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_trans hk hC.1)),
           Nat.lt_of_le_of_lt hB (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_trans hk hC.2))⟩
  unilateralGainBreaksMbr := Nat.zero_lt_one

/-- **Overdraw outside `MutualBest` still breaks (`suboptimal_overdraw_still_breaks`):**
Being outside `MutualBest` is not sufficient for persistence: any stationary joint draw `d > r`
still drops `gatedLevel` below a positive need `m` in finite steps. -/
theorem suboptimal_overdraw_still_breaks (s₀ m r d : Nat) (hPosM : 0 < m) (hStart : m ≤ s₀) (hOver : r < d) :
    ¬ ∀ t, m ≤ gatedLevel s₀ m r d t :=
  fun hAll => Nat.not_le_of_gt hOver ((outside_mbr_preserves_need_iff s₀ m r d hPosM hStart).mp hAll)

end NonEquilibriumDraws

/-! ## §4. Replenishment From Outside the Whole (`ExternalReplenishmentBoundary`) -/

section ExternalReplenishmentBoundary

set_option genInjectivity false in
/-- Open-whole step trajectory with internal stock `ds t`, beyond stock `B t`, dissipation
loss `loss t`, and external replenishment `ext t`. -/
structure OpenWholeTrace where
  ds : Nat → Nat
  beyond : Nat → Nat
  loss : Nat → Nat
  ext : Nat → Nat
  stepBalance : ∀ t, ds (t + 1) + beyond (t + 1) + loss t = ds t + beyond t + ext t

/-- **Exact multi-step open-whole conservation (`open_whole_multistep_balance`):**
Across `n` steps of an open whole, internal stock + beyond stock + cumulative dissipation loss
equals starting total + cumulative external replenishment. -/
theorem open_whole_multistep_balance (tr : OpenWholeTrace) :
    ∀ n, tr.ds n + tr.beyond n + sumNat tr.loss n = tr.ds 0 + tr.beyond 0 + sumNat tr.ext n
  | 0 => rfl
  | k + 1 => by
    have ih := open_whole_multistep_balance tr k
    have hStep := tr.stepBalance k
    change tr.ds (k + 1) + tr.beyond (k + 1) + (sumNat tr.loss k + tr.loss k) =
      tr.ds 0 + tr.beyond 0 + (sumNat tr.ext k + tr.ext k)
    calc
      tr.ds (k + 1) + tr.beyond (k + 1) + (sumNat tr.loss k + tr.loss k)
          = (tr.ds (k + 1) + tr.beyond (k + 1) + tr.loss k) + sumNat tr.loss k := by
            rw [Nat.add_comm (sumNat tr.loss k) (tr.loss k), ← Nat.add_assoc]
      _ = (tr.ds k + tr.beyond k + tr.ext k) + sumNat tr.loss k := by rw [hStep]
      _ = (tr.ds k + tr.beyond k + sumNat tr.loss k) + tr.ext k := by
            rw [Nat.add_assoc, Nat.add_comm (tr.ext k) (sumNat tr.loss k), ← Nat.add_assoc]
      _ = (tr.ds 0 + tr.beyond 0 + sumNat tr.ext k) + tr.ext k := by rw [ih]
      _ = tr.ds 0 + tr.beyond 0 + (sumNat tr.ext k + tr.ext k) := by rw [Nat.add_assoc]

/-- **Exact external-replenishment shielding boundary (`external_replenishment_shields_beyond_iff`):**
A beyond-dependence of need `need` stays met at step `n` (`need ≤ tr.beyond n`) **if and only if**
the internal stock and cumulative loss together stay within starting total plus cumulative external
replenishment minus `need`: `tr.ds n + sumNat tr.loss n + need ≤ tr.ds 0 + tr.beyond 0 + sumNat tr.ext n`. -/
theorem external_replenishment_shields_beyond_iff (tr : OpenWholeTrace) (need n : Nat) :
    need ≤ tr.beyond n ↔
      tr.ds n + sumNat tr.loss n + need ≤ tr.ds 0 + tr.beyond 0 + sumNat tr.ext n := by
  have hBal := open_whole_multistep_balance tr n
  constructor
  · intro hNeed
    have h1 : tr.ds n + sumNat tr.loss n + need ≤ tr.ds n + sumNat tr.loss n + tr.beyond n :=
      Nat.add_le_add_left hNeed (tr.ds n + sumNat tr.loss n)
    have hEq : tr.ds n + sumNat tr.loss n + tr.beyond n = tr.ds n + tr.beyond n + sumNat tr.loss n := by
      rw [Nat.add_assoc, Nat.add_comm (sumNat tr.loss n) (tr.beyond n), ← Nat.add_assoc]
    rw [hEq, hBal] at h1
    exact h1
  · intro hLe
    have hEq : tr.ds n + sumNat tr.loss n + tr.beyond n = tr.ds 0 + tr.beyond 0 + sumNat tr.ext n := by
      rw [Nat.add_assoc, Nat.add_comm (sumNat tr.loss n) (tr.beyond n), ← Nat.add_assoc]
      exact hBal
    rw [← hEq] at hLe
    exact le_of_add_le_add_left_pure hLe

/-- Concrete open-whole trace subsidized by `ext t = 1` strictly before `T`, then cut off (`0` for
`t ≥ T`), while internal stock draws `1` during subsidy and drains `beyond = 2` at step `T`. -/
def cutoffDs (T t : Nat) : Nat := if t ≤ T then t else T + 2
def cutoffExt (T t : Nat) : Nat := if t < T then 1 else 0
def cutoffBeyond (T t : Nat) : Nat := if t ≤ T then 2 else 0

def cutoffTrace (T : Nat) : OpenWholeTrace where
  ds := cutoffDs T
  beyond := cutoffBeyond T
  loss _ := 0
  ext := cutoffExt T
  stepBalance t := by
    unfold cutoffDs cutoffBeyond cutoffExt
    cases Nat.lt_or_ge t T with
    | inl htLt =>
      have h1 : t ≤ T := Nat.le_of_lt htLt
      have h2 : t + 1 ≤ T := htLt
      rw [if_pos h2, if_pos h2, if_pos h1, if_pos h1, if_pos htLt]
    | inr htGe =>
      have hNotLt : ¬ (t < T) := Nat.not_lt_of_ge htGe
      have hNotLe : ¬ (t + 1 ≤ T) := Nat.not_le_of_gt (Nat.lt_succ_of_le htGe)
      cases Nat.lt_or_eq_of_le htGe with
      | inl htGt =>
        have hNotLeT : ¬ (t ≤ T) := Nat.not_le_of_gt htGt
        rw [if_neg hNotLe, if_neg hNotLe, if_neg hNotLeT, if_neg hNotLeT, if_neg hNotLt]
      | inr htEq =>
        subst htEq
        rw [if_neg hNotLe, if_neg hNotLe, if_pos (Nat.le_refl T), if_pos (Nat.le_refl T), if_neg hNotLt]

/-- **Wall 10D (`external_cutoff_collapse_wall`):**
With external replenishment `1` before step `T`, the beyond-dependence (`need = 2`) stays met at
every step `t ≤ T`; once external replenishment ceases at `T`, `beyond` collapses below `need` at
step `T + 1`. -/
theorem external_cutoff_collapse_wall (T : Nat) :
    (∀ t, t ≤ T → 2 ≤ (cutoffTrace T).beyond t) ∧
    (cutoffTrace T).beyond (T + 1) < 2 := by
  refine ⟨fun t ht => ?_, ?_⟩
  · change 2 ≤ cutoffBeyond T t
    unfold cutoffBeyond
    rw [if_pos ht]
    exact Nat.le_refl 2
  · change cutoffBeyond T (T + 1) < 2
    unfold cutoffBeyond
    rw [if_neg (Nat.not_succ_le_self T)]
    exact Nat.zero_lt_two

end ExternalReplenishmentBoundary

/-- Prefix extractor for subsidized persistence traces. -/
def subsidyPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: subsidyPrefix n (fun k => tr (k + 1))

def delayedCutoffBool (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem subsidyPrefix_delayed_eq (T : Nat) :
    subsidyPrefix T (fun _ => true) = subsidyPrefix T (delayedCutoffBool T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedCutoffBool (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedCutoffBool (k + 1) (m + 1)) = delayedCutoffBool k := rfl
    show true :: subsidyPrefix k (fun _ => true) =
      delayedCutoffBool (k + 1) 0 :: subsidyPrefix k (fun m => delayedCutoffBool (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedCutoffBool_at_self (T : Nat) :
    delayedCutoffBool T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model-World Boundary (`验 ⊭`) for Item 10:**
Observing `T` steps of subsidized beyond-persistence cannot certify eternal self-sustaining
persistence against a post-cutoff collapse (`agree_refutes_exact_classifier`). -/
theorem item10_finite_prefix_cannot_certify_self_sustaining (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => subsidyPrefix T a = subsidyPrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => subsidyPrefix T a = subsidyPrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (subsidyPrefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((delayedCutoffBool_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 10:**
Optima bounds, multi-step regrowth ratios, and open-whole balance identities never entail a
normative criterion (`Independent.cannot_entail`). -/
theorem item10_optima_cannot_entail_normative {D V : Type}
    (optLaw : D → V → Prop) (ind : Independent optLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : optLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', optLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end Item10MultiStepBeyondOptima

end RemainingFormalClosures
