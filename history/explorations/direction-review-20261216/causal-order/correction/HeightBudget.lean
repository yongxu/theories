import LiveSources
import CausalHeight
import ExclusiveChoice
import OfferedProfiles

/-!
# HeightBudget: Counting Upper Bounds vs. Finite-Output and First-Receipt Selectors

For a presentation `H : Presentation D E`, consider the infinite source menu `allowance H n`
offering all events of causal height `≤ n`, with the goal `permitAll` permitting every physically
available event, immediate message delivery, and arbitrary duplicate replays:
- `counting`: routing every event to a single constant message `m` and simply counting received
  messages (including replays) suffices to execute `permitAll`; the counter is only an upper bound
  on seen causal height, not an exact depth.
- `finite_capacity` / `bounded_constant` / `finite_capacity_iff`: a controller whose selected
  budget range is finite that executes `permitAll` under `allowance H` exists iff `H` has globally
  bounded causal height, in which case a constant memoryless controller already suffices.
- `firsts_limit`: under a constant-message route `fun _ => some m`, any selector driven by the
  first-receipt learner `learn` can only execute `permitAll` when causal height is globally bounded,
  since reachable memory stays in `{[], [m]}`.

Scope note: these limits depend on the `permitAll` goal together with the unbounded `allowance H`
menu (and, for `firsts_limit`, the constant-message route); they show why forgetting message counts
fails here, not that every selector or source menu requires counting.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- Source menu indexed by a causal-height ceiling `n`: offers every event of height `≤ n`. -/
def allowance (H : Presentation D E) (n : Nat) (_ : S) (d : E) : Prop :=
  height H d ≤ n

/-- Goal permitting every physically available event. -/
def permitAll (_ : S) (_ : E) : Prop :=
  True

private theorem height_le_of_adds {H : Presentation D E} {x y : S} {d : E} {n : Nat}
    (hv : ∀ e, H.seen x e → height H e < n) (hadd : AddsOne H d x y) :
    height H d ≤ n := by
  rcases height_cases H d with h0 | ⟨c, hcd, hc⟩
  · rw [h0]
    exact Nat.zero_le n
  · rw [← hc]
    exact Nat.succ_le_of_lt (hv c (hadd.ready.2 c hcd))

private theorem reach_permitAll (H : Presentation D E) (x : S) :
    (gated H permitAll).Reach D.root x :=
  reach_of_no_act (H := H) (act := fun _ => False) (b := permitAll)
    (fun _ _ _ => trivial) (fun _ _ h => h)

/-- Counting receipts of a single constant message `m` executes `permitAll` under `allowance H`
with arbitrary duplicate replays; the count only maintains an upper bound on seen causal height. -/
theorem counting (H : Presentation D E) (m : M) :
    Executes H permitAll (allowance H) (fun _ => some m)
      (fun (_ : M) (v : ULift.{u} Nat) => ⟨v.down + 1⟩) ⟨0⟩ (fun v => v.down) := by
  refine executes_iff.mpr ⟨fun x v => ∀ e, H.seen x e → height H e < v.down, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact False.elim (H.empty e he)
  · refine ⟨⟨⟨0⟩, fun e he => False.elim (H.empty e he)⟩, ?_⟩
    intro x v hv d y hadd _ e he
    rcases (hadd.seen e).mp he with hxe | rfl
    · exact Nat.lt_trans (hv e hxe) (Nat.lt_succ_self v.down)
    · exact Nat.lt_succ_of_le (height_le_of_adds hv hadd)
  · intro x v hv _ _ e he
    exact Nat.lt_trans (hv e he) (Nat.lt_succ_self v.down)
  · intro x v hv d ⟨_, hadd⟩
    exact ⟨fun _ => trivial, fun _ => height_le_of_adds hv hadd⟩

/-- Any controller over any route whose selected height budgets range over a finite set can
execute `permitAll` under `allowance H` only when causal height in `H` is globally bounded. -/
theorem finite_capacity {H : Presentation D E} {route : E → Option M}
    {step : M → V → V} {init : V} {pick : V → Nat}
    (ok : Executes H permitAll (allowance H) route step init pick)
    (fin : FinitePred (fun b => ∃ v, pick v = b)) :
    ∃ N, ∀ d, height H d ≤ N := by
  rcases bounded_witness fin (fun b n => b ≤ n)
    (fun _ _ _ hij h => Nat.le_trans h hij)
    (fun b _ => ⟨b, Nat.le_refl b⟩) with ⟨N, hN⟩
  refine ⟨N, fun d => ?_⟩
  rcases just_before H d with ⟨x, _, hadd⟩
  rcases (ok.reach_iff x).mp (reach_permitAll H x) with ⟨v, hv⟩
  have hle : height H d ≤ pick v :=
    (ok (x, v) hv d ⟨H.origin d, hadd⟩).mpr trivial
  exact Nat.le_trans hle (hN (pick v) ⟨v, rfl⟩)

/-- Conversely, when causal height is globally bounded by `N`, a constant memoryless controller
with fixed budget `N` executes `permitAll` under `allowance H` for any route. -/
theorem bounded_constant {H : Presentation D E} {route : E → Option M} {N : Nat}
    (hb : ∀ d, height H d ≤ N) (v₀ : V) :
    Executes H permitAll (allowance H) route (fun _ v => v) v₀ (fun _ => N) := by
  intro _ _ d _
  exact ⟨fun _ => trivial, fun _ => hb d⟩

/-- Exact characterization: a finite-output controller exists for `permitAll` under `allowance H`
iff causal height in `H` is globally bounded. -/
theorem finite_capacity_iff {H : Presentation D E} (route : E → Option M) :
    (∃ (W : Type u) (step : M → W → W) (init : W) (pick : W → Nat),
        Executes H permitAll (allowance H) route step init pick ∧
        FinitePred (fun b => ∃ v, pick v = b)) ↔
      ∃ N, ∀ d, height H d ≤ N := by
  constructor
  · rintro ⟨_, _, _, _, ok, fin⟩
    exact finite_capacity ok fin
  · rintro ⟨N, hb⟩
    refine ⟨ULift.{u} Unit, fun _ v => v, ⟨()⟩, fun _ => N, ?_, ?_⟩
    · exact bounded_constant (route := route) hb (⟨()⟩ : ULift.{u} Unit)
    · refine ⟨[N], ?_⟩
      rintro b ⟨_, rfl⟩
      exact List.Mem.head []

/-- Under the constant-message route `fun _ => some m`, a selector driven only by the first-receipt
list `learn` cannot execute `permitAll` on unbounded-height presentations, because reachable
memory never leaves `{[], [m]}`. -/
theorem firsts_limit {H : Presentation D E} (m : M) (f : List M → Nat)
    (ok : Executes H permitAll (allowance H) (fun _ => some m) learn [] f) :
    ∃ N, ∀ d, height H d ≤ N := by
  have hlearn : ∀ ls, ls = [] ∨ ls = [m] → learn m ls = [m] := by
    rintro ls (rfl | rfl)
    · rw [learn, if_neg (fun h => nomatch h)]
    · rw [learn, if_pos (show m ∈ [m] from List.Mem.head [])]
  have hmem : ∀ z,
      (driven H (allowance H) (fun _ => some m) learn [] f).Reach (D.root, []) z →
        z.2 = [] ∨ z.2 = [m] := by
    intro z hr
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨_, _, _, hpush⟩ | ⟨_, _, _, hpush⟩
      · exact Or.inr (hpush.trans (hlearn _ ih))
      · exact Or.inr (hpush.trans (hlearn _ ih))
  refine ⟨Nat.max (f []) (f [m]), fun d => ?_⟩
  rcases just_before H d with ⟨x, _, hadd⟩
  rcases (ok.reach_iff x).mp (reach_permitAll H x) with ⟨ls, hls⟩
  have hle : height H d ≤ f ls :=
    (ok (x, ls) hls d ⟨H.origin d, hadd⟩).mpr trivial
  rcases hmem (x, ls) hls with rfl | rfl
  · exact Nat.le_trans hle (Nat.le_max_left (f []) (f [m]))
  · exact Nat.le_trans hle (Nat.le_max_right (f []) (f [m]))

end Intrinsic.Repair.Receipt
