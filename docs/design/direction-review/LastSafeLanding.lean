import Dao.Core.LandedCatch

/-!
The last safe decision in the existing two-lake model. The plant permits a different
stopping rule at every step. Even with this freedom, can the boat still finish with
recruitment? Closing costs one breeder here. The bounds depend on that cost.
-/

namespace LastSafeLanding

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.LandedCatch
open Dao.Core.LandedCatch.State Dao.Core.LandedCatch.Act

def CanFinish (H : Nat) (s : State) : Prop :=
  ∃ r k, Reach (plant H) s (moored r k) ∧ recruits r = 1

/-- Count the breeder lost in closing once, even if the boat then idles. -/
private def stockWithClosingCost : State → Nat
  | fishing r _ => r
  | moored r _ => r + 1

theorem canFinishIff (H r n : Nat) : CanFinish H (fishing r n) ↔ 3 ≤ r := by
  constructor
  · rintro ⟨s, k, path, recruitsOne⟩
    have inv : Invariant (plant H) (fun x => stockWithClosingCost x ≤ r) := by
      rintro x a y ⟨ask, step⟩ hx
      cases step with
      | land b _ _ _ => exact Nat.le_trans (Nat.le_succ (b+1)) hx
      | tieUp _ _ _ => exact hx
      | rest _ _ => exact hx
    have pair : 2 ≤ s := (healthyIffRecruiting (moored s k)).mpr recruitsOne
    exact Nat.le_trans (Nat.succ_le_succ pair) (inv.reach path (Nat.le_refl r))
  · intro enough
    cases r with
    | zero => exact absurd enough (Nat.not_succ_le_zero _)
    | succ b =>
      exact ⟨b, n, Reach.ofStep (a := close) ⟨fun _ => false, .tieUp b n (.inl rfl)⟩,
        (healthyIffRecruiting (moored b n)).mp (Nat.le_of_succ_le_succ enough)⟩

def OneMore (H : Nat) (x : State) : Prop :=
  ∃ t, (plant H).step x haul t ∧ CanFinish H t

theorem oneMoreIff {H n : Nat} (season : n < H) (r : Nat) :
    OneMore H (fishing r n) ↔ 4 ≤ r := by
  constructor
  · rintro ⟨t, ⟨ask, step⟩, later⟩
    cases step with
    | land b _ _ _ => exact Nat.succ_le_succ ((canFinishIff _ _ _).mp later)
  · intro enough
    obtain ⟨t, ask, step⟩ := (haulOnMenu H r n).mpr ⟨Nat.le_trans (by decide : 2 ≤ 4) enough, season⟩
    refine ⟨t, ⟨ask, step⟩, ?_⟩
    cases step with
    | land b _ _ _ => exact (canFinishIff _ _ _).mpr (Nat.le_of_succ_le_succ enough)

/-- In an open season the precise information required, for any family of stocks and reports. -/
theorem reportIff {X Q : Type} {H n : Nat} (season : n < H) (stock : X → Nat) (q : X → Q) :
    (∃ d : Q → Prop, ∀ x, OneMore H (fishing (stock x) n) ↔ d (q x)) ↔
      ∀ x y, q x = q y → (4 ≤ stock x ↔ 4 ≤ stock y) := by
  apply (readsOffIffFibers q (fun x => OneMore H (fishing (stock x) n))).trans
  constructor
  · intro reads x y same
    exact (oneMoreIff season _).symm.trans ((reads x y same).trans (oneMoreIff season _))
  · intro reads x y same
    exact (oneMoreIff season _).trans ((reads x y same).trans (oneMoreIff season _).symm)

/-- Both first-haul histories occur. They agree on catch and menu, but the answer differs. -/
theorem firstHaulBlind :
    ¬ ∃ d : List (Nat × Bool × Bool) → Prop,
      (OneMore 4 (fishing 3 1) ↔ d (fishingLog (catchAndMenu 4) 4 1)) ∧
      (OneMore 4 (fishing 6 1) ↔ d (fishingLog (catchAndMenu 4) 7 1)) := by
  rintro ⟨d, small, large⟩
  have same := bothAtDecision.2.2.2
  have can := large.mp ((oneMoreIff (by decide : 1 < 4) 6).mpr (by decide))
  rw [← same] at can
  exact Nat.not_succ_le_self 3 ((oneMoreIff (by decide : 1 < 4) 3).mp (small.mpr can))

/-- On the small lake the second haul removes the last healthy finish. The third maximizes
catch and loses recruitment. The peak is in cumulative catch, not in the size of a haul. -/
theorem beforePeak :
    Reach (fleet 4 raw) (fishing 4 0) (fishing 3 1) ∧
    CanFinish 4 (fishing 3 1) ∧
    Step 4 raw (fishing 3 1) haul (fishing 2 2) ∧
    Healthy (fishing 2 2) ∧ ¬ CanFinish 4 (fishing 2 2) ∧
    onMenu 4 (fishing 2 2) close ∧ onMenu 4 (fishing 2 2) haul ∧
    Step 4 raw (fishing 2 2) haul (fishing 1 3) ∧
    RawBest 4 4 raw 3 ∧ ¬ Healthy (fishing 1 3) :=
  ⟨bothAtDecision.1, (canFinishIff _ _ _).mpr (Nat.le_refl _),
    .land 1 1 (by decide) rfl,
    Nat.le_refl 2, fun h => Nat.not_succ_le_self 2 ((canFinishIff _ _ _).mp h),
    (closeOnMenu 4 2 2).mpr (by decide), (haulOnMenu 4 2 2).mpr ⟨by decide, by decide⟩,
    .land 0 2 (by decide) rfl, smallRawFails.1, smallRawFails.2.2⟩

#print axioms canFinishIff
#print axioms oneMoreIff
#print axioms reportIff
#print axioms firstHaulBlind
#print axioms beforePeak

end LastSafeLanding
