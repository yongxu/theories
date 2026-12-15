import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- Existence of a gated physical run of `H` reaching `x` with first-receipt list `ls` and at most
`n` real non-silent routed deliveries (`none` is free; repeated deliveries each count once).
`raise` only relaxes the upper bound and does not claim every larger count `n` can be realized by
replays (in particular, empty `ls` has no replay). -/
inductive Counted (H : Presentation D E) (goal : S → E → Prop) (route : E → Option M) :
    S → List M → Nat → Prop
  | start : Counted H goal route D.root [] 0
  | silent {x y : S} {d : E} {ls : List M} {n : Nat} :
      Counted H goal route x ls n → AddsOne H d x y → goal x d → route d = none →
      Counted H goal route y ls n
  | old {x y : S} {d : E} {ls : List M} {n : Nat} {m : M} :
      Counted H goal route x ls n → AddsOne H d x y → goal x d → route d = some m → m ∈ ls →
      Counted H goal route y ls (n + 1)
  | fresh {x y : S} {d : E} {ls : List M} {n : Nat} {m : M} :
      Counted H goal route x ls n → AddsOne H d x y → goal x d → route d = some m → m ∉ ls →
      Counted H goal route y (m :: ls) (n + 1)
  | raise {x : S} {ls : List M} {n : Nat} :
      Counted H goal route x ls n → Counted H goal route x ls (n + 1)

section

variable {H : Presentation D E} {goal : S → E → Prop} {route : E → Option M}
  {x : S} {ls : List M} {n k : Nat}

/-- Forgetting the delivery-count upper bound recovers the underlying first-receipt list. -/
theorem Counted.forget (h : Counted H goal route x ls n) : Firsts H goal route x ls := by
  induction h with
  | start => exact Firsts.start
  | silent _ hadd hgoal hrd ih =>
    refine Firsts.quiet ih hadd hgoal ?_
    intro m hm
    rw [hrd] at hm
    cases hm
  | old _ hadd hgoal hrd hmem ih =>
    refine Firsts.quiet ih hadd hgoal ?_
    intro m' hm'
    rw [hrd] at hm'
    cases hm'
    exact hmem
  | fresh _ hadd hgoal hrd hnot ih =>
    exact Firsts.fresh ih hadd hgoal hrd hnot
  | raise _ ih =>
    exact ih

/-- Any valid delivery-count upper bound can be relaxed to any larger bound `k ≥ n`. -/
theorem Counted.mono (h : Counted H goal route x ls n) (le : n ≤ k) :
    Counted H goal route x ls k := by
  induction le with
  | refl => exact h
  | step _ ih => exact Counted.raise ih

/-- Every first-receipt list along a gated run admits some finite delivery-count upper bound. -/
theorem Firsts.counted (h : Firsts H goal route x ls) : ∃ n, Counted H goal route x ls n := by
  induction h with
  | start => exact ⟨0, Counted.start⟩
  | quiet _ hadd hgoal hold ih =>
    rcases ih with ⟨n, hn⟩
    have hstep : ∀ {d : E} {x y : S} {ls : List M},
        Counted H goal route x ls n → AddsOne H d x y → goal x d → Old ls (route d) →
        ∃ k, Counted H goal route y ls k := by
      intro d x y ls hn' hadd' hgoal' hold'
      cases hrd : route d with
      | none => exact ⟨n, Counted.silent hn' hadd' hgoal' hrd⟩
      | some m => exact ⟨n + 1, Counted.old hn' hadd' hgoal' hrd (hold' m hrd)⟩
    exact hstep hn hadd hgoal hold
  | fresh _ hadd hgoal hrd hnot ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, Counted.fresh hn hadd hgoal hrd hnot⟩

end

/-- Record an incoming message `m` by updating the first-receipt list and incrementing the total
count of received messages; this counter tracks actual receipts (including replays) and serves only
as an upper bound on real physical deliveries. -/
noncomputable def record (m : M) (p : List M × Nat) : List M × Nat :=
  (learn m p.1, p.2 + 1)

/-- Invariant pairing a state `x` with a `(first-receipts, count)` summary via `Counted`. -/
def measured (H : Presentation D E) (goal : S → E → Prop) (route : E → Option M)
    (x : S) (p : List M × Nat) : Prop :=
  Counted H goal route x p.1 p.2

/-- Tracking first receipts together with total receipt count via `record` forms a repeat-tolerant
observer for `measured`. -/
theorem measuring (H : Presentation D E) (goal : S → E → Prop) (route : E → Option M) :
    Observer H goal route record (measured H goal route) ∧
    Repeats H (pushAt route record) (measured H goal route) := by
  constructor
  · refine ⟨⟨([], 0), Counted.start⟩, ?_⟩
    intro x p hp d y hadd hgoal
    cases hrd : route d with
    | none =>
      simp only [pushAt, hrd]
      exact Counted.silent hp hadd hgoal hrd
    | some m =>
      simp only [pushAt, hrd, record, measured]
      by_cases hm : m ∈ p.1
      · rw [learn, if_pos hm]
        exact Counted.old hp hadd hgoal hrd hm
      · rw [learn, if_neg hm]
        exact Counted.fresh hp hadd hgoal hrd hm
  · intro x p hp d hseen
    cases hrd : route d with
    | none =>
      simp only [pushAt, hrd]
      exact hp
    | some m =>
      simp only [pushAt, hrd, record, measured]
      have hm : m ∈ p.1 := ((Counted.forget hp).mem m).mpr ⟨d, hseen, hrd⟩
      rw [learn, if_pos hm]
      exact Counted.raise hp

end Intrinsic.Repair.Receipt
