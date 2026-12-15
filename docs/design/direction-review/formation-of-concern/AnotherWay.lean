import NoHiddenPenalty

/- Day three rewards work done the previous day. If x is already
    spent, an alternative z may be available on day two. The paths
    queried in the two-object experiment cannot reveal this. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Timing.Work
open Inquiry

inductive Job | x | y | z deriving DecidableEq
open Job

inductive Day | start | middle (worked : Bool) | finish (worked : Bool) | closed
open Day

def supply (extra : Bool) : Test Day Job where
  offer
    | start => [x]
    | middle used => if used && extra then [z] else [x]
    | finish worked => if worked then [y] else []
    | closed => []
  advance s a := match s with
    | start => middle a.isSome
    | middle _ => finish a.isSome
    | _ => closed

theorem observed (extra : Bool) : Observation (supply extra) start x y := by
  refine ⟨?_,List.mem_cons_self ..,by simp [supply],by simp [supply]⟩
  rw [target,legal_cons,legal_cons,legal_cons]
  simp [available,free,supply]
  exact trivial

theorem sameEvidence (extra : Bool) :
    along (supply extra) start [] (target x y) = [[x],[x],[y]] ∧
    ¬ can (supply extra) start (bothEarly x y) ∧
    ¬ can (supply extra) start (moved x y) ∧
    ¬ can (supply extra) start (skipped y) ∧
    ¬ can (supply extra) start [none,none,some x] := by
  cases extra <;>
    simp [bothEarly,moved,skipped,can,legal,feasible,along,free,supply]

theorem only {q : Plan Job} {used : List Job} {day : Day}
    (ok : legal (supply false) day used q) : drawsFrom q (target x y) := by
  induction q generalizing day used with
  | nil => exact fun _ hz => (List.not_mem_nil hz).elim
  | cons a q ih =>
    obtain ⟨first,rest⟩ := legal_cons.mp ok
    intro w hw
    rcases List.mem_cons.mp hw with e | more
    · have inMenu := (List.mem_filter.mp (first w e.symm)).1
      cases day with
      | start | middle => simp [target,supply] at inMenu ⊢; simp [inMenu]
      | finish worked => cases worked <;> simp [supply] at inMenu
                         simp [target,inMenu]
      | closed => contradiction
    exact ih rest _ more

theorem bothFit {d : Nat → Nat} (early : earlierBetter d) (extra : Bool) :
    ∃ u, wins d u (supply extra) start (target x y) := by
  obtain ⟨_,ne,nm,_⟩ := sameEvidence extra
  exact (exact early (observed extra)).mpr
    ⟨fun h => nm h.left,fun h => (ne h).elim⟩

theorem differentAnswer {d : Nat → Nat} (early : earlierBetter d) (extra : Bool) :
    (∃ u, freeGoods u ∧ wins d u (supply extra) start (target x y)) ↔ extra = false := by
  cases extra with
  | false =>
    obtain ⟨_,ne,nm,_⟩ := sameEvidence false
    exact iff_of_true ((withTwo early (observed false) (fun _ _ => only)).mpr ⟨ne,nm⟩) rfl
  | true =>
    constructor
    · rintro ⟨u,h,top⟩
      have more : can (supply true) start [some x,some z,some y] := by
        rw [can,legal_cons,legal_cons,legal_cons]
        simp [available,free,supply]
        exact trivial
      exact (unobserved early h more top).elim
    · intro bad; contradiction

#print axioms sameEvidence
#print axioms bothFit
#print axioms differentAnswer
end OrbitAudit.Stock.Dates.Timing.Work
