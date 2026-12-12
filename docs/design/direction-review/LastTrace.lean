import Dao.Core.LocalRegeneration

/-!
# Carrying two traces through a fixed four-tick schedule

At the start the only possible lights are at −1 and 6. Either, both, or neither
may be present. Each half uses its own fixed writes and cuts on all four inputs.
The map acts on the whole integer line, including both infinite dark tails.
-/

namespace LastTrace

open Dao.Core.LocalRegeneration

private def pairAt (a b : Int) (l r : Bool) : State :=
  fun i => ((i == a) && l) || ((i == b) && r)

def home (l r : Bool) := pairAt (-1) 6 l r
def away (l r : Bool) := pairAt (-5) 10 l r

def light (xs : List Int) (s : State) : State := fun i => sites xs i || s i

def outward (s : State) : State :=
  remove [-2,7] (step (remove [-7,12] (step (light [-6,-5,10,11] s))))

def inward (s : State) : State :=
  remove [-4,9] (step (remove [1,4] (step (light [-1,0,5,6] s))))

private def beforeCut (a b : Int) (l r : Bool) (s : State) : State :=
  fun i => pairAt a b l r i || s i

private theorem strip (a b : Int) (l r : Bool) (s : State)
    (ha : s a = false) (hb : s b = false) :
    Same (remove [a,b] (beforeCut a b l r s)) s := by
  intro i
  change (((((i == a) && l) || ((i == b) && r)) || s i) && !((i == a) || ((i == b) || false))) = s i
  cases ea : i == a with
  | true =>
    have dark : s i = false := (congrArg s (of_decide_eq_true ea : i = a)).trans ha
    rw [dark]
    cases l <;> cases (i == b) <;> cases r <;> rfl
  | false =>
    cases eb : i == b with
    | true =>
      have dark : s i = false := (congrArg s (of_decide_eq_true eb : i = b)).trans hb
      rw [dark]
      cases r <;> rfl
    | false => cases s i <;> rfl

theorem outwardExact (l r : Bool) : Same (outward (home l r)) (away l r) := by
  let first : State := fun i => sites [-7,-4,9,12] i || pairAt (-3) 8 l r i
  have h : Same (step (light [-6,-5,10,11] (home l r))) first := by
    cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | _+2 => rfl
  have j : Same (step (remove [-7,12] first)) (beforeCut (-2) 7 l r (away l r)) := by
    cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | 2 | _+3 => rfl
  exact (((h.remove [-7,12]).step.trans j).remove [-2,7]).trans
    (strip (-2) 7 l r (away l r) rfl rfl)

theorem inwardExact (l r : Bool) : Same (inward (away l r)) (home l r) := by
  let first : State := fun i => sites [-2,1,4,7] i || pairAt (-3) 8 l r i
  have h : Same (step (light [-1,0,5,6] (away l r))) first := by
    cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
      match n with | 0 | 1 | _+2 => rfl
  have j : Same (step (remove [1,4] first)) (beforeCut (-4) 9 l r (home l r)) := by
    cases l <;> cases r <;> exact checked rfl (fun _ => rfl)
  exact (((h.remove [1,4]).step.trans j).remove [-4,9]).trans
    (strip (-4) 9 l r (home l r) rfl rfl)

private theorem lightSame {s t : State} (h : Same s t) (xs : List Int) :
    Same (light xs s) (light xs t) := fun i => congrArg (fun b => sites xs i || b) (h i)

theorem outwardSame {s t : State} (h : Same s t) : Same (outward s) (outward t) :=
  (((lightSame h [-6,-5,10,11]).step.remove [-7,12]).step.remove [-2,7])

theorem inwardSame {s t : State} (h : Same s t) : Same (inward s) (inward t) :=
  (((lightSame h [-1,0,5,6]).step.remove [1,4]).step.remove [-4,9])

def rounds (s : State) : Nat → State
  | 0 => s
  | n+1 => inward (outward (rounds s n))

/-- The same schedule works for all four inputs and all finite round counts. -/
theorem roundTrip (l r : Bool) (n : Nat) :
    Same (rounds (home l r) n) (home l r) ∧
    Same (outward (rounds (home l r) n)) (away l r) := by
  have back : Same (rounds (home l r) n) (home l r) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      exact (inwardSame ((outwardSame ih).trans (outwardExact l r))).trans (inwardExact l r)
  exact ⟨back, (outwardSame back).trans (outwardExact l r)⟩

/-- Without the next scheduled write, both resting configurations go dark. -/
theorem unsupported (l r : Bool) :
    Same (evolve (home l r) 1) (sites []) ∧ Same (evolve (away l r) 1) (sites []) := by
  change Same (step (home l r)) _ ∧ Same (step (away l r)) _
  constructor <;> cases l <;> cases r <;> refine checked rfl ?_ <;> intro n <;>
    match n with | 0 | 1 | _+2 => rfl

#print axioms outwardExact
#print axioms inwardExact
#print axioms roundTrip
#print axioms unsupported

end LastTrace
