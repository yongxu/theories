import EncounterRenewal

/-!
# A visitor with no start flag

Order is local to a visit: false denotes the incoming line, true the other.
The first hit of the incoming line is mandatory. Both lines advance.
The visitor has no absolute source names, clock or state from earlier visits.
Only during the visit can it retain the order and previous observations.
-/

namespace EncounterStart

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal

abbrev Window := Bool × Bool × Bool × Bool
abbrev Pair := State × State

def side (x : Pair) (b : Bool) := if b then x.2 else x.1
def eyes (x : Pair) := (central x.1, central x.2)
def turn (x : Pair) (l r : Bool) : Pair := (move x.1 l, move x.2 r)
def put (x : Pair) (b : Bool) (i : Int) : Pair :=
  if b then (x.1, addAt x.2 i) else (addAt x.1 i, x.2)

structure Result where
  state : Pair
  /-- Is the incoming line the reference at handoff? -/
  here : Bool
  /-- One entry per attempted write, including writes to an already lit site. -/
  bill : List Bool

inductive Plan where
  | done (here : Bool)
  | look (next : Window × Window → Plan)
  | advance (l r : Bool) (next : Plan)
  | light (b : Bool) (i : Int) (next : Plan)

def run : Plan → Pair → Result
  | .done here, x => ⟨x,here,[]⟩
  | .look f, x => run (f (eyes x)) x
  | .advance l r k, x => run k (turn x l r)
  | .light b i k, x =>
    let z := run k (put x b i)
    { z with bill := b :: z.bill }

def dark (v : Window) := !(v.2.2.1 || v.2.2.2)
def lamp (v : Window) : Int :=
  if dark v then (if v.2.1 then 1 else 2) else (if v.2.1 then 4 else 3)

/-- A single finite decision tree, used unchanged on the first and every
later visit. A bright first answer triggers one question to the other line. -/
def policy (full : Bool) : Plan := .look fun v =>
  if dark v.1 then .light false (lamp v.1) (.done true)
  else .advance false true (.look fun w =>
    if dark w.2 then .light false (lamp w.1)
      (if full then .light true (lamp w.2) (.done false) else .done false)
    else .light true (lamp w.2) (.done true))

abbrev visitor := policy true

def Fits (m : Bool) (s : State) := ∃ p, Same s (base m p)

def Leaves (here : Bool) (z : Result) :=
  z.here = here ∧ Fits here z.state.1 ∧ Fits (!here) z.state.2

/-- The three reachable inputs before the incoming hit are F/F, M/F, F/M. -/
def Initial (a b : Bool) (x : Pair) :=
  Fits a x.1 ∧ Fits b x.2 ∧ ¬ (a = true ∧ b = true)

/-- Only the reference can be left temporarily dark. This status is a
specification, never an extra input to the algorithm. -/
def shape (due m : Bool) := if due && m then twice else base m

def Condition (a b due : Bool) (x : Pair) :=
  (∃ p, Same x.1 (shape due a p)) ∧ (∃ q, Same x.2 (shape due b q)) ∧
  ¬ (a = true ∧ b = true)

theorem post {s : State} {due m p : Bool} (h : Same s (shape due m p)) :
    Same (hit s) (used m (!p)) := by
  apply (h.remove [1,2]).step.trans
  cases due <;> cases m
  · exact (strikes p).1
  · exact (strikes p).2.1
  · exact (strikes p).1
  · exact (strikes p).2.2

theorem idle {s : State} {due m p : Bool} (h : Same s (shape due m p)) :
    Same (step s) (shape due m (!p)) := by
  apply h.step.trans
  cases due <;> cases m
  · exact (cycles p).1
  · exact (cycles p).2.1
  · exact (cycles p).1
  · exact (cycles p).2.2

private theorem fixed {s : State} {m p : Bool} (h : Same s (used m p)) :
    Fits m (addAt s (lamp (central s))) :=
  ⟨p, ((oneWrite h).2.2 _).mpr rfl⟩

theorem unfoldVisit (full : Bool) (x : Pair) :
    run (policy full) (turn x true false) =
      let a := hit x.1
      let b := step x.2
      let c := step a
      let d := hit b
      if dark (central a) then ⟨(renew a,b),true,[false]⟩
      else if dark (central d) then
        ⟨(renew c,if full then renew d else d),false,if full then [false,true] else [false]⟩
      else ⟨(c,renew d),true,[true]⟩ := by
  let a := hit x.1
  let b := step x.2
  let y := (a,b)
  dsimp only
  rw [policy,run]
  change run (if dark (central (hit x.1)) then _ else _) y = _
  cases dark (central (hit x.1))
  · rw [if_neg Bool.false_ne_true,run,run]
    change run (if dark (central (hit (step x.2))) then _ else _) (turn y false true) = _
    cases dark (central (hit (step x.2))) <;> cases full <;> rfl
  · rfl

/-- A visit begins with exactly one main contact. Neither a check on the
other line nor a write counts as a new visit. The budget can change at
every handoff. Darkness remains exactly on an unpaid, non-incoming reference. -/
theorem manage (full : Bool) {a b due : Bool} {x : Pair} (ok : Condition a b due x) :
    let z := run (policy full) (turn x true false)
    z.here = (!b) ∧ Condition (!b) b (b && !full) z.state ∧
      z.bill = (if a then [false] else if b then
        (if full then [false,true] else [false]) else [true]) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩,valid⟩ := ok
  have first := post hp
  have other := idle hq
  have see : dark (central (hit x.1)) = a := (oneWrite first).1
  dsimp only
  rw [unfoldVisit]
  dsimp only
  rw [see]
  cases a
  · have wait : Same (step (hit x.1)) (once (!(!p))) :=
      first.step.trans (cycles _).2.1
    have second := post other
    have see' : dark (central (hit (step x.2))) = b := (oneWrite second).1
    rw [see']
    cases b
    · exact ⟨rfl,⟨⟨_,wait⟩,fixed second,fun h => Bool.noConfusion h.2⟩,rfl⟩
    · have own := fixed (m := false) (p := !(!p)) wait
      cases full
      · exact ⟨rfl,⟨own,⟨_,second⟩,fun h => Bool.noConfusion h.1⟩,rfl⟩
      · exact ⟨rfl,⟨own,fixed second,fun h => Bool.noConfusion h.1⟩,rfl⟩
  · cases b
    · cases due <;> exact ⟨rfl,⟨fixed first,⟨_,other⟩,fun h => Bool.noConfusion h.2⟩,rfl⟩
    · exact False.elim (valid ⟨rfl,rfl⟩)

theorem startAndKeep {a b : Bool} {x : Pair} (ok : Initial a b x) :
    let z := run visitor (turn x true false)
    Leaves (!b) z ∧ z.bill =
      (if a then [false] else if b then [false,true] else [true]) := by
  obtain ⟨r,⟨h,k,_⟩,cost⟩ := manage true (due := false) (a := a) (b := b) (x := x) ok
  cases b <;> exact ⟨⟨r,h,k⟩,cost⟩

#print axioms unfoldVisit
#print axioms manage
#print axioms startAndKeep

end EncounterStart
