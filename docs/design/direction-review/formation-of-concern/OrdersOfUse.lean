import WhenTied

/- Does the supplier remember the date of a take? An earlier wait and
    a take followed by a wait can leave different internal states.
    Demand only that future legal plans do not depend on that order.
    No claim about utility, planning or the reply on the present day. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates
open Inquiry

variable {X W : Type} [DecidableEq X] {t : Test W X} {s : W} {used : List X}
  {x : X} {d : Nat → Nat} {u : Option X → Nat}

def afterWaiting (t : Test W X) : W → Nat → W
  | s,0 => s
  | s,n+1 => afterWaiting t (t.advance s none) n

def interchangeable (t : Test W X) :=
  ∀ (s : W) (x : X) (stock : List X) (q : Plan X),
    legal t (t.advance (t.advance s none) (some x)) stock q ↔
    legal t (t.advance (t.advance s (some x)) none) stock q

theorem forgetsDate (commute : ∀ s (x : X),
    t.advance (t.advance s none) (some x) = t.advance (t.advance s (some x)) none) :
    interchangeable t := by
  intro s x _ _; rw [commute]

/-- Covers arbitrary effects of earlier use on both opening and closing
    future offers when the state consists of date and cumulative stock.
    The current date may itself have an arbitrary autonomous evolution. -/
def byStock (advance : W → W) (offer : W → List X → List X) :
    Test (W × List X) X where
  offer s := offer s.1 s.2
  advance s a := (advance s.1,a.toList ++ s.2)

theorem stockForgets (advance : W → W) (offer : W → List X → List X) :
    interchangeable (byStock advance offer) := forgetsDate fun _ _ => rfl

theorem waitPlan (t : Test W X) (s : W) (used : List X) (n : Nat) (p : Plan X) :
    legal t s used (List.replicate n none ++ p) ↔
      legal t (afterWaiting t s n) used p := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,legal_cons,afterWaiting]
    simpa [available] using ih (t.advance s none)

theorem waitsCommute (same : interchangeable t) (s : W) (x : X) (stock : List X)
    (p : Plan X) (n : Nat) :
    legal t (t.advance (afterWaiting t s n) (some x)) stock p ↔
      legal t (afterWaiting t (t.advance s (some x)) n) stock p := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [afterWaiting,ih,afterWaiting]
    rw [← waitPlan,← waitPlan _ (t.advance (t.advance s (some x)) none)]
    exact same s x _ _

omit [DecidableEq X] in
theorem shiftSlot (n : Nat) (x : X) (p : Plan X) :
    deleteAt x (List.replicate n none ++ some x::p) (List.replicate n none ++ none::p) := by
  induction n with
  | zero => exact .here _
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    exact .later _ ih

/-- x is the next item taken. It need not be available during the
    intervening idle dates. Moving it to the first slot is feasible if
    the supplier cannot use its date afterwards. -/
theorem canAdvance (same : interchangeable t) (n : Nat) (p : Plan X)
    (ok : legal t s used (none::(List.replicate n none ++ some x::p)))
    (here : x ∈ free used (t.offer s)) :
    legal t s used (some x::(List.replicate n none ++ none::p)) := by
  have eq : ∀ q : Plan X, none::(List.replicate n none ++ q) =
      List.replicate (n+1) none ++ q := by
    intro q; rw [List.replicate_succ,List.cons_append]
  rw [eq,waitPlan,legal_cons] at ok
  rw [legal_cons]
  refine ⟨fun _ he => (Option.some.inj he) ▸ here,?_⟩
  have move := (waitsCommute same s x (x::used) p (n+1)).mp ok.2
  rw [← waitPlan] at move
  rw [List.replicate_succ',List.append_assoc,List.singleton_append] at move
  exact move

theorem nextIsCostly (early : earlierBetter d) (same : interchangeable t) (n : Nat)
    (p : Plan X) (ok : legal t s used (none::(List.replicate n none ++ some x::p)))
    (here : x ∈ free used (t.offer s))
    (best : firstPlace d u t s used (none::(List.replicate n none ++ some x::p))) :
    u (some x) < u none := by
  obtain ⟨q,e,_,move⟩ := whatIsBlocked early ok here (shiftSlot n x p).present best
  obtain rfl := e.determined (shiftSlot n x p) (lawful (legal_cons.mp ok).2)
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨_,_,_,impossible⟩ := move h
  exact impossible.impossible (canAdvance same n p ok here)

theorem noLastTake (early : earlierBetter d) (same : interchangeable t) (n k : Nat)
    (ok : legal t s used (none::(List.replicate n none ++ some x::List.replicate k none)))
    (here : x ∈ free used (t.offer s)) :
    ¬∃ u, firstPlace d u t s used
      (none::(List.replicate n none ++ some x::List.replicate k none)) := by
  have drop : legal t s used
      (none::(List.replicate n none ++ none::List.replicate k none)) := by
    rw [legal_cons]
    refine ⟨by simp [available],?_⟩
    rw [waitPlan,legal_cons]
    exact ⟨by simp [available],idle ..⟩
  have edit := shiftSlot n x (List.replicate k none)
  exact twoTests early ok here edit.present edit drop (canAdvance same n _ ok here)

#print axioms stockForgets
#print axioms canAdvance
#print axioms nextIsCostly
#print axioms noLastTake
end OrbitAudit.Stock.Dates
