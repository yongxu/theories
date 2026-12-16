import SeedOffer

/-!
One inherited book plus one fresh reading, after a hidden branch. The learner
can derive its successor's book without making additional real queries.
The step that revealed the answer changes the world handed on.
-/
namespace Seed

variable {A O : Type} [DecidableEq A] [DecidableEq O]
    {s : List A} {f : List A → O} {k : Nat} {o : Offer A}
    {abc : Alphabet A} {b : Book A O}

/-- Simulate a new record from a changed start. No source argument. -/
def Book.shift (b : Book A O) (abc : Alphabet A) (k : Nat) (p : List A) : Book A O :=
  record abc k (fun w => b.predict abc k (p ++ w))

/-- An observation inconsistent with both predictions is refused. This cannot
catch unmodelled changes that happen to mimic one of the predicted readings. -/
def Book.receive (b : Book A O) (abc : Alphabet A) (k : Nat) (o : Offer A) (obs : O) :
    Option (Bool × Book A O) :=
  if obs = b.predict abc k (o.finish false) then some (false, b.shift abc k (o.finish false))
  else if obs = b.predict abc k (o.finish true) then some (true, b.shift abc k (o.finish true))
  else none

/-- The actual environment, not an argument passed to the receiver. -/
def nextHistory (s : List A) (o : Offer A) (side : Bool) :=
  s ++ o.begin side ++ [o.button]

theorem shiftFits (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (p : List A) : Fits k (fromWord f (s ++ p)) (b.shift abc k p) := by
  intro w small
  have r := recorded abc k (fun u => b.predict abc k (p ++ u)) w small
  refine r.trans ?_
  change b.predict abc k (p ++ w) = f (s ++ p ++ w)
  rw [assoc]
  exact startRead abc cap fit _

theorem oneReading (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (e : b.propose abc k = some o) (side : Bool) :
    ∃ b', b.receive abc k o (f (nextHistory s o side)) = some (side,b') ∧
      Fits k (fromWord f (nextHistory s o side)) b' ∧ Opportunity f (nextHistory s o side) := by
  have h := proposed cap fit e
  refine ⟨b.shift abc k (o.finish side), ?_, ?_, ?_⟩
  · unfold Book.receive nextHistory
    rw [finishRead abc cap fit, finishRead abc cap fit]
    cases side with
    | false => rw [if_pos rfl]
    | true =>
      have ne : f (s ++ o.begin true ++ [o.button]) ≠ f (s ++ o.begin false ++ [o.button]) :=
        Ne.symm h.apart
      rw [if_neg ne, if_pos rfl]
  · unfold nextHistory
    rw [assoc]
    exact shiftFits abc cap fit _
  · cases side with
    | false => exact h.both.1
    | true => exact h.both.2

/-- The old materials alone cannot fix even the first entry of the next
book jointly for the two possible outcomes. -/
theorem noFixedBook (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (e : b.propose abc k = some o) :
    ¬ ∃ c, ∀ side, Fits k (fromWord f (nextHistory s o side)) c := by
  rintro ⟨c,h⟩
  have atStart (i : Bool) : c.read [] = f (nextHistory s o i) := by
    have q := h i [] (Nat.zero_le _)
    unfold fromWord at q
    rw [appNil] at q
    exact q
  exact (proposed cap fit e).apart ((atStart false).symm.trans (atStart true))

/-- All generations use the same two total routines. Each may enumerate the
operations in its own order. Only the inherited data and the fresh answer
enter the receiver. The outcomes are universally, not existentially, chosen. -/
def Works (k : Nat) (f : List A → O) (s : List A) (b : Book A O) : Nat → Prop
  | 0 => Fits k (fromWord f s) b
  | n+1 => Fits k (fromWord f s) b ∧
      ∀ abc, ∃ o, b.propose abc k = some o ∧
        f (s ++ o.left) = f (s ++ o.right) ∧
        f (nextHistory s o false) ≠ f (nextHistory s o true) ∧
        ∀ i, ∃ c, b.receive abc k o (f (nextHistory s o i)) = some (i,c) ∧
          Works k f (nextHistory s o i) c n

theorem generations (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (live : Opportunity f s) (n : Nat) : Works k f s b n := by
  induction n generalizing s b with
  | zero => exact fit
  | succ n ih =>
    refine ⟨fit, ?_⟩
    intro abc
    cases e : b.propose abc k with
    | none =>
      have yes := (proposalExact abc cap fit).mpr live
      rw [e] at yes
      cases yes
    | some o =>
      have q := proposed cap fit e
      refine ⟨o,rfl,q.hidden,q.apart,?_⟩
      intro i
      obtain ⟨c,r,ok,new⟩ := oneReading cap fit e i
      exact ⟨c,r,ih ok new⟩

theorem actuallyCan (abc : Alphabet A) {n : Nat} (h : Works k f s b n) : Can f s n := by
  induction n generalizing s b with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨o,_,hidden,apart,result⟩ := h.2 abc
    obtain ⟨_,_,l⟩ := result false
    obtain ⟨_,_,r⟩ := result true
    exact ⟨s ++ o.left,s ++ o.right,[o.button],
      ⟨Reach.via _ _ _,Reach.via _ _ _,hidden,apart⟩,ih l,ih r⟩

/-- A finite test against *any* tree of real trials, even one designed with
full knowledge of the source, exactly characterizes the ability of the
fixed data-only algorithm to hand on indefinitely in this task. -/
theorem handoffIff (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b) :
    (∀ n, Works k f s b n) ↔ Can f s (horizon k) :=
  ⟨fun h => actuallyCan abc (h _),
   fun h => generations cap fit (enoughRounds abc cap s h)⟩

theorem learnThenPass (abc : Alphabet A) (cap : Cap f (k+1)) :
    (∀ n, Works k f [] (record abc k f) n) ↔ ∀ n, Can f [] n := by
  have fit : Fits k (fromWord f []) (record abc k f) := recorded abc k f
  exact (handoffIff abc cap fit).trans
    ((threshold abc cap []).1.trans (threshold abc cap []).2)

end Seed
