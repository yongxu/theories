import SeedHandoff

/-!
One causal run, not a separate choice of strategy at each finite horizon.
A change of alphabet enumeration is allowed at every step. The private side
is used to run the world. It is never passed to the recipient as an input.
-/
namespace Seed

variable {A O : Type} [DecidableEq A] [DecidableEq O] {k : Nat} {f : List A → O}
  {s : List A} {b : Book A O}

abbrev Situation (A O : Type) := List A × Book A O

def deliver (f : List A → O) (k : Nat) (abc : Alphabet A) (side : Bool)
    (t : Situation A O) : Option (Situation A O) :=
  match t.2.propose abc k with
  | none => none
  | some o =>
    let now := nextHistory t.1 o side
    match t.2.receive abc k o (f now) with
    | none => none
    | some (_,c) => some (now,c)

private theorem delivered {abc : Alphabet A} {o : Offer A} {i : Bool} {d : Book A O}
    (q : b.propose abc k = some o)
    (r : b.receive abc k o (f (nextHistory s o i)) = some (i,d)) :
    deliver f k abc i (s,b) = some (nextHistory s o i,d) := by
  unfold deliver
  rw [q]
  dsimp only
  rw [r]

def stream (f : List A → O) (k : Nat) (start : Situation A O)
    (readers : Nat → Alphabet A) (outcomes : Nat → Bool) : Nat → Option (Situation A O)
  | 0 => some start
  | n+1 => (stream f k start readers outcomes n).bind
      (deliver f k (readers n) (outcomes n))

private theorem current (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (live : Opportunity f s) (readers : Nat → Alphabet A) (outcomes : Nat → Bool) (n : Nat) :
    ∃ p c, stream f k (s,b) readers outcomes n = some (p,c) ∧
      Fits k (fromWord f p) c ∧ Opportunity f p := by
  induction n with
  | zero => exact ⟨s,b,rfl,fit,live⟩
  | succ n ih =>
    obtain ⟨p,c,e,a,z⟩ := ih
    cases q : c.propose (readers n) k with
    | none =>
      have yes := (proposalExact (readers n) cap a).mpr z
      rw [q] at yes
      cases yes
    | some o =>
      obtain ⟨d,r,g,u⟩ := oneReading cap a q (outcomes n)
      refine ⟨nextHistory p o (outcomes n),d,?_,g,u⟩
      rw [stream,e]
      exact delivered q r

/-- For *each entire infinite stream* of choices the same run continues at
every index. At every handoff the fresh bit is correctly identified and the
new book is exact on all future words, including unrecorded ones. -/
theorem ongoing (cap : Cap f (k+1)) (fit : Fits k (fromWord f s) b)
    (live : Opportunity f s) (readers : Nat → Alphabet A) (outcomes : Nat → Bool) (n : Nat) :
    let path := stream f k (s,b) readers outcomes
    let abc := readers n
    let i := outcomes n
    ∃ p c o d, path n = some (p,c) ∧ c.propose abc k = some o ∧
      f (p ++ o.left) = f (p ++ o.right) ∧
      f (nextHistory p o false) ≠ f (nextHistory p o true) ∧
      c.receive abc k o (f (nextHistory p o i)) = some (i,d) ∧
      path (n+1) = some (nextHistory p o i,d) ∧
      (∀ w, d.predict (readers (n+1)) k w = f (nextHistory p o i ++ w)) ∧
      Opportunity f (nextHistory p o i) := by
  obtain ⟨p,c,e,a,z⟩ := current cap fit live readers outcomes n
  cases q : c.propose (readers n) k with
  | none =>
    have yes := (proposalExact (readers n) cap a).mpr z
    rw [q] at yes
    cases yes
  | some o =>
    obtain ⟨d,r,g,u⟩ := oneReading cap a q (outcomes n)
    have t := proposed cap a q
    refine ⟨p,c,o,d,e,q,t.hidden,t.apart,r,?_,startRead _ cap g,u⟩
    rw [stream,e]
    exact delivered q r

end Seed
