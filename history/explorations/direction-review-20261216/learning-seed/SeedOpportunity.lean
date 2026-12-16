import SeedCapacity

/-!
Can a question which is informative now be followed by another, under
*either* answer? Experiments consume the state on which they are performed.

From a current history s, a trial puts the process into one of two reachable
conditions x and y with the same present reading. A common finite experiment
w distinguishes them. The process continues at the actual endpoint. There
is no reset during this phase. The two alternatives may be selected afresh.
-/
namespace Seed

variable {A O : Type} {s t x y z : List A} {f : List A → O} {n k : Nat}

/-- Reachable up to behaviour. No physical return to an identical carrier. -/
def Reach (f : List A → O) (s t : List A) : Prop := ∃ w, Same f (s ++ w) t

theorem Reach.via (f : List A → O) (s w : List A) : Reach f s (s ++ w) :=
  ⟨w, Same.refl f _⟩

theorem Same.reach (h : Same f s t) : Reach f s t := by
  refine ⟨[], ?_⟩
  rw [appNil]
  exact h

theorem Reach.refl (f : List A → O) (s : List A) : Reach f s s := (Same.refl f s).reach

theorem Reach.trans (h : Reach f x y) (q : Reach f y z) : Reach f x z := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,a⟩ := q
  refine ⟨u ++ v, ?_⟩
  rw [← assoc]
  exact (e.after v).trans a

theorem Reach.follow (h : Reach f x y) (u : List A) : Reach f x (y ++ u) :=
  h.trans (.via f y u)

/-- Count only behaviours still accessible here. -/
def Within (f : List A → O) (s : List A) (n : Nat) : Prop :=
  ∀ l : List (List A), (∀ t, t ∈ l → Reach f s t) →
    l.Pairwise (fun p q => ¬ Same f p q) → l.length ≤ n

theorem Cap.within (cap : Cap f n) (s : List A) : Within f s n :=
  fun l _ d => cap l d

theorem Within.positive (w : Within f s n) : 1 ≤ n := by
  refine w [s] ?_ (.cons (fun _ m => by cases m) .nil)
  intro v m
  rcases memCons.mp m with rfl | t
  · exact Reach.refl f _
  · cases t

/-- Losing every route back costs at least one available behaviour. -/
theorem Within.shrink (w : Within f s (n+1)) (forward : Reach f s t)
    (lost : ¬ Reach f t s) : Within f t n := by
  intro l mem dist
  apply Nat.le_of_succ_le_succ
  refine w (s :: l) ?_ (.cons ?_ dist)
  · intro u m
    rcases memCons.mp m with rfl | m'
    · exact Reach.refl f _
    · exact forward.trans (mem u m')
  · intro u m e
    exact lost ((mem u m).trans e.symm.reach)

/-- Both beginnings are possible. The current reading is insufficient. -/
structure Trial (f : List A → O) (s x y u : List A) : Prop where
  left : Reach f s x
  right : Reach f s y
  hidden : f x = f y
  apart : f (x ++ u) ≠ f (y ++ u)

/-- Favourable paths alone do not suffice. The two subtrees may differ, and
the witness for one horizon need not extend the witness for another. -/
def Can (f : List A → O) (s : List A) : Nat → Prop
  | 0 => True
  | n+1 => ∃ x y u, Trial f s x y u ∧ Can f (x ++ u) n ∧ Can f (y ++ u) n

/-- A one-action test with routes from either endpoint to the other start. -/
structure Returns (f : List A → O) (s x y : List A) (a : A) : Prop
    extends Trial f s x y [a] where
  across : Reach f (x ++ [a]) y
  back : Reach f (y ++ [a]) x

def Opportunity (f : List A → O) (s : List A) :=
  ∃ x y a, Returns f s x y a

theorem Opportunity.before (h : Opportunity f t) (p : Reach f s t) :
    Opportunity f s := by
  obtain ⟨x,y,a,m⟩ := h
  exact ⟨x,y,a,⟨⟨p.trans m.left, p.trans m.right, m.hidden, m.apart⟩,m.across,m.back⟩⟩

theorem Returns.both {a : A} (q : Returns f s x y a) :
    Opportunity f (x ++ [a]) ∧ Opportunity f (y ++ [a]) := by
  have l := (q.across.follow [a]).trans q.back
  have r := (q.back.follow [a]).trans q.across
  exact ⟨⟨x,y,a,⟨⟨l,q.across,q.hidden,q.apart⟩,q.across,q.back⟩⟩,
         ⟨x,y,a,⟨⟨q.back,r,q.hidden,q.apart⟩,q.across,q.back⟩⟩⟩

theorem Opportunity.all (h : Opportunity f s) (n : Nat) : Can f s n := by
  induction n generalizing s with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨x,y,a,m⟩ := h
    exact ⟨x,y,[a],m.toTrial, ih m.both.1, ih m.both.2⟩

variable [DecidableEq O]

/-- If a long test allows both outcomes to return, stop at the *first*
disagreement. The two prefixes just before it give new hidden starts. -/
theorem Trial.first {u : List A} (q : Trial f s x y u)
    (l : Reach f (x ++ u) s) (r : Reach f (y ++ u) s) : Opportunity f s := by
  induction u generalizing x y with
  | nil =>
    have ne := q.apart
    rw [appNil, appNil] at ne
    exact False.elim (ne q.hidden)
  | cons a u ih =>
    have xl : Reach f ((x ++ [a]) ++ u) s := by rw [assoc]; exact l
    have yr : Reach f ((y ++ [a]) ++ u) s := by rw [assoc]; exact r
    by_cases eq : f (x ++ [a]) = f (y ++ [a])
    · refine ih ⟨q.left.follow [a], q.right.follow [a], eq, ?_⟩ xl yr
      rw [assoc, assoc]
      exact q.apart
    · exact ⟨x,y,a,⟨⟨q.left,q.right,q.hidden,eq⟩,
        (.trans (.via f _ u) (xl.trans q.right)), (.trans (.via f _ u) (yr.trans q.left))⟩⟩

theorem Reach.short (abc : Alphabet A) (cap : Cap f (k+1)) (h : Reach f s t) :
    ∃ w, w.length ≤ k ∧ Same f (s ++ w) t := by
  obtain ⟨v,e⟩ := h
  obtain ⟨w,b,q⟩ := reaches abc (cap.after s) v
  exact ⟨w,b,((fromSame f s v w).mp q).symm.trans e⟩

/-- An executable test for whether a return path exists. -/
def route (abc : Alphabet A) (k : Nat) (f : List A → O) (s t : List A) :=
  search (fun w => Agree abc f k (s ++ w) t) (words abc k)

theorem routeIff (abc : Alphabet A) (cap : Cap f (k+1)) (s t : List A) :
    (route abc k f s t).isSome = true ↔ Reach f s t := by
  cases e : route abc k f s t with
  | some w => exact ⟨fun _ => ⟨w,(exactTests cap).mp (found e).2⟩,fun _ => rfl⟩
  | none =>
    refine ⟨fun h => (by cases h), ?_⟩
    intro h
    obtain ⟨w,b,q⟩ := h.short abc cap
    exact False.elim (missed e _ ((listed abc k _).mpr b) (q.agree abc k))

/-- Two distinct same-reading starts plus a different reading at one end. -/
theorem Trial.three {u : List A} (q : Trial f s x y u) (bound : Within f s n) : 3 ≤ n := by
  have count {z : List A} (rz : Reach f s z) (ne : f z ≠ f x) : 3 ≤ n := by
    refine bound [z,x,y] ?_ (.cons ?_ (.cons ?_ (.cons (fun _ m => by cases m) .nil)))
    · intro p m
      rcases memCons.mp m with rfl | t
      · exact rz
      rcases memCons.mp t with rfl | t'
      · exact q.left
      rcases memCons.mp t' with rfl | impossible
      · exact q.right
      · cases impossible
    · intro p m e
      rcases memCons.mp m with rfl | t
      · exact ne e.now
      rcases memCons.mp t with rfl | impossible
      · exact ne (e.now.trans q.hidden.symm)
      · cases impossible
    · intro p m e
      rcases memCons.mp m with rfl | impossible
      · exact q.apart (e u)
      · cases impossible
  by_cases same : f (x ++ u) = f x
  · exact count (q.right.follow u) (fun e => q.apart (same.trans e.symm))
  · exact count (q.left.follow u) same

/-- The nontrivial direction. Either a branch loses a behaviour permanently
or both branches can get back. In the latter case the first split suffices. -/
theorem extracts (abc : Alphabet A) (cap : Cap f (k+1))
    (size : Within f s (n+2)) (tree : Can f s (n+1)) : Opportunity f s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨_,_,_,q,_,_⟩ := tree
    exact False.elim (Nat.not_succ_le_self _ (q.three size))
  | succ n ih =>
    obtain ⟨x,y,u,q,l,r⟩ := tree
    by_cases hl : (route abc k f (x ++ u) s).isSome = true
    · by_cases hr : (route abc k f (y ++ u) s).isSome = true
      · exact q.first ((routeIff abc cap _ _).mp hl) ((routeIff abc cap _ _).mp hr)
      · have p := q.right.follow u
        exact (ih (size.shrink p (fun h => hr ((routeIff abc cap _ _).mpr h))) r).before p
    · have p := q.left.follow u
      exact (ih (size.shrink p (fun h => hl ((routeIff abc cap _ _).mpr h))) l).before p

def horizon : Nat → Nat
  | 0 => 1
  | k+1 => k+1

theorem enoughRounds (abc : Alphabet A) (cap : Cap f (k+1)) (s : List A)
    (tree : Can f s (horizon k)) : Opportunity f s := by
  cases k with
  | zero => exact extracts abc cap ((cap.larger (Nat.le_succ _)).within s) tree
  | succ k => exact extracts abc cap (cap.within s) tree

/-- A single finite horizon decides arbitrarily many successive trials.
No optimality of this horizon is assumed. -/
theorem threshold (abc : Alphabet A) (cap : Cap f (k+1)) (s : List A) :
    (Can f s (horizon k) ↔ Opportunity f s) ∧
    (Opportunity f s ↔ ∀ n, Can f s n) :=
  ⟨⟨enoughRounds abc cap s, fun h => h.all _⟩,
   ⟨fun h => h.all, fun h => enoughRounds abc cap s (h _)⟩⟩

end Seed
