import SeedLearner

/-!
Two roles for one word. As a record it has a learned name. As a procedure
that may be used in a different past, it has a finite table. Tables compose
offline. Failure of substitution returns an actual pair of short contexts.
-/
namespace Seed

variable {A O : Type} {x y : List A} {f : List A → O}
  {abc : Alphabet A} {k : Nat} {b : Book A O}

def Reusable (f : List A → O) (x y : List A) : Prop :=
  ∀ p, Same f (p ++ x) (p ++ y)

/-- The representatives for each side come from the *same* learned world. -/
theorem shortContexts [DecidableEq O] (abc : Alphabet A) (cap : Cap f (k+1)) :
    Reusable f x y ↔
      ∀ p u, p.length ≤ k → u.length < k → f (p ++ x ++ u) = f (p ++ y ++ u) := by
  refine ⟨fun h p u _ _ => h p u, ?_⟩
  intro h w
  obtain ⟨p, bound, eq⟩ := reaches abc cap w
  have r : Agree abc f k (p ++ x) (p ++ y) :=
    fun u m => h p u bound ((tested abc k u).mp m)
  exact (eq.after x).trans (((exactTests cap).mp r).trans (eq.symm.after y))

def contexts (abc : Alphabet A) (k : Nat) : List (List A × List A) :=
  (words abc k).flatMap fun p => (tests abc k).map (fun u => (p, u))

theorem inContexts {p u : List A} :
    (p,u) ∈ contexts abc k ↔ p.length ≤ k ∧ u.length < k := by
  constructor
  · intro h
    obtain ⟨q,m,s⟩ := memFlat.mp h
    obtain ⟨v,t,e⟩ := memMap.mp s
    cases e
    exact ⟨(listed abc k _).mp m, (tested abc k _).mp t⟩
  · rintro ⟨bp,bu⟩
    exact memFlat.mpr ⟨p,(listed abc k p).mpr bp,
      memMap.mpr ⟨u,(tested abc k u).mpr bu,rfl⟩⟩

variable [DecidableEq A] [DecidableEq O]

def Book.objection (b : Book A O) (abc : Alphabet A) (k : Nat) (x y : List A) :=
  search (fun c => b.predict abc k (c.1 ++ x ++ c.2) ≠
    b.predict abc k (c.1 ++ y ++ c.2)) (contexts abc k)

theorem objectionSound (cap : Cap f (k+1)) (fit : Fits k f b) {p u : List A}
    (e : b.objection abc k x y = some (p,u)) :
    p.length ≤ k ∧ u.length < k ∧ f (p ++ x ++ u) ≠ f (p ++ y ++ u) := by
  obtain ⟨m,ne⟩ := found e
  obtain ⟨bp,bu⟩ := inContexts.mp m
  refine ⟨bp,bu,?_⟩
  rw [← predict abc cap fit, ← predict abc cap fit]
  exact ne

theorem objectionExact (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b) :
    b.objection abc k x y = none ↔ Reusable f x y := by
  constructor
  · intro e
    apply (shortContexts abc cap).mpr
    intro p u bp bu
    rw [← predict abc cap fit, ← predict abc cap fit]
    exact Decidable.of_not_not (missed e (p,u) (inContexts.mpr ⟨bp,bu⟩))
  · intro h
    cases e : b.objection abc k x y with
    | none => rfl
    | some c => exact False.elim ((objectionSound cap fit e).2.2 (h c.1 c.2))

/-- Encode procedures by values at all short starts. Repeated entries are OK. -/
abbrev Table (A : Type) := List (List A × List A)

def Book.compile (b : Book A O) (abc : Alphabet A) (k : Nat) (x : List A) : Table A :=
  (words abc k).map fun p => (p, b.name abc k (p ++ x))

def atName (t : Table A) (p : List A) : List A :=
  match search (fun r => r.1 = p) t with
  | some r => r.2
  | none => []

def compose (s t : Table A) : Table A := s.map fun r => (r.1, atName t r.2)

theorem atCompiled (b : Book A O) (abc : Alphabet A) (x : List A) (h : y.length ≤ k) :
    atName (b.compile abc k x) y = b.name abc k (y ++ x) := by
  unfold atName
  cases e : search (fun r : List A × List A => r.1 = y) (b.compile abc k x) with
  | none =>
    have m : (y, b.name abc k (y ++ x)) ∈ b.compile abc k x :=
      memMap.mpr ⟨y,(listed abc k _).mpr h,rfl⟩
    exact False.elim (missed e _ m rfl)
  | some row =>
    obtain ⟨m,eq⟩ := found e
    obtain ⟨p,_,a⟩ := memMap.mp m
    cases a
    change p = y at eq
    cases eq
    rfl

private theorem maps {X Y Z : Type} {l : List X} (a : X → Y) (b : Y → Z) (c : X → Z)
    (eq : ∀ x, x ∈ l → b (a x) = c x) : (l.map a).map b = l.map c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change b (a x) :: (l.map a).map b = c x :: l.map c
    rw [eq x (.head _), ih (fun y m => eq y (.tail _ m))]

theorem compileExact (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b) :
    b.compile abc k x = b.compile abc k y ↔ Reusable f x y := by
  constructor
  · intro e
    apply (shortContexts abc cap).mpr
    intro p u bp _
    have q := atCompiled b abc x bp
    rw [e, atCompiled b abc y bp] at q
    exact (names abc cap fit).mp q.symm u
  · intro h
    unfold Book.compile
    induction words abc k with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.map_cons, (names abc cap fit).mpr (h p), ih]

/-- Each table can be obtained independently. Neither source words nor a live
query to the book are needed to operate on the two resulting tables. -/
theorem offlineJoin (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (x y : List A) :
    compose (b.compile abc k x) (b.compile abc k y) = b.compile abc k (x ++ y) := by
  unfold compose Book.compile
  apply maps
  intro p _
  change (p, atName (b.compile abc k y) (b.name abc k (p ++ x))) =
    (p, b.name abc k (p ++ (x ++ y)))
  have q := nameSpec abc cap fit (p ++ x)
  rw [atCompiled b abc y q.1, (names abc cap fit).mpr (q.2.symm.after y), assoc]

end Seed
