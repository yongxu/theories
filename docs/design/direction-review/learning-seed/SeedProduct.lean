import SeedWiring

/-!
When do all private distinctions become public? The single-clock example
is one way of meeting a general reachability and observability criterion.
-/
namespace Seed

variable {X Y A O : Type} {f : List A → O} {k : Nat}

private theorem togetherNe {l r : List X} (a : l.Pairwise (· ≠ ·)) (b : r.Pairwise (· ≠ ·))
    (h : ∀ x, x ∈ l → ∀ y, y ∈ r → x ≠ y) : (l ++ r).Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact b
  | cons x l ih =>
    obtain ⟨ne,d⟩ := List.pairwise_cons.mp a
    refine .cons ?_ (ih d (fun _ m => h _ (.tail _ m)))
    intro y m
    rcases memApp.mp m with t | t
    · exact ne y t
    · exact h x (.head _) y t

private theorem pairsNe {l r : List X} (a : l.Pairwise (· ≠ ·)) (b : r.Pairwise (· ≠ ·)) :
    (pairs l r).Pairwise (· ≠ ·) := by
  have row (x : X) : (r.map fun y => (x,y)).Pairwise (· ≠ ·) := by
    induction r with
    | nil => exact .nil
    | cons z r ih =>
      obtain ⟨ne,d⟩ := List.pairwise_cons.mp b
      refine .cons ?_ (ih d)
      intro t m e
      obtain ⟨y,my,rfl⟩ := memMap.mp m
      exact ne y my (congrArg Prod.snd e)
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨ne,d⟩ := List.pairwise_cons.mp a
    refine togetherNe (row x) (ih d) ?_
    intro left ml right mr e
    obtain ⟨_,_,rfl⟩ := memMap.mp ml
    obtain ⟨y,my,m⟩ := memFlat.mp mr
    obtain ⟨_,_,rfl⟩ := memMap.mp m
    exact ne y my (congrArg Prod.fst e)

private theorem ontoCount {pool : List Y} {l : List X} {key : X → Y}
    (apart : pool.Pairwise (· ≠ ·)) (all : ∀ y, y ∈ pool → ∃ x, x ∈ l ∧ key x = y) :
    pool.length ≤ l.length := by
  induction pool generalizing l with
  | nil => exact Nat.zero_le _
  | cons a pool ih =>
    obtain ⟨ne,d⟩ := List.pairwise_cons.mp apart
    obtain ⟨x,m,e⟩ := all a (.head _)
    obtain ⟨rest,size,cover⟩ := removeOne m
    rw [← size]
    refine Nat.succ_le_succ (ih d ?_)
    intro y my
    obtain ⟨z,mz,q⟩ := all y (.tail _ my)
    exact ⟨z,cover _ mz (fun same =>
      ne _ my (e.symm.trans ((congrArg key same).trans q))),q⟩

private theorem ontoIff [DecidableEq Y] {key : X → Y} {l : List X} {pool : List Y}
    (distinct : l.Pairwise (fun a b => key a ≠ key b)) (unique : pool.Pairwise (· ≠ ·))
    (mem : ∀ x, key x ∈ pool) :
    l.length = pool.length ↔ ∀ y, y ∈ pool → ∃ x, x ∈ l ∧ key x = y := by
  constructor
  · intro eq y m
    by_cases h : ∃ x, x ∈ l ∧ key x = y
    · exact h
    obtain ⟨rest,size,inc⟩ := removeOne m
    have bound := countBy key rest
      (fun x mx => inc _ (mem x) (fun e => h ⟨x,mx,e.symm⟩)) distinct
    rw [eq,← size] at bound
    exact False.elim (Nat.not_succ_le_self _ bound)
  · intro h
    exact Nat.le_antisymm (countBy key _ (fun x _ => mem x) distinct) (ontoCount unique h)

/-- Both private histories are produced by the *same* public history. -/
def Wiring.independent (w : Wiring A O) (f : List A → O) :=
  ∀ x y, ∃ t, Same f (w.state f t).1 x ∧ Same f (w.state f t).2 y

/-- Whenever the two parts can be told apart, some public continuation
must be able to tell the joint histories apart. -/
def Wiring.faithful (w : Wiring A O) (f : List A → O) :=
  ∀ s t, Same (w.join f) s t →
    Same f (w.state f s).1 (w.state f t).1 ∧ Same f (w.state f s).2 (w.state f t).2

/-- Equality in the product bound iff both independent preparation and public
distinguishability hold. The given k need not be the least bound. -/
theorem Wiring.fullIff [DecidableEq A] [DecidableEq O] (w : Wiring A O)
    (abc : Alphabet A) (cap : Cap f (k+1)) :
    index abc (squareBound k) (w.join f) = index abc k f * index abc k f ↔
      w.independent f ∧ w.faithful f := by
  let base := basis abc k f
  let group := basis abc (squareBound k) (w.join f)
  let key := representative abc k f
  let code (t : List A) := (key (w.state f t).1, key (w.state f t).2)
  have entry (x : List A) : key x ∈ base ∧ Same f x (key x) := represents abc cap x
  have equal {x y : List A} : key x = key y ↔ Same f x y := by
    constructor
    · intro e
      have q := (entry x).2
      rw [e] at q
      exact q.trans (entry y).2.symm
    · intro h
      exact basisUnique (entry x).1 (entry y).1 ((entry x).2.symm.trans (h.trans (entry y).2))
  have sound {x y} (e : code x = code y) : Same (w.join f) x y :=
    w.respects _ _ (equal.mp (congrArg Prod.fst e)) (equal.mp (congrArg Prod.snd e))
  have mem (x) : code x ∈ pairs base base :=
    memFlat.mpr ⟨_,(entry _).1,memMap.mpr ⟨_,(entry _).1,rfl⟩⟩
  have apart : group.Pairwise (fun x y => code x ≠ code y) :=
    (basisApart _ _ _).imp (fun ne e => ne ((sound e).agree _ _))
  have ne : base.Pairwise (· ≠ ·) :=
    (basisApart _ _ _).imp (fun h eq => h (fun u _ => congrArg (fun p => f (p ++ u)) eq))
  change group.length = base.length * base.length ↔ _
  rw [← pairSize]
  refine (ontoIff apart (pairsNe ne ne) mem).trans ?_
  constructor
  · intro covers
    constructor
    · intro x y
      obtain ⟨t,_,e⟩ := covers (key x,key y)
        (memFlat.mpr ⟨_,(entry x).1,memMap.mpr ⟨_,(entry y).1,rfl⟩⟩)
      exact ⟨t,equal.mp (congrArg Prod.fst e),equal.mp (congrArg Prod.snd e)⟩
    · intro s t h
      obtain ⟨p,mp,ep⟩ := covers _ (mem s)
      obtain ⟨q,mq,eq⟩ := covers _ (mem t)
      have same := basisUnique mp mq ((sound ep).trans (h.trans (sound eq).symm))
      have e := ep.symm.trans ((congrArg code same).trans eq)
      exact ⟨equal.mp (congrArg Prod.fst e),equal.mp (congrArg Prod.snd e)⟩
  · rintro ⟨all,see⟩ p m
    obtain ⟨x,mx,b⟩ := memFlat.mp m
    obtain ⟨y,my,rfl⟩ := memMap.mp b
    obtain ⟨t,left,right⟩ := all x y
    let cap' := w.bound abc cap
    obtain ⟨u,mu,same⟩ : ∃ u, u ∈ group ∧ Same (w.join f) t u :=
      ⟨_,represents abc cap' t⟩
    obtain ⟨l,r⟩ := see u t same.symm
    exact ⟨u,mu,Prod.ext
      (basisUnique (entry _).1 mx ((entry _).2.symm.trans (l.trans left)))
      (basisUnique (entry _).1 my ((entry _).2.symm.trans (r.trans right)))⟩

end Seed
