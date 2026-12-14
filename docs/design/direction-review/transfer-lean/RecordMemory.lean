import PatternClosure

/-!
# When one finite part of the record answers all future comparisons

A separate finite certificate for each conclusion does not suffice.
Here the retained comparisons must be a subset of those really recorded.
No new synthesized comparisons, restrictions on future questions,
closure under unions of goals or finite option universe are assumed.
-/
set_option autoImplicit false
namespace RecordMemory

open EvidenceClosure FiniteEvidence

universe u v w
variable {X : Type u} {G : Type v} {T : Type w}
  {ok : G → Prop} {get : X → G → Prop} {M : X → T → Prop}
  {E N : X → X → Prop}

def column (get : X → G → Prop) (g : G) (x : X) := get x g
def Realized (ok : G → Prop) (get : X → G → Prop) (p : X → Prop) :=
  ∃ g, ok g ∧ column get g = p

def Retains (ok : G → Prop) (get : X → G → Prop) :=
  ∀ E, ∃ es, Part es E ∧ Eligible ok get (Listed es) = Eligible ok get E

def Escapes (ok : G → Prop) (get : X → G → Prop) (q : {g // ok g} → Prop) :=
  ∃ p, q = fun g => column get g.val ≠ p

private theorem avoid (qs : List ({g // ok g} → Prop)) (h : ∀ q ∈ qs, Escapes ok get q) :
    ∃ ps : List (X → Prop), ∀ g : {g // ok g}, column get g.val ∉ ps → ∀ q ∈ qs, q g := by
  induction qs with
  | nil => exact ⟨[],fun _ _ _ m => nomatch m⟩
  | cons q qs ih =>
    obtain ⟨p,rfl⟩ := h q (.head _)
    obtain ⟨ps,use⟩ := ih fun _ m => h _ (.tail _ m)
    refine ⟨p :: ps,?_⟩
    intro g no q m
    cases m with
    | head => exact fun eq => no (List.mem_cons.mpr (.inl eq))
    | tail _ k => exact use g (fun mem => no (.tail _ mem)) q k

/-- Infinite variation supplies a limit pattern approximable even
after forbidding any finite list of patterns, including the limit. -/
theorem escaping (infinite : ¬ Intrinsic.FinitePred (Realized ok get)) :
    ∃ p : X → Prop, ∀ xs : List X, ∃ g, ok g ∧
      (∀ x ∈ xs, (get x g ↔ p x)) ∧ column get g ≠ p ∧
      column get g ≠ (fun _ => True) ∧ column get g ≠ (fun _ => False) := by
  have good : FiniteCharacter.Admits FiniteCharacter.Realizable (Escapes ok get) := by
    intro qs h
    obtain ⟨ps,use⟩ := avoid qs h
    apply Classical.byContradiction
    intro none
    apply infinite
    refine ⟨ps,?_⟩
    rintro p ⟨g,v,rfl⟩
    exact Classical.byContradiction fun miss => none ⟨⟨g,v⟩,use _ miss⟩
  obtain ⟨p,yes⟩ := FiniteCharacter.limit good (fun x g => get x g.val)
  let skip := fun s (g : {g // ok g}) => column get g.val ≠ s
  have membership : ∀ q ∈ [skip p,skip (fun _ => True),skip (fun _ => False)], Escapes ok get q := by
    intro q m
    simp at m
    rcases m with rfl | rfl | rfl
    all_goals exact ⟨_,rfl⟩
  refine ⟨p,?_⟩
  intro xs
  obtain ⟨g,free,same⟩ := yes _ membership xs
  exact ⟨g.val,g.property,same,free _ (.head _),free _ (.tail _ (.head _)),
    free _ (.tail _ (.tail _ (.head _)))⟩

/-- In the obstructing record every option satisfying p ties every
other such option. The remaining options also tie, and the first group
beats the second. Only positive observations are needed. -/
theorem necessary (kept : Retains ok get) : Intrinsic.FinitePred (Realized ok get) := by
  apply Classical.byContradiction
  intro infinite
  obtain ⟨p,near⟩ := escaping infinite
  let E := fun x y => p y → p x
  obtain ⟨es,part,sufficient⟩ := kept E
  obtain ⟨g,valid,eq,other,notTop,notBot⟩ := near (PatternClosure.ends es)
  have good : Eligible ok get (Listed es) g := by
    refine ⟨valid,?_⟩
    intro a b h hit
    obtain ⟨ma,mb⟩ := PatternClosure.within es a b h
    exact (eq a ma).mpr (part _ _ h ((eq b mb).mp hit))
  rw [sufficient] at good
  apply other
  funext x
  apply propext
  constructor
  · intro gx
    apply Classical.byContradiction
    intro nx
    apply notTop
    funext y
    exact propext ⟨fun _ => trivial,fun _ => good.2 y x (fun px => (nx px).elim) gx⟩
  · intro px
    apply Classical.byContradiction
    intro nx
    apply notBot
    funext y
    exact propext ⟨fun gy => nx (good.2 x y (fun _ => px) gy),fun h => h.elim⟩

/-- At most one actual positive observation per excluded pattern. -/
theorem select (ps : List (X → Prop)) (E : X → X → Prop) :
    ∃ es : List (X × X), es.length ≤ ps.length ∧ Part es E ∧ ∀ p ∈ ps,
      (∀ a b, Listed es a b → p b → p a) → ∀ a b, E a b → p b → p a := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl 0,(fun _ _ m => nomatch m),fun _ m => nomatch m⟩
  | cons p ps ih =>
    obtain ⟨es,len,part,use⟩ := ih
    by_cases h : ∃ a b, E a b ∧ p b ∧ ¬ p a
    · obtain ⟨a,b,e,hit,miss⟩ := h
      refine ⟨(a,b) :: es,Nat.succ_le_succ len,?_,?_⟩
      · intro x y m
        cases m with
        | head => exact e
        | tail _ k => exact part _ _ k
      · intro q m pass
        cases m with
        | head => exact (miss (pass _ _ (.head _) hit)).elim
        | tail _ k => exact use _ k fun x y s => pass x y (.tail _ s)
    · refine ⟨es,Nat.le_succ_of_le len,part,?_⟩
      intro q m pass
      cases m with
      | head => exact fun a b e hit => Classical.byContradiction fun n => h ⟨a,b,e,hit,n⟩
      | tail _ k => exact use _ k pass

theorem bounded (ps : List (X → Prop)) (all : ∀ g, ok g → column get g ∈ ps)
    (E : X → X → Prop) :
    ∃ es : List (X × X), es.length ≤ ps.length ∧ Part es E ∧ Eligible ok get (Listed es) = Eligible ok get E := by
  obtain ⟨es,len,part,use⟩ := select ps E
  refine ⟨es,len,part,?_⟩
  funext g
  exact propext ⟨fun h => ⟨h.1,use _ (all g h.1) h.2⟩,
    fun h => ⟨h.1,fun a b m => h.2 a b (part a b m)⟩⟩

theorem retainsIff : Retains ok get ↔ Intrinsic.FinitePred (Realized ok get) := by
  refine ⟨necessary,?_⟩
  rintro ⟨ps,all⟩ E
  obtain ⟨es,_,part,h⟩ := bounded ps (fun g v => all _ ⟨g,v,rfl⟩) E
  exact ⟨es,part,h⟩

/-- The same finite subset entails every comparison, including after
any further positive observations, if the incidence of goals is fixed. -/
theorem later (same : Eligible ok get E = Eligible ok get N) (R : X → X → Prop) :
    Eligible ok get (fun x y => E x y ∨ R x y) =
      Eligible ok get (fun x y => N x y ∨ R x y) := by
  have add (B : X → X → Prop) :
      Eligible ok get (fun x y => B x y ∨ R x y) =
        (fun g => Eligible ok get B g ∧ Eligible ok get R g) := by
    funext g
    exact propext ⟨fun h => ⟨⟨h.1,fun a b e => h.2 a b (.inl e)⟩,
      h.1,fun a b e => h.2 a b (.inr e)⟩,
      fun h => ⟨h.1.1,fun a b e => e.elim (h.1.2 a b) (h.2.2 a b)⟩⟩
  rw [add E,add N,same]

theorem consequences (basis : Generates M ok get) (same : Eligible ok get E = Eligible ok get N)
    (x y : X) : Forced M E x y ↔ Forced M N x y := by
  rw [forcedIff basis,forcedIff basis,same]

theorem comparisonIff (basis : Generates M ok get) :
    (∀ E, ∃ es, Part es E ∧ ∀ x y, Forced M (Listed es) x y ↔ Forced M E x y) ↔
      Intrinsic.FinitePred (Realized ok get) := by
  rw [← retainsIff]
  constructor
  · intro all E
    obtain ⟨es,part,same⟩ := all E
    refine ⟨es,part,?_⟩
    funext g
    exact propext ⟨fun h => ⟨h.1,fun x y e => sound basis ((same x y).mpr
      (edge _ e)) g h⟩,fun h => ⟨h.1,fun x y m => h.2 x y (part x y m)⟩⟩
  · intro all E
    obtain ⟨es,part,same⟩ := all E
    exact ⟨es,part,consequences basis same⟩

#print axioms escaping
#print axioms necessary
#print axioms select
#print axioms bounded
#print axioms retainsIff
#print axioms later
#print axioms consequences
#print axioms comparisonIff

end RecordMemory
