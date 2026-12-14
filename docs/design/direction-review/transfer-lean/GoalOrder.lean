import PatternClosure

/-!
# What can finite observations recover about an arbitrary goal language?

Take a language closed under finite conjunction and disjunction. Complete
it by all predicates preserving its directed implications on states.
For options with finitely many outcomes, the completed language fits
exactly those records whose finite fragments the original can explain.
-/
set_option autoImplicit false
namespace GoalOrder

open EvidenceClosure GoalLanguage FiniteEvidence

universe u v
variable {S : Type u} {X : Type v} {ok : (S → Prop) → Prop}
    {R : S → S → Prop} {W : X → S → Prop} {E N : X → X → Prop}

structure Lattice (ok : (S → Prop) → Prop) : Prop where
  top : ok (fun _ => True)
  bottom : ok (fun _ => False)
  meet : ∀ {p q : S → Prop}, ok p → ok q → ok (fun s => p s ∧ q s)
  join : ∀ {p q : S → Prop}, ok p → ok q → ok (fun s => p s ∨ q s)

/-- Direction is essential. Negation need not preserve the language. -/
def Implies (ok : (S → Prop) → Prop) (s t : S) := ∀ p, ok p → p s → p t
def Up (R : S → S → Prop) (p : S → Prop) := ∀ s t, R s t → p s → p t

private theorem avoid (lat : Lattice ok) {p : S → Prop} (ord : Up (Implies ok) p)
    {s : S} (hit : p s) (ts : List S) :
    ∃ q, ok q ∧ q s ∧ ∀ t ∈ ts, ¬ p t → ¬ q t := by
  induction ts with
  | nil => exact ⟨_,lat.top,trivial,fun _ m => nomatch m⟩
  | cons t ts ih =>
    obtain ⟨q,valid,yes,miss⟩ := ih
    by_cases h : p t
    · refine ⟨q,valid,yes,?_⟩
      intro u m no
      cases m with
      | head => exact (no h).elim
      | tail _ k => exact miss u k no
    · have test : ∃ r, ok r ∧ r s ∧ ¬ r t := by
        apply Classical.byContradiction
        intro none
        exact h (ord s t (fun r v hr => Classical.byContradiction fun n =>
          none ⟨r,v,hr,n⟩) hit)
      obtain ⟨r,v,hr,n⟩ := test
      refine ⟨_,lat.meet valid v,⟨yes,hr⟩,?_⟩
      intro u m no both
      cases m with
      | head => exact n both.2
      | tail _ k => exact miss u k no both.1

private theorem matchOn (lat : Lattice ok) {p : S → Prop} (ord : Up (Implies ok) p)
    (ss ts : List S) :
    ∃ q, ok q ∧ (∀ s ∈ ss, p s → q s) ∧ ∀ t ∈ ts, ¬ p t → ¬ q t := by
  induction ss with
  | nil => exact ⟨_,lat.bottom,(fun _ m => nomatch m),fun _ _ _ h => h⟩
  | cons s ss ih =>
    obtain ⟨q,valid,yes,miss⟩ := ih
    by_cases h : p s
    · obtain ⟨r,v,hr,n⟩ := avoid lat ord h ts
      refine ⟨_,lat.join valid v,?_,fun t m no both =>
        both.elim (miss t m no) (n t m no)⟩
      intro u m hit
      cases m with
      | head => exact .inr hr
      | tail _ k => exact .inl (yes u k hit)
    · refine ⟨q,valid,?_,miss⟩
      intro u m hit
      cases m with
      | head => exact (h hit).elim
      | tail _ k => exact yes u k hit

theorem interpolate (lat : Lattice ok) (p : S → Prop) :
    Up (Implies ok) p ↔ PatternClosure.Approx ok PatternClosure.read p := by
  constructor
  · intro ord ss
    obtain ⟨q,v,yes,no⟩ := matchOn lat ord ss ss
    exact ⟨q,v,fun s m => ⟨fun h => Classical.byContradiction fun n =>
      no s m n h,yes s m⟩⟩
  · intro fit s t imp hit
    obtain ⟨q,v,same⟩ := fit [s,t]
    exact (same t (.tail _ (.head _))).mp (imp q v ((same s (.head _)).mpr hit))

private theorem collect (fin : ∀ x, Intrinsic.FinitePred (W x)) (xs : List X) :
    ∃ ss : List S, ∀ x ∈ xs, ∀ s, W x s → s ∈ ss := by
  induction xs with
  | nil => exact ⟨[],fun _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨l,h⟩ := fin x
    obtain ⟨r,k⟩ := ih
    refine ⟨l ++ r,?_⟩
    intro y m s ys
    cases m with
    | head => exact List.mem_append.mpr (.inl (h _ ys))
    | tail _ b => exact List.mem_append.mpr (.inr (k y b s ys))

/-- A test for each option picks out those goals matching the proposed
answer there. Approximation on finite option sets admits all finite lists
of these tests. -/
private def Tests (ok : (S → Prop) → Prop) (W : X → S → Prop) (p : X → Prop)
    (q : {g // ok g} → Prop) :=
  ∃ x, q = fun g => (Hits W x g.val ↔ p x)

private theorem indexes {p : X → Prop} (ps : List ({g // ok g} → Prop))
    (h : ∀ r ∈ ps, Tests ok W p r) :
    ∃ xs : List X, ∀ g : {g // ok g},
      (∀ x ∈ xs, (Hits W x g.val ↔ p x)) → ∀ r ∈ ps, r g := by
  induction ps with
  | nil => exact ⟨[],fun _ _ _ m => nomatch m⟩
  | cons r ps ih =>
    obtain ⟨x,rfl⟩ := h r (.head _)
    obtain ⟨xs,use⟩ := ih fun _ m => h _ (.tail _ m)
    refine ⟨x :: xs,?_⟩
    intro g all r m
    cases m with
    | head => exact all x (.head _)
    | tail _ k => exact use g (fun _ n => all _ (.tail _ n)) r k

/-- Completing the language commutes with taking attainable outcomes
whenever every option has finitely many possible outcomes. This step
does not assume the original language is a lattice. -/
theorem commute (fin : ∀ x, Intrinsic.FinitePred (W x)) (p : X → Prop) :
    PatternClosure.Approx ok (Hits W) p ↔
      ∃ q, PatternClosure.Approx ok PatternClosure.read q ∧ ∀ x, (Hits W x q ↔ p x) := by
  constructor
  · intro approx
    have good : FiniteCharacter.Admits FiniteCharacter.Realizable (Tests ok W p) := by
      intro ps h
      obtain ⟨xs,use⟩ := indexes ps h
      obtain ⟨g,v,same⟩ := approx xs
      exact ⟨⟨g,v⟩,use _ same⟩
    obtain ⟨q,matchQ⟩ := FiniteCharacter.limit good (fun s g => g.val s)
    refine ⟨q,?_,?_⟩
    · intro ss
      obtain ⟨g,_,same⟩ := matchQ [] (fun _ m => nomatch m) ss
      exact ⟨g.val,g.property,same⟩
    · intro x
      let r := fun g : {g // ok g} => Hits W x g.val ↔ p x
      obtain ⟨ss,all⟩ := fin x
      obtain ⟨g,answer,same⟩ := matchQ [r] (fun _ m => ⟨x,List.mem_singleton.mp m⟩) ss
      refine Iff.trans ?_ (answer r (.head _))
      exact ⟨fun ⟨s,ws,u⟩ => ⟨s,ws,(same s (all s ws)).mpr u⟩,
        fun ⟨s,ws,u⟩ => ⟨s,ws,(same s (all s ws)).mp u⟩⟩
  · rintro ⟨q,approx,equiv⟩ xs
    obtain ⟨ss,all⟩ := collect fin xs
    obtain ⟨g,v,same⟩ := approx ss
    refine ⟨g,v,fun x m => Iff.trans ?_ (equiv x)⟩
    exact ⟨fun ⟨s,ws,u⟩ => ⟨s,ws,(same s (all x m s ws)).mp u⟩,
      fun ⟨s,ws,u⟩ => ⟨s,ws,(same s (all x m s ws)).mpr u⟩⟩

theorem completed (fin : ∀ x, Intrinsic.FinitePred (W x)) :
    EveryFragment ok (Hits W) E N ↔
      Fits (PatternClosure.Approx ok PatternClosure.read) (Hits W) E N := by
  rw [PatternClosure.fragmentsIff]
  constructor
  · apply globalIff.mpr _ E N
    intro p h _ _
    obtain ⟨q,v,same⟩ := (commute fin p).mp h
    exact ⟨q,v,fun x _ => same x⟩
  · apply globalIff.mpr _ E N
    intro q v _ _
    exact ⟨fun x => Hits W x q,(commute fin _).mpr ⟨q,v,fun _ => Iff.rfl⟩,fun _ _ => Iff.rfl⟩

theorem fragments (lat : Lattice ok) (fin : ∀ x, Intrinsic.FinitePred (W x)) :
    EveryFragment ok (Hits W) E N ↔ Fits (Up (Implies ok)) (Hits W) E N := by
  have eq : Up (Implies ok) = PatternClosure.Approx ok PatternClosure.read :=
    funext fun p => propext (interpolate lat p)
  rw [eq,completed fin]

#print axioms interpolate
#print axioms commute
#print axioms completed
#print axioms fragments

end GoalOrder
