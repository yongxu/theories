import GoalLanguage
import FiniteCharacter

/-!
# Every finite record versus one fixed explanation

For an arbitrary language of goals, complete it by all option patterns
that one of its goals can match on any given finite list of options.
This gives exactly the judgments left open by finite comparison records.
No closure of the original language under unions is required.
-/
set_option autoImplicit false
namespace PatternClosure

open EvidenceClosure FiniteEvidence GoalLanguage

universe u v w
variable {X : Type u} {G : Type v} {T : Type w} {ok : G → Prop} {get : X → G → Prop}
    {E N : X → X → Prop} {M : X → T → Prop}

def Approx (ok : G → Prop) (get : X → G → Prop) (p : X → Prop) :=
  ∀ xs : List X, ∃ g, ok g ∧ ∀ x ∈ xs, (get x g ↔ p x)

def read (x : X) (p : X → Prop) := p x

def ends (es : List (X × X)) := es.map Prod.fst ++ es.map Prod.snd

theorem within (es : List (X × X)) : Within (fun z => z ∈ ends es) (Listed es) :=
  fun a b h => ⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(a,b),h,rfl⟩)),
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(a,b),h,rfl⟩))⟩

theorem finite (es ns : List (X × X)) :
    Fits (Approx ok get) read (Listed es) (Listed ns) → Fits ok get (Listed es) (Listed ns) := by
  have sub : Replaces (fun z => z ∈ ends (es ++ ns)) (Approx ok get) read ok get :=
    fun _ h _ _ => h _
  apply transferIff.mpr sub
  · exact fun a b h => within _ a b (List.mem_append.mpr (.inl h))
  · exact fun a b h => within _ a b (List.mem_append.mpr (.inr h))

private def Tests (E : X → X → Prop) (get : X → G → Prop) (q : G → Prop) :=
  ∃ a b, E a b ∧ q = fun g => get b g → get a g

private theorem toList (ps : List (G → Prop)) (all : ∀ q ∈ ps, Tests E get q) :
    ∃ es : List (X × X), Part es E ∧ ∀ g,
      (∀ a b, Listed es a b → get b g → get a g) → ∀ q ∈ ps, q g := by
  induction ps with
  | nil => exact ⟨[],(fun _ _ m => nomatch m),fun _ _ _ m => nomatch m⟩
  | cons p ps ih =>
    obtain ⟨a,b,e,rfl⟩ := all p (.head _)
    obtain ⟨es,part,yes⟩ := ih fun _ m => all _ (.tail _ m)
    refine ⟨(a,b) :: es,?_,?_⟩
    · intro x y m
      cases m with
      | head => exact e
      | tail _ k => exact part _ _ k
    · intro g good q m
      cases m with
      | head => exact good a b (.head _)
      | tail _ k => exact yes g (fun _ _ h => good _ _ (.tail _ h)) q k

/-- Fix one denial. Select only candidates which witness that denial.
The resulting limit pattern obeys all positive comparisons at once. -/
theorem pattern (pieces : EveryFragment ok get E N) {x y : X} (n : N x y) :
    ∃ p, Eligible (Approx ok get) read E p ∧ p y ∧ ¬ p x := by
  let C := {g : G // ok g ∧ get y g ∧ ¬ get x g}
  let ask := fun a (g : C) => get a g.val
  have good : FiniteCharacter.Admits FiniteCharacter.Realizable (Tests E ask) := by
    intro ps h
    obtain ⟨es,part,yes⟩ := toList ps h
    have one : Part [(x,y)] N := by
      intro a b m
      cases List.mem_singleton.mp m
      exact n
    obtain ⟨g,⟨valid,pos⟩,hit,miss⟩ := witnesses.mp (pieces es _ part one) x y (.head _)
    exact ⟨⟨g,valid,hit,miss⟩,yes _ pos⟩
  obtain ⟨p,approx⟩ := FiniteCharacter.limit good ask
  have sample := approx [] (fun _ m => nomatch m)
  obtain ⟨g,_,same⟩ := sample [x,y]
  refine ⟨p,⟨?_,?_⟩,(same y (.tail _ (.head _))).mp g.property.2.1,
    fun h => g.property.2.2 ((same x (.head _)).mpr h)⟩
  · intro xs
    obtain ⟨c,_,eq⟩ := sample xs
    exact ⟨c.val,c.property.1,eq⟩
  · intro a b e hb
    let q := fun g => ask b g → ask a g
    have mem : ∀ r ∈ [q], Tests E ask r :=
      fun _ h => ⟨a,b,e,List.mem_singleton.mp h⟩
    obtain ⟨c,okc,eq⟩ := approx _ mem [a,b]
    exact (eq a (.head _)).mp (okc q (.head _) ((eq b (.tail _ (.head _))).mpr hb))

theorem fragmentsIff :
    EveryFragment ok get E N ↔ Fits (Approx ok get) read E N :=
  ⟨fun pieces => witnesses.mpr fun _ _ n => pattern pieces n,
    fun fit es ns pe pn => finite es ns (allFragments fit es ns pe pn)⟩

/-- Only nonconstant patterns are observable by comparisons. -/
theorem exactIff :
    (∀ E N, EveryFragment ok get E N → Fits ok get E N) ↔
      (∀ p, Approx ok get p → (∃ a, p a) → (∃ b, ¬ p b) →
        ∃ g, ok g ∧ ∀ z, (get z g ↔ p z)) := by
  have h : (∀ E N, EveryFragment ok get E N → Fits ok get E N) ↔
      Replaces (fun _ => True) (Approx ok get) read ok get := by
    rw [← globalIff]
    exact ⟨fun all E N fit => all E N (fragmentsIff.mpr fit),
      fun all E N pieces => all E N (fragmentsIff.mp pieces)⟩
  rw [h]
  constructor
  · rintro sub p approx ⟨a,pa⟩ ⟨b,nb⟩
    obtain ⟨g,v,eq⟩ := sub _ approx ⟨a,trivial,pa⟩ ⟨b,trivial,nb⟩
    exact ⟨g,v,fun z => eq z trivial⟩
  · rintro all p approx ⟨a,_,pa⟩ ⟨b,_,nb⟩
    obtain ⟨g,v,eq⟩ := all _ approx ⟨a,pa⟩ ⟨b,nb⟩
    exact ⟨g,v,fun z _ => eq z⟩

theorem coversIff (basis : Generates M ok get) :
    FiniteCovers M ↔
      (∀ p, Approx ok get p → (∃ a, p a) → (∃ b, ¬ p b) →
        ∃ g, ok g ∧ ∀ z, (get z g ↔ p z)) :=
  (compactIff basis).symm.trans exactIff

#print axioms within
#print axioms finite
#print axioms pattern
#print axioms fragmentsIff
#print axioms exactIff
#print axioms coversIff

end PatternClosure
