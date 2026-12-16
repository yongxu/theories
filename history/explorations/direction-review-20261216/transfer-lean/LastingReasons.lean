import RouteExtension

/-!
# Separate witnesses, one common goal, and security against all continuations

The same record can still be defensible for several reasons while no
one target evades all the excluded alternatives. Security here concerns
only the explanation of those exclusions under a fixed relation.
It confers no mandate to eliminate alternatives.
-/
set_option autoImplicit false
namespace LastingReasons

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open RouteExtension EvidenceClosure DisclosedEnds

universe u
variable {S : Type u} {D : System S} {l ms : List (Move S)}
  {a z t y : S} {U : S → Prop}

def Single (D : System S) (l : List (Move S)) :=
  ∃ p, Explains (Persistent D) (future D) (yes l) (no l) (fun q => q = p)

def Apart (D : System S) (U : S → Prop) (t : S) :=
  ∀ x, U x → ¬ D.Bounded x t

def Secure (D : System S) (l : List (Move S)) (z : S) :=
  ∀ ms t, Forward D z ms t → Consistent D (ms ++ l)

theorem apartLater (sep : Apart D U z) (r : D.Reach z t) : Apart D U t :=
  fun x m ⟨y,xy,ty⟩ => sep x m ⟨y,xy,r.trans ty⟩

theorem apartOpen (sep : Apart D U z) : Open D U z :=
  fun x m k => sep x m (k z (.refl _))

theorem foreverIff : (∀ t, D.Reach z t → Open D U t) ↔ Apart D U z := by
  refine ⟨?_,fun sep _ r => apartOpen (apartLater sep r)⟩
  rintro all x m ⟨t,xt,zt⟩
  exact all t zt x m fun v tv => ⟨v,xt.trans tv,.refl _⟩

theorem secureIff (run : Along D a l z) (seen : Seen D l) :
    Secure D l z ↔ Apart D (excluded l) z := by
  rw [← foreverIff]
  constructor
  · intro all t r
    obtain ⟨ms,f⟩ := realize r
    exact (check run seen f).mp (all ms t f)
  · exact fun all _ _ f => (check run seen f).mpr (all _ (reached f.1))

theorem common {p : S → Prop} (run : Along D a l z) (seen : Seen D l)
    (v : Persistent D p) (hit : p z) (miss : ∀ x, excluded l x → ¬ May D x p) :
    Explains (Persistent D) (future D) (yes l) (no l) (fun q => q = p) := by
  apply (familyIff (RouteOpportunity.earlier D) run (seenIff.mp seen) _).mpr
  refine ⟨?_,?_,fun x m h => miss _ m (h p rfl ⟨z,.refl _,hit⟩)⟩
  · rintro _ rfl
    exact v
  · rintro _ rfl _
    exact ⟨z,.refl _,hit⟩

/-- Permitting a different family after each extension buys nothing
against all possible extensions. A single goal already true now works. -/
theorem uniform (run : Along D a l z) (seen : Seen D l) :
    Secure D l z ↔ ∃ p, ∀ ms t, Forward D z ms t →
      Explains (Persistent D) (future D) (yes (ms ++ l)) (no (ms ++ l)) (fun q => q = p) := by
  constructor
  · intro all
    have sep := (secureIff run seen).mp all
    refine ⟨D.Reach z,?_⟩
    intro ms t f
    apply common (append run f.1) (seenAppend seen f.2.1)
      (fun _ _ r h => h.trans r) (reached f.1)
    rw [same f]
    exact fun x m ⟨u,xu,zu⟩ => sep x m ⟨u,xu,zu⟩
  · exact fun ⟨p,h⟩ ms t f => ⟨_,h ms t f⟩

/-- One common goal must have a possible witness beyond the reach
of *every* excluded option. -/
theorem singleIff (run : Along D a l z) (seen : Seen D l) :
    Single D l ↔ ∃ t, D.Reach z t ∧ Apart D (excluded l) t := by
  constructor
  · rintro ⟨p,exp⟩
    obtain ⟨valid,_,deny⟩ := (familyIff (RouteOpportunity.earlier D) run (seenIff.mp seen) _).mp exp
    by_cases any : ∃ x, excluded l x
    · obtain ⟨x,m⟩ := any
      have hit : May D z p := by
        apply Classical.byContradiction
        intro miss
        apply deny x m
        rintro _ rfl h
        exact (miss h).elim
      obtain ⟨t,r,pt⟩ := hit
      refine ⟨t,r,?_⟩
      intro y ex
      apply RouteOpportunity.greatest (valid p rfl) _ _ pt
      intro yp
      apply deny y ex
      rintro _ rfl _
      exact yp
    · exact ⟨z,.refl _,fun x m => (any ⟨x,m⟩).elim⟩
  · rintro ⟨t,r,sep⟩
    refine ⟨D.Reach t,(familyIff (RouteOpportunity.earlier D) run (seenIff.mp seen) _).mpr ?_⟩
    refine ⟨?_,?_,fun x m h => sep x m (h _ rfl ⟨t,r,.refl _⟩)⟩
    · rintro _ rfl
      exact fun _ _ e h => h.trans e
    · rintro _ rfl _
      exact ⟨t,r,.refl _⟩

theorem coverIff : (∃ t, D.Reach z t ∧ Apart D U t) ↔ ¬ Covers D.Bounded U z := by
  rw [Incompatible.dense]
  constructor
  · exact fun ⟨t,r,sep⟩ all =>
      let ⟨x,m,b⟩ := all _ r
      sep x m b
  · intro no
    apply Classical.byContradiction
    intro none
    exact no fun t r => Classical.byContradiction fun miss =>
      none ⟨t,r,fun x m b => miss ⟨x,m,b⟩⟩

/-- A static one-goal explanation is equivalent to the existence
of a finite continuation after which no further positive choices can
contradict those earlier exclusions. Reachability is not controllability. -/
theorem secureLaterIff (run : Along D a l z) (seen : Seen D l) :
    Single D l ↔ ∃ ms t, Forward D z ms t ∧ Secure D (ms ++ l) t := by
  rw [singleIff run seen]
  constructor
  · rintro ⟨t,r,sep⟩
    obtain ⟨ms,f⟩ := realize r
    refine ⟨ms,t,f,(secureIff (append run f.1) (seenAppend seen f.2.1)).mpr ?_⟩
    rw [same f]
    exact sep
  · rintro ⟨ms,t,f,h⟩
    have sep := (secureIff (append run f.1) (seenAppend seen f.2.1)).mp h
    rw [same f] at sep
    exact ⟨t,reached f.1,sep⟩

#print axioms apartLater
#print axioms apartOpen
#print axioms foreverIff
#print axioms secureIff
#print axioms common
#print axioms uniform
#print axioms singleIff
#print axioms coverIff
#print axioms secureLaterIff

end LastingReasons
