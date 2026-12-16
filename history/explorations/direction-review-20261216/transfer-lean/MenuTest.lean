import Beforehand

/-!
# What kinds of experiments can separate the accounts?

A menu contains actual reachable endpoints. They need not be jointly
offerable. We characterize exactly when all pairwise comparisons agree,
and separately when all *best* options agree. A greatest element is
required to count as best. There may be none.
-/
set_option autoImplicit false
namespace MenuTest

open Intrinsic Intrinsic.System Possibility EvidenceClosure DisclosedEnds Beforehand

universe u v
variable {S : Type u} {B : Type v}

def Best (D : System S) (f : (S → Prop) → Prop) (menu : S → Prop) (x : S) :=
  menu x ∧ ∀ y, menu y → Preserves (future D) f x y

def Agree (D : System S) (f g : (S → Prop) → Prop) (menu : S → Prop) :=
  ∀ x, menu x → ∀ y, menu y →
    (Preserves (future D) f x y ↔ Preserves (future D) g x y)

def SameBest (D : System S) (f g : (S → Prop) → Prop) (menu : S → Prop) :=
  ∀ x, Best D f menu x ↔ Best D g menu x

def Uniform (D : System S) (time : S → Nat) (menu : S → Prop) :=
  ∀ x, menu x → ¬ Live D x → ∀ y, menu y → ¬ Live D y → time x = time y

def MaxTime (time : S → Nat) (menu : S → Prop) :=
  ∃ x, menu x ∧ ∀ y, menu y → time y ≤ time x

def Mixed (time : S → Nat) (mark : Nat → B) (menu : S → Prop) :=
  ∃ x y, menu x ∧ menu y ∧ mark (time x) ≠ mark (time y)

variable {D : System S} {a x y : S} {time : S → Nat} {mark : Nat → B}
  {menu : S → Prop} {f g : (S → Prop) → Prop}

theorem ofAgree (h : Agree D f g menu) : SameBest D f g menu :=
  fun x => ⟨fun b => ⟨b.1,fun y m => (h x b.1 y m).mp (b.2 y m)⟩,
    fun b => ⟨b.1,fun y m => (h x b.1 y m).mpr (b.2 y m)⟩⟩

variable (env : Supply D a time mark) (active : ∀ x, menu x → D.Reach a x)
include env active

theorem agreeIff :
    Agree D (Thresholds time) (Stops D time mark) menu ↔ Uniform D time menu := by
  have row : ∀ x, menu x → ¬ Live D x → ∀ y, menu y → ¬ Live D y →
      ((Preserves (future D) (Thresholds time) x y ↔
        Preserves (future D) (Stops D time mark) x y) ↔
        (time y ≤ time x ↔ mark (time y) = mark (time x))) := by
    intro x mx dx y my dy
    rw [thresholdOrder env (active x mx) (active y my), stopOrder env (active x mx) (active y my)]
    simp only [dx,dy,not_false_eq_true,true_and,false_or]
  constructor
  · intro h x mx dx y my dy
    have one := (row x mx dx y my dy).mp (h x mx y my)
    have two := (row y my dy x mx dx).mp (h y my x mx)
    rcases Nat.le_total (time x) (time y) with le | le
    · exact Nat.le_antisymm le (one.mpr (two.mp le).symm)
    · exact Nat.le_antisymm (two.mpr (one.mp le).symm) le
  · intro all x mx y my
    by_cases lx : Live D x
    · rw [thresholdOrder env (active x mx) (active y my),stopOrder env (active x mx) (active y my)]
      exact ⟨fun _ => .inl lx,fun _ => .inl lx⟩
    by_cases ly : Live D y
    · rw [thresholdOrder env (active x mx) (active y my),stopOrder env (active x mx) (active y my)]
      simp only [lx,ly,not_true_eq_false,false_and]
    · apply (row x mx lx y my ly).mpr
      rw [all x mx lx y my ly]
      exact ⟨fun _ => rfl,fun _ => Nat.le_refl _⟩

theorem withLive (avail : ∃ u, menu u ∧ Live D u) (x : S) :
    (Best D (Thresholds time) menu x ↔ menu x ∧ Live D x) ∧
    (Best D (Stops D time mark) menu x ↔ menu x ∧ Live D x) := by
  obtain ⟨u,mu,lu⟩ := avail
  have aux : ∀ {q : Prop}, Live D x ∨ (¬ Live D u ∧ q) → Live D x :=
    fun h => h.elim id fun d => (d.1 lu).elim
  exact ⟨⟨fun b => ⟨b.1,aux ((thresholdOrder env (active _ b.1) (active _ mu)).mp (b.2 _ mu))⟩,
    fun b => ⟨b.1,fun y m => (thresholdOrder env (active _ b.1) (active _ m)).mpr (.inl b.2)⟩⟩,
    ⟨fun b => ⟨b.1,aux ((stopOrder env (active _ b.1) (active _ mu)).mp (b.2 _ mu))⟩,
    fun b => ⟨b.1,fun y m => (stopOrder env (active _ b.1) (active _ m)).mpr (.inl b.2)⟩⟩⟩

theorem onlyStops (dead : ∀ x, menu x → ¬ Live D x) (x : S) :
    (Best D (Thresholds time) menu x ↔ menu x ∧ ∀ y, menu y → time y ≤ time x) ∧
    (Best D (Stops D time mark) menu x ↔ menu x ∧ ¬ Mixed time mark menu) := by
  constructor
  · constructor
    · intro h
      exact ⟨h.1,fun y my => (((thresholdOrder env (active _ h.1) (active _ my)).mp
        (h.2 y my)).resolve_left (dead _ h.1)).2⟩
    · exact fun h => ⟨h.1,fun y my => (thresholdOrder env (active _ h.1) (active _ my)).mpr
        (.inr ⟨dead y my,h.2 y my⟩)⟩
  · constructor
    · intro h
      have same : ∀ y, menu y → mark (time y) = mark (time x) :=
        fun y my => (((stopOrder env (active _ h.1) (active _ my)).mp
          (h.2 y my)).resolve_left (dead _ h.1)).2
      exact ⟨h.1,fun ⟨y,z,my,mz,ne⟩ => ne ((same y my).trans (same z mz).symm)⟩
    · exact fun h => ⟨h.1,fun y my => (stopOrder env (active _ h.1) (active _ my)).mpr
        (.inr ⟨dead y my,Classical.byContradiction fun ne => h.2 ⟨y,x,my,h.1,ne⟩⟩)⟩

/-- Even without a bound on the times, there are just three ways
to agree about the best options. The last is vacuous agreement on
an empty set of best options, when no live state is available. -/
theorem bestIff :
    SameBest D (Thresholds time) (Stops D time mark) menu ↔
      (∃ x, menu x ∧ Live D x) ∨ Uniform D time menu ∨
      (Mixed time mark menu ∧ ¬ MaxTime time menu) := by
  by_cases live : ∃ x, menu x ∧ Live D x
  · have row := withLive env active live
    exact ⟨fun _ => .inl live,fun _ x => (row x).1.trans (row x).2.symm⟩
  have dead : ∀ x, menu x → ¬ Live D x := fun x m l => live ⟨x,m,l⟩
  have row := onlyStops env active dead
  constructor
  · intro h
    by_cases mix : Mixed time mark menu
    · refine .inr (.inr ⟨mix,?_⟩)
      rintro ⟨x,m,hx⟩
      exact ((row x).2.mp ((h x).mp ((row x).1.mpr ⟨m,hx⟩))).2 mix
    · have top : ∀ x, menu x → ∀ y, menu y → time y ≤ time x :=
        fun x mx => ((row x).1.mp ((h x).mpr ((row x).2.mpr ⟨mx,mix⟩))).2
      exact .inr (.inl fun x mx _ y my _ => Nat.le_antisymm (top y my x mx) (top x mx y my))
  · rintro (l|u|⟨mix,none⟩)
    · exact (live l).elim
    · exact ofAgree ((agreeIff env active).mpr u)
    · intro x
      exact ⟨fun h => (none ⟨x,(row x).1.mp h⟩).elim,fun h => (((row x).2.mp h).2 mix).elim⟩

theorem boundedTest (top : MaxTime time menu) :
    SameBest D (Thresholds time) (Stops D time mark) menu ↔
      (∃ x, menu x ∧ Live D x) ∨ Uniform D time menu := by
  rw [bestIff env active]
  exact ⟨fun h => h.imp_right fun g => g.resolve_right fun no => no.2 top,
    fun h => h.imp_right Or.inl⟩

omit active in
theorem everyStep :
    LocalMenus.Same D a (Thresholds time) (Stops D time mark) := by
  intro z r x y ex ey
  have u : Uniform D time (D.step z) :=
    fun _ e _ _ d _ => (env.tick e).trans (env.tick d).symm
  exact (agreeIff env (fun _ e => r.tail e)).mpr u x ex y ey

omit active in
theorem nextBest (r : D.Reach a x) (live : Live D x) (y : S) :
    (Best D (Thresholds time) (D.step x) y ↔ D.step x y ∧ Live D y) ∧
    (Best D (Stops D time mark) (D.step x) y ↔ D.step x y ∧ Live D y) :=
  withLive env (fun _ e => r.tail e) (further env r live) y

#print axioms ofAgree
#print axioms agreeIff
#print axioms withLive
#print axioms onlyStops
#print axioms bestIff
#print axioms boundedTest
#print axioms everyStep
#print axioms nextBest

end MenuTest
