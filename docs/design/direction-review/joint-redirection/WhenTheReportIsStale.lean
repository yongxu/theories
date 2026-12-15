import NoRoomForASign

/-! If both recipients have only the original record, even together
with the actual changes to the materials, all four origins must be
distinguished. No precise intermediate or final state is prescribed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

def stale (s : State G) (g : Bool → G) (f : History → B) :=
  ∃ D E : B → Bool → Plan G, ∀ h i,
    fulfills (own s g i) (delivered s g h) (g i) 2 (D (f h) i) ∧
      fulfills (own s g (!i)) (finish (delivered s g h) 2 (D (f h) i))
        (g (!i)) 2 (E (f h) i)

omit [Group G] in
theorem extremes (s : State G) (g : Bool → G) :
    delivered s g (false,false) = s ∧
    delivered s g (true,true) = insert (g true) (insert (g false) s) := by
  constructor
  · ext x
    simp [delivered]
  ext x
  simp [delivered,options];tauto

theorem cannotReuse (d : Two s g) (ok : stale s g f) :
    f (false,false) ≠ f (true,true) := by
  intro eq
  obtain ⟨D,E,both⟩ := ok
  have l := both (false,false) false
  have r := both (true,true) false
  rw [(extremes s g).1,eq] at l
  let t := delivered s g (true,true)
  let p := D (f (true,true)) false
  have repay (w) (hw : w ∈ options g) : actsWith s w ⊆ finish t 2 p := by
    rcases mem_insert.mp hw with a|a
    · subst w;exact keptAt r.1.2 le_rfl
    rw [mem_singleton.mp a]
    exact r.2.2.initial
  have found : g false ∈ t := (atHand d _ _).mpr rfl
  obtain ⟨lo,hi⟩ := forcedEnds d.origins (member _ false) (inRange _ _ (true,true))
    found l.1.1 r.1.1 repay
  have start := l.2
  have end' := r.2
  rw [lo] at start
  rw [hi,(extremes s g).2] at end'
  have absent : g true ∉ insert (g false) s := by
    intro h
    exact disjoint_left.mp d.origins.apart
      ((mem_insert.mp h).resolve_left (Ne.symm d.distinct)) (member _ true)
  have closed : blockedBy (own s g true) (insert (g false) s) (g true) := by
    intro a ha live
    have here := (mem_insert.mp ha).resolve_left fun h =>
      live (by rw [h];exact d.origins.parallel _ (member _ _) _ (member _ _))
    have act := d.origins.closes _ (member _ true) a here live
    exact ⟨mem_filter.mpr ⟨act.1,(stillActive live).1⟩,mem_filter.mpr ⟨act.2,(stillActive live).2⟩⟩
  exact noSecondTest ((ownSub s g true).trans (subset_insert ..)) absent closed
    ⟨_,start,end'⟩

theorem unupdated (d : Two s g) : stale s g f ↔ Function.Injective f := by
  constructor
  · intro ok
    have diff := cannotReuse d ok
    obtain ⟨D,E,serve⟩ := ok
    have t := needsThree d (f := f)
      ⟨D,fun h i => ⟨(serve h i).1,(serve h i).2.2.initial⟩⟩
    intro h k e
    have scope : ∀ h k : History, telling h = telling k →
        h = k ∨ (h = (false,false) ∧ k = (true,true)) ∨
        (h = (true,true) ∧ k = (false,false)) := by decide
    rcases scope h k (t _ _ e) with same|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · exact (diff e).elim
    exact (diff e.symm).elim
  intro inj
  have knows : tells f telling := fun _ _ e => congrArg telling (inj e)
  obtain ⟨D,send,E,works⟩ := enoughToSend d knows
  let replay (b : B) (i : Bool) :=
    E (!i) (send b i (firstRead (delivered s g (Function.invFun f b)) (D b i)))
  refine ⟨D,replay,fun h i => ⟨(works h i).1,?_⟩⟩
  unfold replay
  rw [Function.leftInverse_invFun inj h]
  exact (works h i).2.1

end JointDecision.Attempts.Futures.Handoff.Several
