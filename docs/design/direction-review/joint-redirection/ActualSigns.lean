import WhichChanges

/-! The scheduler can select any unfinished site and, during
its comparisons, any remaining candidate. The site's continuation
receives ONLY the outcome of the indicated contact. -/
set_option autoImplicit false
namespace JointDecision.Arrival
open Composite Finset
universe u v
variable {I : Type u} {G : Type v}

structure Layout (I : Type u) (G : Type v) where
  base : State G
  item : Item I → G
  pair : I → Try I → Call G

namespace Layout

variable [Group G] [DecidableEq G]

/-- These are algebraic tests on the pairs, before running any
schedule. Comparison with self is not part of the protocol. -/
structure Fits (d : Layout I G) : Prop where
  distinct : Function.Injective d.item
  fresh : ∀ x, d.item x ∉ d.base
  makes : ∀ i a, a ≠ .yieldTo i →
    (d.pair i a).1 * (d.pair i a).2 = d.item (target i a)
  opens : ∀ i a, a ≠ .yieldTo i → ∀ s, d.base ⊆ s →
    (enabled s (d.pair i a).1 (d.pair i a).2 ↔ ∀ x, source a = some x → d.item x ∈ s)

structure Shows (d : Layout I G) (f : Frame I) (s : State G) : Prop where
  named : ∀ x, d.item x ∈ s ↔ f.visible x
  other : ∀ x, (∀ w, x ≠ d.item w) → (x ∈ s ↔ x ∈ d.base)

variable {d : Layout I G} {s : State G} {f : Frame I} {i : I} {a : Try I}

omit [DecidableEq G] in
theorem subset (fit : d.Fits) (shows : d.Shows f s) : d.base ⊆ s := by
  intro x m
  exact (shows.other x (by rintro w rfl;exact fit.fresh w m)).mpr m

omit [DecidableEq G] in
theorem response (fit : d.Fits) (ok : f.Safe) (shows : d.Shows f s)
    (ready : allowed (f.atSite i) a) :
    enabled s (d.pair i a).1 (d.pair i a).2 ↔ f.predicts a = true := by
  have valid : a ≠ .yieldTo i := by rintro rfl;exact ok.distinct _ ready
  rw [fit.opens i a valid s (subset fit shows),Frame.reads]
  simp only [shows.named]

variable [DecidableEq I] [Fintype I]

theorem actual (fit : d.Fits) (ok : f.Safe) (shows : d.Shows f s)
    (ready : allowed (f.atSite i) a) :
    d.Shows (f.move i a) (step s (d.pair i a).1 (d.pair i a).2) := by
  have valid : a ≠ .yieldTo i := by rintro rfl;exact ok.distinct _ ready
  have response := response fit ok shows ready
  by_cases yes : f.predicts a = true
  · rw [step,if_pos (response.mpr yes),fit.makes i a valid]
    constructor
    · intro x
      by_cases e : x = target i a
      · subst x
        rw [Composite.target,shows.named,Frame.changed ok ready yes]
      rw [Composite.other _ (fit.distinct.ne e),shows.named,Frame.onlyOneAffected ok ready e]
    intro x away
    rw [Composite.other _ (away _)]
    exact shows.other _ away
  rw [step,if_neg (mt response.mp yes)]
  exact ⟨fun x => (shows.named x).trans (Frame.noEffect ok ready yes x).symm,shows.other⟩

/-- Real state and private stages. No payload-completed bit. -/
structure Field (I : Type u) (G : Type v) where
  localStage : I → Stage I
  stock : State G

def attempt (d : Layout I G) (z : Field I G) (i : I) (a : Try I) : Field I G :=
  let c := d.pair i a
  let bit := decide (enabled z.stock c.1 c.2)
  ⟨Function.update z.localStage i (after (z.localStage i) i a bit),step z.stock c.1 c.2⟩

/-- A frame is an explanation of the physical run, not an input to it. -/
def explains (d : Layout I G) (f : Frame I) (z : Field I G) :=
  f.Safe ∧ z.localStage = f.atSite ∧ d.Shows f z.stock

theorem follows {z : Field I G} (fit : d.Fits) (proof : d.explains f z)
    (ready : allowed (z.localStage i) a) :
    d.explains (f.move i a) (d.attempt z i a) := by
  obtain ⟨ok,same,shows⟩ := proof
  rw [same] at ready
  refine ⟨Frame.remains ok ready,?_,actual fit ok shows ready⟩
  have hit := response fit ok shows ready
  have eq : decide (enabled z.stock (d.pair i a).1 (d.pair i a).2) = f.predicts a := by
    cases h : f.predicts a
    · exact decide_eq_false (mt hit.mp (by simp [h]))
    exact decide_eq_true (hit.mpr h)
  simp only [attempt,same,eq,Frame.move]

end Layout
end JointDecision.Arrival
