import OneRecovery
import UncertainRead

/-!
# FirstResponse: First Triggered Recovery Step under Uncertain Selective Readings

Over an arbitrary presented causal system, arbitrary multi-round recovery, and arbitrary
pointwise-total selective readings `R` (without assuming `Exclusive`, absence of successors,
pre-given effectiveness, causal delivery, physical availability, knowledge of `G`, or timestamps):
- `new_offer_iff` characterizes when a single step `AddsOne H q x y` newly makes `d` available:
  precisely when `q` is an immediate causal predecessor of `d`.
- `NoCommon` states that the sets of admissible readings of `d` at `x` and `y` are disjoint.
- `Robust.first_response` shows that whenever an external step `q` flips `G` from holding at `x`
  to failing at `y`, any robust rule must unconditionally admit a first `repair` step `d` from `y`
  to `z`, from which there is a finite controlled `active` path to some state `t` where `G t`
  actually holds; moreover, either `d` is newly unlocked by `q` as an immediate causal successor,
  or `d` was already available at `x` yet closed under `mayOpen` and separated from `y` by
  disjoint reading sets (`NoCommon`).

Scope note: the finite controlled path `(active H K (mustOpen K R rule)).Reach z t` to `G t`
uses only unconditionally admitted (`mustOpen`) active steps and relies on the `active`
progress semantics (no further optional arrivals); this theorem does not claim absence of delay
or that `G` holds permanently across all future continuations.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S} {H : Presentation D E}

/-- If `d` is available after a single `q`-step from `x` to `y`, then `d` was unavailable at `x`
iff `q` is an immediate causal predecessor of `d`. -/
theorem new_offer_iff {q d : E} {x y : S}
    (step : AddsOne H q x y) (after : Available H d y) :
    ¬Available H d x ↔ (immediate H).input q d := by
  rcases after with ⟨z, hdz⟩
  have hadd : AddsOne H d y z := hdz
  have hr : Ready H.net (H.seen y) d := hadd.ready
  have hnxd : ¬H.seen x d := fun hxd => hadd.2.1 ((step.seen d).mpr (Or.inl hxd))
  constructor
  · intro hna
    refine ⟨?_, fun f hqf hfd => ?_⟩
    · apply Classical.byContradiction
      intro hnqd
      have hrx : Ready H.net (H.seen x) d := by
        refine ⟨hnxd, fun f hfd => ?_⟩
        rcases (step.seen f).mp (hr.2 f hfd) with hxf | rfl
        · exact hxf
        · exact False.elim (hnqd hfd)
      exact hna ((H.next_iff x d).mpr
        ⟨hrx, z, (Reach.ofStep step.1).trans (Reach.ofStep hadd.1), hadd.2.2⟩)
    · rcases (step.seen f).mp (hr.2 f hfd) with hxf | rfl
      · exact step.2.1 (H.down x hqf hxf)
      · exact H.net.precIrrefl _ hqf
  · intro himm ha
    exact step.2.1 (((H.next_iff x d).mp ha).1.2 q himm.1)

/-- States `x` and `y` share no admissible reading of `d` under `R`. -/
def NoCommon (R : S → E → O → Prop) (x y : S) (d : E) : Prop :=
  ∀ o, R x d o → ¬ R y d o

/-- When an external step `q` flips `G` from holding at `x` to failing at `y`, a robust rule
unconditionally opens a first `repair` step `d` from `y` to `z` with an actual finite controlled
`active` path under unconditionally admitted (`mustOpen`) steps from `z` to a state `t` satisfying
`G t`. Either `q` immediately unlocks `d`, or `d` was already available at `x` with `mayOpen`
closed there and disjoint reading sets at `x` and `y`.

Relies on the `active` progress semantics (no further optional arrivals); makes no claim of zero
delay or permanent preservation of `G` across all futures. -/
theorem Robust.first_response {R : S → E → O → Prop} {rule : O → Prop} {repair : E → Prop}
    {G : S → Prop}
    (ok : Robust H (recovery repair G) R rule) (total : ∀ x e, ∃ o, R x e o)
    {x y : S} {q : E}
    (hx : (gated H (mayOpen (recovery repair G) R rule)).Reach D.root x)
    (step : AddsOne H q x y) (env : ¬repair q) (before : G x) (bad : ¬G y) :
    let K := recovery repair G
    let b := mayOpen K R rule
    ∃ d z t, repair d ∧ AddsOne H d y z ∧ mustOpen K R rule y d ∧
      (active H K (mustOpen K R rule)).Reach z t ∧ G t ∧
      ((immediate H).input q d ∨ (Available H d x ∧ ¬b x d ∧ NoCommon R x y d)) := by
  dsimp only
  let K := recovery repair G
  let b := mayOpen K R rule
  have hy : (gated H b).Reach D.root y := Reach.tail hx ⟨q, step, Or.inl env⟩
  rcases ok.move total hy bad with ⟨d, z, hdz, hno, hmust⟩
  have hd : repair d := Classical.byContradiction hno
  have hbyd : b y d := by
    rcases hmust with hfree | hall
    · exact Or.inl hfree
    · rcases total y d with ⟨o, hR⟩
      exact Or.inr ⟨o, hR, hall o hR⟩
  have hz : (gated H b).Reach D.root z := Reach.tail hy ⟨d, hdz, hbyd⟩
  have hup : Reacts H K b := ok.upper total
  rcases Sure.reaches (ok.sure total hz) with ⟨t, hdn, hzt⟩
  have hgt : G t := Classical.byContradiction hdn
  refine ⟨d, z, t, hd, hdz, hmust, hzt, hgt, ?_⟩
  by_cases hav : Available H d x
  · have hnbx : ¬b x d := by
      intro hbxd
      rcases hav with ⟨w, hdw⟩
      exact hup.safe x hx d w hdw hbxd hd before
    have hnc : NoCommon R x y d := by
      intro o hRx hRy
      rcases hmust with hfree | hall
      · exact hfree hd
      · exact hnbx (Or.inr ⟨o, hRx, hall o hRy⟩)
    exact Or.inr ⟨hav, hnbx, hnc⟩
  · exact Or.inl ((new_offer_iff step ⟨z, hdz⟩).mp hav)

end Intrinsic.Repair
