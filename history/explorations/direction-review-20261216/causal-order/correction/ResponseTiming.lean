import FirstResponse
import LateObservation

/-!
# ResponseTiming: Immediate vs. One-Step Lagged First Response on an Actual Failure

Compares immediate anonymous local feedback (`Feedback I C`) against one-step lagged local
observation (`lagged I C`) on an actual failure step `AddsOne H q x y` (`G x`, `¬G y`,
`¬repair q`), without assuming `Exclusive H repair`:
- `feedback_first_response`: under immediate local feedback, the first repair step `d` at `y`
  either is an immediate causal successor of `q` (`(immediate H).input q d`), or was already
  available and withheld at `x` while receiving a `Fresh` signal from `q` along `C`.
- `lagged_first_response`: under `lagged I C`, any repair already available at `x` shares
  `observation I C x d` between `x` and `y`, ruling out the pre-available branch so the first
  response must be an immediate causal successor of `q`.
- `lagged_impossible`: from any `Unspent H repair x` state stepping across `AddsOne H q x y`
  into `¬G y`, if no available `repair` at `y` is an immediate causal successor of `q`, then
  no rule is `Robust` for `recovery repair G` under `lagged I C`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Exact singleton readings `obs x e = o` lift a reactive rule to `Robust`, with both
`mayOpen` and `mustOpen` coinciding with the original gate `b`. -/
private theorem robust_exact {O : Type u} {K : Mandate S E} {obs : S → E → O}
    {b : S → E → Prop} {rule : O → Prop}
    (hrule : ∀ x e, b x e ↔ K.free e ∨ rule (obs x e)) (ok : Reacts H K b) :
    Robust H K (fun x e o => obs x e = o) rule ∧
    mayOpen K (fun x e o => obs x e = o) rule = b ∧
    mustOpen K (fun x e o => obs x e = o) rule = b := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp_eq : p = obs := by
      funext x e
      exact (hp x e).symm
    have hdec : decideOn K rule p = b := by
      funext x e
      apply propext
      rw [decideOn, hp_eq]
      exact (hrule x e).symm
    exact hdec.symm ▸ ok
  · funext x e
    apply propext
    rw [mayOpen, hrule x e]
    constructor
    · rintro (hfree | ⟨_, hEq, hro⟩)
      · exact Or.inl hfree
      · exact Or.inr (hEq.symm ▸ hro)
    · rintro (hfree | hro)
      · exact Or.inl hfree
      · exact Or.inr ⟨obs x e, rfl, hro⟩
  · funext x e
    apply propext
    rw [mustOpen, hrule x e]
    constructor
    · rintro (hfree | hall)
      · exact Or.inl hfree
      · exact Or.inr (hall (obs x e) rfl)
    · rintro (hfree | hro)
      · exact Or.inl hfree
      · exact Or.inr fun _ hEq => hEq ▸ hro

/-- On an actual failure step `AddsOne H q x y` (`G x`, `¬G y`, `¬repair q`), an immediate
local-feedback controller for `recovery repair G` responds at `y` with a repair `d` that is
either an immediate causal successor of `q`, or was already available and withheld at `x`
while receiving a `Fresh` signal from `q` along `C`. -/
theorem feedback_first_response {I : Feed H} {C : E → E → Prop} {G : S → Prop}
    {repair : E → Prop} {b : S → E → Prop}
    (fb : Feedback I C (fun d => ¬ repair d) b)
    (ok : Reacts H (recovery repair G) b) {x y : S} {q : E}
    (hx : (gated H b).Reach D.root x)
    (step : AddsOne H q x y) (env : ¬ repair q) (before : G x) (bad : ¬ G y) :
    ∃ d z t, repair d ∧ AddsOne H d y z ∧ b y d ∧
      (active H (recovery repair G) b).Reach z t ∧ G t ∧
      ((immediate H).input q d ∨ (Available H d x ∧ ¬ b x d ∧ Fresh I C x d q)) := by
  rcases feedback_iff.mp fb with ⟨rule, hrule⟩
  rcases robust_exact (obs := observation I C) (rule := rule) hrule ok with ⟨hrob, hmay, hmust⟩
  have hx' :
      (gated H (mayOpen (recovery repair G) (fun z e o => observation I C z e = o) rule)).Reach
        D.root x :=
    hmay.symm ▸ hx
  rcases hrob.first_response (fun z e => ⟨observation I C z e, rfl⟩) hx' step env before bad with
    ⟨d, z, t, hd, hadd, hmust_yd, hreach, hgt, hbranch⟩
  rw [hmust] at hmust_yd
  rw [hmust] at hreach
  refine ⟨d, z, t, hd, hadd, hmust_yd, hreach, hgt, ?_⟩
  rcases hbranch with himm | ⟨hav, hnb, hnc⟩
  · exact Or.inl himm
  · rw [hmay] at hnb
    refine Or.inr ⟨hav, hnb, (atomic_difference step).mp ?_⟩
    intro heq
    exact hnc (observation I C x d) rfl heq.symm

/-- Admissible readings at `(x, d)` allowing up to one-step lag: either the current observation
at `x`, or the observation at any one-step predecessor `z` where `d` was already available. -/
def lagged (I : Feed H) (C : E → E → Prop) (x : S) (d : E)
    (o : Report.{u} × (Report.{u} → Prop)) : Prop :=
  observation I C x d = o ∨
    ∃ z, D.step z x ∧ Available H d z ∧ observation I C z d = o

/-- Every `(x, d)` admits at least its current reading under `lagged I C`. -/
theorem lagged_total (I : Feed H) (C : E → E → Prop) : ∀ x d, ∃ o, lagged I C x d o :=
  fun x d => ⟨observation I C x d, Or.inl rfl⟩

/-- Under one-step lagged observation `lagged I C`, any robust rule for `recovery repair G`
must meet an actual failure step `AddsOne H q x y` with a repair `d` that is an immediate
causal successor of `q`. -/
theorem lagged_first_response {I : Feed H} {C : E → E → Prop} {G : S → Prop}
    {repair : E → Prop} {rule : (Report.{u} × (Report.{u} → Prop)) → Prop}
    (ok : Robust H (recovery repair G) (lagged I C) rule) {x y : S} {q : E}
    (hx : (gated H (mayOpen (recovery repair G) (lagged I C) rule)).Reach D.root x)
    (step : AddsOne H q x y) (env : ¬ repair q) (before : G x) (bad : ¬ G y) :
    let K := recovery repair G
    let R := lagged I C
    ∃ d z t, repair d ∧ AddsOne H d y z ∧ mustOpen K R rule y d ∧
      (active H K (mustOpen K R rule)).Reach z t ∧ G t ∧ (immediate H).input q d := by
  rcases ok.first_response (lagged_total I C) hx step env before bad with
    ⟨d, z, t, hd, hadd, hmust, hreach, hgt, himm | ⟨hav, _, hnc⟩⟩
  · exact ⟨d, z, t, hd, hadd, hmust, hreach, hgt, himm⟩
  · exact False.elim (hnc (observation I C x d) (Or.inl rfl) (Or.inr ⟨x, step.1, hav, rfl⟩))

/-- From an unspent state `x` stepping via `AddsOne H q x y` from `G x` to `¬G y`, if no
repair available at `y` is an immediate causal successor of `q`, then no rule is `Robust`
for `recovery repair G` under `lagged I C`. -/
theorem lagged_impossible (I : Feed H) (C : E → E → Prop) {G : S → Prop} {repair : E → Prop}
    {x y : S} {q : E}
    (unspent : Unspent H repair x) (step : AddsOne H q x y)
    (env : ¬ repair q) (before : G x) (bad : ¬ G y)
    (no_direct : ∀ d, repair d → Available H d y → ¬ (immediate H).input q d) :
    ¬ ∃ rule, Robust H (recovery repair G) (lagged I C) rule := by
  rintro ⟨rule, ok⟩
  have hfree : ∀ z d, ¬ repair d → mayOpen (recovery repair G) (lagged I C) rule z d :=
    fun _ _ hnr => Or.inl hnr
  have hx : (gated H (mayOpen (recovery repair G) (lagged I C) rule)).Reach D.root x :=
    reach_of_no_act hfree unspent
  rcases lagged_first_response ok hx step env before bad with
    ⟨d, z, _, hd, hadd, _, _, _, himm⟩
  exact no_direct d hd ⟨z, hadd⟩ himm

end Intrinsic.Repair
