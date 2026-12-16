import UncertainRead
import ForcedNotice

/-!
# UnavailableMail: Collapse of Robust Control to Notice-Free Control Under Bare Readings

For an arbitrary reactive `Mandate` (not merely single-shot repair), if every actually available
candidate action admits a bare (empty-notice) reading and every admissible reading preserves the
action's own causal report `I.view d`, then a rule robust against all admissible readings exists
iff a reactive controller exists that ignores side-channel mail altogether (`WithoutMail`).

Scope note: `Robust` quantifies universally over all admissible reading realizations with
independent per-`(x, d)` choice points, which in particular includes the system-wide empty-notice
(bare-reading) mode on all available actions.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

private theorem gatedEq {b c : S → E → Prop}
    (eq : ∀ x e, Available H e x → (b x e ↔ c x e)) :
    gated H b = gated H c := by
  have hstep : (fun x y => ∃ e, AddsOne H e x y ∧ b x e) =
      (fun x y => ∃ e, AddsOne H e x y ∧ c x e) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨e, hadd, hb⟩
      exact ⟨e, hadd, (eq x e ⟨y, hadd⟩).mp hb⟩
    · rintro ⟨e, hadd, hc⟩
      exact ⟨e, hadd, (eq x e ⟨y, hadd⟩).mpr hc⟩
  unfold gated
  exact congrArg (fun st => System.mk D.root st) hstep

/-- Two admission predicates that agree on all physically available `(x, e)` pairs induce the
same gated and active transition systems, hence the same reactive correctness for any mandate. -/
theorem Reacts.congr {K : Mandate S E} {b c : S → E → Prop}
    (h : Reacts H K b) (eq : ∀ x e, Available H e x → (b x e ↔ c x e)) : Reacts H K c := by
  have hg : gated H b = gated H c := gatedEq eq
  have ha : active H K b = active H K c :=
    gatedEq fun x e hav =>
      ⟨fun ⟨hb, hno⟩ => ⟨(eq x e hav).mp hb, hno⟩,
       fun ⟨hc, hno⟩ => ⟨(eq x e hav).mpr hc, hno⟩⟩
  refine
    { safe := ?_
      progress := ?_ }
  · intro x hx e y hadd hc
    rw [← hg] at hx
    exact h.safe x hx e y hadd ((eq x e ⟨y, hadd⟩).mpr hc)
  · intro x hx
    rw [← hg] at hx
    rw [← ha]
    exact h.progress x hx

/-- Existence of a reactive controller for `K` that reads only each action's own causal report
`I.view e` and never consults side-channel notices. -/
abbrev WithoutMail (I : Feed H) (K : Mandate S E) : Prop :=
  ∃ rule : Report.{u} → Prop, Reacts H K (fun _ e => K.free e ∨ rule (I.view e))

/-- Under universal quantification over all pointwise independent realizations of `R` (including
the system-wide empty-notice mode where every available action reads `bare (I.view d)`), if every
admissible reading preserves `I.view d`, then robust controllability under `R` is equivalent to
controllability without any side-channel mail (`WithoutMail`). -/
theorem without_mail (I : Feed H) (K : Mandate S E)
    (R : S → E → (Report.{u} × (Report.{u} → Prop)) → Prop)
    (total : ∀ x d, ∃ o, R x d o)
    (own : ∀ x d o, R x d o → o.1 = I.view d)
    (blank : ∀ x d, Available H d x → R x d (bare (I.view d))) :
    (∃ rule, Robust H K R rule) ↔ WithoutMail I K := by
  constructor
  · rintro ⟨rule, hrob⟩
    have hchoice : ∀ x d, ∃ o, R x d o ∧ (Available H d x → o = bare (I.view d)) := by
      intro x d
      by_cases hav : Available H d x
      · exact ⟨bare (I.view d), blank x d hav, fun _ => rfl⟩
      · rcases total x d with ⟨o, hR⟩
        exact ⟨o, hR, fun h => False.elim (hav h)⟩
    let p : S → E → (Report.{u} × (Report.{u} → Prop)) := fun x d => Classical.choose (hchoice x d)
    have hp : Samples R p := fun x d => (Classical.choose_spec (hchoice x d)).1
    refine ⟨fun r => rule (bare r), (hrob p hp).congr fun x e hav => ?_⟩
    have hpe : p x e = bare (I.view e) := (Classical.choose_spec (hchoice x e)).2 hav
    change (K.free e ∨ rule (p x e)) ↔ (K.free e ∨ rule (bare (I.view e)))
    rw [hpe]
  · rintro ⟨rule, hreact⟩
    refine ⟨fun o => rule o.1, fun p hp => hreact.congr fun x e _ => ?_⟩
    have hown : (p x e).1 = I.view e := own x e (p x e) (hp x e)
    change (K.free e ∨ rule (I.view e)) ↔ (K.free e ∨ rule (p x e).1)
    rw [hown]

/-- If every event transmitted by channel `C` is causally maximal (a sink), then for any positive
causal-chain lag `n + 1` and any reactive mandate `K`, a controller robust against all admissible
lagged readings (under universal quantification over independent per-`(x, d)` reading choices,
which includes the system-wide empty-notice mode) exists iff a notice-free controller
(`WithoutMail I K`) exists. -/
theorem sink_iff (I : Feed H) (C : E → E → Prop) (K : Mandate S E)
    (sinks : ∀ e d, C e d → ∀ f, ¬H.net.prec e f) (n : Nat) :
    (∃ rule, Robust H K (chainLag I C (n + 1)) rule) ↔ WithoutMail I K :=
  without_mail I K (chainLag I C (n + 1))
    (chain_total I C (n + 1))
    (fun _ _ _ h => by
      rcases h with ⟨_, _, _, _, hobs⟩
      cases hobs
      rfl)
    (fun _ _ hav => sinks_bare I sinks n hav)

end Intrinsic.Repair
