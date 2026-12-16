import ServiceCriterion
import LeastObservation

/-!
# UsableReadings: Reading-Rule Classification and Compression for Aftercare and Joint Feedback

Connects the generic observation-compression framework (`Choices` in `LeastObservation`) to
robust `aftercare` and anonymous `Joint` local-feedback controllers (`ServiceCriterion`):
- `rule_iff`: under unique `good` actions, a reading rule `b` is `Robust` for `aftercare` iff it
  is `valid` for `assignments ... (fun _ _ => True) R`.
- `aftercare_compression_iff`: a summary `obs : O → V` supports a robust `aftercare` rule iff it
  is `enough` for `assignments ... (fun _ _ => True) R`.
- `joint_compression_iff`: specializes `aftercare_compression_iff` to deterministic anonymous
  local feedback (`Snap I C`), classifying which summaries of `observation I C` suffice for
  `Joint` control and bringing `Choices.apart_iff` and `Choices.least_iff` to bear on causal
  observations.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O V : Type u} {D : System S} {H : Presentation D E} {act repair : E → Prop}
  {good fixed : S → E → Prop} {R : S → E → O → Prop}

/-- Under exclusive `act` and `repair`, disjointness, total readings, and unique `good` actions,
a reading rule `b` is robust for `aftercare` iff it is valid for the induced `assignments` choice
problem with `pick := fun _ _ => True`. -/
theorem rule_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (total : ∀ x e, ∃ o, R x e o)
    (unique : ∀ z d e, good z d → good z e → d = e) (b : O → Prop) :
    Robust H (aftercare H act repair good fixed) R b ↔
      (assignments H act repair good fixed (fun _ _ => True) R).valid b := by
  constructor
  · intro run
    exact run.valid_assignments total ex once
      (fun _ _ hnr ho hg _ =>
        (aftercare_at_offer (run.upper total) (fun _ _ h => Or.inl h) ex unique ho hnr).mpr hg)
      (fun _ _ _ _ _ => trivial)
  · intro h
    exact assignments_robust h ex once sep

/-- A reading summary `obs : O → V` supports a robust `aftercare` rule iff it is `enough` for
`assignments H act repair good fixed (fun _ _ => True) R`. -/
theorem aftercare_compression_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (total : ∀ x e, ∃ o, R x e o)
    (unique : ∀ z d e, good z d → good z e → d = e) (obs : O → V) :
    (∃ b : V → Prop, Robust H (aftercare H act repair good fixed) R (fun o => b (obs o))) ↔
      (assignments H act repair good fixed (fun _ _ => True) R).enough obs := by
  constructor
  · rintro ⟨b, hrun⟩
    exact ⟨b, (rule_iff (fixed := fixed) ex once sep total unique (fun o => b (obs o))).mp hrun⟩
  · rintro ⟨b, hval⟩
    exact ⟨b, (rule_iff (fixed := fixed) ex once sep total unique (fun o => b (obs o))).mpr hval⟩

/-- A summary `obs` of `observation I C` supports a `Joint` anonymous local-feedback controller
via `decideOn` iff `obs` is `enough` for `assignments` under `Snap I C`. -/
theorem joint_compression_iff (I : Feed H) (C : E → E → Prop)
    (ex : Exclusive H act) (once : Exclusive H repair) (sep : ∀ d, act d → ¬repair d)
    (unique : ∀ z d e, good z d → good z e → d = e)
    (obs : Report.{u} × (Report.{u} → Prop) → V) :
    (∃ b : V → Prop, Joint I C act repair good fixed
      (decideOn (aftercare H act repair good fixed) (fun o => b (obs o)) (observation I C))) ↔
    (assignments H act repair good fixed (fun _ _ => True) (Snap I C)).enough obs := by
  have htotal : ∀ x e, ∃ o, Snap I C x e o := fun x e => ⟨observation I C x e, rfl⟩
  rw [← aftercare_compression_iff (good := good) (fixed := fixed) (R := Snap I C)
    ex once sep htotal unique obs]
  constructor
  · rintro ⟨b, hjoint⟩
    refine ⟨b, fun p hp => ?_⟩
    have hpeq : p = observation I C := by
      funext x e
      exact (hp x e).symm
    rw [hpeq]
    exact hjoint.2
  · rintro ⟨b, hrob⟩
    exact ⟨b,
      feedback_iff.mpr ⟨fun o => b (obs o), fun _ _ => Iff.rfl⟩,
      hrob (observation I C) (fun _ _ => rfl)⟩

end Intrinsic.Repair
