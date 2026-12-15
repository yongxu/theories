import ServiceCriterion
import CommitmentRisk
import ConsumedInput

/-!
# UsableAfter: Combining Local-Feedback Coverage with Downstream After-Use Compatibility

Combines `ServiceCriterion`, `CommitmentRisk`, and `ConsumedInput` into a single-gate
characterization of when an anonymous local-feedback controller satisfies both the external
aftercare condition `fixed` and downstream post-use switchability `AfterUse R (v c) (v k)`
from every at-risk commitment `c` to a replacement event `k`:

- `usable_after_iff`: existence of a single `Joint` controller for
  `fun x c => fixed x c ∧ AfterUse R (v c) (v k)` coincides with `Coverage` for `fixed` under
  `Snap I C` together with the single-diagram `Continues` trial condition for every `c` in `Risk`.
- `paired_stable`: for `EitherAct a b` tracking `disputed H q s`, if neither `q` nor `s` is a
  `repair` event, then `NoRelabel` holds automatically because `repair` steps leave `disputed H q s`
  unchanged.

Scope and limits:
- `v : E → M` is supplied as a parameter giving the actual interface value seen downstream; this
  general theorem does not derive `v` from the anonymous feed `I` (concrete instances establish
  that link separately).
- `fixed` is an external post-hoc condition and does not assert that `k` itself must occur.
- `AfterUse R (v c) (v k)` fixes the already-consumed inner input at `v c` (`pin R (v c)`) and
  locks any downward-closed prefix already influenced by it, asking whether every well-founded
  receiver that could continue with the same value `v c` on the unused outer input can instead
  consume `v k`; it never reassigns already-consumed inputs from scratch.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System Intrinsic.Formation Handoff

universe u

variable {S E M A : Type u} {P : A → Type u} {D : System S} {H : Presentation D E}
  {act repair : E → Prop} {good fixed gate : S → E → Prop}

/-- Existence of a single `Joint` local-feedback controller satisfying both `fixed` and
downstream `AfterUse R (v c) (v k)` coincides with `Coverage` for `fixed` under `Snap I C`
together with the single-diagram `Trial` continuation condition on every `c` in `Risk`. -/
theorem usable_after_iff (I : Feed H) (C : E → E → Prop) (R : Law P M) (v : E → M) (k : E)
    (ex : Exclusive H act) (once : Exclusive H repair)
    (sep : ∀ d, act d → ¬repair d) (steady : NoRelabel H act repair good)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    (∃ b, Joint I C act repair good
      (fun x c => fixed x c ∧ AfterUse R (v c) (v k)) b) ↔
    Coverage H act repair good fixed (fun _ _ => True) (Snap I C) ∧
      ∀ c, Risk H act repair good c →
        Continues (pin R (v c)) (Trial (pin R (v c)) (fun y => y = v c))
          (Agreed (pin R (v c)) (fun y => y = v c)) (fun t => t.1 ⟨v c, rfl⟩) (v k) := by
  constructor
  · rintro ⟨b, hb⟩
    rcases (joint_stronger_iff (fixed := fixed) (Q := fun c => AfterUse R (v c) (v k))
      ex once steady unique).mp hb with ⟨hb0, hq⟩
    exact ⟨(joint_coverage_iff (fixed := fixed) I C ex once sep unique).mp ⟨b, hb0⟩,
      fun c hc => (after_use_trial R (v c) (v k)).mp (hq c hc)⟩
  · rintro ⟨hcov, hcont⟩
    rcases (joint_coverage_iff (fixed := fixed) I C ex once sep unique).mpr hcov with ⟨b, hb0⟩
    exact ⟨b, (joint_stronger_iff (fixed := fixed) (Q := fun c => AfterUse R (v c) (v k))
      ex once steady unique).mpr
      ⟨hb0, fun c hc => (after_use_trial R (v c) (v k)).mpr (hcont c hc)⟩⟩

/-- When neither `q` nor `s` is a `repair` event, `repair` steps leave `disputed H q s` invariant
and therefore never relabel an unsatisfied `EitherAct a b` choice from `¬wanted` to `wanted`. -/
theorem paired_stable {a b q s : E} (hq : ¬repair q) (hs : ¬repair s) :
    NoRelabel H (EitherAct a b) repair (wanted a b (disputed H q s)) := by
  intro x d y c hadd hd _ _ hng hgy
  have hsq : H.seen y q ↔ H.seen x q :=
    ⟨fun hyq => ((hadd.seen q).mp hyq).elim id fun h => False.elim (hq (h.symm ▸ hd)),
     fun hxq => (hadd.seen q).mpr (Or.inl hxq)⟩
  have hss : H.seen y s ↔ H.seen x s :=
    ⟨fun hys => ((hadd.seen s).mp hys).elim id fun h => False.elim (hs (h.symm ▸ hd)),
     fun hxs => (hadd.seen s).mpr (Or.inl hxs)⟩
  have hdisp : disputed H q s y ↔ disputed H q s x :=
    ⟨fun ⟨hyq, hnys⟩ => ⟨hsq.mp hyq, fun hxs => hnys (hss.mpr hxs)⟩,
     fun ⟨hxq, hnxs⟩ => ⟨hsq.mpr hxq, fun hys => hnxs (hss.mp hys)⟩⟩
  exact hng (hgy.imp
    (fun h1 => ⟨h1.1, fun hdx => h1.2 (hdisp.mpr hdx)⟩)
    (fun h2 => ⟨h2.1, hdisp.mp h2.2⟩))

end Intrinsic.Repair
