import Dao.Core.Observation
import ChoiceTests

/-!
When can a record of choices supported by attainable outcomes be explained
using only a summary? Use the original menus, including explicit rejections.
The tests below describe possible evidence, not decisions caused by the model.
-/

set_option autoImplicit false
namespace ContinuationChoice

open Dao.Core.Observation EvidenceClosure
open ChoiceTests (Accounts)

universe u v w
variable {X : Type u} {T : Type v} {B : Type w}
variable {M : X → T → Prop} {N : X → B → Prop} {x y : X}

/-- Read the transfer theorem in terms of what menus can cover. -/
theorem transfer :
    (∀ H, Accounts N H → Accounts M H) ↔
      ∀ U : X → Prop, (∃ a, U a) → ∀ y, Covers M U y → Covers N U y :=
  ChoiceTests.allIff.trans (Coverage.transferIff.symm.trans Coverage.coverIff)

/-- An ordinary report is a single outcome per option. All readings of
the continuation tests can be recovered exactly iff every account is still
explainable by a fixed preorder on the reports. The preorder can depend on H. -/
theorem summary (M : X → T → Prop) (q : X → B) :
    ExactSummary (fun t x => M x t) q ↔ ∀ H, Accounts M H → Concern.Fits q H := by
  have e (H) : Concern.Fits q H ↔ Accounts (ConcernTransfer.outcome q) H :=
    (ConcernTransfer.fits q H).trans ChoiceTests.signsIff.symm
  simp only [e,transfer,exactSummaryIffFibers]
  constructor
  · intro same V _ y c t yt
    obtain ⟨x,hx,eq⟩ := c (q y) rfl
    exact ⟨x,hx,(same x y eq t).mpr yt⟩
  · intro cover x y eq t
    have keep (a b : X) (h : q a = q b) (atA : M a t) : M b t := by
      obtain ⟨z,rfl,ok⟩ := cover (fun z => z = b) ⟨b,rfl⟩ a
        (fun _ p => ⟨b,rfl,h.symm.trans p⟩) t atA
      exact ok
    exact ⟨keep x y eq,keep y x eq.symm⟩

/-- One menu in which y is confirmed best and x explicitly is not. -/
abbrev strict (y x : X) := ChoiceTests.only (ChoiceTests.pair y x)

/-- x can be substituted for y without losing any continuation exactly
when no fixed family of attainable ends can explain this strict test for y. -/
theorem pair :
    Accounts M (strict y x) ↔ ¬ ContextDominates (fun t a => M a t) y x := by
  rw [strict,ChoiceTests.pairIff]
  constructor
  · rintro ⟨t,p,n⟩ keep
    exact n (keep t p)
  · intro lost
    exact Classical.byContradiction fun miss =>
      lost fun t h => Classical.byContradiction fun n => miss ⟨t,h,n⟩

/-- A single reading cannot justify a strict distinction inside a fiber. -/
theorem sameReport {q : X → B} (h : q x = q y) :
    ¬ Concern.Fits q (strict y x) := by
  rw [ConcernTransfer.fits, ← ChoiceTests.signsIff, pair]
  exact fun bad => bad (fun _ p => h.trans p)

end ContinuationChoice
