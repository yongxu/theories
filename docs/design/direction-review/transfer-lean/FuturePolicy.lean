import Horizon
import FutureEvents

/-!
# From unlabelled future possibilities to a policy under partial observation

Only here add a channel with actual requests and actions. A request
may cover a different family of combinations at each possible source.
We test a single response *before* quantifying over outcomes, cared-for
combinations and their subfamilies. Nothing forces a later request.
-/

namespace FuturePolicy

open Possibility Responsible Horizon Dao.Core.Handoff

universe u v
variable {S R A O : Type u} {E : Type v}
  (D : Intrinsic.System S) (a : E → S) (care : R → S → List E → Prop)

def protect (d : R) (s t : S) :=
  ∀ xs, care d s xs → Can D a s xs → Can D a t xs

def inspect (k : Nat) (d : R) (s t : S) :=
  ∀ xs, care d s xs → Checks D a s xs (k+1) → Checks D a t xs k

theorem inspectIff {k : Nat} (det : Detects D a k) (d : R) {s t : S}
    (active : ∀ s, D.Reach D.root s) (step : D.Reach s t) :
    protect D a care d s t ↔ inspect D a care k d s t := by
  have short := atSource det (fun e => active (a e)) (active s)
  constructor
  · intro h xs need possible us sub _
    obtain ⟨u,tu,ok⟩ := h xs need ((short xs).mpr possible)
    exact ⟨u,tu,fun e m => ok e (sub m)⟩
  · exact fun check xs need ok => along det (active s) step ok (check xs need ((short xs).mp ok))

variable (L : Channel S R A O) (due : Range S → R → Prop)

/-- It suffices for each implemented action to be a finite physical
continuation. One label need not denote a single event. -/
def Physical := ∀ d s b t, (L.move d).step s b t → D.Reach s t

theorem samePolicy {k : Nat} (det : Detects D a k) (active : ∀ s, D.Reach D.root s)
    (steps : Physical D L) (X : Range S) (rule : Range S → R → Option A) :
    Serves L due (protect D a care) X rule ↔ Serves L due (inspect D a care k) X rule := by
  constructor <;> intro serves Y path d req
  · obtain ⟨b,take,enabled,safe⟩ := serves Y path d req
    exact ⟨b,take,enabled,fun s hs t st =>
      (inspectIff D a care det d active (steps d s b t st)).mp (safe s hs t st)⟩
  · obtain ⟨b,take,enabled,safe⟩ := serves Y path d req
    exact ⟨b,take,enabled,fun s hs t st =>
      (inspectIff D a care det d active (steps d s b t st)).mpr (safe s hs t st)⟩

/-- All finite horizons, all attainable reports, and only the
short combinations. There is no finite cap on the horizons. -/
theorem fromTests (h : D.Laws) {k : Nat}
    (joint : Helly D (fun e : D.Event => e.val) (k+1)) (steps : Physical D L)
    (menu : Menu L due) (want : R → S → List D.Event → Prop) (X : Range S) :
    (∃ rule, Serves L due (protect D (fun e => e.val) want) X rule) ↔
      ∀ n, through L due (inspect D (fun e => e.val) want k) n X := by
  have det := (FutureEvents.arityIff h k).mpr joint
  apply Iff.trans _ (readyIffAll L due _ menu X)
  apply Iff.trans _ (policyIff L due _ X).symm
  exact ⟨fun ⟨r,p⟩ => ⟨r,(samePolicy D _ want L due det h.rooted steps X r).mp p⟩,
    fun ⟨r,p⟩ => ⟨r,(samePolicy D _ want L due det h.rooted steps X r).mpr p⟩⟩

#print axioms inspectIff
#print axioms samePolicy
#print axioms fromTests

end FuturePolicy
