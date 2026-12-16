import EffectClass
import FiniteReceipts
import MenuCriterion

set_option autoImplicit false

/-!
# Finite-State Live Service via First-Receipt Logs

Characterizes when a finite-state controller can serve a mandate under routed receipt streams.

This is a non-algorithmic existence equivalence: it preserves `Serves` only, and does not
guarantee identical step-by-step menu choices or a minimal number of memory states. Moreover,
when `supply : B → S → E → Prop` is allowed to read the hidden state `S`, the equivalence
constrains only the controller's receipt memory rather than hidden-state dependence inside
`supply`.
-/

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {supply : B → S → E → Prop} {K : Mandate S E} {route : E → Option M}

/-- Existence of a finite-state live serving controller over routed receipt memory. -/
def FiniteService (H : Presentation D E) (K : Mandate S E) (supply : B → S → E → Prop)
    (route : E → Option M) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (init : V) (pick : V → B),
    FinitePred (fun _ : V => True) ∧ Serves H K supply route step init pick

/-- A first-receipt policy over a finite message alphabet pulls back to a finite-state controller
on duplicate-free logs `Log N`. -/
private theorem finite_service_of_learn
    {N : Type u} {route' : E → Option N}
    (fin : FinitePred (fun _ : N => True))
    (pick : List N → B)
    (ok : Serves H K supply route' learn [] pick) :
    FiniteService H K supply route' :=
  ⟨Log N, updateLog, ⟨[], List.nodup_nil⟩, pick ∘ Subtype.val, finite_log fin,
    ok.pullback (push := updateLog) (start := ⟨[], List.nodup_nil⟩)
      Subtype.val rfl (fun _ _ => rfl)⟩

/-- Finite-state live service over an arbitrary receipt alphabet `M` is equivalent to the
existence of a finite recoding `code : M → F` together with a first-receipt policy `learn` on
the recoded stream. This is a non-algorithmic existence equivalence that preserves `Serves` only
(not step-by-step choices or minimal state count); if `supply` can read the hidden state `S`, the
characterization constrains only the controller's memory. -/
theorem finite_service_iff :
    FiniteService H K supply route ↔
    ∃ (F : Type u) (code : M → F), FinitePred (fun _ : F => True) ∧
      ∃ pick : List F → B, Serves H K supply (fun e => (route e).map code) learn [] pick := by
  constructor
  · rintro ⟨V, step, init, pick, hfin, ok⟩
    have hcoded : Serves H K supply (fun e => (route e).map step) id init pick :=
      (serves_code_iff (route := route) step id).mpr ok
    exact ⟨V → V, step, finite_effects hfin, hcoded.finite_first hfin⟩
  · rintro ⟨F, code, hfin, pick, ok⟩
    rcases finite_service_of_learn hfin pick ok with ⟨V, step, init, sel, hfinV, okV⟩
    exact ⟨V, fun m => step (code m), init, sel, hfinV,
      (serves_code_iff (route := route) code step).mp okV⟩

/-- Over a finite receipt alphabet `M`, finite-state live service is equivalent to the existence of
a first-receipt policy directly on `List M`. This is a non-algorithmic existence equivalence
preserving `Serves` only (not identical choices or minimal state count); if `supply` depends on
the hidden state `S`, only the controller's memory is constrained. -/
theorem finite_alphabet_iff (fin : FinitePred (fun _ : M => True)) :
    FiniteService H K supply route ↔ ∃ pick : List M → B, Serves H K supply route learn [] pick := by
  constructor
  · rintro ⟨_, _, _, _, hfin, ok⟩
    exact ok.finite_first hfin
  · rintro ⟨pick, ok⟩
    exact finite_service_of_learn fin pick ok

end Intrinsic.Repair.Receipt
