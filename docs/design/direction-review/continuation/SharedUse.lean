import ChoiceAndUse
import Transfer

/-!
A downstream test is a well-founded diagram, including all uses of the
same source. The menu need not be finite and the source need not determine
a unique product. All occurrences of the input in one run share its value.
-/
set_option autoImplicit false
namespace ContinuationChoice

open Intrinsic.Formation EvidenceClosure Dao.Core.Observation
open ChoiceTests (Accounts two)

universe u v w
variable {S : Type u} {P : S → Type u} {V : Type u} {X : Type v}

structure Test {S : Type u} (P : S → Type u) where
  nodes : Type u
  graph : Diagram (OpenPorts P) nodes
  wf : WellFounded graph.Earlier

variable (R : Law P V) (source : X → V → Prop)

def usable (x : X) (d : Test P) := MayUse R (source x) d.graph
def supplies (x : X) (v : V) := ∃ w, source x w ∧ Relabels R v w

/-- For each product of y we can fix an alternative and a product of it
before seeing the graph. Different products can require different alternatives. -/
theorem menuCover (U : X → Prop) (y : X) :
    Covers (usable R source) U y ↔
      ∀ v, source y v → ∃ x, U x ∧ supplies R source x v := by
  let pool := fun w => ∃ x, U x ∧ source x w
  have h := mayUse_imp_iff R (source y) pool
  constructor
  · intro covers
    have all := h.mp (by
      intro N D wf works
      obtain ⟨x,hx,w,fromX,run⟩ := covers ⟨N,D,wf⟩ works
      exact ⟨w,⟨x,hx,fromX⟩,run⟩)
    intro v hv
    obtain ⟨w,⟨x,hx,fromX⟩,sim⟩ := all v hv
    exact ⟨x,hx,w,fromX,sim⟩
  · intro all d works
    have send := h.mpr (by
      intro v hv
      obtain ⟨x,hx,w,fromX,sim⟩ := all v hv
      exact ⟨w,⟨x,hx,fromX⟩,sim⟩)
    obtain ⟨w,⟨x,hx,fromX⟩,run⟩ := send _ d.graph d.wf works
    exact ⟨x,hx,w,fromX,run⟩

/-- Generated products with the substitution order suffice in place of
the entire class of graphs, for every history of verified choices. -/
theorem sourceAccount (H : Concern.History X) :
    Accounts (usable R source) H ↔ Accounts (supplies R source) H := by
  have same (U : X → Prop) (y : X) :
      Covers (usable R source) U y ↔ Covers (supplies R source) U y := by
    rw [menuCover]
    constructor
    · rintro h v ⟨w,hw,sim⟩
      obtain ⟨x,hx,z,hz,sim'⟩ := h w hw
      exact ⟨x,hx,z,hz,relabels_trans sim sim'⟩
    · intro h v hv
      exact h v ⟨v,hv,relabels_refl R v⟩
  exact ⟨transfer.mpr (fun U _ y => (same U y).mpr) H,
         transfer.mpr (fun U _ y => (same U y).mp) H⟩

/-- Old options cover the new one exactly when a fixed-end explanation
of this replay is impossible. A positive witness gives a single graph
(the catalogue of v) that defeats every old option at once. -/
theorem newUse {U : X → Prop} {x : X} (hx : U x) (y : X) :
    Accounts (usable R source) (two U hx y) ↔
      ∃ v, source y v ∧ ∀ a, U a → ∀ w, source a w → ¬ Relabels R v w := by
  rw [ChoiceTests.twoIff,menuCover]
  constructor
  · intro no
    exact Classical.byContradiction fun missing => no fun v hv =>
      Classical.byContradiction fun absent =>
        missing ⟨v,hv,fun a ha w hw sim => absent ⟨a,ha,w,hw,sim⟩⟩
  · rintro ⟨v,hv,apart⟩ all
    obtain ⟨a,ha,w,hw,sim⟩ := all v hv
    exact apart a ha w hw sim

/-- All allowed uses of x survive at y exactly when y can replace
each of x's products before any downstream diagram is specified. -/
theorem preserves (x y : X) :
    ContextDominates (fun d a => usable R source a d) x y ↔
      ∀ v, source x v → supplies R source y v := by
  constructor
  · intro pass v hv
    have cov : Covers (usable R source) (· = y) x := fun d ok => ⟨y,rfl,pass d ok⟩
    obtain ⟨a,rfl,found⟩ := (menuCover _ _ _ _).mp cov v hv
    exact found
  · rintro all d ⟨v,hv,run⟩
    obtain ⟨w,hw,relabel⟩ := all v hv
    exact ⟨w,hw,(relabels_iff _ _ _).mp relabel _ _ d.wf run⟩

theorem byProduct {B : Type w} (q : X → B) :
    ExactSummary (fun d x => usable R source x d) q ↔
      ∀ x y, q x = q y → ∀ v, source x v → supplies R source y v := by
  rw [exactSummaryIffFibers]
  constructor
  · exact fun same x y h => (preserves _ _ _ _).mp (fun d => (same x y h d).mp)
  · intro all x y h d
    exact ⟨(preserves _ _ _ _).mpr (all x y h) d,
      (preserves _ _ _ _).mpr (all y x h.symm) d⟩

/-- Arbitrary downstream runs have the same input in all occurrences.
For a single product per option the menu test reduces to substitution. -/
theorem oneProduct (x y : V) :
    Accounts (usable R Eq) (strict y x) ↔ ¬ Relabels R y x := by
  rw [pair,preserves]
  simp [supplies]

/-- A total law may generate different values, but the bare feasibility
of these diagrams can never justify a strict choice. -/
theorem total (h : Total R) (x y : V) :
    ¬ Accounts (usable R Eq) (strict y x) := by
  rw [oneProduct]
  exact fun no => no ((catalogue (Allows R y)).feasible_of_total
    (catalogue_wf _) (pin_total h x))

end ContinuationChoice
