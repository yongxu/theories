import BothGoneAtOnce

/-! When exactly does a current report of a withdrawal answer a question about an initially present result? Old withdrawal records for this result are excluded. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {f : Call H}

/-- Check whether a visible cut has this product. It is not necessary
that the name of the product still be visible in the neighborhood. -/
def sawLoss (t : Scene H) (e : Call H) (x : H) :=
  ∃ f ∈ (view t (one t e)).cuts, child f = x

instance (s : Scene H) (e : Call H) (x : H) : Decidable (sawLoss s e x) := by
  unfold sawLoss;infer_instance

def onOneSide (t : Scene H) (e f : Call H) := f.1 ∈ one t e ∨ f.2 ∈ one t e

instance (t : Scene H) (e f : Call H) : Decidable (onOneSide t e f) := by
  unfold onOneSide;infer_instance

theorem noEarlier (no : ∀ g ∈ s.cuts, child g ≠ x) (e : Call H) : ¬ sawLoss s e x := by
  rintro ⟨g,k,u⟩
  exact no g (mem_filter.mp k).1 u

theorem goneJustNow (live : x ∈ s.here) (h : enabled s.here f.1 f.2) :
    x ∉ (act s f).here ↔ child f = x := by
  rw [matter,step,if_pos h]
  by_cases a : child f = x
  · subst x;exact iff_of_true (fun v => (target _ _).mp v live) rfl
  exact iff_of_false (fun v => v ((other _ (Ne.symm a)).mpr live)) a

theorem newReport (live : x ∈ s.here) (no : ∀ g ∈ s.cuts, child g ≠ x)
    (h : enabled s.here f.1 f.2) (e : Call H) :
    sawLoss (act s f) e x ↔ child f = x ∧ onOneSide (act s f) e f := by
  constructor
  · rintro ⟨g,k,gx⟩
    obtain ⟨cutHere,seen⟩ := mem_filter.mp k
    have sub : (act s f).cuts ⊆ insert f s.cuts := by
      rw [act,if_pos h]
      split
      · exact filter_subset _ _
      exact (erase_subset _ _).trans (subset_insert _ _)
    have eq := (mem_insert.mp (sub cutHere)).resolve_right (fun b => no g b gx)
    subst g
    exact ⟨gx,seen⟩
  rintro ⟨rfl,seen⟩
  refine ⟨f,mem_filter.mpr ⟨?_,seen⟩,rfl⟩
  rw [act,if_pos h,if_pos live]
  refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
  exact fun b => b.elim (fun q => (twoChildren h.2.2).1 q.symm)
    (fun q => (twoChildren (Ne.symm h.2.2)).2 q.symm)

def possibleContacts (s : Scene H) :=
  (s.here ×ˢ s.here).filter (fun f => enabled s.here f.1 f.2)

theorem possibleExactly : f ∈ possibleContacts s ↔ enabled s.here f.1 f.2 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩

def causes (s : Scene H) (x : H) := (possibleContacts s).filter (fun f => child f = x)

def coveredBy (s : Scene H) (e : Call H) (x : H) :=
  ∀ f ∈ causes s x, Ready (act s f) e → onOneSide (act s f) e f

instance (s : Scene H) (e : Call H) (x : H) : Decidable (coveredBy s e x) := by
  unfold coveredBy;infer_instance

/-- Exact at the chosen pair, conditional on it still being able to act.
The first two premises concern the starting situation, not which
external contact, if any, will be chosen. -/
theorem coverage (live : x ∈ s.here) (no : ∀ g ∈ s.cuts, child g ≠ x) :
    (∀ f, enabled s.here f.1 f.2 → Ready (act s f) e →
        (sawLoss (act s f) e x ↔ x ∉ (act s f).here)) ↔ coveredBy s e x := by
  constructor
  · intro works f v ready
    obtain ⟨valid,eq⟩ := mem_filter.mp v
    have h := possibleExactly.mp valid
    have seen := (works f h ready).mpr ((goneJustNow live h).mpr eq)
    exact ((newReport live no h e).mp seen).2
  intro sees f valid ready
  rw [newReport live no valid,goneJustNow live valid]
  exact ⟨And.left,fun eq => ⟨eq,sees f (mem_filter.mpr ⟨possibleExactly.mpr valid,eq⟩) ready⟩⟩

end Composite.Ties.Returns
