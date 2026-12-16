import TwoIncomingEdges
import ActOnTheReport

/-! Same current incident records, same number, direction and recipient
of messages. Choosing the same action in the two cases cannot leave U
present in both. Keeping the actual route is enough at this step. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

abbrev Reading := Site × Finset (G × Bool) × Nat
def pooled (s : Site) (p : G) : Reading :=
  (view (remove s p) {J,M}, (routes s p).image (fun t => (t.1,t.2.1)), (routes s p).card)

def afterChoice (p : G) (go : Bool) : Site :=
  if go then Ties.act (remove shared p) (J,M) else remove shared p

theorem incoming :
    routes shared U = {(M,true,A)} ∧ routes shared B = {(M,true,P)} ∧ A ≠ P ∧
    twiceAt true A U = M ∧ twiceAt true P B = M ∧ child (J,M) = U := by
  decide

theorem indistinguishable :
    pooled shared U = pooled shared B ∧
    receives shared U = {M} ∧ receives shared B = {M} ∧
    sever shared ∅ U = {(J,M)} ∧ sever shared ∅ B = {(J,M)} ∧
    options (remove shared U) = {(J,M)} ∧ options (remove shared B) = {(J,M)} := by
  have a : view (remove shared U) {J,M} = view (remove shared B) {J,M} := by
    simp only [scene_eq]; decide
  obtain ⟨u,b,_⟩ := incoming
  refine ⟨by simp only [pooled,a,u,b,image_singleton,card_singleton],?_⟩
  decide

theorem opposite (g : Bool) :
    (U ∈ (afterChoice U g).here ↔ g = true) ∧
    (U ∈ (afterChoice B g).here ↔ g = false) := by
  cases g <;> decide

theorem preserved :
    selective shared U = {(J,M)} ∧ selective shared B = ∅ ∧
    (afterChoice U true).here = shared.here ∧
    (afterChoice B false).here = shared.here.erase B := by
  obtain ⟨_,_,_,a,b,_⟩ := indistinguishable
  have m : child (J,M) = U := incoming.2.2.2.2.2
  refine ⟨?_,?_,?_,rfl⟩
  · ext e
    rw [pass_exact,a,mem_singleton]
    exact ⟨And.left,fun h => ⟨h,by rw [h,m]⟩⟩
  · ext e
    simp only [pass_exact,b,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,g⟩
    exact at_rest.2.2.2.2.2 (m.symm.trans g)
  · decide

theorem actual_choice :
    Lit (remove shared U) (onLoss shared ∅ U) (J,M) ∧
    (∀ l, Fires (remove shared B) (onLoss shared ∅ B) l → l = []) ∧
    U ∈ (afterChoice U true).here ∧ U ∈ (afterChoice B false).here ∧
    U ∉ (afterChoice B true).here := by
  obtain ⟨a,b,_⟩ := preserved
  refine ⟨⟨ready_iff.mpr ?_,?_⟩,fun _ => not_started b,?_⟩
  · rw [indistinguishable.2.2.2.2.2.1]; exact mem_singleton_self _
  · simp [onLoss,a]
  · decide

end Composite.Possibility.Four.Echo.Linked.Crossing
