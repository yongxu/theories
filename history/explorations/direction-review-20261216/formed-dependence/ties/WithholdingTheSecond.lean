import TheCallThatWaits
import WhoCanComeBack

/-! Same origin, same single message, same first useful act.
The arithmetic test keeps U but blocks a real opportunity for D
even if one waits until there are no more triggered contacts. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def asleep := omitCall (leftAfter true) chooseD
def markedFirst := forward expanded ∅ (T,X)
def markedNext := forward twoOpen markedFirst chooseU

set_option maxRecDepth 2200 in
theorem filtered :
    (∀ f, Lit twoOpen markedFirst f ↔ f = chooseU) ∧
    markedNext = (leftAfter true).calls.erase chooseD ∧
    options asleep = nextFour ∧ D ∉ harvest asleep ∧ C ∈ harvest asleep ∧
    (harvest asleep).card + 5 = weight asleep := by
  have m : markedFirst = {chooseU} := two_replies.2.2.2.2.2.2.2.1
  refine ⟨?_,?_⟩
  · intro f
    exact ⟨fun h => mem_singleton.mp (m ▸ h.2),fun k => k.symm ▸ which_starts.2.2.1⟩
  · rw [markedNext,m]; decide

theorem mark_stays_off (l : Script G) (h : Fires (leftAfter true) markedNext l) :
    Ready (sceneAfter (leftAfter true) l) chooseD ∧
    chooseD ∉ marksAfter (leftAfter true) markedNext l ∧
    D ∉ (sceneAfter (leftAfter true) l).here := by
  have k : Pending (leftAfter true) chooseD (delayed true) := (can_be_delayed true).1
  rw [filtered.2.1] at h ⊢
  obtain ⟨_,q,p⟩ := k.silent_end h
  rw [q]
  refine ⟨p.1,notMem_erase _ _,?_⟩
  rw [← show child chooseD = D by decide]
  exact p.2.1

theorem after_filter (l : Script G) :
    Fires twoOpen markedFirst (chooseU::l) ↔ Fires (leftAfter true) markedNext l := by
  rw [Fires,different_first.1,and_iff_right ((filtered.1 chooseU).mpr rfl)]
  rfl

set_option maxRecDepth 2200 in
theorem cost_of_selecting :
    (∃ l, Over (leftAfter true) markedNext l) ∧
    (∀ l, Over (leftAfter true) markedNext l →
      l.length = 5 ∧ U ∈ (sceneAfter (leftAfter true) l).here ∧
      C ∈ (sceneAfter (leftAfter true) l).here ∧ D ∉ (sceneAfter (leftAfter true) l).here) ∧
    (∀ u l, Complete (leftAfter u) l → D ∈ (sceneAfter (leftAfter u) l).here) := by
  have a : Pending (leftAfter true) chooseD (delayed true) := (can_be_delayed true).1
  refine ⟨?_,?_,?_⟩
  · obtain ⟨l,k⟩ := a.restricted.stop
    exact ⟨l,by rw [filtered.2.1,a.over]; exact k⟩
  · intro l h
    have n := (mark_stays_off l h.1).2.2
    rw [filtered.2.1] at h
    have step := (a.silent_end h.1).1
    obtain ⟨b,k⟩ := a.restricted.outcome ((a.over l).mp h)
    rw [step] at b
    change (sceneAfter (leftAfter true) l).here = harvest asleep at b
    change l.length + (harvest asleep).card = weight asleep at k
    have z := filtered.2.2.2.2.2
    exact ⟨by omega,by rw [b]; decide,by rw [b]; exact filtered.2.2.2.2.1,n⟩
  · intro u l h
    rw [((already_decided u).maximal h).2]
    exact (final_calculation u).2.2.2.1

/-- D can be generated after U with both contact tests visible
from the first layer. The contact remains physically possible. -/
theorem no_extra_look :
    Visible twoOpen chooseU ∧ Visible (leftAfter true) chooseD ∧
    Ready (leftAfter true) chooseD ∧ D ∈ (Ties.act (leftAfter true) chooseD).here ∧
    ¬ Visible (leftAfter true) (U,K) := by
  rw [matter]
  decide

end Composite.Possibility.Four.Echo.Linked.Crossing
