import WhichLinksToAsk

/-! The choice of observation channel matters even when every prefix has the same inventory. Externally supplying a contact differs from using a listed but unmarked one. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

private theorem finishFrom (u : Bool) (l : Script G) :
    openNet.finished (firstAction u :: l) ↔ (keptNet u).finished l := by
  have q := (actual_first u).1
  have p : Lit openNet.site openNet.lit (firstAction u) := ⟨q,q.1⟩
  rw [Net.finished,Net.running,Net.after,and_iff_right p]
  rfl

private theorem readFrom (u : Bool) (l : Script G) (p : Net G → Site) :
    Net.reads p openNet 2 (firstAction u :: l) ↔
      seesAt (p openNet) 2 (firstAction u) ∧ Net.reads p (keptNet u) 2 l := Iff.rfl

theorem fromTheFirstStep (u : Bool) :
    ∃ l, openNet.finished (firstAction u :: l) ∧
      Net.reads Net.site openNet 2 (firstAction u :: l) := by
  obtain ⟨fin,ok⟩ := betterSight u
  refine ⟨secondAction u :: afterSelection u,?_,?_⟩
  · exact (finishFrom u _).mpr fin
  rw [readFrom,Net.existing (openPart u).1 fin.1,(atFirst u).1]
  exact ⟨by cases u <;> decide,ok⟩

theorem ifOnlyActive (l : Script G) (stop : openNet.finished (firstAction false :: l)) :
    ¬ Net.reads Net.openSite openNet 2 (firstAction false :: l) := by
  intro v
  have endAt := (finishFrom false l).mp stop
  have read := ((readFrom false l _).mp v).2
  have missing := (Net.started (n := 2) (openPart false).1 endAt.1).mp read
  rw [(openPart false).2] at missing
  have done := (alsoHere false l).2.mp endAt
  exact (by decide : ¬ (if false then 2 else 3) ≤ (2 : ℕ))
    (((whetherTheyWait false 2).2.2).mp ⟨_,done,missing⟩)

theorem differentAccess (u : Bool) {l : Script G} (stop : (keptNet u).finished l) :
    let t := ((keptNet u).after l).site
    let r := sceneAfter (selectiveAt u) l
    let f := unused u
    Ready t f ∧ f ∉ r.calls ∧ V ∈ t.here ∧ V ∈ r.here ∧
      V ∉ (Ties.act t f).here ∧ V ∉ (Ties.act r f).here := by
  obtain ⟨g,b⟩ := openPart u
  obtain ⟨_,e,_⟩ := Net.afterEach g stop.1
  have ext := Net.outside g stop (unused u)
  rw [b] at e ext
  obtain ⟨_,a,no,here,out⟩ := stillPossible u stop
  refine ⟨a,?_,here,?_,out,?_⟩
  · rw [← e];exact no
  · rw [← e];exact here
  · rw [ext.2];exact out

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
