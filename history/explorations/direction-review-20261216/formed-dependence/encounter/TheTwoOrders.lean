import TheSameLiveScene
import TwoTruePossibilities

/-! Both histories and the changed convention on exactly the same
participants, with no independent pulse during the preparation. -/
namespace Composite.Ties.Return.Six
open Finset Trial Generative

set_option maxRecDepth 3000 in
theorem extra (d : Bool) :
    (model false d).Added Q ∧ X*Q*Q ∉ (model false d).board.here := by
  constructor
  · cases d <;> constructor <;> decide
  · cases d <;> decide

theorem both_orders (d : Bool) :
    let w := model false d
    let word := w.prepare [K,Q] ++ [(A,Q)]
    let s := Ties.start w.initial
    Planted s word ((w.side Q).put w.board) ∧
    Planted s (word ++ [w.secondPair Q]) ((w.more Q).put w.board) ∧
    EmptyDuring (full false) s (word ++ [w.secondPair Q]) ∧
    (w.firstWindow Q).1 = w.stayed Q ∧
    Enabled (process (full false)) (w.firstWindow Q) w.answer ∧
    ¬Enabled (process (full false)) (w.stayed Q,∅) w.answer := by
  obtain ⟨g,n⟩ := extra d
  have t := (works false d).moved_earlier g n (qs := [K,Q]) (by decide) (by simp [model])
  obtain ⟨_,_,a,_,p,k⟩ := (works false d).same_scene g n
  exact ⟨t.1,t.2,t.2.1.quiet_all rfl rfl _,a,p,k⟩

theorem life_of_a_request (d : Bool) :
    let w := model false d
    let l := [w.reply,w.secondPair Q]
    Trace (process (full false)) (w.shortStart Q) l (w.stayed Q,∅) ∧
    Trace (holding (full false)) (w.shortStart Q)
      (l ++ [w.answer,w.answer,w.reply]) (w.withNew Q,∅) ∧
    X ∉ (w.stayed Q).here ∧ X*Q*Q ∈ (w.stayed Q).here ∧
    X ∈ (w.withNew Q).here ∧ X*Q*Q ∈ (w.withNew Q).here := by
  have t := (works false d).the_same_two_actions (extra d).1 (extra d).2
  exact ⟨t.1,t.2.2⟩

end Composite.Ties.Return.Six
