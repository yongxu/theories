import AfterThreeOutsideContacts

/-! Opening the connection after the loss is too late here. Even
if all old cut records are available afterwards, the two worlds
cannot be distinguished by repeated readings of the component. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval Composite.Invitation

def lateL : Scene G := ⟨insert A lostL.here,{extra},{loseL},∅,∅⟩
def lateT : Scene G := ⟨insert A lostT.here,{extra},{loseT},∅,∅⟩

theorem building_late :
    record lostL extra lateL ∧ record lostT extra lateT ∧
    T ∈ lateL.here ∧ T ∉ lateT.here ∧ ¬restored lateL ∧ restored lateT := by
  have r : record lostL extra lateL ∧ record lostT extra lateT := by
    simp only [record,scene_eq]
    repeat' first | apply And.intro | decide
  have a : T ∈ lateL.here := by decide
  have b : T ∉ lateT.here := by decide
  have c : enabled lateL.here X J := by decide
  have d : enabled lateT.here X J := by decide
  have t : X*J = T := by decide
  refine ⟨r.1,r.2,a,b,?_,?_⟩ <;>
    simp only [restored,matter,step,c,d,if_true,t,target,a,b,not_false_eq_true,not_true_eq_false]

theorem lost_the_witness :
    peerBit (change (net lostL) extra) U ask = false ∧
    peerBit (change (net lostT) extra) U ask = false ∧
    twoActions lostL extra ask ≠ net (act lateL ask) ∧
    T ∈ (twoActions lostL extra ask).1 := by
  obtain ⟨a,b,c,_,d,_⟩ := building_late
  have x : Made lostL := the_two_ends.1 ▸ separated_made.path _
  have y : Made lostT := the_two_ends.2 ▸ separated_made.path _
  have i : change (net lostL) extra = net lateL := (x.same_change a.2.1).trans (congrArg net a.2.2)
  have j : change (net lostT) extra = net lateT := (y.same_change b.2.1).trans (congrArg net b.2.2)
  have m : peerBit (net lateL) U ask = false := by decide
  have w : peerBit (net lateT) U ask = false := by decide
  simp only [twoActions,show extra.2 = U from rfl,i,j,m,w,onReceipt,Bool.false_eq_true,if_false,true_and]
  have p : T ∈ (change (net lateL) ask).1 := by
    have q : enabled lateL.here ask.1 ask.2 := by decide
    have r : child ask ∉ one (asScene (net lateL)) ask := by decide
    rw [change,show (net lateL).1 = lateL.here from rfl,if_pos q,if_neg r]
    exact mem_insert_of_mem c
  refine ⟨?_,p⟩
  intro e
  rw [e] at p
  exact d p

theorem completely_alike (n : Nat) :
    Ties.heard lateL ask n = Ties.heard lateT ask n ∧
    names (Ties.heard lateL ask n) = {X,J,U,A} := by
  induction n with
  | zero =>
    rw [scene_eq]
    repeat' first | apply And.intro | decide
  | succ n ih =>
    change view lateL (names (Ties.heard lateL ask n)) =
        view lateT (names (Ties.heard lateT ask n)) ∧
      names (view lateL (names (Ties.heard lateL ask n))) = _
    rw [← ih.1,ih.2,scene_eq]
    repeat' first | apply And.intro | decide

theorem U_too_late (judge : (Nat → List (Scene G)) →
    (List (Scene G) × List Bool × Book G) → (Nat → Scene G) → Prop) :
    let see := fun g s => judge (fun n => received ask n separated (three g))
      (logAt U separated (three g)) (Ties.heard s ask)
    ¬ ((see loseL lateL ↔ restored lateL) ∧ (see loseT lateT ↔ restored lateT)) := by
  have q (n : Nat) : received ask n separated (three loseL) =
      received ask n separated (three loseT) := by
    obtain ⟨l,r⟩ := still_silent n
    rw [l.same_input,r.same_input];rfl
  dsimp only
  rw [funext q,indistinguishable_to_U.1,funext (fun n => (completely_alike n).1)]
  rintro ⟨a,b⟩
  exact building_late.2.2.2.2.1 (a.mp (b.mpr building_late.2.2.2.2.2))

end Composite.Ties.Return.Gap
