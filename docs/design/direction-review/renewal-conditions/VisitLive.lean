import VisitSpread

/-!
# Equal eventual service and equal counts of real withdrawals

The immediate and the delayed circuits do not operate on the same
phase. Each reactivates two carriers per machine in total.
-/
namespace ReturnFuel.Rebuild.Fault.Front

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)
open Relay (Stage)

def pending (here : Bool) :=
  together (withVisit [-9,-8,-7,-6,-5,-4,-2,-1] here true) .rest

theorem waitThenTake (here : Bool) :
    path true here 5 = pending here ∧
    path true here 6 = together (paired here false) .ready ∧
    path true here 7 = together (paired here true) .launch := by
  have five : path true here 5 = pending here := by
    rw [path,opened _ _ _ (by decide)]
    cases here <;> refine verify rfl rfl (checked rfl ?_) <;>
      intro k <;> match k with | 0 | 1 | _+2 => rfl
  have six : path true here 6 = together (paired here false) .ready := by
    rw [path,five]
    cases here <;> refine verify rfl rfl (checked rfl ?_) <;>
      intro k <;> match k with | 0 | 1 | _+2 => rfl
  refine ⟨five,six,?_⟩
  rw [path,six]
  cases here <;> refine verify rfl rfl (checked rfl ?_) <;>
    intro k <;> match k with | 0 | 1 | _+2 => rfl

def launchAt (hold : Bool) : Nat := if hold then 7 else 6

def supplyA (hold here : Bool) (i : Nat) :=
  let s := (path hold here i).field
  s (-7) && (order hold i s).allowA

def supplyB (hold here : Bool) (i : Nat) :=
  let s := (path hold here i).field
  s (-4) && (order hold i s).allowB

theorem freeRun {z : Nat → Stage} {p : Stream} {n : Nat}
    (step : Follows z p width) (l : 6 ≤ n) (go : z n = .launch) :
    Kept z ∧ ∀ i, n ≤ i → (z i).charge = false := by
  have w (i : Nat) (li : n ≤ i) : width i = true := decide_eq_true (by omega)
  refine ⟨keepGoing step (.inl go) (fun j => w _ (by omega)),?_⟩
  intro i hi
  have pass : z i = .launch ∨ z i = .stay ∨ z i = .receive := by
    induction hi with
    | refl => exact .inl go
    | @step j hj ih =>
      rw [step,w j hj]
      rcases ih with r|r|r <;> rw [r] <;> first | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  rcases pass with h|h|h <;> rw [h] <;> rfl

theorem kept (hold here : Bool) :
    Kept (fun i => (path hold here i).a) ∧ Kept (fun i => (path hold here i).b) ∧
    ∀ i, launchAt hold ≤ i →
      (path hold here i).a.charge = false ∧ (path hold here i).b.charge = false := by
  have start : (path hold here (launchAt hold)).a = .launch ∧
      (path hold here (launchAt hold)).b = .launch := by
    cases hold
    · rw [launchAt,if_neg (by decide),fast _ _ (by decide)]; exact ⟨rfl,rfl⟩
    · rw [launchAt,if_pos rfl,(waitThenTake here).2.2]; exact ⟨rfl,rfl⟩
  have lo : 6 ≤ launchAt hold := by cases hold <;> decide
  have a := freeRun (z:=fun i => (path hold here i).a) (p:=supplyA hold here)
    (fun _ => rfl) lo start.1
  have b := freeRun (z:=fun i => (path hold here i).b) (p:=supplyB hold here)
    (fun _ => rfl) lo start.2
  exact ⟨a.1,b.1,fun i l => ⟨a.2 i l,b.2 i l⟩⟩

theorem bothLive (d e : Piece) (hold here : Bool) :
    Succeeds (fun n => view (machines d e hold here n).a) ∧
    Succeeds (fun n => view (machines d e hold here n).b) := by
  rw [funext (fun i => (followsPath d e hold here i).2.1),
    funext (fun i => (followsPath d e hold here i).2.2)]
  exact ⟨(kept hold here).1,(kept hold here).2.1⟩

def takes (hold : Bool) (n : Nat) : Bool := decide (n = 0 ∨ n = if hold then 5 else 4)

theorem bothPaid (hold here : Bool) (n : Nat) :
    paid hold here n = (takes hold n,takes hold n) := by
  unfold paid
  by_cases e : n ≤ 4
  · rw [opened _ _ _ e]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      cases hold <;> cases here <;> rfl
  by_cases l : launchAt hold ≤ n
  · dsimp only [Row.takeA,Row.takeB]
    obtain ⟨a,b⟩ := (kept hold here).2.2 _ l
    have off : takes hold n = false := by
      apply decide_eq_false
      unfold launchAt at l
      cases hold <;> simp at l ⊢ <;> omega
    rw [a,b,off,Bool.and_false,Bool.and_false]
  cases hold
  · have q : n = 5 := by change ¬ 6 ≤ n at l; omega
    rw [q,fast _ _ (by decide)]
    rfl
  · change ¬ 7 ≤ n at l
    rcases (show n = 5 ∨ n = 6 by omega) with rfl|rfl
    · rw [(waitThenTake here).1]; cases here <;> rfl
    · rw [(waitThenTake here).2.1]; cases here <;> rfl

/-- Once there are no more draws, a swap of equal values has no effect. -/
theorem justVote {hold here : Bool} {n : Nat}
    (l : launchAt hold ≤ n)
    (still : (order hold n (path hold here n).field).turn = false ∨
      (path hold here n).field (-10) = (path hold here n).field (-8)) :
    (path hold here (n+1)).field = step (path hold here n).field := by
  let r := path hold here n
  let c := order hold n r.field
  have g : (if c.turn then swing r.field else r.field) = r.field := by
    rcases still with no|same
    · exact if_neg (by rw [show c.turn = false from no]; decide)
    split
    · funext i
      unfold swing flipAt
      split
      · subst i; exact same.symm
      split
      · subst i; exact same
      rfl
    rfl
  have a : r.a.charge = false := ((kept hold here).2.2 _ l).1
  have b : r.b.charge = false := ((kept hold here).2.2 _ l).2
  change Common.cut (if c.turn then swing r.field else r.field) (r.takeA c) (r.takeB c) = step r.field
  rw [g,Row.takeA,Row.takeB,a,b,Bool.and_false,Bool.and_false]
  apply congrArg step
  funext i
  unfold FixedContact.leave
  split <;> simp

#print axioms waitThenTake
#print axioms kept
#print axioms bothLive
#print axioms bothPaid
#print axioms justVote

end ReturnFuel.Rebuild.Fault.Front
