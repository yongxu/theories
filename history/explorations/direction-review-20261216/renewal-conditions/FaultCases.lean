import FaultReaders

/-!
# A bounded check followed by two unbounded arguments

Branch only at actual right landings. Every branch claimed here enters
one of the two proved regions in at most five further updates. Positions
are still integers and voters beyond any particular window are retained.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open Relay (Stage)

private def east (s : State) := s (-3) && s (-1) && s (-2) && s (-4)

private theorem eastYes {s : State} (p : east s = true) : East s := by
  simp only [east,Bool.and_eq_true] at p
  intro i l r
  rcases (show i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 by omega) with rfl|rfl|rfl|rfl
  · exact p.2
  · exact p.1.1.1
  · exact p.1.2
  · exact p.1.1.2

private def lands (s : Stage) := s.frame.right
private def both (s : Stage) (f : Bool → Bool) := f false && (!lands s || f true)

private theorem allNext {s : Stage} {f : Bool → Bool} (h : both s f = true) (b : Bool) :
    f (lands s && b) = true := by
  revert h
  unfold both
  cases lands s <;> cases b <;> simp <;> intros <;> assumption

private theorem narrow (s : Stage) (a b : Bool) :
    s.next a true (lands s && b) = s.next a true b := by cases s <;> rfl

def test (g : Gate) : Nat → Row → Bool
  | 0,r => east r.field
  | k+1,r => east r.field || both r.a fun a => both r.b fun b => test g k (r.go g a b)

private def allFour (g : Gate) := test g 5 (entry false false) && test g 5 (entry false true) &&
  test g 5 (entry true false) && test g 5 (entry true true)

variable {m : Switch} {g : Gate} {x y : Stream} {n : Nat}

theorem checkedEast (k : Nat) (tail : ∀ i, n ≤ i → m i = g)
    (p : test g k (history m x y n) = true) :
    ∃ i, n ≤ i ∧ i ≤ n+k ∧ East (history m x y i).field := by
  induction k generalizing n with
  | zero => exact ⟨n,by omega,by omega,eastYes p⟩
  | succ k ih =>
    rw [test,Bool.or_eq_true] at p
    rcases p with yes | branch
    · exact ⟨n,by omega,by omega,eastYes yes⟩
    have h := allNext (allNext branch (x n)) (y n)
    have t : test g k (history m x y (n+1)) = true := by
      rw [history,tail n (Nat.le_refl _)]
      dsimp only [Row.go] at h ⊢
      rw [narrow,narrow] at h
      exact h
    obtain ⟨i,l,r,u⟩ := ih (fun j v => tail j (by omega)) t
    exact ⟨i,by omega,by omega,u⟩

set_option maxHeartbeats 900000 in
private theorem eastRows {j : Int} {b : Bool} (h : extra j) (ok : hardened j b)
    (away : j ≠ -7) : allFour (gate j b) = true := by
  rcases ok with rfl|rfl
  · cases b <;> decide +kernel
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel

theorem intoEast {j : Int} {b : Bool} (h : extra j) (ok : hardened j b)
    (away : j ≠ -7) (draw : Double (missOnce (gate j b) n) x y n) :
    ∃ i, n+4 ≤ i ∧ i ≤ n+9 ∧ East (history (missOnce (gate j b) n) x y i).field := by
  apply checkedEast (g:=gate j b) 5
  · intro i hi
    funext s
    exact if_neg (by omega)
  rw [enters (calibrated h b) draw]
  have q := eastRows h ok away
  simp only [allFour,Bool.and_eq_true] at q
  cases x (n+2) <;> cases y (n+2)
  · exact q.1.1.1
  · exact q.1.1.2
  · exact q.1.2
  · exact q.2

-- The adjacent two-site rule has exactly one four-width exception.
-- There it already recovers the original phase, without a solid strip.
private def fourBits (a b u v : Bool) :=
  ((entry a b).go (gate (-7) true) u v).go (gate (-7) true) false false

private theorem branch :
    ∀ a b u v : Bool, (a && b && !u && !v) = true ∨
      test (gate (-7) true) 1 (fourBits a b u v) = true := by decide +kernel

private theorem exactPhase :
    Returns (fourBits true true false false).field := by
  have h : Same ((entry true true).go (gate (-7) true) false false).field
      (sites [-9,-8,-7,-6,-5,-4,-2,-1]) := by
    change Same (Common.cut (swing broken) false false) _
    refine checked rfl ?_
    intro k
    match k with | 0 | 1 | _+2 => rfl
  change Returns (Common.cut (swing ((entry true true).go (gate (-7) true) false false).field)
    true true)
  rw [funext h]
  exact checked rfl (fun _ => rfl)

private theorem early (a b u v x y : Bool) :
    ((entry a b).go (gate (-7) true) u v).go (gate (-7) true) x y = fourBits a b u v := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

def closedAfter (m : Switch) (x y : Stream) (n : Nat) :=
  Returns (history m x y (n+6)).field

theorem adjacent (draw : Double (missOnce (gate (-7) true) n) x y n) :
    let sw := missOnce (gate (-7) true) n
    (x (n+2) = true ∧ y (n+2) = true ∧ x (n+4) = false ∧ y (n+4) = false ∧
      closedAfter sw x y n) ∨
    ∃ i, n+6 ≤ i ∧ i ≤ n+7 ∧ East (history sw x y i).field := by
  intro sw
  have tail : ∀ j, n+4 ≤ j → sw j = gate (-7) true := by
    intro j hj
    funext s
    exact if_neg (by omega)
  have atSix : history sw x y (n+6) = fourBits (x (n+2)) (y (n+2)) (x (n+4)) (y (n+4)) := by
    rw [history,history,tail _ (by omega),tail _ (by omega),
      enters (calibrated (j:= -7) (.inr (.inl rfl)) true) draw]
    exact early ..
  rcases branch (x (n+2)) (y (n+2)) (x (n+4)) (y (n+4)) with special | done
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at special
    obtain ⟨⟨⟨a,b⟩,u⟩,v⟩ := special
    left
    refine ⟨a,b,u,v,?_⟩
    unfold closedAfter
    rw [atSix,a,b,u,v]
    exact exactPhase
  · right
    apply checkedEast (g:=gate (-7) true) 1 (fun j hj => tail _ (by omega))
    rw [atSix]
    exact done

def Robust (g : Gate) : Prop :=
  ∀ x y : Stream, Lasting x → Lasting y → ∀ k,
    Double (missOnce g k) x y k → Works (missOnce g k) x y

theorem survives {j : Int} {b : Bool} (h : extra j) (ok : hardened j b) :
    Robust (gate j b) := by
  intro x y hx hy k draw
  by_cases eq : j = -7
  · subst j
    have yes : b = true := (show (-7:Int) = -9 ∨ b = true from ok).resolve_left (by decide)
    subst b
    rcases adjacent draw with ⟨_,_,_,_,p⟩ | ⟨i,_,_,q⟩
    · apply resume p _ hx hy
      intro i l
      have e : missOnce (gate (-7) true) k i = gate (-7) true :=
        funext fun _ => if_neg (by omega)
      rw [e]; exact calibrated h _
    · exact eastWorks q hx hy
  · obtain ⟨i,_,_,q⟩ := intoEast h ok eq draw
    exact eastWorks q hx hy

#print axioms intoEast
#print axioms adjacent
#print axioms survives

end ReturnFuel.Rebuild.Fault
