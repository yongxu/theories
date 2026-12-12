import ProbeLimit

/-!
# Where can a nine-tick preview come from?

Each block of eight positions carries one independent two-cycle. A
sampler moves right by one block per tick. A second, equally fast
sampler may look farther to the right. All future bits are prepared in
the initial line. This is a control for stored information. Only the
line obeys the local rule. Sampler motion and delivery are given.
-/

namespace MovingCue

open Dao.Core.LocalRegeneration (State step fire Same evolve)
open Dao.Core.Arithmetic (subNatNatOfGe addSubCancel leOfAddLeAddRight)
open LocalPeriod (History)
open EncounterTrace (advance)
open WornPaths TwoPassages Restart TrialTimes SharedCue AfterProbe ProbeChoice

private def rest (c : Cue) : Cue := fun k => c (k+1)
private def flip (c : Cue) : Cue := fun k => !(c k)

private def cells (c : Cue) : Nat → Bool
  | 0 | 3 => c 0
  | 1 | 2 => !(c 0)
  | 4 | 5 | 6 | 7 => false
  | k+8 => cells (rest c) k

def bank (c : Cue) : State
  | .ofNat n => cells c n
  | .negSucc _ => false

private theorem four (c : Cue) (n : Nat) :
    step (bank c) (.ofNat (n+2)) =
      fire (cells c n) (cells c (n+1)) (cells c (n+3)) (cells c (n+4)) := by
  have sub (m k : Nat) : Int.subNatNat (m+k) k = .ofNat m :=
    (subNatNatOfGe (Nat.le_add_left k m)).trans (congrArg Int.ofNat (addSubCancel _ _))
  change fire (bank c (Int.subNatNat (n+2) 2)) (bank c (Int.subNatNat (n+1+1) 1))
    (bank c (.ofNat (n+3))) (bank c (.ofNat (n+4))) = _
  rw [sub,sub]
  rfl

/-- Verification on the entire integer line, including the gaps
between blocks and the empty negative half. -/
theorem update (c : Cue) : Same (step (bank c)) (bank (flip c)) := by
  have interior (n : Nat) :
      step (bank c) (.ofNat (n+2)) = bank (flip c) (.ofNat (n+2)) := by
    induction n using Nat.strongRecOn generalizing c with
    | ind n ih =>
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        rw [four]
        dsimp only [bank,cells,rest,flip]
        cases c 0 <;> cases c 1 <;> rfl
      | k+8 =>
        have y := ih k (Nat.lt_add_of_pos_right (by decide)) (rest c)
        rw [four] at y ⊢
        exact y
  intro i
  cases i with
  | ofNat n =>
    match n with
    | 0 =>
      change fire false false (!(c 0)) (!(c 0)) = !(c 0)
      cases c 0 <;> rfl
    | 1 =>
      change fire false (c 0) (!(c 0)) (c 0) = !(!(c 0))
      cases c 0 <;> rfl
    | k+2 => exact interior k
  | negSucc n =>
    match n with
    | 0 =>
      change fire false false (c 0) (!(c 0)) = false
      cases c 0 <;> rfl
    | 1 =>
      change fire false false false (c 0) = false
      cases c 0 <;> rfl
    | _+2 => rfl

private theorem marker (c : Cue) (i : Nat) :
    cells c (8*i) = c i ∧ cells c (8*i+3) = c i ∧ cells c (8*i+1) = !(c i) := by
  induction i generalizing c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact ih (rest c)

theorem ends (c : Cue) (i : Nat) : bank c (.ofNat (8*i)) = c i := (marker c i).1

/-- The code at block i accounts for the i steps before the sampler
arrives. No change to the line is made thereafter. -/
def code (x : History) (i : Nat) := advance (x i 0) i

def raw (x : History) := evolve (bank (code x))

theorem orbit (x : History) (t : Nat) :
    Same (raw x t) (bank (fun i => advance (code x i) t)) := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih => exact ih.step.trans (update _)

private theorem cancel (b : Bool) (n : Nat) : advance (advance b n) n = b := by
  rw [← AfterProbe.plus,← Nat.two_mul]
  exact advanceEven b n

theorem output (x : History) (t : Nat) :
    raw x t (.ofNat (8*t)) = x t 0 ∧ raw x t (.ofNat (8*t+3)) = x t 0 := by
  rw [orbit,orbit]
  obtain ⟨l,r,_⟩ := marker (fun i => advance (code x i) t) t
  exact ⟨l.trans (cancel _ _),r.trans (cancel _ _)⟩

def ahead (x : History) (t : Nat) := raw x t (.ofNat (8*t+72))

theorem preview (x : History) (t : Nat) : (!ahead x t) = x (t+9) 0 := by
  unfold ahead
  rw [show 8*t+72 = 8*(t+9) from (Nat.mul_add 8 t 9).symm,orbit]
  change (!cells (fun i => advance (code x i) t) (8*(t+9))) = _
  rw [(marker _ _).1]
  have r (b : Bool) : (!advance b t) = advance b (t+9) := by
    have e : advance b (t+9) = advance (advance b t) (2*4+1) := AfterProbe.plus _ _ _
    rw [e,advance,advanceEven]
  rw [r]
  exact cancel _ _

/-- The right edge of the oscillating group also carries today's value.
From that edge the next ninth bit is 69 cells away if negated, 70 if
taken directly from the next position. Neither number is universal. -/
theorem direct (x : History) (t : Nat) :
    raw x t (.ofNat (8*t+3+70)) = x (t+9) 0 := by
  rw [show 8*t+3+70 = 8*(t+9)+1 by rw [Nat.mul_add],orbit]
  have h := preview x t
  unfold ahead at h
  rw [show 8*t+72 = 8*(t+9) from (Nat.mul_add 8 t 9).symm,orbit] at h
  obtain ⟨l,_,r⟩ := marker (fun i => advance (code x i) t) (t+9)
  exact r.trans ((congrArg Bool.not l).symm.trans h)

/-- Only two successive readings from one leading sampler are needed.
This is the very candidate on which the successful first plan acts. -/
theorem now (u : Device) (x : History) (s r : Nat) :
    candidate u x s (r+2) =
      if s ≤ r+2 then
        look (RouteMemory.memory RouteMemory.counter u (signal x 0) r)
          (RouteMemory.event (run u (signal x 0) r)) (!ahead x (r+1)) (!ahead x (r+2))
      else none := by
  rw [candidate,preview,preview]

variable {x y : History} {s : Nat}

private theorem within (c d : Cue) (m : Nat)
    (eq : ∀ i, i ≤ m → c i = d i) (n : Nat) (l : n < 8*(m+1)) :
    cells c n = cells d n := by
  induction m generalizing c d n with
  | zero =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [cells,cells] <;> rw [eq 0 (Nat.zero_le _)]
    | k+8 =>
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_left 8 k)) l)
  | succ m ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rw [cells,cells] <;> rw [eq 0 (Nat.zero_le _)]
    | k+8 =>
      rw [Nat.mul_succ 8 (m+1)] at l
      have z : k+1+8 ≤ 8*(m+1)+8 := l
      exact ih (rest c) (rest d) (fun i j => eq (i+1) (Nat.succ_le_succ j))
        k (leOfAddLeAddRight 8 z)

/-- Permission even to inspect the complete past line through a
right boundary, measured from the LEFT EDGE of each current block.
All negative positions stay dark by orbit. -/
def Seen (x y : History) (t r : Nat) :=
  ∀ j, j ≤ t → ∀ i, i ≤ 8*j+r → raw x j (.ofNat i) = raw y j (.ofNat i)

def Reach (f : Plan) (domain : History → Prop) (r : Nat) :=
  ∀ ⦃u x y s t p⦄, domain x → domain y →
    Seen x y t r → f u x s t p → f u y s t p

private theorem line {t : Nat} (q : SameTo x y (t+8)) : Seen x y t 71 := by
  intro j le n h
  rw [orbit,orbit]
  have z : n < 8*(t+8+1) := by
    rw [Nat.mul_add 8 t 9]
    exact Nat.succ_le_succ (Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) _))
  apply within (fun i => advance (code x i) j) (fun i => advance (code y i) j) (t+8) _ n z
  intro i l
  dsimp only [code]
  rw [q i l]

private theorem recover {a b : Bool} (n : Nat) (h : advance a n = advance b n) : a = b :=
  (cancel a n).symm.trans ((congrArg (fun d => advance d n) h).trans (cancel b n))

private theorem history {t : Nat} (v : Seen x y t 72) : SameTo x y (t+9) := by
  intro i l
  have z : 8*i ≤ 8*t+72 := by
    have e := Nat.mul_le_mul_left 8 l
    rw [Nat.mul_add] at e
    exact e
  have e := v t (Nat.le_refl _) _ z
  rw [orbit,orbit] at e
  have a := (marker (fun j => advance (code x j) t) i).1
  have b := (marker (fun j => advance (code y j) t) i).1
  exact recover i (recover t (a.symm.trans (e.trans b)))

/-- With a current sample at coordinate 8*t+3, the furthest
sample needed is at +69 relative to it, and even reading the
entire exposed prefix of the line through +68 cannot suffice. -/
theorem enough : Reach ProbeChoice.first Late (3+69) := by
  intro u x y s t p g h e
  exact nine g h (history e)

theorem shortfall {f : Plan} (act : Total f ProbeLimit.Simple)
    (win : Sound f ProbeLimit.Simple) (see : Reach f ProbeLimit.Simple (3+68)) : False := by
  apply ProbeLimit.eight act win
  intro u x y s t p g h e
  exact see g h (line e)

#print axioms update
#print axioms orbit
#print axioms output
#print axioms preview
#print axioms direct
#print axioms now
#print axioms enough
#print axioms shortfall

end MovingCue
