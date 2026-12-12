import Dao.Core.LocalRegeneration

/-!
# Can a recovered window still respond differently to a second event?

Each encounter removes the lights at 1 and 2, then advances the local rule
one tick. The three families below are *proposed* orbits. All transitions,
including every unlisted integer, are proved from the same four neighbours.
-/

namespace EncounterTrace

open Dao.Core.LocalRegeneration

def fresh : Bool → State
  | false => sites [-2,-1,2,3]
  | true => sites [-3,0,1,4]

def once : Bool → State
  | false => sites [-2,-1,2]
  | true => sites [-3,0,1]

def twice : Bool → State
  | false => sites [-2,-1]
  | true => sites [-3,0]

def hit (s : State) := step (remove [1,2] s)

def right (s : State) := s 1 || s 2

/-- The later observer needs no clock. -/
def register (s : State) := !(right s)

theorem cycles (p : Bool) :
    Same (step (fresh p)) (fresh (!p)) ∧
    Same (step (once p)) (once (!p)) ∧
    Same (step (twice p)) (twice (!p)) := by
  cases p <;> exact ⟨checked rfl (fun _ => rfl), checked rfl (fun _ => rfl),
    checked rfl (fun _ => rfl)⟩

theorem strikes (p : Bool) :
    Same (hit (fresh p)) (once (!p)) ∧
    Same (hit (once p)) (twice (!p)) ∧
    Same (hit (twice p)) (twice (!p)) := by
  cases p <;> exact ⟨checked rfl (fun _ => rfl), checked rfl (fun _ => rfl),
    checked rfl (fun _ => rfl)⟩

def advance (p : Bool) : Nat → Bool
  | 0 => p
  | n+1 => !(advance p n)

private theorem follow {s : State} {p : Bool} {family : Bool → State}
    (h : Same s (family p)) (flip : ∀ b, Same (step (family b)) (family (!b)))
    (n : Nat) : Same (evolve s n) (family (advance p n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step.trans (flip _)

/-- At a given source the first event either occurred here or elsewhere. -/
def before (p here : Bool) (wait : Nat) : State :=
  evolve (if here then hit (fresh p) else step (fresh p)) wait

theorem beforeEq (p here : Bool) (wait : Nat) :
    Same (before p here wait) ((if here then once else fresh) (advance (!p) wait)) := by
  cases here
  · exact follow (cycles p).1 (fun b => (cycles b).1) wait
  · exact follow (strikes p).1 (fun b => (cycles b).2.1) wait

/-- Every passive central observation agrees, yet the next hit separates them. -/
theorem hidden (p : Bool) (wait : Nat) :
    central (before p true wait) = central (before p false wait) := by
  rw [(beforeEq p true wait).central, (beforeEq p false wait).central]
  cases advance (!p) wait <;> rfl

def afterSecond (p here : Bool) (wait lag : Nat) :=
  evolve (hit (before p here wait)) lag

theorem response (p here : Bool) (wait lag : Nat) :
    register (afterSecond p here wait lag) = here := by
  let b := advance (!p) wait
  have one : Same (hit (before p here wait)) ((if here then twice else once) (!b)) := by
    apply ((beforeEq p here wait).remove [1,2]).step.trans
    cases here
    · exact (strikes b).1
    · exact (strikes b).2.1
  have orbit := follow (family := if here then twice else once) one
    (by intro q; cases here
        · exact (cycles q).2.1
        · exact (cycles q).2.2) lag
  unfold afterSecond register right
  rw [orbit 1, orbit 2]
  cases here <;> cases advance (!b) lag <;> rfl

/-- A phase-aware intervention at the missing flank, with no central write. -/
def mend (p : Bool) (s : State) : State :=
  fun i => s i || (i == if p then (4 : Int) else 3)

theorem restore (p : Bool) (wait : Nat) :
    Same (mend (advance (!p) wait) (before p true wait)) (before p false wait) := by
  intro i
  unfold mend
  rw [beforeEq p true wait i, beforeEq p false wait i]
  cases advance (!p) wait <;> cases i with
  | negSucc n => match n with | 0 | 1 | 2 | _+3 => rfl
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem erased (p : Bool) (wait lag : Nat) :
    register (evolve (hit (mend (advance (!p) wait) (before p true wait))) lag) = false := by
  have h := ((restore p wait).remove [1,2]).step
  have go (n : Nat) : Same (evolve (hit (mend (advance (!p) wait) (before p true wait))) n)
      (afterSecond p false wait n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.step
  apply Eq.trans _ (response p false wait lag)
  unfold register right
  rw [go lag 1, go lag 2]

/-! The following boundary is for *any* initial state with this central phase.
No assumption of finite support, periodicity, or a named source is used. -/

private def masked (s : State) : State :=
  fun i => if [1,2].contains i then false else s i

private theorem hitEq (s : State) : Same (hit s) (step (masked s)) := by
  apply Same.step
  intro i
  unfold remove masked
  cases s i <;> cases [1,2].contains i <;> rfl

theorem firstIff (s : State) (h : central s = (true,false,false,true)) :
    central (hit s) = (false,true,true,false) ↔
      s (-3) = false ∧ s (-2) = true ∧ s 3 = true ∧ s 4 = false := by
  obtain ⟨a,r⟩ := Prod.mk.inj h
  obtain ⟨b,r⟩ := Prod.mk.inj r
  obtain ⟨c,d⟩ := Prod.mk.inj r
  rw [(hitEq s).central]
  change (fire (s (-3)) (s (-2)) (s 0) false, fire (s (-2)) (s (-1)) false false,
    fire (s (-1)) (s 0) false (s 3), fire (s 0) false (s 3) (s 4)) = _ ↔ _
  rw [a,b]
  cases s (-3) <;> cases s (-2) <;> cases s 3 <;> cases s 4 <;> decide

theorem nextRight (s : State) (h : central s = (true,false,false,true))
    (k : central (hit s) = (false,true,true,false)) :
    right (hit (hit s)) = (s 5 || s 6) := by
  obtain ⟨_,_,u,v⟩ := (firstIff s h).mp k
  obtain ⟨a,r⟩ := Prod.mk.inj k
  obtain ⟨b,_⟩ := Prod.mk.inj r
  unfold right
  rw [hitEq (hit s) 1, hitEq (hit s) 2]
  change (fire (hit s (-1)) (hit s 0) false (hit s 3) ||
    fire (hit s 0) false (hit s 3) (hit s 4)) = _
  rw [a,b,hitEq s 3,hitEq s 4]
  change (fire false true false (fire false false (s 4) (s 5)) ||
    fire true false (fire false false (s 4) (s 5)) (fire false (s 3) (s 5) (s 6))) = _
  rw [u,v]
  cases s 5 <;> cases s 6 <;> rfl

/-- From either phase, a full right response without a spurious central
light forces the corresponding flank to have been present. -/
theorem flank (p : Bool) (s : State) (h : central s = central (fresh p))
    (k : central (hit s) = central (fresh (!p))) :
    s (if p then 4 else 3) = true := by
  cases p
  · exact ((firstIff s h).mp k).2.2.1
  · obtain ⟨a,r⟩ := Prod.mk.inj h
    obtain ⟨b,_⟩ := Prod.mk.inj r
    rw [(hitEq s).central] at k
    have last := (Prod.mk.inj (Prod.mk.inj k).2).2
    change (fire (s (-1)) (s 0) false (s 3), fire (s 0) false (s 3) (s 4)) =
      (false,true) at last
    rw [a,b] at last
    change s 4 = true
    cases u : s 3 <;> cases v : s 4 <;> rw [u,v] at last <;> first | rfl | cases last

#print axioms flank
#print axioms cycles
#print axioms strikes
#print axioms beforeEq
#print axioms hidden
#print axioms response
#print axioms restore
#print axioms erased
#print axioms firstIff
#print axioms nextRight

end EncounterTrace
