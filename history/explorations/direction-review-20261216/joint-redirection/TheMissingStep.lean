import HowMuchCanBeShared
import WhatOutlivesTheChoice

/-! Classify rather than choose the two orders that survive. No
exclusion of A, no prescribed size or shape for the deliveries and no
prescribed end state. The initial question concerns every positive
opportunity at times zero and one. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def bridge : M := sr 5
def enlarged := insert bridge stock
def direction (plus : Bool) : M := if plus then r 1 else r (-1)

def candidate (w z : M) :=
  let C := insert w stock
  z ∉ C ∧ ¬canMake stock z ∧ usable C (sr 6) z ∧ usable C (sr 4) z

instance (w z : M) : Decidable (candidate w z) := by
  unfold candidate; dsimp only; infer_instance

/- Only multiplications are enumerated. No restriction on the
arguments of arbitrary attempted calls is introduced. -/
set_option maxHeartbeats 3000000 in
theorem options :
    ∀ x ∈ stock, ∀ y ∈ stock, x*y ≠ y*x → x*y ∉ stock →
      ∀ h ∈ stock,
        (candidate (x*y) (h*(x*y)) → x*y = bridge ∧ (h*(x*y) = r 1 ∨ h*(x*y) = r (-1))) ∧
        (candidate (x*y) (x*y*h) → x*y = bridge ∧ (x*y*h = r 1 ∨ x*y*h = r (-1))) := by
  decide

def builds (s t : State M) := prepared stock s t (sr 6) (sr 4) 3
def complete (s t : State M) := builds s t ∧ retainsUpTo stock s t 1
def short (s t : State M) := forgets s t (sr 6) (sr 4) 2

theorem builds.linked {s t : State M} (h : builds s t) : connected s t := by
  obtain ⟨tree,rfl,rfl⟩ := h
  have start : connected (stock.erase (sr 6)) (stock.erase (sr 4)) :=
    ⟨[(sr 4,r 2),(r 2,sr 6)],by decide⟩
  exact (connected.after tree 3).symm.trans (start.trans (connected.after tree 3))

def side (s t : State M) (z : M) :=
  s = enlarged ∧ t = insert z enlarged ∨ s = insert z enlarged ∧ t = enlarged

theorem onlyTwo {s t : State M} (ok : complete s t) (fast : short s t) :
    ∃ plus, side s t (direction plus) := by
  obtain ⟨w,z,out,⟨x,xt,y,yt,on,rfl⟩,absent,no,⟨i,hi,j,hj,act,eq⟩,a,b,ends⟩ :=
    afterOne (by decide) (by decide) (by decide) ok.1.linked ok.1 ok.2 fast
  have item : candidate (x*y) z := ⟨absent,no,a,b⟩
  have found : x*y = bridge ∧ (z = r 1 ∨ z = r (-1)) := by
    rcases mem_insert.mp hi with e | left
    · subst i
      have jt := (mem_insert.mp hj).resolve_left (fun h => act (by rw [h]))
      rw [← eq] at item ⊢
      exact (options _ xt _ yt on out _ jt).2 item
    rcases mem_insert.mp hj with e | right
    · subst j
      rw [← eq] at item ⊢
      exact (options _ xt _ yt on out _ left).1 item
    exact (no ⟨_,left,_,right,act,eq⟩).elim
  rw [found.1] at ends
  rcases found.2 with rfl|rfl
  · exact ⟨true,ends⟩
  exact ⟨false,ends⟩

end InTime.Arrivals.Remainder
