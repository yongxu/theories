import TestHorizon

/-!
# How quickly the old occupancy can clear during a sequence of single holds
-/
set_option autoImplicit false
namespace ReleaseWindow

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale TestHorizon

def capped (xs : List Nat) := ∀ v ∈ xs, v ≤ 2

theorem generated (N lag : Nat) (o : S) (life w : Nat) (s : State S) (rs : List (Round edge x y))
    (init : capped s.busy) : capped (play N lag o life w s rs).busy := by
  induction rs generalizing s with
  | nil => exact init
  | cons a qs ih =>
    apply ih
    have bound {v : S} (z : Trip edge v) (n : Nat) : unbound o life z n ≤ 1 := by
      unfold unbound; split <;> decide
    intro u h
    simp only [tick,post,List.mem_cons] at h
    rcases h with rfl|m
    · apply Nat.le_trans (Nat.min_le_right _ _)
      exact Nat.add_le_add (bound _ _) (bound _ _)
    · exact init _ m

theorem dropBound {xs : List Nat} (ok : capped xs) (n k : Nat) (le : k ≤ n) :
    load n xs ≤ load k xs + 2 * (n-k) := by
  induction n generalizing xs k with
  | zero => simp [load]
  | succ n ih =>
    cases xs with
    | nil => simp [load]
    | cons a xs =>
      have rest : capped xs := fun v h => ok v (.tail _ h)
      cases k with
      | zero =>
        have h := ih rest 0 (Nat.zero_le _)
        have v := ok a (.head _)
        simp only [load,List.take_zero,List.sum_nil,List.take_succ_cons,List.sum_cons] at *
        omega
      | succ k =>
        have h := ih rest k (by omega)
        simp only [load,List.take_succ_cons,List.sum_cons] at *
        omega

omit [DecidableEq S] in
theorem held (s : State S) (i lag : Nat) :
    load lag (after s i).busy = min lag i + load (lag-i) s.busy := by
  simp only [after,load,List.take_append,List.take_replicate,List.length_replicate,
    List.sum_append,List.sum_replicate_nat,Nat.mul_one]

/-- The d oldest positions of the active window contain 2d holds. -/
def fullEnd (lag : Nat) (xs : List Nat) (d : Nat) :=
  d ≤ lag ∧ load lag xs = load (lag-d) xs + 2*d

omit [DecidableEq S] in
theorem speed (ok : capped s.busy) (N lag i : Nat) :
    free N lag (after s i).busy ≤ free N lag s.busy + min lag i := by
  have a := dropBound ok lag (lag-i) (by omega)
  rw [free,held,free]
  omega

omit [DecidableEq S] in
theorem fast {d i : Nat} (ok : capped s.busy) (openNow : 0 < free N lag s.busy)
    (matchEnd : fullEnd lag s.busy d) (upto : i ≤ d) :
    free N lag (after s i).busy = free N lag s.busy + i := by
  have a := speed ok N lag i
  have z := dropBound ok (lag-i) (lag-d) (by omega)
  unfold fullEnd at matchEnd
  rw [free,held,free]
  rw [free,held,free] at a
  unfold free at openNow
  omega

omit [DecidableEq S] in
theorem required {d i : Nat} (ok : capped s.busy)
    (gain : free N lag s.busy + d ≤ free N lag (after s i).busy)
    (short : i ≤ d ∨ load lag s.busy ≤ 2*d) :
    fullEnd lag s.busy d ∧ d ≤ i := by
  have a := speed ok N lag i
  have low : d ≤ min lag i := by omega
  by_cases z : d = 0
  · simp [z,fullEnd]
  rw [free,free,held] at gain
  have e : min lag i = d := by omega
  have same : lag-i = lag-d := by omega
  rw [same] at gain
  have b := dropBound ok lag (lag-d) (by omega)
  unfold fullEnd
  omega

#print axioms generated
#print axioms dropBound
#print axioms held
#print axioms speed
#print axioms fast
#print axioms required

end ReleaseWindow
