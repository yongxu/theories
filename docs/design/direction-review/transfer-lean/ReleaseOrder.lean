import ArrivalOrder
import LateSignal

/-!
# Net release determined by the order of single and double returns
-/
set_option autoImplicit false
namespace ReleaseOrder

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ArrivalOrder TestHorizon ShortScript SpareFlight WindowTime ReleaseWindow

variable {d h k : Nat} {p : Menu R}

omit [DecidableEq S] in
theorem freeAt (x : S) (le : k ≤ h) (i : Nat) (before : i ≤ d+k) :
    free (2*d+h+4) (3*d+h+8) (after (endState x d h k) i).busy = 4 + (i-k) := by
  have eq : (endState x d h k).busy = List.replicate (2*d+8) 0 ++
      (List.replicate (h-k) 1 ++ (List.replicate d 2 ++ List.replicate k 1)) :=
    by rw [show 2*d+8 = (2*d+7)+1 by omega,List.replicate_succ]; rfl
  rw [free,held,eq]
  simp only [load,List.take_append,List.length_replicate,List.take_replicate,List.sum_append,
    List.sum_replicate_nat,Nat.mul_zero,Nat.mul_one,Nat.zero_add]
  rw [Nat.min_eq_right (show i ≤ 3*d+h+8 by omega),
    Nat.min_eq_right (show h-k ≤ 3*d+h+8-i-(2*d+8) by omega),
    show 3*d+h+8-i-(2*d+8)-(h-k) = d+k-i by omega]
  omega

omit [DecidableEq S] in
theorem shortage (x : S) (pos : 0 < d) (h i : Nat) :
    free (2*d+h+4) (3*d+h+8) (after (MovePause.insertOld (ArrivalOrder.initial x d h 0)) i).busy < d+4 := by
  rw [free,held]
  have zero (n : Nat) : (([0] : List Nat).take n).sum = 0 := by cases n <;> simp
  simp only [load,MovePause.insertOld,ArrivalOrder.initial,List.take_append,List.length_append,List.length_replicate,
    List.take_replicate,List.sum_append,List.sum_replicate_nat,zero,Nat.mul_zero,Nat.mul_one,Nat.sub_zero,
    Nat.min_zero,Nat.zero_add,Nat.add_zero]
  omega

omit [DecidableEq S] in
theorem stock (x : S) (le : k ≤ h) (d : Nat) :
    load (3*d+h+8) (endState x d h k).busy = 2*d+h ∧
    load (3*d+h+8) (MovePause.insertOld (ArrivalOrder.initial x d h 0)).busy = 2*d+h := by
  have a : (endState x d h k).busy.length ≤ 3*d+h+8 := by
    simp [endState,ArrivalOrder.initial]; omega
  have b : (MovePause.insertOld (ArrivalOrder.initial x d h 0)).busy.length ≤ 3*d+h+8 := by
    simp [MovePause.insertOld,ArrivalOrder.initial]; omega
  rw [load,load,List.take_of_length_le a,List.take_of_length_le b]
  simp [endState,MovePause.insertOld,ArrivalOrder.initial,List.sum_replicate_nat]
  omega

theorem regime (ne : x ≠ y) (le : k ≤ h) (d : Nat) :
    Short x y (2*d+h+4) (3*d+h+8) 3 (endState x d h k) d := by
  apply fromCounts (i := 4) ne (by decide)
  · simp [capped,endState,ArrivalOrder.initial,List.mem_replicate]
    omega
  · rw [show 2*d + 2*4 - 1 = 2*d+7 by omega]; rfl
  · rw [free,(stock x le d).1]; omega

#print axioms freeAt
#print axioms shortage
#print axioms stock
#print axioms regime

end ReleaseOrder
