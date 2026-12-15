import AnotherLocalPast

/-! Vary all relative orders of the two contacts on each side of the new product, including orders with identical local memories. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several
set_option maxRecDepth 4096

open Four Four.Local Roles

def permute {α : Type*} (l r : α) : Fin 6 → List α
  | 0 => [l,r,l,r] | 1 => [l,l,r,r] | 2 => [l,r,r,l]
  | 3 => [r,l,l,r] | 4 => [r,l,r,l] | 5 => [r,r,l,l]

def prep (n : Fin 8) (o : Fin 6) :=
  startPair n :: permute (lCall n) (rCall n) o

def arrange (n : Fin 8) (o i j : Fin 6) :=
  addTwo (prep n o) (askL n) (askR n) i j

theorem covers (n : Fin 8) (i j : Fin 6) :
    arrange n 0 i j = Local.trials n i j := rfl

theorem collisionIncluded : arrange 0 1 0 0 = oppositeOrder := by decide

def quiet (w : Field M) :=
  (∀ x ∈ stock, (w x).level ≠ 2) ∧
  (∀ i : Bool, (w (pairOf i).1).sent = false ∨ (w (pairOf i).2).level = 3) ∧
  (∀ z ∈ options goal, (w z).sent = false)

def stays (n : Fin 8) (t : State M) (w : Field M) :=
  fits (key n) t ∧ quiet w ∧ w (key n) = ⟨true,2⟩ ∧ (w (startPair n).2).level = 3

set_option maxHeartbeats 9000000 in
theorem everyOrder (n : Fin 8) (o : Fin 6) {i j : Fin 6} (le : i ≤ j) :
    let L := making ++ arrange n o i j
    stays n (run source L) (bare source L) := by
  have keyIn : key n ∈ outcomes := by rw [← allKeys];exact mem_image_of_mem _ (mem_univ n)
  simp only [stays,fits,between,keyIn,true_and,quiet,bare,sequence,Composite.append,encountered.2.1]
  clear keyIn
  revert n o i j
  decide

end JointDecision.Attempts.Futures.Handoff.Shared
