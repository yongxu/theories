import EightPossibleContacts

/-! No role is assigned to a participant in advance. All start in state 0. Each uses the very same two updates. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

def update : Fin 4 → Bool → Fin 4
  | 0,false => 1
  | 1,false => 0
  | 2,false => 2
  | 3,false => 3
  | 0,true => 0
  | 1,true => 2
  | 2,true => 3
  | 3,true => 0

def four : Reader (Fin 4) := ⟨0,update,fun q => decide (q = 3)⟩
def mark (l : Word) : Fin 4 := l.foldl update 0
theorem spoke (l : Word) : voice four l = true ↔ mark l = 3 := by simp [mark,voice,four]

def heardHere (n : Fin 8) (i j : Fin 6) :=
  hear source (fun _ => []) (making ++ trials n i j)

def ready (k : M) (t : State M) (log : M → Word) :=
  mark (log k) = 3 ∧
  (∀ z ∈ options goal, z ∈ t → mark (log z) = 0) ∧
  (∀ x ∈ stock, mark (log x) ≠ 3) ∧
  (u ∉ t → mark (log g) ≠ 2) ∧
  (v ∉ t → mark (log h) ≠ 2)

theorem recorded : ∀ x ∈ stock, hear source (fun _ => []) making x =
    if x = b ∨ x = d then [true,true,true] else
    if x = h then [false,false,true] else
    if x = g then [true,false,false] else
    if x = c ∨ x = f then [false] else [] := by decide

theorem beforeNew (n : Fin 8) :
    hear source (fun _ => []) making (key n) = [] ∧
    hear source (fun _ => []) making u = [] ∧ hear source (fun _ => []) making v = [] := by
  revert n
  decide

theorem heardFromStock (n : Fin 8) (i j : Fin 6) :
    heardHere n i j = hear stock (hear source (fun _ => []) making) (trials n i j) := by
  rw [heardHere,Roles.hearing,encountered.2.1]

set_option maxHeartbeats 4000000 in
theorem allReady : ∀ n : Fin 8, ∀ i j : Fin 6, i ≤ j →
    ready (key n) (actualStock n i j) (heardHere n i j) := by
  simp only [heardFromStock,ready]
  decide

end Local

end JointDecision.Attempts.Futures.Handoff.Four
