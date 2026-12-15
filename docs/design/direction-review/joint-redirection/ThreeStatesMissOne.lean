import OnlyMyEncounters

/-! Six other words that a local controller must distinguish from the eligible one. The result applies to every deterministic controller with at most three states. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

abbrev L : Bool := false
abbrev R : Bool := true
def reachWord : Word := [L,R,L,R]
def avoid : List Word :=
  [[R,L,L,R],[R,R,R,L,L,L,R],[],[L],[L,L,L,R,L],[L,L,R]]

def table (a b c d e f : Fin 3) : Fin 3 → Bool → Fin 3
  | 0,false => a | 0,true => b
  | 1,false => c | 1,true => d
  | 2,false => e | 2,true => f

set_option maxHeartbeats 1700000 in
theorem threeRows (v : Fin 3) (step : Fin 3 → Bool → Fin 3) :
    ∃ w ∈ avoid, w.foldl step v = reachWord.foldl step v := by
  have all : ∀ v a b c d e f : Fin 3, ∃ w ∈ avoid,
      w.foldl (table a b c d e f) v = reachWord.foldl (table a b c d e f) v := by decide
  have same : table (step 0 L) (step 0 R) (step 1 L) (step 1 R)
      (step 2 L) (step 2 R) = step := by
    funext x y
    fin_cases x <;> cases y <;> rfl
  simpa only [same] using all v (step 0 L) (step 0 R) (step 1 L) (step 1 R) (step 2 L) (step 2 R)

theorem repeats {Q : Type*} (d : Reader Q) (small : Q ↪ Fin 3) :
    ∃ w ∈ avoid, voice d w = voice d reachWord := by
  classical
  letI : Nonempty Q := ⟨d.start⟩
  let q (i : Fin 3) (b : Bool) := small (d.next (Function.invFun small i) b)
  have move (l : Word) (x : Q) :
      l.foldl q (small x) = small (l.foldl d.next x) := by
    induction l generalizing x with
    | nil => rfl
    | cons y l ih =>
      have h : q (small x) y = small (d.next x y) := by
        unfold q
        rw [Function.leftInverse_invFun small.injective x]
      rw [List.foldl_cons,List.foldl_cons,h,ih]
  obtain ⟨w,b,c⟩ := threeRows (small d.start) q
  rw [move,move] at c
  exact ⟨w,b,congrArg d.offer (small.injective c)⟩

end Local

end JointDecision.Attempts.Futures.Handoff.Four
