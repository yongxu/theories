import UnseenExit

/-! The same material change can be made through f. A single anonymous rule then selects the appropriate caller even if v was removed again. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def sign (word : Word) :=
  decide (word = [false,false] ∨ word = [false,false,true,true])

def heard (L : Script M) := hear source (fun _ => []) (prior ++ L)
def reads (L : Script M) (x : M) := sign (heard L x)

def via (left : Bool) : Script M := if left then involved else stay
def route (left withdraw : Bool) : Script M :=
  via left ++ if withdraw then [(a,h)] else []
def runner (left : Bool) := if left then f else key 3

def here (L : Script M) := run intact L

theorem comesFromThere (L : Script M) : run source (prior ++ L) = here L :=
  Composite.append _ _ _

theorem sameAtEveryStep :
    ∀ n, here (involved.take n) = here (hidden.take n) := by
  rintro (_|_|n)
  · rfl
  · rfl
  rw [List.take_of_length_le (show involved.length ≤ n+1+1 by simp [involved]),
    List.take_of_length_le (show hidden.length ≤ n+1+1 by simp [hidden])]
  exact departure.2.trans departure.1.symm

theorem words :
    heard stay f = [false] ∧ heard hidden f = [false] ∧
    heard involved f = [false,false] ∧ heard stay (key 3) = [false,false,true,true] := by decide

set_option maxHeartbeats 2000000 in
theorem voices (left withdraw : Bool) :
    let L := route left withdraw
    sentBy (here L) (reads L) = {runner left} := by
  cases left <;> cases withdraw <;> decide

theorem correct (left withdraw : Bool) :
    let L := route left withdraw
    serves (run source (prior ++ L)) (reads L) true := by
  dsimp only
  rw [comesFromThere,← allCare,byOne (Subset.refl _) _ (voices left withdraw)]
  · cases left <;> cases withdraw <;> decide
  cases left <;> cases withdraw <;> decide

theorem hasBoth (left withdraw : Bool) :
    v ∈ here (route left withdraw) ↔ withdraw = false := by
  cases left <;> cases withdraw <;> decide

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
