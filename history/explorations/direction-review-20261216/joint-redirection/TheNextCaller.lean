import OneMoreQuestion

/-! After the local update the question can change, be repeated, or cease. No helper argument or old speaker is supplied to the next step. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

variable {t : State M} {log : Log} {k : M}

def offers (t : State M) (log : Log) (x : M) :=
  emit (voice four) t log x = some x

def available (t : State M) (log : Log) : List Bool → Prop
  | [] => True
  | i::tail =>
    (∃! x, offers t log x) ∧
    ∀ x, offers t log x →
      let response := talk i x
      (firstRead t response = true ↔ goal i ∈ t) ∧
      endsAt t t (insert (goal i) t) 2 response ∧
      available (finish t 2 response) (hear t log (path t 2 response)) tail

theorem nowAndLater (fit : fits k t) (rd : ready k t log) (questions : List Bool) :
    available t log questions := by
  induction questions generalizing t log with
  | nil => exact True.intro
  | cons i tail ih =>
    have signal := rd.aloneHere fit
    have present : offers t log k := if_pos ⟨signal.1,signal.2.1⟩
    have unique (x : M) (calls : offers t log x) : x = k := by
      by_contra ne
      unfold offers emit at calls
      split at calls
      next h => exact Bool.false_ne_true ((signal.2.2 x h.1 ne).symm.trans h.2)
      contradiction
    refine ⟨⟨k,present,unique⟩,fun x hx => ?_⟩
    obtain rfl := unique x hx
    have ok := answers fit signal i
    exact ⟨ok.2.1,ok.2.2.2,ih (by rw [ok.2.2.2.2];exact fitsAgain fit i) (nextReady fit rd i)⟩

theorem eachOrder (n : Fin 8) {i j : Fin 6} (le : i ≤ j) (questions : List Bool) :
    let calls := making ++ trials n i j
    available (run source calls) (hear source (fun _ => []) calls) questions := by
  dsimp only
  rw [Composite.append,encountered.2.1]
  exact nowAndLater (fitsKey n le) (allReady n i j le) questions

/-- Keep the whole finite word only for checking the answer.
At execution one value in Fin 4 is enough per item. -/
theorem explicit (s : State M) (calls : Script M) (x : M) :
    offers (run s calls) (hear s (fun _ => []) calls) x ↔
      x ∈ run s calls ∧ runLocal four s x 0 calls = 3 := by
  rw [show runLocal four s x 0 calls = mark (hear s (fun _ => []) calls x) from
    noLog four s x [] calls]
  simp [offers,emit,spoke]

end Local

end JointDecision.Attempts.Futures.Handoff.Four
