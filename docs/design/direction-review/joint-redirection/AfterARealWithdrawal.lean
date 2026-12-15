import TheNextCaller
import WhenTheRolesCoincide

/-! The first four-state solution can fail after a single real withdrawal. Even while the helper remains, repeating the same request no longer works automatically. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

def gap := actualStock 0 2 2
def priorLog := heardHere 0 2 2
def filled := finish gap 2 (talk false (key 0))
def filledLog := subsequent gap priorLog (key 0) false
def withdrawn := step filled b g
def nowHeard := hear filled filledLog [(b,g)]

theorem twoVoices :
    u ∉ gap ∧ filled = insert u gap ∧ withdrawn = gap ∧
    offers withdrawn nowHeard (key 0) ∧ offers withdrawn nowHeard g ∧
    mark (priorLog g) = 1 ∧ mark (filledLog g) = 2 ∧ mark (nowHeard g) = 3 := by
  unfold offers emit voice
  decide

theorem stopped (i : Bool) :
    work false (voice four) gap priorLog ∧ ¬work i (voice four) withdrawn nowHeard := by
  refine ⟨works 0 2 2 le_rfl false,fun h => ?_⟩
  have impossible (x : M) : some x ≠ none := by simp
  have keyHere := twoVoices.2.2.2.1
  have other := twoVoices.2.2.2.2.1
  rcases h with ⟨_,none⟩|⟨x,_,_,_,_,unique⟩
  · exact impossible _ (keyHere.symm.trans (none _ id))
  by_cases eq : key 0 = x
  · subst x
    exact impossible _ (other.symm.trans (unique g id (by decide)))
  exact impossible _ (keyHere.symm.trans (unique _ id eq))

end Local

end JointDecision.Attempts.Futures.Handoff.Four
