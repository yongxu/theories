import SameEncounters
import WhenRepliesBegin

/-!
The response can open the new continuation while removing an old participant.
Reintroduce exactly that participant in one encounter. All three ways restore
the same material. Only one permits handback after any number of rounds.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local
set_option maxRecDepth 4096

def whole := full 0
def schedule := making ++ Shared.arrange 0 1 0 0
def point := schedule.foldl act origin
def notes := recordedAt origin (fun _ => Shared.fresh) schedule
def fromHere (p : Call M) := act point p
def marks (p : Call M) := recordedAt point notes [p]

def returnToF : Call M := (key 0,f)
def fromGoal : Call M := (u,d)
def toGoal : Call M := (g,u)

set_option maxHeartbeats 2400000 in
theorem originOfLoss :
    schedule = making ++ [(b,g),(a,h),(g,f),returnToF,returnToF,(g,key 0),(g,key 0)] ∧
    run source schedule = whole ∧ quiet origin (schedule.take 13) = true ∧
    answer ((schedule.take 13).foldl act origin) returnToF = true ∧
    performed origin schedule =
      making ++ [(b,g),(a,h),(g,f),returnToF,returnToF,returnToF,(g,key 0),(g,key 0)] ∧
    point.scene.stock = whole.erase b ∧ b ∈ whole := by
  decide +kernel

theorem actual :
    Live source schedule ∧ Live source (performed origin schedule) ∧
    run source (performed origin schedule) = point.scene.stock := by
  refine ⟨?_,?_,sameStock origin schedule⟩
  · rw [originOfLoss.1,live_append,encountered.2.1]
    refine ⟨encountered.1,?_⟩
    simp only [returnToF,Live]
    decide +kernel
  rw [originOfLoss.2.2.2.2.1,live_append,encountered.2.1]
  refine ⟨encountered.1,?_⟩
  simp only [returnToF,Live]
  decide +kernel

set_option maxHeartbeats 3200000 in
/-- Without intervention, the old schedule is good for the old requests
but the first new round may fail. With feedback b has disappeared, yet
every new round is now supported. -/
theorem switch :
    (∀ E, Shared.handlesAll (run source schedule) (Shared.bare source schedule) E) ∧
    ¬ works (schedule.foldl write origin) [([],0)] ∧ (∀ R, works point R) := by
  refine ⟨Shared.fromTheBeginning 0 1 (le_rfl : (0 : Fin 6) ≤ 0),?_,?_⟩
  · exact fun ok => (by decide +kernel :
      v ∉ (act (atF (schedule.foldl write origin)) (c,f)).scene.stock) (recovered ok)
  apply continueFrom
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
theorem allThree :
    ∀ p ∈ ({returnToF,fromGoal,toGoal} : State (Call M)),
      enabled point.scene.stock p.1 p.2 ∧ answer point p = false ∧
      (fromHere p).scene.stock = whole := by
  decide +kernel

theorem onlyThree (x y : M) (back : (fromHere (x,y)).scene.stock = whole) :
    (x,y) = returnToF ∨ (x,y) = fromGoal ∨ (x,y) = toGoal := by
  have diff : step point.scene.stock x y = whole := by
    change (act point (x,y)).scene.stock = whole at back
    rw [act] at back
    split at back
    · change step (step point.scene.stock x y) x y = whole at back
      rw [Composite.undo] at back
      have here : b ∈ point.scene.stock := back.symm ▸ originOfLoss.2.2.2.2.2.2
      exact ((by decide +kernel : b ∉ point.scene.stock) here).elim
    exact back
  have missing : b ∉ point.scene.stock := by decide +kernel
  have here : b ∈ step point.scene.stock x y := diff.symm ▸ originOfLoss.2.2.2.2.2.2
  rw [step] at here
  split at here
  next on =>
    have eq : x*y = b := by
      by_contra no
      exact missing ((other _ (Ne.symm no)).mp here)
    have list : ∀ i ∈ point.scene.stock, ∀ j ∈ point.scene.stock, i*j ≠ j*i → i*j = b →
        (i,j) = returnToF ∨ (i,j) = fromGoal ∨ (i,j) = toGoal := by decide +kernel
    exact list x on.1 y on.2.1 on.2.2 eq
  exact (missing here).elim

end ContinuationChoice.Encounter.Field.Renew.Together
