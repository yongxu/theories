import TwoWithdrawals
import WhileItTravels

/-! A correct alert can be out of date after just one other action.
Both comparisons below take exactly one step, both with T and with
a fresh product. The tagged pulse itself is identical. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def afterLoss : Site :=
  ⟨{X,B,P,K,W,J,T,A,M},{(K,A),(T,W)},{(B,P),(T,X)},shared.calls,shared.later⟩

def gap (other : Bool) : Call G := if other then (T,K) else (T,X)
def laterSite (other : Bool) : Site :=
  if other then
    ⟨insert D afterLoss.here,insert (T,K) afterLoss.parents,afterLoss.cuts,
      afterLoss.calls,afterLoss.later⟩
  else
    ⟨shared.here,insert (T,X) afterLoss.parents,{(B,P)},afterLoss.calls,afterLoss.later⟩

def pulse : Marks G := {(J,M)}

theorem after_loss : struck (T,X) = afterLoss ∧ forward shared ∅ (T,X) = pulse := by
  exact ⟨by simp only [scene_eq]; decide,by_contact.1⟩

theorem meanwhile (other : Bool) :
    enabled afterLoss.here (gap other).1 (gap other).2 ∧
    child (gap other) ∉ afterLoss.here ∧
    Ties.act afterLoss (gap other) = laterSite other ∧
    forward afterLoss pulse (gap other) = pulse ∧
    Lit (laterSite other) pulse (J,M) ∧
    options (laterSite other) = {(J,M)} := by
  cases other <;> simp only [Lit,scene_eq] <;> decide

theorem same_elapsed (other : Bool) :
    let script := [(T,X),gap other]
    VisiblePath shared script ∧
    sceneAfter shared script = laterSite other ∧
    marksAfter shared ∅ script = pulse := by
  obtain ⟨_,v,a,b,_⟩ := meanwhile other
  have g : Ties.act shared (T,X) = afterLoss := after_loss.1
  simp only [VisiblePath,sceneAfter,marksAfter,g,after_loss.2,a,b]
  exact ⟨⟨two_causes.1.2.2,fun _ h => (v h).elim,trivial⟩,trivial,trivial⟩

def localRead (other : Bool) :=
  (view (laterSite other) {J,M},marksAfter shared ∅ [(T,X),gap other],routes shared U)

/-- The receipt can include its actual port. At the later decision,
the entire joint incident view is unchanged. T's own view would
reveal that it had already restored the missing item. -/
theorem stale :
    localRead true = localRead false ∧
    U ∉ one (laterSite true) (J,M) ∧ U ∉ one (laterSite false) (J,M) ∧
    U ∉ two (laterSite true) (J,M) ∧ U ∈ two (laterSite false) (J,M) ∧
    U ∉ (laterSite true).here ∧ U ∈ (laterSite false).here ∧
    U ∈ (Ties.act (laterSite true) (J,M)).here ∧
    U ∉ (Ties.act (laterSite false) (J,M)).here := by
  have a : view (laterSite true) {J,M} = view (laterSite false) {J,M} := by
    simp only [scene_eq]; decide
  refine ⟨?_,by decide⟩
  rw [localRead,localRead,(same_elapsed true).2.2,(same_elapsed false).2.2,a]

def intervening (other : Bool) : Script G := [gap other]

theorem no_clock_fix :
    ¬ ∃ predict : (Site × Marks G × Finset (Later G)) → Prop,
      ∀ i, U ∈ (Ties.act (sceneAfter afterLoss (intervening i)) (J,M)).here ↔
        predict (localRead i) := by
  have h (i : Bool) : Ready (sceneAfter afterLoss (intervening i)) (J,M) := by
    rw [intervening,sceneAfter,sceneAfter,(meanwhile i).2.2.1]
    exact (meanwhile i).2.2.2.2.1.1
  rw [enough_to_decide intervening localRead (by decide : U ∉ afterLoss.here)
    (by decide : child (J,M) = U) h]
  intro k
  have a := k true false stale.1
  exact (by decide : timesChanged afterLoss.here U (intervening true) % 2 ≠
    timesChanged afterLoss.here U (intervening false) % 2) a

end Composite.Possibility.Four.Echo.Linked.Crossing
