import RecordsInUse
import InOneTick

/-! The same pair now has a second possible source of its product. A single extra event, with no hidden change to the entire prior history, defeats every policy restricted to their direct reports. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def extra (takeX : Bool) : Call G := if takeX then (T,J) else (T,W)
def disturbed (takeX : Bool) := Ties.act (selected false) (extra takeX)
def localUK (s : Site) := Ties.view s (pair (U,K))
def nextUK (s : Site) (choice : Bool) := if choice then Ties.act s (U,K) else s

theorem twoLegalDisturbances (b : Bool) :
    let s := selected false
    let e := extra b
    Withdrawal s e ∧ e ∉ s.calls ∧ ¬ touches U e ∧ ¬ touches K e ∧
    Ready (disturbed b) (U,K) ∧
    localUK (disturbed b) = localUK s ∧
    respond s s.calls e = s.calls ∧ revise onHand s e (disturbed b) = onHand ∧
    (X ∈ (disturbed b).here ↔ b = false) ∧ X ∉ two (disturbed b) (U,K) := by
  cases b <;> simp only [scene_eq] <;> decide

theorem eachTime (b r : Bool) :
    X ∈ (nextUK (disturbed b) r).here ↔ r = b := by cases b <;> cases r <;> decide

theorem noAnswer {I : Type*} (memory : I) (read : I → Site → I) (go : I → Bool) :
    ¬ ∀ b, X ∈ (nextUK (disturbed b) (go (read memory (localUK (disturbed b))))).here := by
  intro good
  have eq (b : Bool) := (twoLegalDisturbances b).2.2.2.2.2.1
  have l := (eachTime true _).mp (good true)
  have r := (eachTime false _).mp (good false)
  rw [eq true] at l
  rw [eq false] at r
  exact Bool.false_ne_true (r.symm.trans l)

theorem misread :
    actOnRecord (disturbed true) onHand (U,K) ≠ Ties.act (disturbed true) (U,K) ∧
    X ∈ (Ties.act (disturbed true) (U,K)).here ∧
    X ∉ (actOnRecord (disturbed true) onHand (U,K)).here := by
  have old : X ∉ (actOnRecord (disturbed true) onHand (U,K)).here := by decide
  have new : X ∈ (Ties.act (disturbed true) (U,K)).here := (eachTime true true).mpr rfl
  exact ⟨fun eq => old (eq.symm ▸ new),new,old⟩

theorem aGapMatters :
    let short := Ties.act twoOpen (T,J)
    Ties.view short {K} = Ties.view twoOpen {K} ∧
    learn K expanded short = {X,W} ∧ X ∉ short.here ∧ enabled twoOpen.here T J := by
  simp only [scene_eq];decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
