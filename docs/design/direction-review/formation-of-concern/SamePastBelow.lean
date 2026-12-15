import ReversibleBelow
import AfterTheSameHistory
import Mathlib.GroupTheory.Perm.Support

/-! Two permutations of the finer states, the same complete preparation,
different answers to the actual intervention. Both have reachable
differences invisible to the original stock. -/
set_option autoImplicit false
namespace Concern.Arrangements.Below
open Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Attempts.Futures.Handoff Shared Four Four.Local
open JointDecision.Attempts.Futures.Handoff.Shared.Pending
set_option maxRecDepth 4096

def singleSwap (p : Call M) := decide (p.1.support.card = 2)

theorem renamed (r x y : M) :
    singleSwap (r*x*r⁻¹,r*y*r⁻¹) = singleSwap (x,y) := by
  simp [singleSwap]

def agree (l : Script M) :=
  scenes singleSwap false (start source) l = scenes singleSwap true (start source) l ∧
  (scenes singleSwap false (start source) l).map visible = film old source l

theorem unseen (j : Bool) : agree (before j) ∧ agree (before j ++ remaining j) := by
  unfold agree
  cases j <;> decide

def meets (long j ask : Bool) :=
  u ∈ visible (last singleSwap long (start source)
    (before j ++ intervene ask ++ remaining j))

theorem differs (long j ask : Bool) :
    meets long j ask ↔ ask = j ∨ (ask = true ∧ long = true) := by
  unfold meets
  cases long <;> cases j <;> cases ask <;> decide

theorem together (long : Bool) : (∃ ask, ∀ j, meets long j ask) ↔ long = true := by
  simp only [Bool.exists_bool,Bool.forall_bool,differs]
  simp

def here (long : Bool) := last singleSwap long (start source) (before false)

def code (s : Board M) : Bool × Bool := (decide (u ∈ s.1),decide (u ∈ s.2))

/-- Same stock apart from the new material at u. All four possible
contents at u are actually accessible from the prepared state. -/
theorem reachable (l : Bool) :
    let s := here l
    let f := effect singleSwap l (b,g)
    let k := effect singleSwap l (d,b)
    visible s = now false ∧ b*g = u ∧ d*b = u ∧
    code s = (false,false) ∧ code (k s) = (false,true) ∧
    code (f s) = (true,false) ∧ code (k (f s)) = (true,true) ∧
    visible (k s) = insert u (now false) ∧ visible (f s) = insert u (now false) ∧
    visible (k (f s)) = insert u (now false) := by
  cases l <;> decide

/-- Even keeping the law fixed, two ways of producing the same visible
material from the same cut are not interchangeable. -/
theorem projectionFails (l : Bool) :
    let s := here l
    let f := effect singleSwap l (b,g)
    let k := effect singleSwap l (d,b)
    ∃ t, (t = f s ∨ t = k (f s)) ∧ visible t = visible (k s) ∧
      u ∈ visible (f (k s)) ∧ u ∉ visible (f t) := by
  cases l
  · exact ⟨effect singleSwap false (b,g) (here false),by decide⟩
  · exact ⟨effect singleSwap true (d,b) (effect singleSwap true (b,g) (here true)),by decide⟩

def repeatedly (l : Bool) (n : ℕ) :=
  u ∈ visible ((effect singleSwap l (b,g))^[n] (here l))

theorem threeIsNotForever :
    (∀ i : Fin 3, repeatedly true (i.val+1)) ∧ ¬repeatedly true 4 ∧
    repeatedly false 1 ∧ ¬repeatedly false 2 := by
  unfold repeatedly
  decide

end Concern.Arrangements.Below
