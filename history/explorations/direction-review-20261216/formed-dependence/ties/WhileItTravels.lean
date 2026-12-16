import TwoOrders
import Dao.Core.Observation

/-! Latency. Count actual changes of the disputed product, regardless
of the sequence used to list them. Reordering attempts can of course
change which of them really happen. -/
namespace Composite.Ties
open Invitation Dao.Core.Observation
variable {H : Type*} [Group H] [DecidableEq H]

def timesChanged (m : State H) (p : H) (l : Script H) : Nat :=
  ((hits m l).filter (fun e => child e = p)).length

theorem same_events {s t : State H} {l r : Script H}
    (h : (hits s l).Perm (hits t r)) (p : H) :
    timesChanged s p l = timesChanged t p r := (h.filter _).length_eq

def amount (m : State H) (p : H) : Nat := if p ∈ m then 1 else 0

theorem count_changes (m : State H) (p : H) (l : Script H) :
    amount (run m l) p = (amount m p + timesChanged m p l) % 2 := by
  induction l generalizing m with
  | nil => simp [timesChanged,hits,run,amount]; split <;> decide
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    rw [run,ih]
    by_cases g : enabled m x y
    · have eq : step m x y = flip (x*y) m := if_pos g
      by_cases f : p = x*y
      · subst p
        have k : timesChanged m (x*y) ((x,y)::l) = timesChanged (step m x y) (x*y) l + 1 := by
          simp [timesChanged,hits,g,child]
        rw [k,eq]
        unfold amount
        by_cases t : x*y ∈ m <;> simp [t] <;> omega
      · have k : timesChanged m p ((x,y)::l) = timesChanged (step m x y) p l := by
          simp [timesChanged,hits,g,child,Ne.symm f]
        simp only [k,eq,amount,other m f]
    · have k : timesChanged m p ((x,y)::l) = timesChanged m p l := by
        simp [timesChanged,hits,g]
      rw [k,step,if_neg g]

variable {s : Scene H} {e : Call H} {p : H}

theorem still_away (n : p ∉ s.here) (l : Script H) :
    p ∉ (sceneAfter s l).here ↔ timesChanged s.here p l % 2 = 0 := by
  rw [same_matter]
  have a := count_changes s.here p l
  simp only [amount,if_neg n,zero_add] at a
  by_cases b : p ∈ run s.here l <;> simp_all

/-- If the call remains possible, its execution adds the missing
item precisely at even parity. It withdraws it at odd parity. -/
theorem after_delay (n : p ∉ s.here) (w : child e = p) {l : Script H}
    (ready : Ready (sceneAfter s l) e) :
    p ∈ (act (sceneAfter s l) e).here ↔ timesChanged s.here p l % 2 = 0 := by
  rw [← still_away n,matter,step,if_pos ready.2]
  rw [← w]
  exact target _ _

/-- On any declared family of delays for which this call remains
available, the receiver needs exactly enough information to separate
even from odd. A factorization into Prop is not an acquired sensor. -/
theorem enough_to_decide {I O : Type*} (world : I → Script H) (readout : I → O)
    (n : p ∉ s.here) (w : child e = p)
    (available : ∀ i, Ready (sceneAfter s (world i)) e) :
    (∃ decideGo : O → Prop, ∀ i,
        p ∈ (act (sceneAfter s (world i)) e).here ↔ decideGo (readout i)) ↔
    ∀ i j, readout i = readout j →
      timesChanged s.here p (world i) % 2 = timesChanged s.here p (world j) % 2 := by
  rw [readsOffIffFibers]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [after_delay n w (available i),after_delay n w (available j)]
  omega

end Composite.Ties
