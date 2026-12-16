import OneUsefulDetail
import HowManyContacts

/-! For an input-only record, reduce the later, material choice
to propagation of one question. Use the previous local contact
interface without giving any site the earlier origin. -/
set_option autoImplicit false
namespace InTime.Arrivals.Later
open Composite Finset JointDecision.Hidden JointDecision.Attempts
open JointDecision.Hidden.Delivery Missing Spread
noncomputable section
open Classical
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {I V : Type} [Fintype I] [DecidableEq V]

def signal (q : Past) (z : Fin 3) (_ : Unit) := history z = q

def nameOf (d : Two G) (p q : Past) (r : Unit → Prop) :=
  input d p q ⟨false,decide (r ())⟩

def single (r : Unit → Prop) := r ()

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem testInput (w : Route) : signal q (input d p q w) () ↔ w.first = true := by
  unfold signal
  rw [readCall fr]
  cases w.first <;> simp [LastCrossing.which,ne]

/-- Switching the input and the earlier partner at once keeps
K unchanged. Every adequate input-only record must therefore be
adequate for the one-bit test on the actual attempted input. -/
theorem mustTell (view : Fin 3 → I → V) (old : Bool) {n f : ℕ}
    (ok : canChoose d p q old n f (fun w => view (input d p q w))) :
    2 ≤ n ∧ possible (fun r => view (nameOf d p q r)) (Spread.upTo f)
      (fun r a => a ↔ single r) := by
  obtain ⟨time,see⟩ := ((allRoutes fr ne _ _ _ _).1.mp ok)
  refine ⟨time,?_⟩
  have enough : possible (fun r => view (nameOf d p q r)) (Spread.upTo f)
      (fun r a => a = single r) := by
    rw [Spread.distance]
    intro r s diff
    let route (t : Unit → Prop) : Route := ⟨decide (single t),decide (single t)⟩
    have same : carries (route r) = carries (route s) := by simp [carries,route]
    have changed : (route r).earlier ≠ (route s).earlier := by
      intro e
      exact diff (propext (by simpa [route] using congrArg (· = true) e))
    have h := see _ _ same changed
    exact h
  obtain ⟨f,prove⟩ := enough
  exact ⟨f,fun r l ok => Iff.of_eq (prove r l ok)⟩

theorem enoughToTell (view : (Unit → Prop) → I → V) {n f : ℕ}
    (time : 2 ≤ n) (ok : possible view (Spread.upTo f) (fun r a => a ↔ single r))
    (old : Bool) :
    canKeep d p q old n f (fun w => view (signal q (input d p q w))) := by
  obtain ⟨a,yes⟩ := ok
  have can : possible view (Spread.upTo f) (fun r b => b = single r) :=
    ⟨a,fun r l valid => propext (yes r l valid)⟩
  have distinguish := (Spread.distance view single f).mp can
  apply (allRoutes fr ne _ _ _ _).2.mpr
  refine ⟨time,?_⟩
  intro w v same diff
  apply distinguish
  intro eq
  have e := Iff.of_eq eq
  unfold single at e
  rw [testInput fr ne,testInput fr ne] at e
  exact agreeSide w v same diff (Bool.eq_iff_iff.mpr e)

end
end InTime.Arrivals.Later
