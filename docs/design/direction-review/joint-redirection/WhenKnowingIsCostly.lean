import TheShortestTests
import WhoseEvidenceSurvives

/-! Two genuine histories still leave room for an invariant law which requires five attempts. It agrees with every material event already seen, but the third contact in the usual four-step test would remove an original item. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

/-- Two of the actual orders of the outstanding contact and the later
appointment, both after the last regular contact of the original plan. -/
def history (first : Bool) : Script M :=
  Pending.before true ++
    if first then [(b,g),(b,key 4)] else [(b,key 4),(b,g)]

theorem actual (first : Bool) :
    let t := if first then Standing.early b (key 4) else Standing.late b (key 4)
    run source (history first) = bothPresent ∧
    run source (history first) = t.stock ∧ bare source (history first) = t.marks := by
  simp only [history,bare,Composite.append,sequence]
  cases first <;> exact ⟨by decide,rfl,rfl⟩

def plausible (R : Rule M) :=
  invariant R ∧ ∀ l, film R source (history l) = film old source (history l)

theorem pastLeft (l : Bool) :
    film involutiveLeft source (history l) = film old source (history l) := by
  cases l <;> decide

theorem square (r x : M) :
    (r*x*r⁻¹)*(r*x*r⁻¹) = 1 ↔ x*x = 1 := by
  rw [show (r*x*r⁻¹)*(r*x*r⁻¹) = r*(x*x)*r⁻¹ by simp [mul_assoc]]
  constructor
  · intro e
    simpa [mul_assoc] using congrArg (fun w => r⁻¹*w*r) e
  intro e
  simp [e]

theorem fixes (r x : M) :
    (∃ i, (r*x*r⁻¹) i = i) ↔ (∃ i, x i = i) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨r⁻¹ i,by simpa using congrArg (fun j => r⁻¹ j) h⟩
  rintro ⟨i,h⟩
  exact ⟨r i,by simp [h]⟩

/-- A transposition followed by a non-involution can retain a
fixed-point-free involution. Neither input may be such a product. -/
def narrow : Rule M := fun _ p =>
  decide (p.1*p.1 = 1 ∧ (∃ i, p.1 i = i) ∧ p.2*p.2 ≠ 1 ∧
    (p.1*p.2)*(p.1*p.2) = 1 ∧ ¬∃ i, (p.1*p.2) i = i)

theorem oldOK : plausible old := ⟨fun _ _ _ _ _ => rfl,fun _ => rfl⟩

theorem leftOK : plausible involutiveLeft := by
  refine ⟨fun _ _ r x y => ?_,pastLeft⟩
  simp only [involutiveLeft,square]

theorem narrowOK : plausible narrow := by
  constructor
  · intro s t r x y
    have pair : r*x*r⁻¹*(r*y*r⁻¹) = r*(x*y)*r⁻¹ := by simp [mul_assoc]
    simp only [narrow,pair,ne_eq,square,fixes]
  intro l
  apply lessOften _ (pastLeft l)
  intro s p h
  simp only [narrow,decide_eq_true_eq] at h
  exact decide_eq_true h.1

theorem narrowNeedsFive : noSecondUse narrow := by
  intro s x y i j h h'
  simp only [narrow,decide_eq_true_eq] at h h'
  constructor
  · rintro rfl
    exact h.2.2.2.2 h'.2.1
  rintro rfl
  exact h'.2.2.1 h.2.2.2.1

theorem misled :
    hits narrow bothPresent (trial a f a) = hits involutiveLeft bothPresent (trial a f a) ∧
    f ∉ Concern.Arrangements.follow (applyRule narrow) bothPresent (trial a f a) ∧
    narrow bothPresent (a,h) = true ∧ old bothPresent (a,h) = false := by decide

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
