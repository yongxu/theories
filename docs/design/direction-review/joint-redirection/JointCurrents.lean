import TwoCurrents
import JointProduct

/-!
The supply consists exactly of the possible simultaneous readings at
A and D. A subsequent operation combines two nets and records which
activity remains (including when neither does). This tests ability to
realize a specified outcome, not the ability to choose that outcome.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation Raw.Four

def supply (U : ℤ → Prop) (f : Bool → ℤ) :=
  ∃ x, U x ∧ ∃ w, f = pair x w

theorem source (U : ℤ → Prop) (f : Bool → ℤ) : supply U f ↔ U (net f) := by
  constructor
  · rintro ⟨x,ok,w,rfl⟩; rwa [started]
  · intro h
    refine ⟨_,h,fun _ => -f false,?_⟩
    funext b
    cases b <;> simp [pair,inputs,(Four.readings _ _).1,(Four.readings _ _).2.2.2,
      Four.background,net]

/-- Every marginal is unrestricted, as soon as one input is possible. -/
theorem apart {U : ℤ → Prop} (ok : ∃ x, U x) (v : Bool → ℤ) : recombine (supply U) v := by
  obtain ⟨x,h⟩ := ok
  rintro (_|_)
  · exact ⟨inputs (v false + x) (v false), (source ..).mpr (by rw [netInputs,add_sub_cancel_left]; exact h), rfl⟩
  · exact ⟨inputs (v true) (v true - x), (source ..).mpr (by rw [netInputs,sub_sub_cancel]; exact h), rfl⟩

abbrev Port (_ : Result) := Bool

def rule : Law Port ℤ := fun r f z => z = net f ∧ shows r z

theorem canCheck : CanProbe rule Bool := Or.inl ⟨true⟩

def Safe (U : ℤ → Prop) := ∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M),
    WellFounded D.Earlier →
      (MayFeed rule (recombine (supply U)) D ↔ MayFeed rule (supply U) D)

theorem safeIff {U : ℤ → Prop} (ok : ∃ x, U x) :
    Safe U ↔ ∀ z : Bool → ℤ, ∃ y, U (net y) ∧
      ∃ B, Simulates rule rule B ∧ ∀ i, B (z i) (y i) := by
  rw [Safe,forget_iff rule _ canCheck]
  simp only [apart ok,true_implies,source]

/-- If only completion of the total subtraction is queried and
no outcome can be tested, a universal relation suffices. -/
def unchecked : Law Port ℤ := fun _ f z => z = net f

theorem resultMatters {U : ℤ → Prop} (ok : ∃ x, U x) :
    ∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M),
      WellFounded D.Earlier →
        (MayFeed unchecked (recombine (supply U)) D ↔ MayFeed unchecked (supply U) D) := by
  obtain ⟨x,h⟩ := ok
  apply (forget_iff unchecked _ (Or.inl ⟨true⟩)).mpr
  exact fun _ _ => ⟨pair x 0,⟨x,h,_,rfl⟩,fun _ _ => True,
    fun _ _ _ _ _ _ => ⟨_,rfl,trivial⟩,fun _ => trivial⟩

end JointDecision.Field.Currents
