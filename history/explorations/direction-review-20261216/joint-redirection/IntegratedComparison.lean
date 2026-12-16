import PairedCounts
import ThreeComparisons
import RelativeReadings

/-! From actual counts at the ports to feasibility of the requested
residue. The three quantifiers over later use are intentionally distinct. -/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation Concern.Reaction
variable {U : ℤ → Prop}

def checks (X : (Bool → Pulses) → Prop) (r : Result) :=
  ∃ f, X f ∧ ∃ z, react r f z

theorem checksIff (X : (Bool → ℤ) → Prop) (r : Result) :
    checks (packets X) r ↔ ∃ f, X f ∧ shows r (net f) := by
  constructor
  · rintro ⟨f,fromX,z,reaction⟩
    have e := project reaction
    exact ⟨nets f,fromX,e.1 ▸ e.2⟩
  · rintro ⟨f,h,side⟩
    exact ⟨realizeAll f,by rwa [packets,recovered],_,
      (realizeStep r _ (net f)).mpr (by rw [recovered];exact ⟨rfl,side⟩)⟩

def atContact (U : ℤ → Prop) :=
  ∀ r, checks (recombine (packets (supply U))) r ↔ checks (packets (supply U)) r

theorem contactIff (ok : ∃ x, U x) :
    atContact U ↔ ∀ r, ∃ d, U d ∧ shows r d := by
  simp only [atContact,margins,checksIff]
  exact justOnce ok

theorem withTypes (ok : ∃ x, U x) : Relative.accurate U ↔ atContact U := by
  rw [Relative.relativeIff ok,justOnce ok,contactIff ok]

theorem pulseIff (ok : ∃ x, U x) :
    (∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M), WellFounded D.Earlier →
      (MayFeed react (recombine (packets (supply U))) D ↔
        MayFeed react (packets (supply U)) D)) ↔ multiples U := by
  simp only [margins,sameDiagram]
  exact allComparisons ok

theorem firstFailure :
    atContact tiny ∧ Relative.accurate tiny ∧ WellFounded Witness.test.Earlier ∧
    MayFeed react (recombine (packets (supply tiny))) Witness.test ∧
    ¬ MayFeed react (packets (supply tiny)) Witness.test := by
  have ok : ∃ x, tiny x := ⟨0,by unfold tiny;decide⟩
  have one : atContact tiny := by
    rw [contactIff ok]
    rintro (_|_|_)
    · exact ⟨1,by unfold tiny shows;decide⟩
    · exact ⟨0,by unfold tiny shows;decide⟩
    · exact ⟨-1,by unfold tiny shows;decide⟩
  refine ⟨one,(withTypes ok).mpr one,Witness.earlier,?_⟩
  rw [margins,sameDiagram,sameDiagram]
  exact Witness.falsePositive

end JointDecision.Field.Currents
