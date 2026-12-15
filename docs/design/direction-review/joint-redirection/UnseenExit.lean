import TwoDepartures

/-! No memory capacity bound. The only restriction on the local record is how two successful contacts away from f can change a previously identical record. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

variable {Q : Type*}

def away (p : Call M) := f ≠ p.1 ∧ f ≠ p.2 ∧ f ≠ p.1*p.2

/-- The local state can incorporate a clock, the public success bit,
its own identity and everything ever received on previous contacts.
No restriction at all on what it records on an incident call. -/
def localAtF (read : Script M → Q) :=
  ∀ L R : Script M, L.length = R.length → read L = read R →
  ∀ p q : Call M, away p → away q →
    enabled (run source L) p.1 p.2 → enabled (run source R) q.1 q.2 →
    read (L ++ [p]) = read (R ++ [q])

theorem noNews {read : Script M → Q} (loc : localAtF read) :
    read (prior ++ stay) = read (prior ++ hidden) := by
  have one := loc prior prior rfl rfl (h,c) (h,g)
    (by unfold away; decide) (by unfold away; decide) (by decide) (by decide)
  exact loc (prior ++ [(h,c)]) (prior ++ [(h,g)]) rfl one (h,c) (v,h)
    (by unfold away; decide) (by unfold away; decide) (by decide) (by decide)

/-- Other sites may even have complete knowledge. The decision at f
alone cannot be made from its own past in both cases. -/
theorem impossible {read : Script M → Q} (loc : localAtF read)
    (vote : Script M → M → Bool) (decideHere : Q → Bool)
    (uses : ∀ L, vote L f = decideHere (read L)) :
    ¬ (serves (run source (prior ++ stay)) (vote (prior ++ stay)) true ∧
       serves (run source (prior ++ hidden)) (vote (prior ++ hidden)) true) := by
  rintro ⟨yes,other⟩
  rw [Composite.append,show run source prior = intact from rfl,
    encounters.2.2.2.1] at yes
  rw [Composite.append,show run source prior = intact from rfl,departure.1] at other
  obtain ⟨l,r⟩ := needsChange yes other
  rw [uses,noNews loc,← uses,r] at l
  contradiction

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
