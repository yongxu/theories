import ResponseConditions

/-! With the same starting encounters a participant can become the only safe caller, without ever being contacted. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def intact := run source prior
def afterK := intact.erase (key 3)
def afterBoth := afterK.erase c

def stay : Script M := [(h,c),(h,c)]
def hidden : Script M := [(h,g),(v,h)]
def involved : Script M := [(h,g),(f,v)]

theorem encounters :
    Live intact stay ∧ Live intact hidden ∧ Live intact involved ∧
    run intact stay = intact ∧ step intact h g = afterK ∧
    step afterK v h = afterBoth ∧ step afterK f v = afterBoth ∧
    f ∈ afterBoth ∧ c ∈ afterK ∧ f*v = c ∧ v*h = c ∧
    step afterBoth f v = afterK := by
  simp only [stay,hidden,involved,Live]
  decide

theorem departure : run intact hidden = afterBoth ∧ run intact involved = afterBoth := by
  simp only [hidden,involved,run,encounters.2.2.2.2.1]
  exact ⟨encounters.2.2.2.2.2.1,encounters.2.2.2.2.2.2.1⟩

theorem changeOfPlace :
    eligible intact intact v = {key 3} ∧
    eligible afterK afterK v = ∅ ∧ eligible afterBoth afterBoth v = {f} ∧
    eligible afterBoth afterK v = {f} := by decide

theorem atFirst (vote : M → Bool) :
    serves intact vote true ↔ sentBy intact vote = {key 3} :=
  onlyOne (Subset.refl _) (by decide) (by decide) changeOfPlace.1

theorem noOne (vote : M → Bool) : ¬serves afterK vote true := by
  rw [← allCare,exactlyOne (Subset.refl _) (by decide) (by decide),changeOfPlace.2.1]
  simp

theorem atLast (vote : M → Bool) :
    serves afterBoth vote true ↔ sentBy afterBoth vote = {f} :=
  onlyOne (Subset.refl _) (by decide) (by decide) changeOfPlace.2.2.1

theorem canYield (vote : M → Bool) :
    care afterBoth afterK vote ↔ sentBy afterK vote = {f} :=
  onlyOne (erase_subset ..) (by decide) (by decide) changeOfPlace.2.2.2

theorem needsChange {first last : M → Bool}
    (one : serves intact first true) (two : serves afterBoth last true) :
    first f = false ∧ last f = true := by
  rw [aloneAt (by decide : f ∈ intact) _ ((atFirst first).mp one),
      aloneAt (by decide : f ∈ afterBoth) _ ((atLast last).mp two)]
  decide

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
