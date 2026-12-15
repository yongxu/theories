import SharedProbeOrMaker

/-! Both replacement sites are present after either pair of exits. Which direction would create a temporarily absent operation? Which pair could make v? -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

open TwoWorlds

def aFirst : Script M := [(key 3,g),(c,b)]
def withoutA := afterK.erase a
def whenC := afterBoth.erase v
def whenA := withoutA.erase v

theorem lostA :
    Live intact aFirst ∧ step intact (key 3) g = intact.erase a ∧
    run intact aFirst = withoutA ∧ (intact.erase a).card = 10 ∧ withoutA.card = 9 ∧
    insert v whenC = afterBoth ∧ insert v whenA = withoutA := by
  simp only [aFirst,Live]
  decide

set_option maxHeartbeats 1200000 in
theorem eachChoice :
    probes whenC v = {(f,v),(v,h)} ∧ probes whenA v = {(v,f),(h,v)} ∧
    makers whenC v = {(a,h),(f,a)} ∧ makers whenA v = {(c,f),(h,c)} := by
  decide

theorem disjointProbes : Disjoint (probes whenC v) (probes whenA v) := by
  rw [eachChoice.1,eachChoice.2.1];decide

theorem disjointMakers : Disjoint (makers whenC v) (makers whenA v) := by
  rw [eachChoice.2.2.1,eachChoice.2.2.2];decide

theorem threeTooFew : ¬∃ p, exactBoth whenC v 3 p ∧ exactBoth whenA v 3 p := by
  rintro ⟨p,l,r⟩
  exact (shared (notMem_erase _ _) (notMem_erase _ _) l r).elim
    (fun bad => bad disjointProbes) (fun bad => bad disjointMakers)

theorem eachInTwo :
    exactBoth whenC v 2 (probeThenMake f v a h) ∧
    exactBoth whenA v 2 (probeThenMake v f c f) := by
  constructor <;> apply meetsBoth (notMem_erase _ _) <;>
    first | (unfold commonTest; decide) | decide

theorem sameOptionsToStart :
    availableOn whenC v = {f,h} ∧ availableOn whenA v = {f,h} := by decide

set_option maxHeartbeats 800000 in
/-- The same success, disappearance and count information reaches
both potential callers. -/
theorem equalAtBoth {Q : Type*} {i : M} {read : Script M → Q}
    (old : i = f ∨ i = h) (locality : locally i read) :
    read (prior ++ cFirst) = read (prior ++ aFirst) := by
  have one := locality prior prior rfl rfl (key 3,b) (key 3,g)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by decide) (by decide) (by unfold drops;decide)
  exact locality (prior ++ [(key 3,b)]) (prior ++ [(key 3,g)]) rfl one (a,d) (c,b)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by rcases old with rfl|rfl <;> unfold skips <;> decide)
    (by decide) (by decide) (by unfold drops;decide)

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
