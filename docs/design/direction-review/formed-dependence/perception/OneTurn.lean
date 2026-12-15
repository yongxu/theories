import WhoCanReturn

/-! A recovery that exists in each circumstance need not be selectable
with the same information in both. -/
namespace Composite.Possibility
open Finset

section General
variable {G : Type*} [Group G] [DecidableEq G] {s t : State G} {z x y : G}

def restores (s : State G) (z x y : G) :=
  enabled (s.erase z) x y ∧ step (s.erase z) x y = s

theorem by_pair (m : z ∈ s) :
    restores s z x y ↔ enabled s x y ∧ x*y = z := by
  constructor
  · rintro ⟨e,p⟩
    refine ⟨⟨(mem_erase.mp e.1).2,(mem_erase.mp e.2.1).2,e.2.2⟩,?_⟩
    by_contra h
    have a := m
    rw [← p,step,if_pos e,other _ (Ne.symm h)] at a
    exact notMem_erase _ _ a
  · rintro ⟨e,rfl⟩
    obtain ⟨a,b⟩ := different e.2.2
    have g : enabled (s.erase (x*y)) x y :=
      ⟨mem_erase.mpr ⟨a,e.1⟩,mem_erase.mpr ⟨b,e.2.1⟩,e.2.2⟩
    exact ⟨g,by rw [step,if_pos g,flip,if_neg (notMem_erase _ _),insert_erase m]⟩

/-- A single attempt must work after the same loss on either side. -/
theorem common_pair (m : z ∈ s) (n : z ∈ t) :
    (∃ x y, restores s z x y ∧ restores t z x y) ↔ Repairs (s ∩ t) z := by
  rw [← leave_iff,leave_by_product (mem_inter.mpr ⟨m,n⟩)]
  simp only [by_pair m,by_pair n,enabled,mem_inter]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  tauto
end General

namespace Four.Echo

/-- Equally informative traces. The two old signals agree. In the
deadline of one attempt, each has a repair but there is no shared pair. -/
theorem one_turn :
    let s := insert M base
    let t := insert N base
    (sense s).1 = (sense t).1 ∧ Repairs s U ∧ Repairs t U ∧
    ¬ ∃ x y, restores s U x y ∧ restores t U x y := by
  obtain ⟨b,m,n,_⟩ := distribution
  refine ⟨by decide,m.1.mpr rfl,n.1.mpr rfl,?_⟩
  rw [common_pair (by decide) (by decide),show insert M base ∩ insert N base = base by decide]
  exact b.1

/-- The schedule can spend a second attempt instead of learning the
orientation. One of the attempts has no effect in each state. -/
theorem two_turns :
    let s := insert M base
    let t := insert N base
    restores s U J M ∧ restores t U N J ∧
    ¬enabled (s.erase U) N J ∧ ¬enabled (t.erase U) J M ∧
    run (s.erase U) [(J,M),(N,J)] = s ∧ run (t.erase U) [(J,M),(N,J)] = t := by
  dsimp only [restores]
  decide

end Four.Echo
end Composite.Possibility
