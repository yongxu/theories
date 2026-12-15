import WhatSurvivesRestoration
import LastChance

/-! Reverse choices may secure the final presence or the final absence of u. Each fits a fixed family of goals. Who has the information and ability to realize it? -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

/-- The same comparison and both alternatives are used in both
worlds. Distinguish evidence against a ranking from the goal itself. -/
theorem eitherEnd (pick : Bool → Bool) (strict : Bool → Prop) (strictAt : ∃ i, strict i) :
    admits (fun p => after p.1 p.2) (Concern.Comparisons.log pick strict) ↔
      (∀ i, met i (pick i)) ∨ (∀ i, ¬ met i (pick i)) := by
  have eq : (fun p : Bool × Bool => after p.1 p.2) = Concern.Pending.outcome :=
    funext fun ⟨i,j⟩ => inTheSameTrial i j
  rw [eq]
  rw [labelIff,Concern.Pending.byConsequence pick strict strictAt]
  simp only [mustAct,Bool.forall_bool]
  cases hf : pick false <;> cases ht : pick true <;> decide

/-- Both can use one and the same bit at the very same caller.
The preference between the two is not supplied by the relay. -/
def requested (keep : Bool) (j : Bool) (x : M) :=
  live (written (now j) (marks j) [tell,tell] x) && decide (afterMessage j x = keep)

theorem asRequested (keep j : Bool) :
    (∀ x ∈ now j, requested keep j x → x = key 4) ∧
    (met j (requested keep j (key 4)) ↔ keep = true) := by
  have same : written (now j) (marks j) [tell,tell] = marks j := (whatItCosts j).2.2.2.2.2.2
  constructor
  · intro x hx send
    rw [requested,same,Bool.and_eq_true] at send
    exact actualName (readyHere j) (k := x) ⟨hx,send.1⟩
  rw [mustAct,requested,same,heard,(available j).2]
  cases keep <;> cases j <;> decide

/-- When the shared goal is to return every old item and u, even
allowing additional products does not provide another one-call pair. -/
theorem inclusion (p q : Call M) :
    (∀ j, complete ⊆ run complete (p :: (remaining j ++ [q]))) ↔
      ∃ i, p ∈ via i ∧ q ∈ via i := by
  refine ⟨?_,fun ok j => by rw [(returned p q j ok).1]⟩
  intro all
  have first : complete ⊆ next (next complete p) q := by
    have h := all true
    rw [order.2.2.2.1] at h
    obtain ⟨x,y⟩ := p
    obtain ⟨w,z⟩ := q
    exact h
  have other : complete ⊆ next (step (next complete p) b g) q := by
    have h := all false
    rw [order.2.2.1] at h
    obtain ⟨x,y⟩ := p
    obtain ⟨w,z⟩ := q
    exact h
  have off : ¬enabled (next complete p) b g := by
    intro on
    have goal : b*g ∈ complete := by decide
    have bound := Concern.Pending.stillTwo (p := .ask q.1 q.2 .stop .stop) (n := 1)
      on (first goal) (other goal)
    exact (by decide : ¬2 ≤ 1) bound
  have possible : ∃ i, p ∈ via i := by
    obtain ⟨x,y⟩ := p
    change ¬enabled (step complete x y) b g at off
    by_cases on : enabled complete x y
    · exact (by decide : ∀ x ∈ complete, ∀ y ∈ complete,
        ¬enabled (step complete x y) b g → ∃ i, (x,y) ∈ via i) x on.1 y on.2.1 off
    rw [step,if_neg on] at off
    exact (off (by decide)).elim
  obtain ⟨i,pm⟩ := possible
  refine ⟨i,pm,(listed i q).mp ?_⟩
  have gap := (allWays i p pm).1
  have present : away i ∈ complete := by cases i <;> decide
  have came := first present
  rw [gap] at came
  have eq : q.1*q.2 = away i := by
    by_contra no
    exact notMem_erase _ _ ((notChanged _ (Ne.symm no)).mp came)
  have on : enabled (complete.erase (away i)) q.1 q.2 := by
    by_contra no
    rw [next,step,if_neg no] at came
    exact notMem_erase _ _ came
  exact ⟨enabledMore (erase_subset ..) on,eq⟩

/-- The extra permission is case dependent. Both notification
protocols rely on being offered this cut. Both leave the stock and
the old admission rule ready for every finite subsequent history. -/
def withNotice (j : Bool) :=
  [tell,tell] ++
    ((if upon j (key 4) then path (now j) 2 (talk false (key 4)) else []) ++ remaining j)

theorem identicalDestinations (j : Bool) :
    let retry := (answerAt j g).toList ++ remaining j
    let done := fun L => run (now j) L = complete ∧ written (now j) (marks j) L = readyMark
    done retry ∧ done (withNotice j) ∧ many readyMark := by
  have ready : stays 4 complete readyMark := by
    have ok := (readyHere false).change false
    have made : step (now false) b g = complete := by decide
    change stays 4 (step (now false) b g) readyMark at ok
    rwa [made] at ok
  have simple : run (now j) [(b,g)] = complete ∧
      written (now j) (marks j) [(b,g)] = readyMark := by
    cases j
    · exact ⟨by decide,rfl⟩
    rw [identical.1,identical.2.1]
    exact ⟨by decide,rfl⟩
  refine ⟨?_,?_,beyond ready⟩
  · dsimp only
    rw [(atSource j).2.1]
    exact simple
  have receipt := whatItCosts j
  dsimp only
  simp only [withNotice,Composite.append,sequence,receipt.2.2.2.2.2.1,receipt.2.2.2.2.2.2]
  by_cases on : upon j (key 4) = true
  · have spent := ((speaks j _ (available j).1).mp on).2
    rw [if_pos on,show remaining j = [] from spent.symm ▸ order.2.2.2.1]
    simpa only [Composite.append,sequence,written,run,List.append_nil] using afterRequest j
  have pending : j = false := Bool.eq_false_iff.mpr
    (fun e => on ((speaks j _ (available j).1).mpr ⟨rfl,e⟩))
  rw [if_neg on,show remaining j = [(b,g)] from pending.symm ▸ order.2.2.1]
  simpa only [Composite.append,sequence,written,run,List.nil_append] using simple

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
