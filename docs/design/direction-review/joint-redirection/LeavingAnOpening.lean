import WhenTheReportIsStale

/-! The second product controls a real gap instead of a message.
The gap is not harmless. It removes exactly one partner which the
second recipient must be allowed to lack at the handoff. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

def slipped (t : State G) (w r : G) := if w ∈ t then t.erase r else t

theorem gapFirst (d : Two s g) (i : Bool)
    {r : G} (risk : r ∈ own s g (!i)) (free : r ∉ own s g i) :
    ∃ D : Bool → Plan G, ∀ h,
      let t := delivered s g h
      let p := D (parity h)
      fulfills (own s g i) t (g i) 2 p ∧
      keptDuring (s.erase r) t (path t 2 p) ∧
      finish t 2 p = slipped (insert (g i) t) (g (!i)) r := by
  have old := (mem_filter.mp risk).1
  have fresh : g i ≠ r := fun e =>
    disjoint_left.mp d.origins.apart old (e ▸ member g i)
  obtain ⟨x,works⟩ := chooseTest d.origins (member g (!i)) risk
  obtain ⟨produce,add⟩ := maker (makeAfterLoss d.origins (member g i) old)
  let act (odd hit : Bool) := if odd = hit then produce else Plan.stop
  let D (b : Bool) := Plan.ask x (g (!i)) (act b true) (act b false)
  refine ⟨D,fun h => ?_⟩
  let t := delivered s g h
  let p := D (parity h)
  have sub : s ⊆ t := (inRange _ _ h).1
  have holds := atHand d h (!i)
  obtain ⟨test,hit,miss⟩ := works t sub
  let m := step t x (g (!i))
  have event : m = slipped t (g (!i)) r := by
    unfold slipped
    split
    · exact hit (by assumption)
    exact miss (by assumption)
  have includesOld : s.erase r ⊆ m := by
    rw [event,slipped];split
    · exact erase_subset_erase _ sub
    exact (erase_subset _ _).trans sub
  have status : g i ∈ m ↔ bit h i = true := by
    rw [event,slipped]
    split
    · rw [mem_erase,and_iff_right fresh]
      exact atHand d h i
    exact atHand d h i
  have seen : finish t 2 p = finish m 1 (act (parity h) (bit h (!i))) := by
    unfold p D
    rw [finish,path,run]
    by_cases yes : bit h (!i) = true
    · rw [if_pos (test.mpr (holds.mpr yes)),yes];rfl
    rw [if_neg (fun e => yes (holds.mp (test.mp e))),Bool.eq_false_iff.mpr yes];rfl
  have done : finish t 2 p = insert (g i) m := by
    rw [seen]
    unfold act
    have sign := (by decide : ∀ h : History, ∀ i,
      (parity h = bit h (!i) ↔ bit h i ≠ true)) h i
    by_cases yes : g i ∈ m
    · rw [if_neg (fun e => sign.mp e (status.mp yes)),insert_eq_of_mem yes];rfl
    rw [if_pos (sign.mpr (fun e => yes (status.mpr e)))]
    exact add m includesOld yes 1 le_rfl
  have kept : keptDuring (s.erase r) t (path t 2 p) := by
    apply throughDeadline
    intro k time
    have levels : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases levels with rfl|rfl|rfl
    · exact (erase_subset _ _).trans sub
    · exact includesOld
    rw [done];exact includesOld.trans (subset_insert ..)
  have main : own s g i ⊆ s.erase r := fun _ h =>
    mem_erase.mpr ⟨fun e => free (e ▸ h),ownSub s g i h⟩
  refine ⟨⟨?_,throughDeadline (fun _ time => main.trans (keptAt kept time))⟩,kept,?_⟩
  · rw [done];exact mem_insert_self ..
  change finish t 2 p = slipped (insert (g i) t) (g (!i)) r
  rw [done,event,slipped,slipped]
  by_cases seen' : g (!i) ∈ t
  · rw [if_pos seen',if_pos (show g (!i) ∈ insert (g i) t from mem_insert_of_mem seen')]
    ext y
    simp only [mem_insert,mem_erase]
    by_cases eq : y = g i
    · subst y;simp [fresh]
    simp [eq]
  rw [if_neg seen',if_neg (show g (!i) ∉ insert (g i) t from fun h =>
    seen' ((mem_insert.mp h).resolve_left (unlike d i)))]

end JointDecision.Attempts.Futures.Handoff.Several
