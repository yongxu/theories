import AfterAnAnswer

/-! Handling either answer leaves enough local distinction for the next question, even if the next one is a repeat. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

variable {k : M} {t : State M} {log : Log} {i : Bool}

theorem afterHit (fit : fits k t) (rd : ready k t log) (on : goal i ∈ t) :
    ready k (insert (goal i) t) (subsequent t log k i) := by
  rw [insert_eq_of_mem on]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [usedProbe fit rd on fit.2.2,if_pos rfl,appendTwo,rd.1];rfl
  · intro x m here
    have ne : x ≠ k := fun h => (notOneOf fit).2 (h ▸ m)
    rw [usedProbe fit rd on here,if_neg ne]
    split
    · rw [appendTwo,rd.2.1 x m here];rfl
    exact rd.2.1 x m here
  · intro x old
    rw [forOld fit rd on old]
    exact rd.2.2.1 x old
  · rw [forOld fit rd on (by decide : g ∈ stock)]
    exact rd.2.2.2.1
  rw [forOld fit rd on (by decide : h ∈ stock)]
  exact rd.2.2.2.2

theorem afterMiss (fit : fits k t) (rd : ready k t log) (off : goal i ∉ t) :
    ready k (insert (goal i) t) (subsequent t log k i) := by
  have fst := (oldPair i).1.1
  have snd := (oldPair i).1.2.1
  have outside (x : M) (hx : x ∉ stock) :
      subsequent t log k i x = if x = goal i then [] else log x := by
    rw [madeOne fit rd off,if_neg (show x ≠ (pairOf i).1 from fun e => hx (e.symm ▸ fst)),
      if_neg (show x ≠ (pairOf i).2 from fun e => hx (e.symm ▸ snd))]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ne : k ≠ goal i := fun e => (notOneOf fit).2 (e.symm ▸ member _ i)
    rw [outside k (notOneOf fit).1,if_neg ne,rd.1]
  · intro x m here
    rw [outside x (fun e => disjoint_left.mp paired.origins.apart e m)]
    split
    · rfl
    next ne => exact rd.2.1 x m ((mem_insert.mp here).resolve_left ne)
  · intro x old
    rw [madeOne fit rd off,if_neg (noCommon old)]
    split
    · rw [appendMark]
      exact (by decide : ∀ q : Fin 4, q ≠ 3 → update q false ≠ 3) _ (rd.2.2.1 x old)
    split
    next e =>
      have ne : mark (log (pairOf i).2) ≠ 2 := by
        cases i
        · exact rd.2.2.2.1 off
        exact rd.2.2.2.2 off
      rw [e,appendMark]
      exact (by decide : ∀ q : Fin 4, q ≠ 2 → update q true ≠ 3) _ ne
    exact rd.2.2.1 x old
  · intro absent
    have now : u ∉ t := fun h => absent (mem_insert_of_mem h)
    cases i with
    | false => exact (absent (mem_insert_self ..)).elim
    | true =>
      rw [madeOne fit rd off,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
      exact rd.2.2.2.1 now
  intro absent
  have now : v ∉ t := fun h => absent (mem_insert_of_mem h)
  cases i with
  | false =>
    rw [madeOne fit rd off,if_neg (by decide),if_neg (by decide),if_neg (by decide)]
    exact rd.2.2.2.2 now
  | true => exact (absent (mem_insert_self ..)).elim

theorem nextReady (fit : fits k t) (rd : ready k t log) (i : Bool) :
    ready k (finish t 2 (talk i k)) (subsequent t log k i) := by
  rw [(answers fit (rd.aloneHere fit) i).2.2.2.2]
  by_cases h : goal i ∈ t
  · exact afterHit fit rd h
  exact afterMiss fit rd h

end Local

end JointDecision.Attempts.Futures.Handoff.Four
