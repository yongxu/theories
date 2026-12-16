import WhoCanAnswerHere

/-! Recompute the local records from the actually executed calls. No agreement to reuse an earlier speaker is assumed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

variable {k x : M} {t : State M} {log : Log}
def subsequent (t : State M) (log : Log) (k : M) (i : Bool) :=
  hear t log (path t 2 (talk i k))

theorem oldWithin (fit : fits k t) : stock ⊆ t :=
  fun _ hx => mem_of_mem_erase (fit.2.1.1 hx)

theorem noCommon {i : Bool} (old : x ∈ stock) : x ≠ goal i :=
  fun e => disjoint_left.mp paired.origins.apart old (e.symm ▸ member _ i)

theorem fitsAgain (fit : fits k t) (i : Bool) : fits k (insert (goal i) t) := by
  have ne : goal i ≠ k := fun e => (notOneOf fit).2 (e ▸ member _ i)
  refine ⟨fit.1,?_,mem_insert_of_mem fit.2.2⟩
  rw [erase_insert_of_ne ne]
  exact ⟨fit.2.1.1.trans (subset_insert ..),
    insert_subset (mem_union_right _ (member _ i)) fit.2.1.2⟩

theorem usedProbe (fit : fits k t) (rd : ready k t log)
    {i : Bool} (on : goal i ∈ t) (old : x ∈ t) :
    subsequent t log k i x =
    if x = k then log x ++ [false,false] else
    if x = goal i then log x ++ [true,true] else log x := by
  have step1 := answers fit (rd.aloneHere fit) i
  have premise := cannotMiss (enabledMore (oldWithin fit) (oldPair i).1) (oldPair i).2 on
    (x := k) step1.2.2.2
  obtain ⟨hit,new⟩ := premise
  have again := enabledMore (show t ⊆ step t k (goal i) by
    rw [inserted hit new];exact subset_insert ..) hit
  have other : x ≠ k*goal i := fun e => new (e ▸ old)
  rw [subsequent,step1.2.2.1,if_pos on]
  simp only [hear,localWord,Roles.note,if_pos hit,if_pos again,if_neg other]
  split_ifs <;> simp

theorem madeOne (fit : fits k t) (rd : ready k t log)
    {i : Bool} (off : goal i ∉ t) (x : M) :
    subsequent t log k i x =
    if x = (pairOf i).1 then log x ++ [false] else
    if x = (pairOf i).2 then log x ++ [true] else
    if x = goal i then [] else log x := by
  have step1 := answers fit (rd.aloneHere fit) i
  have hit := enabledMore (oldWithin fit) (oldPair i).1
  have no : ¬enabled t k (goal i) := fun h => off h.2.1
  rw [subsequent,step1.2.2.1,if_neg off]
  simp only [hear,localWord,Roles.note,if_neg no,show step t k (goal i) = t from if_neg no,
    if_pos hit,(oldPair i).2]

theorem forOld (fit : fits k t) (rd : ready k t log)
    {i : Bool} (on : goal i ∈ t) (old : x ∈ stock) :
    subsequent t log k i x = log x := by
  have ne : x ≠ k := fun e => (notOneOf fit).1 (e ▸ old)
  rw [usedProbe fit rd on (oldWithin fit old),if_neg ne,if_neg (noCommon old)]

theorem appendMark (l : Word) (b : Bool) : mark (l ++ [b]) = update (mark l) b := by
  simp [mark,List.foldl_append]

theorem appendTwo (l : Word) (b : Bool) :
    mark (l ++ [b,b]) = update (update (mark l) b) b := by simp [mark,List.foldl_append]

end Local

end JointDecision.Attempts.Futures.Handoff.Four
