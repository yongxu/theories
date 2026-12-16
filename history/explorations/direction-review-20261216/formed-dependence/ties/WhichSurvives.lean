import AnotherChance

/-! The same U can be restored from the outside under the two
retention laws. Their material effects at that contact agree and
the lists of available calls still agree. A real later withdrawal
separates their *internal* continuations. -/
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def shiftedParents := more (variant false true)
def unlit : Site := ⟨twoOpen.here,{(K,W),(W,B),(T,W)},twoOpen.cuts,
  twoOpen.calls,twoOpen.later⟩
def repaired (useLinks : Bool) : Site :=
  {leftAfter true with
    parents := insert chooseU unlit.parents
    later := if useLinks then (retained true).later else (leftAfter true).later}
def laterBreak (useLinks : Bool) : Site :=
  ⟨(repaired useLinks).here.erase B,{(K,W),chooseU},{(T,X),(T,W)},
    insert (P,P) (repaired useLinks).calls,insert (P,true,W) (repaired useLinks).later⟩

theorem left_untouched :
    Withdrawal shiftedParents (T,X) ∧ Ties.act shiftedParents (T,X) = unlit ∧
    linkedStep shiftedParents (T,X) = unlit ∧
    sharing shiftedParents ∅ (T,X) = unlit ∧
    respond shiftedParents ∅ (T,X) = ∅ ∧
    Ready unlit chooseU ∧ Visible unlit chooseU ∧ U ∉ unlit.here := by
  simp only [scene_eq]; decide

/-- This is a supplied, unmarked contact. Both physical laws add U. -/
theorem outside_assistance :
    sharing unlit ∅ chooseU = repaired false ∧
    linkedStep unlit chooseU = repaired true ∧
    respond unlit ∅ chooseU = ∅ ∧
    (repaired false).here = (repaired true).here ∧
    (repaired false).parents = (repaired true).parents ∧
    (repaired false).cuts = (repaired true).cuts ∧
    (repaired false).calls = (repaired true).calls ∧
    U ∈ (repaired false).here ∧ U ∈ (repaired true).here ∧
    (M,true,P) ∉ (repaired false).later ∧ (M,true,P) ∈ (repaired true).later := by
  simp only [scene_eq]; decide

theorem another_loss (i : Bool) :
    Withdrawal (repaired i) (T,W) ∧
    kinPorts (repaired i) B = (if i then {(M,true,P)} else ∅) ∧
    linkedStep (repaired i) (T,W) = laterBreak i ∧
    sharing (repaired i) ∅ (T,W) = laterBreak i ∧
    respond (repaired i) ∅ (T,W) = (if i then {chooseD} else ∅) ∧
    B ∉ (laterBreak i).here ∧ Ready (laterBreak i) chooseD ∧
    Visible (laterBreak i) chooseD ∧ D ∉ (laterBreak i).here ∧ Y ∉ (laterBreak i).here := by
  cases i <;> simp only [Withdrawal,scene_eq] <;> decide

def comparison := past ++ another false true ++ [(T,X),chooseU,(T,W)]

theorem different_states :
    shareAfter root ∅ comparison = (laterBreak false,∅) ∧
    linkedAfter root ∅ comparison = (laterBreak true,{chooseD}) ∧
    (laterBreak true).here = (laterBreak false).here ∧
    (laterBreak true).calls = (laterBreak false).calls := by
  obtain ⟨a,b⟩ := (before_change false true).same
  change shareAfter root ∅ (past ++ another false true) = (shiftedParents,∅) at a
  change linkedAfter root ∅ (past ++ another false true) = (shiftedParents,∅) at b
  obtain ⟨_,_,x,y,u,_⟩ := left_untouched
  obtain ⟨j,k,z,_⟩ := outside_assistance
  obtain ⟨_,_,_,f,g,_⟩ := another_loss false
  obtain ⟨_,_,m,_,n,_⟩ := another_loss true
  rw [comparison,share_append,linked_append,a,b]
  simp only [shareAfter,linkedAfter,x,y,u,j,k,z,f,g,m,n,if_true,Bool.false_eq_true,if_false]
  exact ⟨trivial,trivial,rfl,rfl⟩

def afterD : Site := ⟨insert D (laterBreak true).here,insert chooseD (laterBreak true).parents,
    (laterBreak true).cuts,((laterBreak true).calls.erase chooseD) ∪ {(D,P),(D,A),(T,D),(D,K)},
    {(P,true,W)}⟩
def newMarks : Marks G := {(D,P),(D,A),(T,D),(D,K)}

theorem contact_at_last :
    linkedStep (laterBreak true) chooseD = afterD ∧
    respond (laterBreak true) {chooseD} chooseD = newMarks ∧
    Visible afterD (T,D) ∧ Lit afterD newMarks (T,D) ∧ D ∈ afterD.here ∧ Y ∉ afterD.here ∧
    D ∈ (linkedStep afterD (T,D)).here ∧ Y ∈ (linkedStep afterD (T,D)).here := by
  unfold Lit
  simp only [scene_eq]; decide

theorem material_difference :
    (∀ l, SharedRun (shareAfter root ∅ comparison).1 (shareAfter root ∅ comparison).2 l → l = []) ∧
    let s := linkedAfter root ∅ comparison
    let l := [chooseD,(T,D)]
    LinkedRun s.1 s.2 l ∧ D ∈ (linkedAfter s.1 s.2 l).1.here ∧ Y ∈ (linkedAfter s.1 s.2 l).1.here := by
  rw [different_states.1,different_states.2.1]
  constructor
  · rintro (_|⟨e,l⟩) h
    · rfl
    · exact (notMem_empty e h.1.2).elim
  · obtain ⟨x,y,_,g,_,_,u,v⟩ := contact_at_last
    simp only [linkedAfter,LinkedRun,x,y]
    exact ⟨⟨⟨(another_loss true).2.2.2.2.2.2.1,mem_singleton_self _⟩,g,trivial⟩,u,v⟩

end Composite.Possibility.Four.Echo.Linked.Crossing
