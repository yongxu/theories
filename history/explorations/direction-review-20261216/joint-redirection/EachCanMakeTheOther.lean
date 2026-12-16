import TwoPossibleStocks

/-! If a different item survives on EACH side, there may be no
loss at any deadline. A contact using the other surviving item
can fill the gap on exactly the side where the product is absent. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
  {s t goal : State G} {x y z w : G} {n : ℕ} {L : Script G}

def crosses (s : State G) (w z : G) :=
  ∃ x y, enabled (insert w s) x y ∧ (x = w ∨ y = w) ∧ x*y = z

theorem crosses.need (nZ : z ∉ s) (ne : z ≠ w)
    (h : serves (insert z s) (insert w s) {z} 1) : crosses s w z := by
  obtain ⟨tree,a,b⟩ := h
  have absent : z ∉ insert w s := by simp [ne,nZ]
  have l := a (mem_singleton_self _)
  have r := b (mem_singleton_self _)
  cases tree with
  | stop => exact (absent r).elim
  | ask x y yes no =>
    simp only [finish,path,run] at l r
    have on : enabled (insert w s) x y := by
      by_contra off
      rw [step,if_neg off] at r
      exact absent r
    have hit : x*y = z := by
      by_contra diff
      exact absent ((notChanged _ (Ne.symm diff)).mp r)
    refine ⟨x,y,on,?_,hit⟩
    by_contra! other
    have both := enabledMore (subset_insert z s)
      (show enabled s x y from ⟨(mem_insert.mp on.1).resolve_left other.1,
        (mem_insert.mp on.2.1).resolve_left other.2,on.2.2⟩)
    rw [step,if_pos both,hit,target] at l
    exact l (mem_insert_self ..)

/-- Only the first response, if any, can affect the remaining calls. -/
inductive Single : Plan G → Prop
  | fixedOnly (L : Script G) : Single (fixed L)
  | fork (x y : G) (a b : Script G) : Single (.ask x y (fixed a) (fixed b))

def once (s t goal : State G) (n : ℕ) :=
  ∃ tree : Plan G, Single tree ∧ goal ⊆ finish s n tree ∧ goal ⊆ finish t n tree

theorem once.flip (h : once s t goal n) : once t s goal n :=
  let ⟨tree,one,l,r⟩ := h
  ⟨tree,one,r,l⟩

theorem replaceOne (nZ : z ∉ s) (nW : w ∉ s) (ne : z ≠ w)
    (h : crosses s w z) (rest : within (insert z s) goal n) :
    once (insert z s) (insert w s) goal (n+1) := by
  obtain ⟨x,y,on,p,rfl⟩ := h
  have off : ¬enabled (insert (x*y) s) x y := by
    intro e
    have no : w ∉ insert (x*y) s := by simp [nW,ne.symm]
    rcases p with rfl|rfl
    · exact no e.1
    exact no e.2.1
  have eq : step (insert w s) x y = insert (x*y) (insert w s) :=
    inserted on (by simp [nZ,ne])
  have sub : insert (x*y) s ⊆ step (insert w s) x y := by
    rw [eq]
    exact insert_subset_insert _ (subset_insert ..)
  obtain ⟨B,b,ready⟩ := more sub rest
  obtain ⟨A,a,left⟩ := rest
  refine ⟨.ask x y (fixed B) (fixed A),.fork ..,?_,?_⟩
  · rw [finish,path,if_neg off,fixedPath _ _ _ a,run,step,if_neg off]
    exact left
  rw [finish,path,if_pos on,fixedPath _ _ _ b,run]
  exact ready

theorem saveFirst (out : z ∉ s) (add : adding s L) (used : z ∈ run s L) :
    ∃ R, R.length + 1 = L.length ∧ run (insert z s) R = run s L := by
  obtain ⟨A,good,_,eq⟩ := harvest (subset_insert z s) L
  have l := (sizeOf add).1
  have r := (sizeOf good).1
  rw [card_insert_of_notMem out] at r
  have base := (sizeOf add).2
  have all : seen s L = run s L := by
    have h := changes s L
    exact eq_of_subset_of_card_le (endSub ..) (by omega) |>.symm
  rw [all,union_eq_right.mpr (insert_subset used base)] at eq
  rw [eq] at r
  exact ⟨A,by omega,eq⟩

theorem maintain (nZ : z ∉ s) (nW : w ∉ s) (ne : z ≠ w)
    (wz : crosses s w z) (zw : crosses s z w) (add : adding s L) (bound : L.length ≤ n)
    (haveGoal : goal ⊆ run s L) : once (insert z s) (insert w s) goal n := by
  by_cases hz : z ∈ run s L
  · obtain ⟨A,k,e⟩ := saveFirst nZ add hz
    cases n with
    | zero => omega
    | succ n => exact replaceOne nZ nW ne wz ⟨A,by omega,by rw [e];exact haveGoal⟩
  by_cases hw : w ∈ run s L
  · obtain ⟨A,k,e⟩ := saveFirst nW add hw
    cases n with
    | zero => omega
    | succ n => exact (replaceOne nW nZ ne.symm zw ⟨A,by omega,by rw [e];exact haveGoal⟩).flip
  refine ⟨fixed L,.fixedOnly L,?_,?_⟩
  · rw [finish,fixedPath _ _ _ bound,unchanged add hz]
    exact haveGoal.trans (subset_insert ..)
  rw [finish,fixedPath _ _ _ bound,unchanged add hw]
  exact haveGoal.trans (subset_insert ..)

/-- To retain an old guarantee, the new items need not themselves
have been individually obtainable in one attempt. -/
theorem onFirst (nZ : z ∉ s) (nW : w ∉ s) (ne : z ≠ w)
    (wz : crosses s w z) (zw : crosses s z w) (ok : within s goal n) :
    once (insert z s) (insert w s) goal n := by
  obtain ⟨L,k,g⟩ := ok
  obtain ⟨M,add,b,eq⟩ := harvest (Subset.refl s) L
  have finishM : goal ⊆ run s M := by rw [eq];exact (g.trans (endSub ..)).trans subset_union_right
  exact maintain nZ nW ne wz zw add (b.trans k) finishM

/-- Two one-step tests decide equality for every future positive
goal and every deadline. Both possible deliveries must extend the
common base by an item that the base itself can make in one call. -/
theorem allDeadlines (nZ : z ∉ s) (nW : w ∉ s) (ne : z ≠ w)
    (canZ : canMake s z) (canW : canMake s w) :
    (∀ goal n, serves (insert z s) (insert w s) goal n ↔ within s goal n) ↔
    crosses s w z ∧ crosses s z w := by
  constructor
  · intro h
    refine ⟨crosses.need nZ ne ((h {z} 1).mpr ?_),
      crosses.need nW ne.symm (servesComm.mp ((h {w} 1).mpr ?_))⟩
    · obtain ⟨L,b,a⟩ := inOne canZ
      exact ⟨L,b,singleton_subset_iff.mpr (a (mem_insert_self ..))⟩
    obtain ⟨L,b,a⟩ := inOne canW
    exact ⟨L,b,singleton_subset_iff.mpr (a (mem_insert_self ..))⟩
  rintro ⟨wz,zw⟩ goal n
  have both : insert z s ∩ insert w s ⊆ s := by
    intro x h
    obtain ⟨l,r⟩ := mem_inter.mp h
    rcases mem_insert.mp l with rfl|a
    · exact (mem_insert.mp r).resolve_left ne
    exact a
  refine ⟨noHeadStart both (inOne canZ) (inOne canW),?_⟩
  intro can
  obtain ⟨tree,_,left,right⟩ := onFirst nZ nW ne wz zw can
  exact ⟨tree,left,right⟩

end JointDecision.Attempts.Futures
