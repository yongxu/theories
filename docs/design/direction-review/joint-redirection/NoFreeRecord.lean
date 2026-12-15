import EachCanMakeTheOther

/-! No bound is imposed on how much the delivery may leave, or
how it got there. The two-call requirement alone forces one plain
delivery and one delivery with an extra one-step product. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset JointDecision.Hidden.Delivery
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u : State G} {a b z : G}
    {n : ℕ} {tree : Plan G}

/-- Select a different single removal for each of the two origins. -/
def choose (s t u : State G) (a b : G) (n : ℕ) :=
  ∃ tree, finish t n tree = s.erase a ∧ finish u n tree = s.erase b

theorem shape (sub : s ⊆ t) (here : a ∈ s) (ok : finish t 2 tree = s.erase a) :
    t = s ∨ ∃ z, z ∉ s ∧ t = insert z s ∧ canMake s z := by
  by_cases other : t ⊆ s
  · exact .inl (Subset.antisymm other sub)
  obtain ⟨z,mem,out⟩ := not_subset.mp other
  have sizeT := changes t (path t 2 tree)
  change 2 * _ ≤ _ + _ + (finish t 2 tree).card at sizeT
  rw [ok,card_erase_of_mem here] at sizeT
  have l := card_le_card (startSub t (path t 2 tree))
  have n := size t 2 tree
  have positive := card_pos.mpr ⟨a,here⟩
  have e : t = insert z s := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mem sub)
    rw [card_insert_of_notMem out]
    omega
  refine .inr ⟨z,out,e,?_⟩
  subst t
  have yes : ∃ k, within s {z} k := by
    have back : run (s.erase a) (path (insert z s) 2 tree).reverse = insert z s := by
      rw [← ok,finish,rewind]
    exact ⟨_,more (erase_subset ..) ⟨_,le_rfl,by rw [back];simp⟩⟩
  classical
  have h : FirstAt s z (Nat.find yes) :=
    ⟨Nat.find_spec yes,fun _ h => Nat.find_min' yes h⟩
  have pay := h.bill out (erase_subset ..) ok
  rw [card_erase_of_mem here] at pay
  obtain ⟨L,len,can⟩ := h.can
  by_contra no
  exact noFirst out no (L := L) (by omega) (can (mem_singleton_self _))

theorem twoExtra (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    {w : G} (out : z ∉ s) (away : w ∉ s)
    (l : finish (insert z s) 2 tree = s.erase a)
    (r : finish (insert w s) 2 tree = s.erase b) : False := by
  have zw : z ≠ w := by
    rintro rfl
    have same := l.symm.trans r
    have m : a ∈ s.erase b := mem_erase.mpr ⟨ne,ma⟩
    rw [← same] at m
    exact notMem_erase _ _ m
  cases tree with
  | stop =>
    have m : a ∈ finish (insert z s) 2 .stop := mem_insert_of_mem ma
    rw [l] at m
    exact notMem_erase _ _ m
  | ask x y yes no =>
    rw [finish,path,run] at l r
    have d := (mustTouch (x := x) (y := y) (l := s.erase a)
      ⟨_,size _ 1 _,l⟩ out ma (notMem_erase _ _) (fun h => out (erase_subset _ _ h))).2
    have e := (mustTouch (x := x) (y := y) (l := s.erase b)
      ⟨_,size _ 1 _,r⟩ away mb (notMem_erase _ _) (fun h => away (erase_subset _ _ h))).2
    rcases d with d|d <;> rcases e with e|e
    · exact zw (d.symm.trans e)
    · exact out (by rw [d.symm.trans e];exact mb)
    · exact away (by rw [e.symm.trans d];exact ma)
    exact ne (d.symm.trans e)

theorem oneMissing (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    (lt : s ⊆ t) (rt : s ⊆ u) (yes : choose s t u a b 2) :
    ∃ z, z ∉ s ∧ canMake s z ∧
      ((t = s ∧ u = insert z s) ∨ (t = insert z s ∧ u = s)) := by
  obtain ⟨tree,l,r⟩ := yes
  rcases shape lt ma l with rfl|⟨z,out,rfl,c⟩
  · rcases shape rt mb r with rfl|⟨z,out,rfl,c⟩
    · have m : a ∈ u.erase b := mem_erase.mpr ⟨ne,ma⟩
      rw [r.symm,l] at m
      exact (notMem_erase _ _ m).elim
    exact ⟨z,out,c,.inl ⟨rfl,rfl⟩⟩
  rcases shape rt mb r with rfl|⟨w,away,rfl,_⟩
  · exact ⟨z,out,c,.inr ⟨rfl,rfl⟩⟩
  exact (twoExtra ma mb ne out away l r).elim

theorem lostOne (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    (lt : s ⊆ t) (rt : s ⊆ u) (yes : choose s t u a b 2) :
    ∃ g : G, within s {g} 1 ∧ ¬serves t u {g} 1 := by
  obtain ⟨g,out,casesG,poss⟩ := oneMissing ma mb ne lt rt yes
  obtain ⟨L,len,yes⟩ := inOne casesG
  have can : within s {g} 1 := ⟨L,len,singleton_subset_iff.mpr (yes (mem_insert_self ..))⟩
  refine ⟨g,can,?_⟩
  intro success
  have h : common s g {g} 1 := by
    rcases poss with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact success
    exact servesComm.mp success
  rcases forcedChoice out h with ⟨R,_,e,absent⟩|⟨R,time,e⟩
  · exact absent (endSub _ _ (e (mem_singleton_self _)))
  have emp : R = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst R
  exact out (e (mem_singleton_self _))


theorem preservesBase (keep : ∀ goal n, within s goal n → serves t u goal n) :
    s ⊆ t ∧ s ⊆ u := by
  obtain ⟨tree,a,b⟩ := keep s 0 ⟨[],le_rfl,Subset.rfl⟩
  exact ⟨a,b⟩

/-- The horizon zero is part of the question. No restriction on
possible deliveries is needed in this statement. -/
theorem price (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    (keep : ∀ goal n, within s goal n → serves t u goal n) :
    ¬choose s t u a b 2 := by
  intro ok
  obtain ⟨left,right⟩ := preservesBase keep
  obtain ⟨g,can,no⟩ := lostOne ma mb ne left right ok
  exact no (keep {g} 1 can)

end JointDecision.Attempts.Futures
