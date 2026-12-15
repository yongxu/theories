import ThreeCommitments

/-! Extra time before handover can replace time afterwards. The
test for every inherited use is about which earlier paths have been
covered by the *new common material*, not how long a trace lasts. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t : State G} {z a b : G} {n : ℕ}

theorem firstCommon (sub : s ⊆ t) (out : z ∉ t)
    (cover : ∀ w, canMake s w → w ∈ t) (n : ℕ) : retainsUpTo s t (insert z t) n := by
  rw [relative sub out]
  rintro ⟨L,add,_,has,ind⟩
  cases L with
  | nil => exact out (sub has)
  | cons c L =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,grow⟩ := add
    rw [run,inserted on fresh] at ind
    exact fresh (ind (mem_inter.mpr ⟨cover _ (byThis on),(sizeOf grow).2 (mem_insert_self ..)⟩))

/-- With two attempts, only products capable of directly giving z
have to be covered. -/
theorem firstTwo (sub : s ⊆ t) (out : z ∉ t) (late : ¬ canMake s z)
    (cover : ∀ w, canMake s w → canMake (insert w s) z → w ∈ t) :
    retainsUpTo s t (insert z t) 2 := by
  rw [relative sub out]
  rintro ⟨L,add,short,has,ind⟩
  have old : z ∉ s := fun h => out (sub h)
  cases L with
  | nil => exact old has
  | cons c L =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,fresh,grow⟩ := add
    rw [run,inserted on fresh] at ind has
    have missing : z ∉ insert (x*y) s := by
      intro h
      exact late ((mem_insert.mp h).resolve_right old ▸ byThis on)
    have prod : canMake (insert (x*y) s) z := by
      by_contra no
      exact noFirst missing no (by simpa using short : L.length ≤ 1) has
    exact fresh (ind (mem_inter.mpr
      ⟨cover _ (byThis on) prod,(sizeOf grow).2 (mem_insert_self ..)⟩))

def roundOf (s : State G) : State G :=
  s ∪ ((s ×ˢ s).filter (fun pair => pair.1 * pair.2 ≠ pair.2 * pair.1)).image
    (fun pair => pair.1 * pair.2)

theorem inRound (s : State G) (x : G) : x ∈ roundOf s ↔ x ∈ s ∨ canMake s x := by
  unfold roundOf
  rw [mem_union]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,e⟩ := mem_image.mp h
    obtain ⟨m1,m2⟩ := mem_filter.mp m
    exact ⟨a,(mem_product.mp m1).1,b,(mem_product.mp m1).2,m2,e⟩
  rintro ⟨a,ma,b,mb,ne,h⟩
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,ne⟩,h⟩

theorem addable (s t : State G) (h : ∀ x ∈ t, x ∈ s ∨ canMake s x) :
    ∃ L, run s L = s ∪ t ∧ s.card + L.length = (s ∪ t).card := by
  induction t using Finset.induction_on with
  | empty => exact ⟨[],by simp [run],by simp⟩
  | @insert a t neg ih =>
    obtain ⟨L,e,k⟩ := ih (fun _ m => h _ (mem_insert_of_mem m))
    rw [union_insert]
    by_cases present : a ∈ s ∪ t
    · rw [insert_eq_of_mem present]; exact ⟨L,e,k⟩
    obtain ⟨x,hx,y,hy,act,prod⟩ := (h a (mem_insert_self ..)).resolve_left
      (fun h => present (mem_union.mpr (.inl h)))
    refine ⟨L ++ [(x,y)],?_,?_⟩
    · rw [Composite.append,e,run,run,inserted
        (enabledMore subset_union_left (show enabled s x y from ⟨hx,hy,act⟩))
        (fun h => present (prod ▸ h)),prod]
    rw [card_insert_of_notMem present,List.length_append,List.length_singleton,← add_assoc,k]

theorem buildRound (s : State G) :
    ∃ L, run s L = roundOf s ∧ s.card + L.length = (roundOf s).card := by
  have sub : s ⊆ roundOf s := subset_union_left
  obtain ⟨L,e,k⟩ := addable s (roundOf s) (fun x h => (inRound s x).mp h)
  rw [union_eq_right.mpr sub] at e k
  exact ⟨L,e,k⟩

theorem removes (present : a ∈ s) (made : canMake s a) :
    ∃ x y, step s x y = s.erase a := by
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := made
  exact ⟨x,y,by rw [step,if_pos (show enabled s x y from ⟨hx,hy,ne⟩),
    Composite.flip,if_pos present]⟩

/-- One use of z to remove a, one subsequent call to remove z,
or a miss followed by the direct removal of b. -/
theorem byMark (ma : a ∈ s) (mb : b ∈ s) (out : z ∉ s) (take : crosses s z a)
    (removeZ : canMake (s.erase a) z) (removeB : canMake s b) :
    choose s (insert z s) s a b 2 := by
  obtain ⟨x,y,on,side,e⟩ := take
  have off : ¬enabled s x y := by
    intro h
    exact side.elim (fun eq => out (eq ▸ h.1)) (fun eq => out (eq ▸ h.2.1))
  have neq : z ≠ a := fun eq => out (eq.symm ▸ ma)
  have first : step (insert z s) x y = insert z (s.erase a) := by
    rw [step,if_pos on,e,Composite.flip,if_pos (mem_insert_of_mem ma),erase_insert_of_ne neq]
  obtain ⟨j,k,next⟩ := removes mb removeB
  have more : canMake (insert z (s.erase a)) z := by
    obtain ⟨i,m,j,n,h,e⟩ := removeZ
    exact ⟨i,mem_insert_of_mem m,j,mem_insert_of_mem n,h,e⟩
  obtain ⟨l,r,drop⟩ := removes (mem_insert_self ..) more
  rw [erase_insert (fun h => out (erase_subset _ _ h))] at drop
  refine ⟨.ask x y (fixed [(l,r)]) (fixed [(j,k)]),?_,?_⟩
  · rw [finish,path,if_pos on,run,first];exact drop
  rw [finish,path,if_neg off,run,step,if_neg off];exact next


/-- If both removals are directly possible, the exact requirements
on a single residue are also sufficient for two-call forgetting. -/
theorem whenUseful (sa : a ∈ s) (sb : b ∈ s) (ne : a ≠ b)
    (removeA : canMake s a) (removeB : canMake s b)
    (out : z ∉ s) (way : connected (insert z s) s) :
    forgets (insert z s) s a b 2 ↔ usable s a z ∧ usable s b z := by
  constructor
  · intro done
    have pick := forcedCommon (mem_insert_of_mem sa) (mem_insert_of_mem sb) sa sb ne way done
    rw [inter_eq_right.mpr (subset_insert ..)] at pick
    exact ⟨necessaryRecord sa sb ne out pick.1,necessaryRecord sb sa ne.symm out pick.2⟩
  rintro ⟨x,y⟩
  exact comesOff sa sb ne ⟨byMark sa sb out x.active x.1 removeB,
    byMark sb sa out y.active y.1 removeA⟩

end JointDecision.Attempts.Futures
