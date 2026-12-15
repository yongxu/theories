import NoFreeRecord

/-! What qualities must a residue have if either of two different
removals might be requested later? Test all possible extra items,
not just a proposed menu. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset JointDecision.Hidden.Delivery
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u : State G}
  {a b z : G} {n : ℕ}

def eitherChoice (s t u : State G) (a b : G) (n : ℕ) :=
  choose s t u a b n ∧ choose s t u b a n

theorem exchange : eitherChoice s t u a b n → eitherChoice s u t a b n := by
  rintro ⟨⟨tree,x,y⟩,⟨next,l,r⟩⟩
  exact ⟨⟨next,r,l⟩,⟨tree,y,x⟩⟩

/-- The residue must help withdraw the unwanted item and
must itself be removable when that item has already gone. -/
def usable (s : State G) (a z : G) :=
  canMake (s.erase a) z ∧ ∃ x ∈ s, x*z ≠ z*x ∧ (x*z = a ∨ z*x = a)

instance (s : State G) (a z : G) : Decidable (usable s a z) := by
  unfold usable
  infer_instance

theorem necessaryRecord (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b) (out : z ∉ s)
    (ok : choose s (insert z s) s a b 2) : usable s a z := by
  obtain ⟨tree,l,r⟩ := ok
  cases tree with
  | stop =>
    have e : b ∈ finish s 2 .stop := mb
    rw [r] at e
    exact (notMem_erase _ _ e).elim
  | ask x y yes no =>
    rw [finish,path,run] at l r
    have notA : z ∉ s.erase a := fun h => out (erase_subset _ _ h)
    have notB : z ∉ s.erase b := fun h => out (erase_subset _ _ h)
    obtain ⟨on,off,e⟩ := mustSeparate (x := x) (y := y) out mb ma (notMem_erase _ _) notA
      (notMem_erase _ _) (mem_erase.mpr ⟨ne,ma⟩) notB ⟨_,size _ 1 _,l⟩ ⟨_,size _ 1 _,r⟩
    constructor
    · have za : a ≠ z := fun h => out (h ▸ ma)
      have eq : step (insert z s) x y = insert z (s.erase a) := by
        rw [step,if_pos on,e,Composite.flip,if_pos (mem_insert_of_mem ma),erase_insert_of_ne za.symm]
      rw [eq] at l
      have rev := rewind (insert z (s.erase a)) (path (insert z (s.erase a)) 1
        (if enabled (insert z s) x y then yes else no))
      rw [l] at rev
      by_contra impossible
      exact noFirst notA impossible (L := (path (insert z (s.erase a)) 1
        (if enabled (insert z s) x y then yes else no)).reverse)
        (by rw [List.length_reverse];exact size ..)
        (by rw [rev];simp)
    obtain ⟨left,right,diff⟩ := on
    rcases mem_insert.mp left with rfl|memX
    · exact ⟨y,(mem_insert.mp right).resolve_left (fun h => diff (by rw [h])),diff.symm,.inr e⟩
    have zy := (mem_insert.mp right).resolve_right (fun r => off ⟨memX,r,diff⟩)
    subst y
    exact ⟨x,memX,diff,.inl e⟩

theorem eitherShape (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b) (lt : s ⊆ t) (rt : s ⊆ u)
    (ok : eitherChoice s t u a b 2) :
    ∃ z, z ∉ s ∧ canMake s z ∧ usable s a z ∧ usable s b z ∧
      ((t = s ∧ u = insert z s) ∨ (t = insert z s ∧ u = s)) := by
  obtain ⟨z,out,first,orient⟩ := oneMissing ma mb ne lt rt ok.1
  refine ⟨z,out,first,?_,?_,orient⟩
  · apply necessaryRecord ma mb ne out
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (exchange ok).1
    exact ok.1
  apply necessaryRecord mb ma ne.symm out
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (exchange ok).2
  exact ok.2


theorem usable.active (h : usable s a z) : crosses s z a := by
  obtain ⟨_,x,p,n,e|e⟩ := h
  · exact ⟨x,z,⟨mem_insert_of_mem p,mem_insert_self ..,n⟩,.inr rfl,e⟩
  exact ⟨z,x,⟨mem_insert_self ..,mem_insert_of_mem p,n.symm⟩,.inl rfl,e⟩

end JointDecision.Attempts.Futures
