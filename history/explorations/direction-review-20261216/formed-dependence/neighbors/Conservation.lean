import Choices

open Finset Intrinsic
namespace Alternatives.Family
variable {α : Type*} [DecidableEq α] (F : Family α)

/-- The finite augmentation axiom. No basis or rank is assumed. -/
def Augments := ∀ ⦃s t : Finset α⦄, F.ok s → F.ok t → s.card < t.card →
  ∃ e ∈ t, F.Allows s e

def Same (s t : F.State) := ∀ e, F.Allows s.val e ↔ F.Allows t.val e
def Stable := ∀ ⦃s t : F.State⦄, F.system.Neighbor s t → F.Same s t

private theorem pass (aug : F.Augments) {s t : F.State} (h : F.system.Neighbor s t)
    {e : α} (free : F.Allows s.val e) : F.Allows t.val e := by
  have smaller : t.val.card < (insert e s.val).card := by
    rw [card_insert_of_notMem free.1, F.level h]; exact Nat.lt_succ_self _
  obtain ⟨b,hb,p⟩ := aug t.property free.2 smaller
  rcases mem_insert.mp hb with eq | old
  · exact eq ▸ p
  obtain ⟨k,x,y,_,_,g,f,bad⟩ := (F.edge _ _).mp h
  exfalso
  apply bad
  apply F.down _ p.2
  rw [g] at old
  rw [g,f]
  rw [f] at p
  have nb := p.1
  intro a ha
  simp only [mem_union,mem_insert] at ha old nb ⊢
  grind

theorem preserve (aug : F.Augments) : F.Stable :=
  fun _ _ h _ => ⟨F.pass aug h,F.pass aug h.symm⟩

/-- If b is blocked, it can replace *one* old element outside any compatible
target containing b. Descend until the first obstruction, then lift the
exchange across all previously removed elements using stability. -/
theorem release (st : F.Stable) {t : Finset α} (ht : F.ok t)
    {b : α} (bt : b ∈ t) (s : Finset α) (hs : F.ok s) (bs : b ∉ s)
    (blocked : ¬F.ok (insert b s)) :
    ∃ a ∈ s, a ∉ t ∧ F.ok (insert b (s.erase a)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have missing : ¬s ⊆ t := fun sub => blocked (F.down (insert_subset bt sub) ht)
    obtain ⟨a,ha,na⟩ := Finset.not_subset.mp missing
    by_cases free : F.ok (insert b (s.erase a))
    · exact ⟨a,ha,na,free⟩
    have small := F.down (erase_subset a s) hs
    have bsmall : b ∉ s.erase a := fun p => bs (mem_of_mem_erase p)
    obtain ⟨d,hd,nd,good⟩ :=
      ih _ (erase_ssubset ha) small bsmall free
    have ab : a ≠ b := fun eq => na (eq.symm ▸ bt)
    have da := (mem_erase.mp hd).1
    have k := insert_erase hd
    have h := F.replace (a := d) (b := b) (notMem_erase _ _)
      (fun e => bsmall (mem_of_mem_erase e))
      (by rwa [k]) good (by rwa [k])
    have avail : F.Allows (insert d ((s.erase a).erase d)) a := by
      rw [k]
      exact ⟨notMem_erase _ _, by rwa [insert_erase ha]⟩
    have carry : F.ok (insert a (insert b ((s.erase a).erase d))) :=
      ((st h a).mp avail).2
    refine ⟨d,mem_of_mem_erase hd,nd,?_⟩
    rwa [insert_comm,erase_right_comm,insert_erase (mem_erase.mpr ⟨da.symm,ha⟩)] at carry

/-- Walk length is defined without a prior distance function. -/
inductive Walk {S : Type*} (D : System S) : S → S → Nat → Prop
  | stop (s : S) : Walk D s s 0
  | next {s u t n} : D.Neighbor s u → Walk D u t n → Walk D s t (n+1)

theorem walk_laws (st : F.Stable) {s t : F.State} {n : Nat}
    (p : Walk F.system s t n) : F.Same s t ∧ s.val.card = t.val.card := by
  induction p with
  | stop => exact ⟨fun _ => Iff.rfl,rfl⟩
  | next h _ ih => exact ⟨fun e => (st h e).trans (ih.1 e),(F.level h).trans ih.2⟩

/-- If all the elements of t are blocked at s (including those already
present), one can exchange until t is included, in exactly the deficit. -/
theorem fill (st : F.Stable) (t : F.State) (s : F.State)
    (block : ∀ e ∈ t.val, ¬F.Allows s.val e) :
    ∃ u : F.State, Walk F.system s u (t.val \ s.val).card ∧ t.val ⊆ u.val := by
  by_cases sub : t.val ⊆ s.val
  · rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
    exact ⟨s,.stop _,sub⟩
  obtain ⟨b,bt,bs⟩ := Finset.not_subset.mp sub
  have n : ¬F.ok (insert b s.val) := fun h => block b bt ⟨bs,h⟩
  obtain ⟨a,ha,at',g⟩ := F.release st t.property bt s.val s.property bs n
  let v : F.State := ⟨_,g⟩
  have h : F.system.Neighbor s v := by
    apply (F.edge _ _).mpr
    refine ⟨s.val.erase a,a,b,notMem_erase _ _,fun e => bs (mem_of_mem_erase e),
      (insert_erase ha).symm,rfl,?_⟩
    intro bad
    exact n (F.down (insert_subset (mem_union_right _ (mem_insert_self b _)) subset_union_left) bad)
  have less : (t.val \ v.val).card + 1 = (t.val \ s.val).card := by
    change (t.val \ insert b (s.val.erase a)).card + 1 = _
    rw [sdiff_insert,show t.val \ s.val.erase a = t.val \ s.val by
      ext x; simp only [mem_sdiff,mem_erase]; grind]
    exact card_erase_add_one (mem_sdiff.mpr ⟨bt,bs⟩)
  obtain ⟨u,p,q⟩ := fill st t v (fun e k a' => block e k ((st h e).mpr a'))
  exact ⟨u, less ▸ (Walk.next h p),q⟩
termination_by (t.val \ s.val).card
decreasing_by exact Nat.lt_of_succ_le less.le

theorem criterion : F.Stable ↔ F.Augments := by
  refine ⟨?_, F.preserve⟩
  intro st s t hs ht lt
  by_contra nob
  obtain ⟨u,p,sub⟩ := F.fill st ⟨t,ht⟩ ⟨s,hs⟩
    (fun e k free => nob ⟨e,k,free⟩)
  exact lt.not_ge ((card_le_card sub).trans_eq (F.walk_laws st p).2.symm)

end Alternatives.Family
