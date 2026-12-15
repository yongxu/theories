import RelativeToWhat

/-! First consequences of two-call forgetting after at most three
attempts to prepare the deliveries. The common part may change.
The argument needs no list of permitted or forbidden products. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t u : State G}
    {a b z : G} {n : ℕ} {tree : Plan G}

theorem retainsUpTo.ends (all : retainsUpTo s t u n) : s ⊆ t ∧ s ⊆ u := by
  obtain ⟨tree,x,y⟩ := all s 0 (Nat.zero_le _) (stay ..)
  exact ⟨x,y⟩

theorem retainsUpTo.symm (h : retainsUpTo s t u n) : retainsUpTo s u t n :=
  fun goal m b yes => servesComm.mp (h goal m b yes)

theorem retainsUpTo.le {m : ℕ} (h : retainsUpTo s t u n) (e : m ≤ n) :
    retainsUpTo s t u m := fun goal k b => h goal k (b.trans e)

theorem neverInOne (sub : s ⊆ t) (out : z ∉ t) :
    retainsUpTo s t (insert z t) 1 ↔ ¬ canMake s z := by
  rw [relative sub out]
  have no : z ∉ s := fun h => out (sub h)
  constructor
  · rintro held ⟨x,hx,y,hy,on,rfl⟩
    apply held
    refine ⟨[(x,y)],⟨⟨hx,hy,on⟩,no,trivial⟩,le_rfl,?_,?_⟩
    · rw [run,run,inserted ⟨hx,hy,on⟩ no];exact mem_insert_self ..
    rw [run,run,inserted ⟨hx,hy,on⟩ no]
    intro w h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact (mem_insert.mp b).resolve_left (fun e => out (e ▸ a))
  rintro notOne ⟨L,_,time,has,_⟩
  exact noFirst no notOne time has

/-- The larger delivery contains the common part and z. Because one
partner was missing initially, at most one new item is common.
If it is present, even the smaller delivery has no budget left for
creating and destroying another temporary item. -/
theorem plusOne (here : a ∈ s) (sub : s ⊆ t) (out : z ∉ t)
    (larger : ∃ b ∈ s, ∃ q, finish (s.erase b) 3 q = insert z t)
    (done : finish (s.erase a) 3 tree = t) :
    t = s ∨ ∃ w, w ∉ s ∧ t = insert w s ∧ canMake s w := by
  obtain ⟨b,hb,q,endEq⟩ := larger
  have bound := changes (s.erase b) (path (s.erase b) 3 q)
  have covers := card_le_card (endSub (s.erase b) (path (s.erase b) 3 q))
  unfold finish at done endEq
  rw [endEq,card_insert_of_notMem out,card_erase_of_mem hb] at bound
  rw [endEq,card_insert_of_notMem out] at covers
  have calls := size (s.erase b) 3 q
  have pos := card_pos.mpr ⟨_,hb⟩
  have upper : t.card ≤ s.card+1 := by omega
  by_cases same : t ⊆ s
  · exact .inl (Subset.antisymm same sub)
  obtain ⟨w,hw,miss⟩ := not_subset.mp same
  have eq : t = insert w s := by
    apply Eq.symm (eq_of_subset_of_card_le (insert_subset hw sub) ?_)
    rw [card_insert_of_notMem miss]
    exact upper
  refine .inr ⟨w,miss,eq,?_⟩
  have bill := changes (s.erase a) (path (s.erase a) 3 tree)
  rw [done,card_erase_of_mem here] at bill
  have limit := size (s.erase a) 3 tree
  obtain ⟨R,h,_,e⟩ := harvest (erase_subset a s) (path (s.erase a) 3 tree)
  have contained := endSub (s.erase a) (path (s.erase a) 3 tree)
  rw [done] at contained
  rw [union_eq_right.mpr (sub.trans contained)] at e
  have count := (sizeOf h).1
  rw [e] at count
  by_contra no
  exact noFirst miss no (L := R) (by omega) (by rw [e];exact contained hw)

def prepared (s t u : State G) (a b : G) (n : ℕ) :=
  ∃ tree, finish (s.erase a) n tree = t ∧ finish (s.erase b) n tree = u

/-- On the original material one-step possibilities are all
preserved. Consequently one of the new common items is necessary,
and the item that differs was not originally a one-call product. -/
theorem afterOne (sa : a ∈ s) (sb : b ∈ s) (ne : a ≠ b)
    (way : connected t u) (p : prepared s t u a b 3)
    (keep : retainsUpTo s t u 1) (act : forgets t u a b 2) :
    ∃ w z, let C := insert w s
      w ∉ s ∧ canMake s w ∧ z ∉ C ∧ ¬canMake s z ∧ canMake C z ∧
      usable C a z ∧ usable C b z ∧
      ((t = C ∧ u = insert z C) ∨ (t = insert z C ∧ u = C)) := by
  obtain ⟨lt,rt⟩ := keep.ends
  have sub := subset_inter lt rt
  have ends := forcedCommon (lt sa) (lt sb) (rt sa) (rt sb) ne way act
  obtain ⟨z,out,made,canA,canB,side⟩ :=
    eitherShape (sub sa) (sub sb) ne inter_subset_left inter_subset_right ends
  obtain ⟨tree,x,y⟩ := p
  have no : ¬canMake s z := by
    apply (neverInOne sub out).mp
    rcases side with ⟨tx,uy⟩|⟨tx,uy⟩
    · exact (congrArg₂ (fun i j => retainsUpTo s i j 1) tx uy).mp keep
    exact (congrArg₂ (fun i j => retainsUpTo s j i 1) tx uy).mp keep.symm
  have size : t ∩ u = s ∨ ∃ w, w ∉ s ∧ t ∩ u = insert w s ∧ canMake s w := by
    rcases side with ⟨tx,uy⟩|⟨tx,uy⟩
    · exact plusOne sa sub out ⟨b,sb,tree,y.trans uy⟩ (x.trans tx)
    exact plusOne sb sub out ⟨a,sa,tree,x.trans tx⟩ (y.trans uy)
  rcases size with equal|⟨w,miss,base,one⟩
  · exact (no (equal ▸ made)).elim
  refine ⟨w,z,?_⟩
  dsimp only
  rw [← base]
  exact ⟨miss,one,out,no,made,canA,canB,side⟩

end JointDecision.Attempts.Futures
