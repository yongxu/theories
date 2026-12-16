import RestoringTheOthers

/-! Two products not available immediately. For both to be made
in three attempts, the same first product has to help. It is not
assumed that the two later productions are independent. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {a b x y z : G} {L : Script G}

def canMake (s : State G) (a : G) :=
  ∃ x ∈ s, ∃ y ∈ s, x*y ≠ y*x ∧ x*y = a

def nextBoth (s : State G) (a b c : G) :=
  canMake (insert c s) a ∧ canMake (insert a (insert c s)) b

def requiresFirst (s : State G) (a b z : G) :=
  ∀ x ∈ s, ∀ y ∈ s, x*y ≠ y*x →
    (nextBoth s a b (x*y) ∨ nextBoth s b a (x*y)) → x*y = z

instance (s : State G) (a : G) : Decidable (canMake s a) := by unfold canMake;infer_instance
instance (s : State G) (a b c : G) : Decidable (nextBoth s a b c) :=
  by unfold nextBoth;infer_instance
instance (s : State G) (a b z : G) : Decidable (requiresFirst s a b z) :=
  by unfold requiresFirst;infer_instance

omit [DecidableEq G] in
theorem byThis (on : enabled s x y) : canMake s (x*y) :=
  ⟨x,on.1,y,on.2.1,on.2.2,rfl⟩

theorem noFirst (out : a ∉ s) (no : ¬canMake s a)
    (short : L.length ≤ 1) (has : a ∈ run s L) : False := by
  match L with
  | [] => exact out has
  | [(x,y)] =>
    by_cases on : enabled s x y
    · by_cases hit : x*y = a
      · exact no (hit ▸ byThis on)
      exact out ((notChanged s (Ne.symm hit)).mp has)
    rw [run,run,step,if_neg on] at has
    exact out has
  | _::_::_ => simp at short

theorem lastTwo (ne : a ≠ b) (left : a ∉ s) (right : b ∉ s)
    (short : L.length ≤ 2) (add : adding s L) (ha : a ∈ run s L) (hb : b ∈ run s L) :
    (canMake s a ∧ canMake (insert a s) b) ∨ (canMake s b ∧ canMake (insert b s) a) := by
  have first := needed left ha
  have second := needed right hb
  match L with
  | [] => exact (left ha).elim
  | [c] =>
    simp [products] at first second
    exact (ne (first.trans second.symm)).elim
  | [(x,y),(u,v)] =>
    obtain ⟨on,_,later,_,_⟩ := add
    simp [products] at first second
    have one := byThis on
    have two := byThis later
    rcases first with h|h <;> rcases second with k|k
    · exact (ne (h.trans k.symm)).elim
    · exact .inl (by rw [h,k];exact ⟨one,two⟩)
    · exact .inr (by rw [h,k];exact ⟨one,two⟩)
    exact (ne (h.trans k.symm)).elim
  | _::_::_::_ => simp at short

theorem usesFirst (ne : a ≠ b) (left : a ∉ s) (right : b ∉ s)
    (noA : ¬canMake s a) (noB : ¬canMake s b) (only : requiresFirst s a b z)
    (time : L.length ≤ 3) (both : ({a,b} : State G) ⊆ run s L) :
    3 ≤ L.length ∧ z ∈ seen s L := by
  obtain ⟨M,grows,len,eq⟩ := harvest (Subset.refl s) L
  rw [union_eq_right.mpr (startSub ..)] at eq
  have aM : a ∈ run s M := by rw [eq];exact endSub _ _ (both (by simp))
  have bM : b ∈ run s M := by rw [eq];exact endSub _ _ (both (by simp))
  cases M with
  | nil => exact (left aM).elim
  | cons c F =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,new,tail⟩ := grows
    have nA : a ∉ insert (x*y) s :=
      fun h => noA (((mem_insert.mp h).resolve_right left).symm ▸ byThis on)
    have nB : b ∉ insert (x*y) s :=
      fun h => noB (((mem_insert.mp h).resolve_right right).symm ▸ byThis on)
    rw [run,inserted on new] at aM bM eq
    rw [List.length_cons] at len
    have h := lastTwo ne nA nB (L := F) (by omega) tail aM bM
    have pick := only x on.1 y on.2.1 on.2.2 h
    have bound : 2 ≤ F.length := by
      have back := eachNeedsACall ne aM bM nA nB (L := F.reverse) (rewind _ F)
      simpa using back
    rw [← eq,← pick]
    exact ⟨by omega,(sizeOf tail).2 (mem_insert_self ..)⟩

theorem conflict (ne : a ≠ b) (left : a ∉ s) (right : b ∉ s) (out : z ∉ s)
    (noA : ¬canMake s a) (noB : ¬canMake s b) (only : requiresFirst s a b z) :
    ¬common s z {a,b} 3 := by
  rintro h
  rcases forcedChoice out h with ⟨L,len,yes,absent⟩|⟨L,len,yes⟩
  · exact absent (usesFirst ne left right noA noB only len yes).2
  exact (Nat.not_le.mpr len) (usesFirst ne left right noA noB only len.le yes).1

end JointDecision.Attempts.Futures
