import Emission

namespace Release
open Equiv Finset Matrix
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V] {s : Net I V}

def Once (s : Net I V) := ∀ i j, op s j (s i).1 = (s i).2 ↔ j = i

omit [DecidableEq I] [Fintype V] in
theorem Lists.once {s : Net (Return.Pairs.Cell V) V} (h : Lists s) : Once s := by
  intro i j
  constructor
  · intro moved
    have a : (s i).1 ∈ j.val := by
      rw [(h j).2,mem_insert,mem_singleton]
      by_contra! no
      rw [op,swap_apply_of_ne_of_ne no.1 no.2] at moved
      exact (h i).1 moved
    have b : (s i).2 ∈ j.val := by
      rw [← moved,(h j).2,mem_insert,mem_singleton]
      rw [(h j).2,mem_insert,mem_singleton] at a
      rcases a with a|a <;> simp [op,a]
    exact (Subtype.ext (eq_of_subset_of_card_le
      (show i.val ⊆ j.val by rw [(h i).2]; exact insert_subset a (singleton_subset_iff.mpr b))
      (j.property.trans i.property.symm).le)).symm
  · rintro rfl; simp [op]

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem others (all : AllPairs s) {u : V → ℝ} {i : I}
    (silent : ∀ j, j ≠ i → u (s j).1 + u (s j).2 = 0)
    {x y : V} (ne : x ≠ y)
    (diff : ¬Ends (s i) x y) : u x + u y = 0 := by
  obtain ⟨j,g⟩ := all x y ne
  have z := silent j (by rintro rfl; exact diff g)
  rcases g with e|e <;> rw [e] at z <;> dsimp at z <;> linarith

theorem blocked (v : Valid s) (all : AllPairs s) (size : 4 ≤ Fintype.card V) (i : I) :
    ¬Single (table s) i := by
  rintro ⟨u,h⟩
  have silent : ∀ j, j ≠ i → u (s j).1 + u (s j).2 = 0 := by
    intro j ne
    rw [← read s v,h,Pi.single_eq_of_ne ne]
  let a := (s i).1
  let b := (s i).2
  have n : a ≠ b := v i
  have big : 1 < (univ \ ({a,b} : Finset V)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair n]
    omega
  obtain ⟨x,m,y,p,xy⟩ := one_lt_card.mp big
  simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] at m p
  have not_x (z : V) : ¬Ends (s i) z x := by
    rintro (e|e)
    · exact m.2 (congrArg Prod.snd e.symm)
    · exact m.1 (congrArg Prod.fst e.symm)
  have not_y (z : V) : ¬Ends (s i) z y := by
    rintro (e|e)
    · exact p.2 (congrArg Prod.snd e.symm)
    · exact p.1 (congrArg Prod.fst e.symm)
  have ax := others all silent (Ne.symm m.1) (not_x a)
  have by' := others all silent (Ne.symm p.2) (not_y b)
  have between := others all silent xy (not_y x)
  have one : u a + u b = 1 := (read s v u i).symm.trans
    ((congrFun h i).trans (Pi.single_eq_same _ _))
  linarith

variable [Fintype I]

omit [DecidableEq I] in
theorem total {g : Perm V} {y : I → ℝ} (p : Pure s y g) (x : V) :
    ∑ i, y i = 1 := by
  have h : ∑ z, send s y x z = ∑ z, if g x = z then (1:ℝ) else 0 :=
    sum_congr rfl fun z _ => p x z
  unfold send at h
  rw [sum_comm] at h
  simpa using h

theorem forced {g : Perm V} {y : I → ℝ} (once : Once s) (p : Pure s y g) (x : V) :
    ∃ i, y = Pi.single i 1 := by
  have values (i : I) : y i = 0 ∨ y i = 1 := by
    have h := p (s i).1 (s i).2
    simp only [send,once i,sum_ite_eq',mem_univ,if_true] at h
    split at h
    · exact .inr h
    · exact .inl h
  have eq := total p x
  have pos : ∃ i, y i ≠ 0 := by
    by_contra! no
    simp [no] at eq
  obtain ⟨i,ne⟩ := pos
  have yes := (values i).resolve_left ne
  rw [← add_sum_erase _ _ (mem_univ i),yes] at eq
  have rest : ∑ j ∈ univ.erase i, y j = 0 := by linarith
  refine ⟨i,?_⟩
  funext j
  by_cases e : j = i
  · subst j; rwa [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e]
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => show 0 ≤ y k by
    rcases values k with h|h <;> simp [h])).mp rest j (mem_erase.mpr ⟨e,mem_univ _⟩)

/-- No exact permutation, even the identity, can be emitted from the
unmodified full table on four or more items. -/
theorem cannot_start (v : Valid s) (all : AllPairs s) (once : Once s)
    (size : 4 ≤ Fintype.card V) (n : Nat) (u : V → ℝ) (g : Perm V) :
    ¬Pure s (Return.update^[n] (table s) *ᵥ u) g := by
  intro p
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨i,h⟩ := forced once p x
  exact blocked v all size i (original_only _ n _ ⟨u,h⟩)

end
end Release
