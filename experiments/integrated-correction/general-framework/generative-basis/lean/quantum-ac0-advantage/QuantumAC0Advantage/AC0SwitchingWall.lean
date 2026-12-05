import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# WKST1 Module 3: The Classical `AC^0` Switching Wall (`AC0SwitchingWall`)

**Phase-1 status: pure text, not yet compiled (no Lean run has touched this file).**

A standalone classical circuit module: no quantum import, no complex numbers, no game. It holds the
deterministic half of Håstad's route to `Parity ∉ AC^0`, the half that is reused by the `WKST`
separation (`QNC^0 ⊄ AC^0`) after a random restriction has collapsed an `AC^0` circuit.

Håstad's argument has two halves:
* **(probabilistic) the switching lemma:** under a random restriction keeping each variable alive
  with probability `p`, a width-`w` DNF fails to collapse to a decision tree of depth `≤ t` with
  probability at most `(5 p w)^t`; iterated over the `d` layers of a size-`s` depth-`d` circuit,
  some restriction leaves `n / O(log s)^(d-1)` variables alive while every output agrees with a
  shallow decision tree (`CollapsesTo`);
* **(deterministic) the wall:** parity does not collapse on any restriction.

This module proves the deterministic half and the collapse-output interface:

1. **Full sensitivity (`xorParity_flipAt`):** flipping any coordinate flips parity.
2. **Decision trees (`DTree`):** evaluation depends only on the queried variables
   (`DTree.eval_congr`), and a depth-`t` tree queries fewer than `2^t` variables
   (`DTree.card_vars_lt`), so a collapsed output is local with locality `< 2^t`.
3. **Sensitivity depth wall (`DTree.depth_ge_of_sensitive`):** a tree that agrees on a subcube with
   a function sensitive in every alive coordinate has depth at least the number of alive variables.
   Instance: **parity needs full depth on every restriction (`parity_dtree_depth_ge`)**, hence
   **parity never collapses below the alive count (`parity_not_collapses`)**.
4. **Switching output form (`DTree.toDNF_eval`, `DTree.toDNF_width`, `DTree.toDNF_neg_eval`):** a
   depth-`t` tree is a width-`t` DNF, and its negation is a width-`t` DNF of the complement (the CNF
   side, De Morgan dual); this is why a collapsed layer merges into the layer above.
5. **Width wall (`parity_dnf_term_covers`, `parity_dnf_width_ge`, `parity_dnf_wide_term`):** every
   term of a DNF that computes parity on a subcube and fires there mentions every alive variable,
   so some term has width at least the alive count.

What is not proved here (Rule 2): the switching lemma itself (the probability bound
`(5 p w)^t` and its iteration over circuit layers), any `AC^0` size lower bound such as
`exp (Ω (n^(1/(d-1))))` for parity, the definition of `AC^0` circuit families, and any statement
about quantum circuits. The lab `experiments/quantum-ac0-lab/` measures the switching tail on
random DNFs and checks items 1–5 exhaustively on small cases; that is evidence, not proof.
-/

namespace QuantumAC0Advantage

open Finset

universe u

/-! ## 1. Parity, flips and subcubes -/

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parity of a Boolean vector: whether the number of `true` coordinates is odd. -/
def xorParity (x : V → Bool) : Bool :=
  decide (Odd (univ.filter fun i => x i = true).card)

/-- Flip coordinate `i`. -/
def flipAt (x : V → Bool) (i : V) : V → Bool :=
  Function.update x i (!x i)

/-- Subcube of a restriction: the assignments agreeing with `z` outside the alive set `A`. -/
def subcube (A : Finset V) (z : V → Bool) : Finset (V → Bool) :=
  univ.filter fun x => ∀ i, i ∉ A → x i = z i

theorem mem_subcube {A : Finset V} {z x : V → Bool} :
    x ∈ subcube A z ↔ ∀ i, i ∉ A → x i = z i := by
  simp [subcube]

theorem self_mem_subcube (A : Finset V) (z : V → Bool) : z ∈ subcube A z :=
  mem_subcube.mpr fun _ _ => rfl

theorem flipAt_mem_subcube {A : Finset V} {z x : V → Bool} (hx : x ∈ subcube A z) {i : V}
    (hi : i ∈ A) : flipAt x i ∈ subcube A z := by
  refine mem_subcube.mpr fun j hj => ?_
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  rw [flipAt, Function.update_of_ne hji]
  exact mem_subcube.mp hx j hj

/-- The `true`-count moves by exactly one under a flip. -/
theorem card_true_flipAt (x : V → Bool) (i : V) :
    (if x i = true then
        (univ.filter fun j => flipAt x i j = true).card + 1 = (univ.filter fun j => x j = true).card
      else
        (univ.filter fun j => flipAt x i j = true).card = (univ.filter fun j => x j = true).card + 1) := by
  by_cases hxi : x i = true
  · rw [if_pos hxi]
    have hset : (univ.filter fun j => flipAt x i j = true) = (univ.filter fun j => x j = true).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [flipAt, hxi]
      · simp [flipAt, hj]
    rw [hset]
    exact Finset.card_erase_add_one (by simp [hxi])
  · rw [if_neg hxi]
    have hset : (univ.filter fun j => flipAt x i j = true) = insert i (univ.filter fun j => x j = true) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [flipAt, hxi]
      · simp [flipAt, hj]
    rw [hset]
    exact Finset.card_insert_of_notMem (by simp [hxi])

/-- **Full sensitivity (`xorParity_flipAt`):** flipping any coordinate flips parity. -/
theorem xorParity_flipAt (x : V → Bool) (i : V) : xorParity (flipAt x i) = !xorParity x := by
  have h := card_true_flipAt x i
  unfold xorParity
  by_cases hxi : x i = true
  · rw [if_pos hxi] at h
    rw [← h]
    by_cases ho : Odd (univ.filter fun j => flipAt x i j = true).card <;>
      simp [ho, Nat.odd_add_one]
  · rw [if_neg hxi] at h
    rw [h]
    by_cases ho : Odd (univ.filter fun j => x j = true).card <;>
      simp [ho, Nat.odd_add_one]

end Parity

/-! ## 2. Decision trees -/

/-- A Boolean decision tree over variables `V`: a leaf answers, a node queries `v` and continues in
`t₀` on `false` and in `t₁` on `true`. -/
inductive DTree (V : Type u) : Type u
  | leaf (b : Bool) : DTree V
  | node (v : V) (t₀ t₁ : DTree V) : DTree V

section Trees

variable {V : Type u} [DecidableEq V]

/-- Evaluation of a decision tree. -/
def DTree.eval : DTree V → (V → Bool) → Bool
  | .leaf b, _ => b
  | .node v t₀ t₁, x => cond (x v) (t₁.eval x) (t₀.eval x)

/-- Depth: the longest query path. -/
def DTree.depth : DTree V → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The variables a tree may query. -/
def DTree.vars : DTree V → Finset V
  | .leaf _ => ∅
  | .node v t₀ t₁ => insert v (t₀.vars ∪ t₁.vars)

/-- Negation: swap every leaf. -/
def DTree.neg : DTree V → DTree V
  | .leaf b => .leaf (!b)
  | .node v t₀ t₁ => .node v t₀.neg t₁.neg

/-- **Locality of a tree (`DTree.eval_congr`):** two inputs agreeing on the queried variables get
the same value. -/
theorem DTree.eval_congr :
    ∀ (T : DTree V) (x x' : V → Bool), (∀ i ∈ T.vars, x i = x' i) → T.eval x = T.eval x'
  | .leaf _, _, _, _ => rfl
  | .node v t₀ t₁, x, x', h => by
    have hv : x v = x' v := h v (Finset.mem_insert_self _ _)
    have h₀ := DTree.eval_congr t₀ x x' fun i hi =>
      h i (Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
    have h₁ := DTree.eval_congr t₁ x x' fun i hi =>
      h i (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
    simp only [DTree.eval, hv, h₀, h₁]

/-- **Query count (`DTree.card_vars_lt`):** a depth-`t` tree queries fewer than `2^t` variables. -/
theorem DTree.card_vars_lt : ∀ T : DTree V, T.vars.card + 1 ≤ 2 ^ T.depth
  | .leaf _ => by simp [DTree.vars, DTree.depth]
  | .node v t₀ t₁ => by
    have h₀ := DTree.card_vars_lt t₀
    have h₁ := DTree.card_vars_lt t₁
    have hp₀ : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hp₁ : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hc : (insert v (t₀.vars ∪ t₁.vars)).card ≤ t₀.vars.card + t₁.vars.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _))
    simp only [DTree.vars, DTree.depth, pow_succ]
    generalize 2 ^ max t₀.depth t₁.depth = P at hp₀ hp₁ ⊢
    omega

omit [DecidableEq V] in
theorem DTree.neg_eval : ∀ (T : DTree V) (x : V → Bool), T.neg.eval x = !T.eval x
  | .leaf _, _ => rfl
  | .node v t₀ t₁, x => by
    simp only [DTree.neg, DTree.eval, DTree.neg_eval t₀ x, DTree.neg_eval t₁ x]
    cases x v <;> rfl

omit [DecidableEq V] in
theorem DTree.neg_depth : ∀ T : DTree V, T.neg.depth = T.depth
  | .leaf _ => rfl
  | .node _ t₀ t₁ => by simp only [DTree.neg, DTree.depth, DTree.neg_depth t₀, DTree.neg_depth t₁]

end Trees

/-! ## 3. The sensitivity depth wall and parity -/

section Wall

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Sensitivity depth wall (`DTree.depth_ge_of_sensitive`):** if `T` agrees with `f` on the
subcube `A z`, and flipping any alive coordinate flips `f` there, then `|A| ≤ depth T`. -/
theorem DTree.depth_ge_of_sensitive (f : (V → Bool) → Bool) :
    ∀ (T : DTree V) (A : Finset V) (z : V → Bool),
      (∀ x ∈ subcube A z, T.eval x = f x) →
      (∀ x ∈ subcube A z, ∀ i ∈ A, f (flipAt x i) = !f x) →
      A.card ≤ T.depth
  | .leaf b, A, z, hT, hf => by
    rcases A.eq_empty_or_nonempty with hA | ⟨i, hi⟩
    · simp [hA]
    · exfalso
      have hz := self_mem_subcube A z
      have h1 := hT z hz
      have h2 := hT _ (flipAt_mem_subcube hz hi)
      have h3 := hf z hz i hi
      simp only [DTree.eval] at h1 h2
      rw [← h2, ← h1] at h3
      cases b <;> simp at h3
  | .node v t₀ t₁, A, z, hT, hf => by
    have hl := le_max_left t₀.depth t₁.depth
    have hr := le_max_right t₀.depth t₁.depth
    simp only [DTree.depth]
    by_cases hv : v ∈ A
    · -- follow the `false` branch on the subcube with `v` fixed to `false`
      have hsub : ∀ x ∈ subcube (A.erase v) (Function.update z v false),
          x ∈ subcube A z ∧ x v = false := by
        intro x hx
        have hx' := mem_subcube.mp hx
        refine ⟨mem_subcube.mpr fun j hj => ?_, ?_⟩
        · have hjv : j ≠ v := fun h => hj (h ▸ hv)
          rw [hx' j fun h => hj (Finset.mem_of_mem_erase h), Function.update_of_ne hjv]
        · rw [hx' v (Finset.notMem_erase v A), Function.update_self]
      have ih := DTree.depth_ge_of_sensitive f t₀ (A.erase v) (Function.update z v false)
        (fun x hx => by
          obtain ⟨hxA, hxv⟩ := hsub x hx
          have h := hT x hxA
          simp only [DTree.eval, hxv, cond_false] at h
          exact h)
        (fun x hx i hi => hf x (hsub x hx).1 i (Finset.mem_of_mem_erase hi))
      have hcard := Finset.card_erase_add_one hv
      omega
    · have hxv : ∀ x ∈ subcube A z, x v = z v := fun x hx => mem_subcube.mp hx v hv
      cases hzv : z v
      · have ih := DTree.depth_ge_of_sensitive f t₀ A z
          (fun x hx => by
            have h := hT x hx
            simp only [DTree.eval, hxv x hx, hzv, cond_false] at h
            exact h) hf
        omega
      · have ih := DTree.depth_ge_of_sensitive f t₁ A z
          (fun x hx => by
            have h := hT x hx
            simp only [DTree.eval, hxv x hx, hzv, cond_true] at h
            exact h) hf
        omega

/-- **Parity needs full depth on every restriction (`parity_dtree_depth_ge`).** -/
theorem parity_dtree_depth_ge (T : DTree V) (A : Finset V) (z : V → Bool)
    (hT : ∀ x ∈ subcube A z, T.eval x = xorParity x) : A.card ≤ T.depth :=
  DTree.depth_ge_of_sensitive xorParity T A z hT fun x _ i _ => xorParity_flipAt x i

/-- Collapse certificate: on the subcube `A z`, `f` agrees with a decision tree of depth at most
`t`. Håstad's switching lemma (not proved here) produces such certificates for every output of an
`AC^0` circuit under a suitable random restriction. -/
def CollapsesTo (f : (V → Bool) → Bool) (A : Finset V) (z : V → Bool) (t : ℕ) : Prop :=
  ∃ T : DTree V, T.depth ≤ t ∧ ∀ x ∈ subcube A z, T.eval x = f x

/-- **Parity never collapses below the alive count (`parity_not_collapses`):** the deterministic
endgame of `Parity ∉ AC^0`. -/
theorem parity_not_collapses (A : Finset V) (z : V → Bool) {t : ℕ} (ht : t < A.card) :
    ¬ CollapsesTo xorParity A z t := by
  rintro ⟨T, hdepth, hT⟩
  have h := parity_dtree_depth_ge T A z hT
  omega

end Wall

/-! ## 4. Switching output form: trees are narrow DNFs (and narrow CNFs by duality) -/

section Normal

variable {V : Type u} [DecidableEq V]

/-- A term (conjunction of literals) is satisfied by `x`. -/
def termSat (c : List (V × Bool)) (x : V → Bool) : Bool :=
  c.all fun l => decide (x l.1 = l.2)

/-- Evaluation of a DNF (list of terms). -/
def dnfEval (F : List (List (V × Bool))) (x : V → Bool) : Bool :=
  F.any fun c => termSat c x

/-- The DNF of a tree: one term per accepting path. -/
def DTree.toDNF : DTree V → List (List (V × Bool))
  | .leaf b => if b then [[]] else []
  | .node v t₀ t₁ =>
      (t₀.toDNF.map fun c => (v, false) :: c) ++ (t₁.toDNF.map fun c => (v, true) :: c)

omit [DecidableEq V] in
/-- **Trees are DNFs (`DTree.toDNF_eval`).** -/
theorem DTree.toDNF_eval : ∀ (T : DTree V) (x : V → Bool), dnfEval T.toDNF x = T.eval x
  | .leaf b, x => by cases b <;> simp [DTree.toDNF, dnfEval, termSat, DTree.eval]
  | .node v t₀ t₁, x => by
    have h₀ := DTree.toDNF_eval t₀ x
    have h₁ := DTree.toDNF_eval t₁ x
    unfold dnfEval at h₀ h₁ ⊢
    simp only [DTree.toDNF, List.any_append, List.any_map, Function.comp_def, termSat,
      List.all_cons] at h₀ h₁ ⊢
    cases hxv : x v <;> simp [DTree.eval, hxv, h₀, h₁]

omit [DecidableEq V] in
/-- **Narrow terms (`DTree.toDNF_width`):** every term has width at most the depth. -/
theorem DTree.toDNF_width : ∀ (T : DTree V), ∀ c ∈ T.toDNF, c.length ≤ T.depth
  | .leaf b => by cases b <;> simp [DTree.toDNF, DTree.depth]
  | .node v t₀ t₁ => by
    intro c hc
    have hl := le_max_left t₀.depth t₁.depth
    have hr := le_max_right t₀.depth t₁.depth
    simp only [DTree.toDNF, List.mem_append, List.mem_map] at hc
    simp only [DTree.depth]
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · have := DTree.toDNF_width t₀ c' hc'
      simp only [List.length_cons]
      omega
    · have := DTree.toDNF_width t₁ c' hc'
      simp only [List.length_cons]
      omega

omit [DecidableEq V] in
/-- **The CNF side (`DTree.toDNF_neg_eval`):** the negated tree's DNF, of width at most the same
depth, computes the complement; read through De Morgan this is a width-`t` CNF of `T`. -/
theorem DTree.toDNF_neg_eval (T : DTree V) (x : V → Bool) :
    dnfEval T.neg.toDNF x = !T.eval x ∧ ∀ c ∈ T.neg.toDNF, c.length ≤ T.depth := by
  refine ⟨by rw [DTree.toDNF_eval, DTree.neg_eval], fun c hc => ?_⟩
  have h := DTree.toDNF_width T.neg c hc
  rwa [DTree.neg_depth] at h

end Normal

/-! ## 5. The width wall for parity -/

section WidthWall

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Every firing term covers the alive set (`parity_dnf_term_covers`):** if `F` computes parity
on the subcube `A z`, every term of `F` satisfied at a point of the subcube mentions every alive
variable. -/
theorem parity_dnf_term_covers (F : List (List (V × Bool))) (A : Finset V) (z : V → Bool)
    (hF : ∀ x ∈ subcube A z, dnfEval F x = xorParity x) (c : List (V × Bool)) (hc : c ∈ F)
    (x : V → Bool) (hx : x ∈ subcube A z) (hsat : termSat c x = true) :
    ∀ i ∈ A, ∃ b, (i, b) ∈ c := by
  intro i hi
  by_contra hno
  push Not at hno
  have hsat' : termSat c (flipAt x i) = true := by
    unfold termSat at hsat ⊢
    rw [List.all_eq_true] at hsat ⊢
    intro l hl
    have hli : l.1 ≠ i := fun h => hno l.2 (by rw [← h]; exact hl)
    have h := hsat l hl
    simpa [flipAt, Function.update_of_ne hli] using h
  have h1 : dnfEval F x = true := List.any_eq_true.mpr ⟨c, hc, hsat⟩
  have h2 : dnfEval F (flipAt x i) = true := List.any_eq_true.mpr ⟨c, hc, hsat'⟩
  rw [hF x hx] at h1
  rw [hF _ (flipAt_mem_subcube hx hi), xorParity_flipAt, h1] at h2
  simp at h2

/-- **Firing terms are wide (`parity_dnf_width_ge`).** -/
theorem parity_dnf_width_ge (F : List (List (V × Bool))) (A : Finset V) (z : V → Bool)
    (hF : ∀ x ∈ subcube A z, dnfEval F x = xorParity x) (c : List (V × Bool)) (hc : c ∈ F)
    (x : V → Bool) (hx : x ∈ subcube A z) (hsat : termSat c x = true) :
    A.card ≤ c.length := by
  have hcov := parity_dnf_term_covers F A z hF c hc x hx hsat
  have hsub : A ⊆ (c.map Prod.fst).toFinset := by
    intro i hi
    obtain ⟨b, hb⟩ := hcov i hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, b), hb, rfl⟩)
  calc A.card ≤ (c.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ (c.map Prod.fst).length := List.toFinset_card_le _
    _ = c.length := by simp

/-- **Width wall (`parity_dnf_wide_term`):** a DNF computing parity on a subcube with a nonempty
alive set has a term of width at least the alive count. -/
theorem parity_dnf_wide_term (F : List (List (V × Bool))) (A : Finset V) (hA : A.Nonempty)
    (z : V → Bool) (hF : ∀ x ∈ subcube A z, dnfEval F x = xorParity x) :
    ∃ c ∈ F, A.card ≤ c.length := by
  obtain ⟨i, hi⟩ := hA
  have hz := self_mem_subcube A z
  have hpoint : ∃ x ∈ subcube A z, xorParity x = true := by
    cases hp : xorParity z
    · refine ⟨flipAt z i, flipAt_mem_subcube hz hi, ?_⟩
      rw [xorParity_flipAt, hp]
      rfl
    · exact ⟨z, hz, hp⟩
  obtain ⟨x, hx, hpx⟩ := hpoint
  have hfire : dnfEval F x = true := by rw [hF x hx, hpx]
  obtain ⟨c, hc, hsat⟩ := List.any_eq_true.mp hfire
  exact ⟨c, hc, parity_dnf_width_ge F A z hF c hc x hx hsat⟩

end WidthWall

end QuantumAC0Advantage
