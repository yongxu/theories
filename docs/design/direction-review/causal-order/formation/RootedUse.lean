import DiagonalGraph
import TreeDiagram

/-!
# RootedUse: Exact Rooted-Diagram Boundary for Single-Hole Contextual Equivalence

Under arbitrary (possibly nondeterministic) formation laws `R : Law P V`, single-hole
contextual equivalence `Equiv (Possible R)` guarantees agreement on `MayUse R (Builds R ·) E`
for every rooted, well-founded open-input diagram `E : Diagram (OpenPorts P) N` if and only if
every constructor has at most one input port whenever `Tree P` is nonempty
(`rooted_use_boundary`). No determinacy is assumed, and no separate finiteness hypothesis
on `E` is added. Under the unary, rooted, and well-founded conditions, the diagram already
forms a single finite prerequisite chain covering every node.

- **Necessity:** via `diagDiagram_forkSame_boundary` and `equiv_of_joint_iff`, using
  `diagDiagram_rooted` and `diagDiagram_wf` when `P a` is nonempty and reducing empty `P a`
  directly through `mayUse_diagDiagram_iff` and `diagonalUse_iff_of_equiv`.
- **Sufficiency (`equiv_iff_rooted_use_of_unary`):** when every port type has at most one
  element, `OpenPorts P` is also unary, so every well-founded diagram has `NoSharing`
  (any two reachable paths are comparable along the transitive closure of `Earlier`,
  which is irreflexive by well-foundedness). `Diagram.feasible_iff_of_noSharing` reduces
  feasibility to the root unfolding, and unary-port grafting equates
  `Builds R (graft t s) z` with `∃ v, Builds R t v ∧ Builds (pin R v) s z` for any possible `t`.
  Combining `equiv_now`, `equiv_graft`, and `compositional_of_finitePorts` yields sufficiency,
  while `TreeDiagram.context_diagram` gives the converse equivalence.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private inductive Trans {α : Type u} (r : α → α → Prop) (a : α) : α → Prop where
  | single {b : α} : r a b → Trans r a b
  | tail {b c : α} : Trans r a b → r b c → Trans r a c

private theorem trans_trans {α : Type u} {r : α → α → Prop} {a b c : α}
    (hab : Trans r a b) (hbc : Trans r b c) : Trans r a c := by
  induction hbc with
  | single h => exact Trans.tail hab h
  | tail _ h ih => exact Trans.tail ih h

private theorem wf_trans {α : Type u} {r : α → α → Prop} (hw : WellFounded r) :
    WellFounded (Trans r) := by
  refine WellFounded.intro fun x => ?_
  refine hw.induction (C := fun a => Acc (Trans r) a) x ?_
  intro a ih
  refine Acc.intro a fun y hy => ?_
  cases hy with
  | single h => exact ih y h
  | tail hyz hza =>
    match ih _ hza with
    | Acc.intro _ h => exact h y hyz

private theorem trans_irrefl {α : Type u} {r : α → α → Prop} (hw : WellFounded r) (x : α) :
    ¬ Trans r x x := by
  refine (wf_trans hw).induction (C := fun a => ¬ Trans r a a) x ?_
  intro a ih haa
  exact ih a haa haa

section

variable {S : Type u}

private theorem openPorts_subsingleton {P : S → Type u}
    (hsub : ∀ a (i j : P a), i = j) :
    ∀ a (i j : OpenPorts P a), i = j := by
  intro a i j
  cases a with
  | none => nomatch i
  | some a => exact hsub a i j

private theorem finitePorts_of_subsingleton {P : S → Type u}
    (hsub : ∀ a (i j : P a), i = j) : FinitePorts P := by
  intro a
  by_cases hne : Nonempty (P a)
  · rcases hne with ⟨i⟩
    refine ⟨[i], fun j => ?_⟩
    rw [hsub a j i]
    exact List.Mem.head []
  · exact ⟨[], fun j => False.elim (hne ⟨j⟩)⟩

private theorem at_eq_root_or_earlier {P : S → Type u} {N : Type u}
    (D : Diagram P N) {n : N} {p : Addr P} (h : D.At n p) :
    n = D.root ∨ Trans D.Earlier n D.root := by
  induction h with
  | root => exact Or.inl rfl
  | @down m _ _ i ih =>
    right
    cases ih with
    | inl hm =>
      rw [← hm]
      exact Trans.single ⟨i, rfl⟩
    | inr htrans =>
      exact trans_trans (Trans.single ⟨i, rfl⟩) htrans

private theorem at_down_earlier_root {P : S → Type u} {N : Type u}
    (D : Diagram P N) {m : N} {p : Addr P} (h : D.At m p) (i : P (D.op m)) :
    Trans D.Earlier (D.src m i) D.root := by
  cases at_eq_root_or_earlier D h with
  | inl hm =>
    rw [← hm]
    exact Trans.single ⟨i, rfl⟩
  | inr htrans =>
    exact trans_trans (Trans.single ⟨i, rfl⟩) htrans

private theorem trans_earlier_src {P : S → Type u} {N : Type u}
    (D : Diagram P N) (hsub : ∀ a (i j : P a), i = j)
    {n' m' : N} (hnm : Trans D.Earlier n' m')
    (i : P (D.op n')) (j : P (D.op m')) :
    Trans D.Earlier (D.src n' i) (D.src m' j) := by
  have hi : Trans D.Earlier (D.src n' i) n' := Trans.single ⟨i, rfl⟩
  cases hnm with
  | single h1 =>
    rcases h1 with ⟨k, hk⟩
    rw [hsub (D.op m') k j] at hk
    rw [hk]
    exact hi
  | tail h1 h2 =>
    rcases h2 with ⟨k, hk⟩
    rw [hsub (D.op m') k j] at hk
    rw [hk]
    exact trans_trans hi h1

private theorem at_trichotomy {P : S → Type u} {N : Type u}
    (D : Diagram P N) (hsub : ∀ a (i j : P a), i = j)
    {n m : N} {p q : Addr P} (hn : D.At n p) (hm : D.At m q) :
    (n = m ∧ p = q) ∨ Trans D.Earlier n m ∨ Trans D.Earlier m n := by
  induction hn generalizing m q with
  | root =>
    cases hm with
    | root => exact Or.inl ⟨rfl, rfl⟩
    | @down m' _ hm' j => exact Or.inr (Or.inr (at_down_earlier_root D hm' j))
  | @down n' p' hn' i ih =>
    cases hm with
    | root => exact Or.inr (Or.inl (at_down_earlier_root D hn' i))
    | @down m' q' hm' j =>
      rcases ih hm' with ⟨hnm, hpq⟩ | hlt | hgt
      · cases hnm
        cases hpq
        have hij : i = j := hsub _ i j
        cases hij
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (trans_earlier_src D hsub hlt i j))
      · exact Or.inr (Or.inr (trans_earlier_src D hsub hgt j i))

private theorem noSharing_of_subsingleton {P : S → Type u} {N : Type u}
    (D : Diagram P N) (hsub : ∀ a (i j : P a), i = j) (hw : WellFounded D.Earlier) :
    D.NoSharing := by
  intro n p q hp hq
  rcases at_trichotomy D hsub hp hq with ⟨_, hpq⟩ | hlt | hgt
  · exact hpq
  · exact False.elim (trans_irrefl hw n hlt)
  · exact False.elim (trans_irrefl hw n hgt)

private theorem builds_graft_iff_of_subsingleton {P : S → Type u} {V : Type u}
    (R : Law P V) (hsub : ∀ a (i j : P a), i = j)
    {t : Tree P} (ht : Possible R t) (s : Tree (OpenPorts P)) (z : V) :
    Builds R (graft t s) z ↔ ∃ v, Builds R t v ∧ Builds (pin R v) s z := by
  induction s generalizing z with
  | node a f ih =>
    cases a with
    | none =>
      rw [graft_none]
      constructor
      · intro htz
        refine ⟨z, htz, ?_⟩
        rw [builds_node]
        exact ⟨(fun i => nomatch i), rfl, (fun i => nomatch i)⟩
      · rintro ⟨v, htv, hvz⟩
        rw [builds_node] at hvz
        rcases hvz with ⟨_, hzv, _⟩
        have hz : z = v := hzv
        rw [hz]
        exact htv
    | some a =>
      rw [graft_some, builds_node]
      constructor
      · rintro ⟨g, hR, hkids⟩
        by_cases hne : Nonempty (P a)
        · rcases hne with ⟨i⟩
          rcases (ih i (g i)).mp (hkids i) with ⟨v, htv, hv_fi⟩
          refine ⟨v, htv, ?_⟩
          rw [builds_node]
          refine ⟨g, hR, fun j => ?_⟩
          have hji : j = i := hsub a j i
          cases hji
          exact hv_fi
        · rcases ht with ⟨v, htv⟩
          refine ⟨v, htv, ?_⟩
          rw [builds_node]
          exact ⟨g, hR, fun j => False.elim (hne ⟨j⟩)⟩
      · rintro ⟨v, htv, hsz⟩
        rw [builds_node] at hsz
        rcases hsz with ⟨g, hR, hkids⟩
        exact ⟨g, hR, fun j => (ih j (g j)).mpr ⟨v, htv, hkids j⟩⟩

private theorem mayUse_iff_possible_graft_of_unary {P : S → Type u} {V : Type u}
    (R : Law P V) (hsub : ∀ a (i j : P a), i = j)
    (t : Tree P) {N : Type u} (E : Diagram (OpenPorts P) N)
    (hroot : E.Rooted) (hw : WellFounded E.Earlier)
    {s : N → Tree (OpenPorts P)} (hs : E.Unfolds s) :
    MayUse R (Builds R t) E ↔ Possible R t ∧ Possible R (graft t (s E.root)) := by
  have hns : E.NoSharing := noSharing_of_subsingleton E (openPorts_subsingleton hsub) hw
  constructor
  · rintro ⟨v, htv, hfeas⟩
    have ht : Possible R t := ⟨v, htv⟩
    rcases (E.feasible_iff_of_noSharing hroot hns hs).mp hfeas with ⟨z, hsz⟩
    exact ⟨ht, ⟨z, (builds_graft_iff_of_subsingleton R hsub ht (s E.root) z).mpr ⟨v, htv, hsz⟩⟩⟩
  · rintro ⟨ht, z, hgz⟩
    rcases (builds_graft_iff_of_subsingleton R hsub ht (s E.root) z).mp hgz with ⟨v, htv, hsz⟩
    exact ⟨v, htv, (E.feasible_iff_of_noSharing hroot hns hs).mpr ⟨z, hsz⟩⟩

/-- When every constructor has at most one input port, single-hole contextual equivalence
`Equiv (Possible R)` coincides with `MayUse` agreement across all rooted, well-founded
open-input diagrams, for any formation law `R` without assuming determinacy. Under the
unary, rooted, and well-founded hypotheses, each such diagram already forms a single finite
prerequisite chain covering all nodes, so no separate finiteness assumption on `E` is needed. -/
theorem equiv_iff_rooted_use_of_unary {P : S → Type u} {V : Type u}
    (R : Law P V) (hsub : ∀ a (i j : P a), i = j) (t u : Tree P) :
    Equiv (Possible R) t u ↔
      ∀ (N : Type u) (E : Diagram (OpenPorts P) N), E.Rooted → WellFounded E.Earlier →
        (MayUse R (Builds R t) E ↔ MayUse R (Builds R u) E) := by
  have hfin : FinitePorts P := finitePorts_of_subsingleton hsub
  constructor
  · intro heq N E hroot hw
    rcases E.unfolds_iff.mpr hw with ⟨s, hs⟩
    have hC : Compositional (Possible R) := compositional_of_finitePorts hfin
    have hnow : Possible R t ↔ Possible R u := equiv_now heq
    have hgraft : Possible R (graft t (s E.root)) ↔ Possible R (graft u (s E.root)) :=
      equiv_now (equiv_graft hC heq (s E.root))
    rw [mayUse_iff_possible_graft_of_unary R hsub t E hroot hw hs,
      mayUse_iff_possible_graft_of_unary R hsub u E hroot hw hs]
    exact ⟨fun ⟨ht, hgt⟩ => ⟨hnow.mp ht, hgraft.mp hgt⟩,
      fun ⟨hu, hgu⟩ => ⟨hnow.mpr hu, hgraft.mpr hgu⟩⟩
  · intro h c
    rcases context_diagram hfin c with ⟨N, E, hroot, hw, _, _, hmay⟩
    exact (hmay V R t).symm.trans ((h N E hroot hw).trans (hmay V R u))

/-- Exact cross-signature boundary for rooted, well-founded open-input diagrams under
arbitrary formation laws: `Equiv (Possible R)` forces `MayUse` agreement on all rooted,
well-founded diagrams for every law `R` on `P` if and only if every constructor has at
most one input port whenever `Tree P` is nonempty. -/
theorem rooted_use_boundary (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
     ∀ (N : Type u) (E : Diagram (OpenPorts P) N), E.Rooted → WellFounded E.Earlier →
        (MayUse R (Builds R t) E ↔ MayUse R (Builds R u) E)) ↔
     (Nonempty (Tree P) → ∀ a (i j : P a), i = j) := by
  constructor
  · intro hall
    refine (diagDiagram_forkSame_boundary P).mp fun V R t u hfork a => ?_
    have heq : Equiv (Possible R) t u := equiv_of_joint_iff R t u hfork
    by_cases hne : Nonempty (P a)
    · exact hall V R t u heq (Option PUnit.{u+1}) (diagDiagram P a)
        (diagDiagram_rooted P hne) (diagDiagram_wf P a)
    · have hsub : ∀ i j : P a, i = j := fun i _ => False.elim (hne ⟨i⟩)
      exact (mayUse_diagDiagram_iff R (Builds R t) a).trans
        ((diagonalUse_iff_of_equiv hsub heq).trans
          (mayUse_diagDiagram_iff R (Builds R u) a).symm)
  · intro hsub V R t u heq
    exact (equiv_iff_rooted_use_of_unary R (hsub ⟨t⟩) t u).mp heq

end

end Intrinsic.Formation
