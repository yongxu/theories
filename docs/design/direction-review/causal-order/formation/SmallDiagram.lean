import RootedUse
import FirstLoss

/-!
# SmallDiagram: Exact Node-Count Boundary for Contextual Preservation on Open Diagrams

Across arbitrary port signatures `P : S → Type u`, value carriers `V : Type u`, and
possibly nondeterministic formation laws `R : Law P V`, this module characterizes when
single-hole contextual equivalence `Equiv (Possible R)` preserves `MayUse R (Builds R ·)`
across all well-founded open-input diagrams whose node type is covered by at most `b`
nodes (`NodeBound N b`, with no rootedness assumption and no enumeration of fixed graph
shapes):

- `PreservesThrough.mono`: node-bound preservation is antitone in the bound `b`.
- Any finite well-founded open-input diagram separating contextually equivalent trees
  `t` and `u` yields, via `exists_firstLoss` and `FirstLoss.exists_open_chain_to_last`,
  a maximal node `n` with a non-self-loop input port `E.src n j ≠ n`
  (`exists_nonloop_port_of_separation`).
- `preservesThrough_one`: every single-node well-founded open-input diagram
  unconditionally preserves `MayUse` across all signatures `P` (since two distinct nodes
  cannot fit inside a covering list of length `≤ 1`).
- `preservesThrough_two_iff`: preservation through all at-most-two-node well-founded
  open-input diagrams holds if and only if every constructor has at most one port whenever
  `Tree P` is nonempty. For sufficiency, the two distinct nodes `n` and `E.src n j`
  exhaust `N`, so re-rooting `E` at `n` produces a `Rooted` diagram with identical
  `Earlier` and `MayUse`, contradicting `equiv_iff_rooted_use_of_unary`. For necessity,
  the two-node diagonal diagrams `diagDiagram P a` on `Option PUnit` (covered by
  `[none, some PUnit.unit]`) already witness the boundary via
  `diagDiagram_forkSame_boundary` and `equiv_of_joint_iff`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- `N` is covered by a finite list of length at most `b`. -/
def NodeBound (N : Type u) (b : Nat) : Prop :=
  ∃ l : List N, l.length ≤ b ∧ ∀ n : N, n ∈ l

/-- Single-hole contextual equivalence `Equiv (Possible R)` preserves `MayUse` across all
well-founded open-input diagrams over `P` whose node type satisfies `NodeBound N b`
(with no rootedness restriction and across all value carriers and formation laws). -/
def PreservesThrough {S : Type u} (P : S → Type u) (b : Nat) : Prop :=
  ∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
    ∀ (N : Type u) (E : Diagram (OpenPorts P) N), WellFounded E.Earlier →
      NodeBound N b → MayUse R (Builds R t) E → MayUse R (Builds R u) E

/-- Preservation through diagrams of size at most `n` implies preservation through
diagrams of any smaller size `m ≤ n`. -/
theorem PreservesThrough.mono {S : Type u} {P : S → Type u} {m n : Nat}
    (hn : PreservesThrough P n) (hmn : m ≤ n) : PreservesThrough P m := by
  intro V R t u heq N E hw hb hmay
  rcases hb with ⟨l, hlen, hmem⟩
  exact hn V R t u heq N E hw ⟨l, Nat.le_trans hlen hmn, hmem⟩ hmay

/-- Any finite well-founded open-input diagram separating contextually equivalent trees
`t` and `u` has a maximal failure node `n` with an input port `j` pointing to a distinct
node `E.src n j ≠ n`. -/
private theorem exists_nonloop_port_of_separation {S : Type u} {P : S → Type u} {V N : Type u}
    {R : Law P V} {t u : Tree P} (heq : Equiv (Possible R) t u)
    {E : Diagram (OpenPorts P) N} (hw : WellFounded E.Earlier)
    (hcov : Covered (fun _ : N => True))
    (ht : MayUse R (Builds R t) E) (hu : ¬ MayUse R (Builds R u) E) :
    ∃ (n : N) (j : OpenPorts P (E.op n)), E.src n j ≠ n := by
  have hpt : Possible R t := by
    rcases ht with ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  have hY : ∃ y, Builds R u y := (equiv_now heq).mp hpt
  have ht_on : MayOn R (Builds R t) E (fun _ => True) := by
    rcases ht with ⟨v, hv, g, hg⟩
    exact ⟨v, hv, g, fun n _ => hg n⟩
  have hu_on : ¬ MayOn R (Builds R u) E (fun _ => True) := by
    rintro ⟨v, hv, g, hg⟩
    exact hu ⟨v, hv, g, fun n => hg n True.intro⟩
  rcases exists_firstLoss (fun _ _ _ => True.intro) hcov ht_on hu_on with ⟨_, _, hfl⟩
  rcases hfl.exists_open_chain_to_last hw hY with ⟨_, n, _, _, hlast, hchain⟩
  cases hchain with
  | single h =>
    rcases h with ⟨j, _⟩
    exact ⟨n, j, fun hself => hlast.2 n hlast.1 ⟨j, hself⟩⟩
  | tail _ h =>
    rcases h with ⟨j, _⟩
    exact ⟨n, j, fun hself => hlast.2 n hlast.1 ⟨j, hself⟩⟩

private theorem mem_singleton {α : Type u} {x a : α} (h : x ∈ [a]) : x = a := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

private theorem mem_pair {α : Type u} {x a b : α} (h : x ∈ [a, b]) : x = a ∨ x = b := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' =>
    cases h' with
    | head => exact Or.inr rfl
    | tail _ h'' => cases h''

private theorem eq_or_eq_of_nodeBound_two {N : Type u}
    (hb : NodeBound N 2) {m n : N} (hne : m ≠ n) (x : N) :
    x = n ∨ x = m := by
  rcases hb with ⟨l, hlen, hmem⟩
  cases l with
  | nil => cases hmem n
  | cons a l₁ =>
    cases l₁ with
    | nil =>
      exact False.elim (hne ((mem_singleton (hmem m)).trans (mem_singleton (hmem n)).symm))
    | cons b l₂ =>
      cases l₂ with
      | nil =>
        rcases mem_pair (hmem n) with hna | hnb
        · cases hna
          rcases mem_pair (hmem m) with hma | hmb
          · exact False.elim (hne hma)
          · cases hmb
            exact mem_pair (hmem x)
        · cases hnb
          rcases mem_pair (hmem m) with hma | hmb
          · cases hma
            cases mem_pair (hmem x) with
            | inl h => exact Or.inr h
            | inr h => exact Or.inl h
          · exact False.elim (hne hmb)
      | cons _ _ =>
        exact False.elim
          (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlen)))

private theorem nodeBound_option_punit : NodeBound (Option PUnit.{u+1}) 2 := by
  refine ⟨[none, some PUnit.unit], Nat.le_refl 2, fun x => ?_⟩
  cases x with
  | none => exact List.Mem.head [some PUnit.unit]
  | some u =>
    cases u
    exact List.Mem.tail none (List.Mem.head [])

/-- Every well-founded open-input diagram with at most one node unconditionally preserves
`MayUse` across contextually equivalent trees, over arbitrary port signatures and laws. -/
theorem preservesThrough_one {S : Type u} (P : S → Type u) : PreservesThrough P 1 := by
  intro V R t u heq N E hw hb ht
  rcases hb with ⟨l, hlen, hmem⟩
  exact Classical.byContradiction fun hu => by
    rcases exists_nonloop_port_of_separation heq hw ⟨l, fun x _ => hmem x⟩ ht hu with
      ⟨n, j, hne⟩
    cases l with
    | nil => cases hmem n
    | cons a l' =>
      cases l' with
      | nil =>
        exact hne ((mem_singleton (hmem (E.src n j))).trans (mem_singleton (hmem n)).symm)
      | cons _ _ =>
        exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hlen)

/-- Exact two-node boundary across arbitrary port signatures and formation laws:
single-hole contextual equivalence preserves `MayUse` on every well-founded open-input
diagram with at most two nodes (without rootedness) if and only if every constructor has
at most one input port whenever `Tree P` is nonempty. -/
theorem preservesThrough_two_iff {S : Type u} (P : S → Type u) :
    PreservesThrough P 2 ↔ (Nonempty (Tree P) → ∀ a (i j : P a), i = j) := by
  constructor
  · intro hall
    refine (diagDiagram_forkSame_boundary P).mp fun V R t u hfork a => ?_
    have heq : Equiv (Possible R) t u := equiv_of_joint_iff R t u hfork
    exact ⟨hall V R t u heq (Option PUnit.{u+1}) (diagDiagram P a)
        (diagDiagram_wf P a) nodeBound_option_punit,
      hall V R u t ((equiv_eqv (Possible R)).symm heq) (Option PUnit.{u+1}) (diagDiagram P a)
        (diagDiagram_wf P a) nodeBound_option_punit⟩
  · intro hsub V R t u heq N E hw hb ht
    exact Classical.byContradiction fun hu => by
      rcases hb with ⟨l, hlen, hmem⟩
      rcases exists_nonloop_port_of_separation heq hw ⟨l, fun x _ => hmem x⟩ ht hu with
        ⟨n, j, hne⟩
      let E' : Diagram (OpenPorts P) N := { root := n, op := E.op, src := E.src }
      have hroot : E'.Rooted := by
        intro x
        cases eq_or_eq_of_nodeBound_two ⟨l, hlen, hmem⟩ hne x with
        | inl hxn =>
          rw [hxn]
          exact ⟨[], Diagram.At.root⟩
        | inr hxm =>
          rw [hxm]
          exact ⟨[⟨E'.op n, j⟩], Diagram.At.down (D := E') Diagram.At.root j⟩
      have hiff : MayUse R (Builds R t) E' ↔ MayUse R (Builds R u) E' :=
        (equiv_iff_rooted_use_of_unary R (hsub ⟨t⟩) t u).mp heq N E' hroot hw
      exact hu (hiff.mp ht)

end Intrinsic.Formation
