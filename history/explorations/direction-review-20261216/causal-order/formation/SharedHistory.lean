import Resumption
import FiniteUse

/-!
# SharedHistory: Question-Free Resumption vs. Shared Finite-Diagram Use

Bridges the question-free resumption inquiry `inquiry (Possible R) (Possible R)` on
actual feasible histories `Made (Possible R)` with finite open-input diagram use under
existential feasibility (`MayUse`) and single-value source sharing (`OpenPorts` / `pin`):
- `shared_history_boundary`: universal agreement of `Same` with mutual `FiniteTransfer`
  on `Made (Possible R)` iff `P` has at most one port globally when `Tree P` is nonempty.
- `exists_shared_separation_iff`: exact node-bound and port-arity threshold for
  separating two `Same`-indistinguishable feasible histories by a well-founded shared diagram.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem possible_of_mayUse {S : Type u} {P : S → Type u} {V N : Type u}
    {R : Law P V} {t : Tree P} {E : Diagram (OpenPorts P) N}
    (h : MayUse R (Builds R t) E) : Possible R t := let ⟨v, hv, _⟩ := h; ⟨v, hv⟩

/-- On actual feasible histories `Made (Possible R)`, question-free resumption
indistinguishability coincides universally with mutual finite-diagram `MayUse`-transfer
(single-value sharing) iff `P` has at most one port globally whenever `Tree P` is nonempty. -/
theorem shared_history_boundary {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (x y : Made (Possible R)),
      (inquiry (Possible R) (Possible R)).Same x y ↔
        FiniteTransfer R (Builds R x.val) (Builds R y.val) ∧
        FiniteTransfer R (Builds R y.val) (Builds R x.val)) ↔
      (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) := by
  constructor
  · intro h
    refine (finite_use_boundary P).mp ?_
    intro V R t u heq M E hw hcov hmay
    have ht : Possible R t := possible_of_mayUse hmay
    let x : Made (Possible R) := ⟨t, ht⟩
    let y : Made (Possible R) := ⟨u, (equiv_now heq).mp ht⟩
    have hsame : (inquiry (Possible R) (Possible R)).Same x y :=
      (same_iff_equiv (hereditary_possible R) x y).mpr heq
    exact ((h V R x y).mp hsame).1 M E hw hcov hmay
  · intro hP V R x y
    exact (same_iff_equiv (hereditary_possible R) x y).trans
      (equiv_iff_finiteTransfer_of_one_port (hP ⟨x.val⟩) R x.val y.val)

private theorem exists_shared_separation_iff_not_preservesThrough
    {S : Type u} (P : S → Type u) (b : Nat) :
    (∃ (V : Type u) (R : Law P V) (x y : Made (Possible R))
        (N : Type u) (E : Diagram (OpenPorts P) N),
      (inquiry (Possible R) (Possible R)).Same x y ∧
      WellFounded E.Earlier ∧ NodeBound N b ∧
      MayUse R (Builds R x.val) E ∧ ¬ MayUse R (Builds R y.val) E) ↔
    ¬ PreservesThrough P b := by
  constructor
  · rintro ⟨V, R, x, y, N, E, hsame, hw, hb, hmx, hnmy⟩ hpres
    exact hnmy (hpres V R x.val y.val
      ((same_iff_equiv (hereditary_possible R) x y).mp hsame) N E hw hb hmx)
  · intro hnot
    refine Classical.byContradiction fun hno => hnot ?_
    intro V R t u heq N E hw hb hmt
    refine Classical.byContradiction fun hnmu => ?_
    have ht : Possible R t := possible_of_mayUse hmt
    let x : Made (Possible R) := ⟨t, ht⟩
    let y : Made (Possible R) := ⟨u, (equiv_now heq).mp ht⟩
    have hsame : (inquiry (Possible R) (Possible R)).Same x y :=
      (same_iff_equiv (hereditary_possible R) x y).mpr heq
    exact hno ⟨V, R, x, y, N, E, hsame, hw, hb, hmt, hnmu⟩

private theorem not_preservesThrough_iff {S : Type u} (P : S → Type u) (b : Nat) :
    ¬ PreservesThrough P b ↔
      (Nonempty (Tree P) ∧
        ((2 ≤ b ∧ ∃ a : S, ∃ i j : P a, i ≠ j) ∨
         (3 ≤ b ∧ ∃ a c : S, a ≠ c ∧ Nonempty (P a) ∧ Nonempty (P c)))) := by
  constructor
  · intro hnot
    have hnot' : ¬ (Nonempty (Tree P) →
        (2 ≤ b → ∀ a (i j : P a), i = j) ∧ (3 ≤ b → ∀ i j : Sigma P, i = j)) :=
      fun h => hnot ((preservesThrough_iff P b).mpr h)
    refine ⟨Classical.byContradiction fun hEmpty => hnot' fun ht => False.elim (hEmpty ht), ?_⟩
    refine Classical.byContradiction fun hno => hnot' fun _ => ⟨?_, ?_⟩
    · intro h2 a i j
      exact Classical.byContradiction fun hneij => hno (Or.inl ⟨h2, a, i, j, hneij⟩)
    · intro h3 i j
      rcases i with ⟨a, pi⟩
      rcases j with ⟨c, pj⟩
      by_cases hac : a = c
      · subst hac
        have hp : pi = pj :=
          Classical.byContradiction fun hnep =>
            hno (Or.inl ⟨Nat.le_trans (Nat.le_succ 2) h3, a, pi, pj, hnep⟩)
        rw [hp]
      · exact False.elim (hno (Or.inr ⟨h3, a, c, hac, ⟨pi⟩, ⟨pj⟩⟩))
  · rintro ⟨hne, hdisj⟩ hpres
    have ⟨h2imp, h3imp⟩ := ((preservesThrough_iff P b).mp hpres) hne
    rcases hdisj with ⟨h2, a, i, j, hneij⟩ | ⟨h3, a, c, hac, ⟨pi⟩, ⟨pj⟩⟩
    · exact hneij (h2imp h2 a i j)
    · exact hac (congrArg (fun k : Sigma P => k.1) (h3imp h3 ⟨a, pi⟩ ⟨c, pj⟩))

/-- Exact port-threshold characterization for separating two question-free resumption-
indistinguishable feasible histories `x y : Made (Possible R)` by a well-founded
`b`-node-bounded shared open-input diagram under existential feasibility (`MayUse`).
Both the 2-node and 3-node thresholds fix `P` and existentially quantify jointly over
`V`, `R`, `x`, `y`, and `E` (the 3-node witness is a fork without reconvergence);
neither guarantees a witness size bound for a fixed law `R` and fixed pair `x, y`.
Here `Same` uses the full available material pool `Possible R` and no atomic questions,
observing feasibility. (In `shared_history_boundary`, the reverse implication from
mutual `FiniteTransfer` to `Same` uses `FinitePorts P`, automatic in the one-port case.) -/
theorem exists_shared_separation_iff {S : Type u} (P : S → Type u) (b : Nat) :
    (∃ (V : Type u) (R : Law P V) (x y : Made (Possible R))
        (N : Type u) (E : Diagram (OpenPorts P) N),
      (inquiry (Possible R) (Possible R)).Same x y ∧
      WellFounded E.Earlier ∧ NodeBound N b ∧
      MayUse R (Builds R x.val) E ∧ ¬ MayUse R (Builds R y.val) E) ↔
    (Nonempty (Tree P) ∧
      ((2 ≤ b ∧ ∃ a : S, ∃ i j : P a, i ≠ j) ∨
       (3 ≤ b ∧ ∃ a c : S, a ≠ c ∧ Nonempty (P a) ∧ Nonempty (P c)))) :=
  (exists_shared_separation_iff_not_preservesThrough P b).trans
    (not_preservesThrough_iff P b)

end Intrinsic.Formation
