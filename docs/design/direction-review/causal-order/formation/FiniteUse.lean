import OnePort
import PortFork
import FiniteImpact

/-!
# FiniteUse: Exact Signature Boundary for Finite-Diagram Substitutability

This synthesis module connects `OnePort`, `PortFork`, and `FiniteImpact` to state the
exact signature-level boundary between single-hole contextual equivalence
`Equiv (Possible R)` and finite shared-diagram substitutability `FiniteTransfer`,
as well as node-bounded preservation `PreservesThrough P b` for arbitrary `b : Nat`:

- `finite_use_boundary`: across all carriers `V`, laws `R : Law P V`, and trees
  `t, u : Tree P`, single-hole equivalence implies `FiniteTransfer` if and only if
  whenever `Tree P` is nonempty, `P` has at most one port overall (`∀ i j : Sigma P, i = j`).
- `preservesThrough_ge_three_iff` and `preservesThrough_iff`: collapse every node bound
  `b : Nat` into one classification (`b ≤ 1` always holds; `b = 2` holds iff every
  constructor has at most one port when `Tree P` is nonempty; `b ≥ 3` holds iff `P` has
  at most one port overall when `Tree P` is nonempty).
- `equiv_iff_finiteTransfer_of_one_port`: under `∀ i j : Sigma P, i = j`, `FinitePorts P`
  holds automatically, so for any fixed law `R` and trees `t, u`, single-hole equivalence
  coincides with two-way `FiniteTransfer`.

Important scope distinction: both the 2-node and 3-node thresholds in
`preservesThrough_ge_three_iff` and `preservesThrough_iff` are **universal, cross-law
signature boundaries**. For a fixed signature `P`, negating preservation existentially
quantifies jointly over the carrier `V`, law `R`, equivalent histories `t, u`, and
well-founded diagram `E` (at 3 nodes, a fork without reconvergence). Neither threshold
guarantees a 2- or 3-node witness for a fixed law `R` and a fixed pair of histories.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Universal `FiniteTransfer` implies `PreservesThrough P b` for every node bound `b`. -/
private theorem preservesThrough_of_finiteTransfer {S : Type u} {P : S → Type u}
    (hall : ∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
      FiniteTransfer R (Builds R t) (Builds R u)) (b : Nat) :
    PreservesThrough P b := by
  intro V R t u heq N E hwf hnb hmay
  rcases hnb with ⟨l, _, hl⟩
  exact hall V R t u heq N E hwf ⟨l, fun n _ => hl n⟩ hmay

/-- Exact signature boundary for universal `FiniteTransfer`: single-hole equivalence implies
finite shared-diagram transfer for all laws `R` and pairs `t, u` if and only if `P` has at
most one port overall whenever `Tree P` is nonempty. -/
theorem finite_use_boundary {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
      FiniteTransfer R (Builds R t) (Builds R u)) ↔
      (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) :=
  ⟨fun hall => one_port_of_three P (preservesThrough_of_finiteTransfer hall 3),
   fun hP _ R t _ heq => finiteTransfer_of_one_port (hP ⟨t⟩) R heq⟩

/-- At any node bound `b ≥ 3`, universal cross-law preservation `PreservesThrough P b`
already collapses to the full one-port signature condition. This is a cross-law signature
threshold, not a claim that a counterexample for a fixed law `R` and fixed pair `t, u` can
always be taken with at most 3 nodes. -/
theorem preservesThrough_ge_three_iff {S : Type u} (P : S → Type u) {b : Nat} (hb : 3 ≤ b) :
    PreservesThrough P b ↔ (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) :=
  ⟨fun h => one_port_of_three P (PreservesThrough.mono h hb),
   fun hP => preservesThrough_of_finiteTransfer ((finite_use_boundary P).mpr hP) b⟩

/-- Complete node-bound classification of universal cross-law `PreservesThrough P b`:
- `b ≤ 1`: always holds;
- `b = 2`: holds iff every constructor has at most one port (when `Tree P` is nonempty);
- `b ≥ 3`: holds iff `P` has at most one port overall (when `Tree P` is nonempty).

Again, the threshold at 3 nodes characterizes universal preservation across all laws `R` and
pairs `t, u`; it does not assert a 3-node counterexample bound for an arbitrary fixed law
and fixed pair. -/
theorem preservesThrough_iff {S : Type u} (P : S → Type u) (b : Nat) :
    PreservesThrough P b ↔
      (Nonempty (Tree P) →
        (2 ≤ b → ∀ a (i j : P a), i = j) ∧
        (3 ≤ b → ∀ i j : Sigma P, i = j)) := by
  constructor
  · intro h hne
    exact ⟨fun h2 => (preservesThrough_two_iff P).mp (PreservesThrough.mono h h2) hne,
           fun h3 => (preservesThrough_ge_three_iff P h3).mp h hne⟩
  · intro h
    by_cases h3 : 3 ≤ b
    · exact (preservesThrough_ge_three_iff P h3).mpr (fun hne => (h hne).2 h3)
    · by_cases h2 : 2 ≤ b
      · have hle : b ≤ 2 := by omega
        exact PreservesThrough.mono
          ((preservesThrough_two_iff P).mpr (fun hne => (h hne).1 h2)) hle
      · have hle : b ≤ 1 := by omega
        exact PreservesThrough.mono (preservesThrough_one P) hle

/-- For any fixed law `R` over a one-port signature `∀ i j : Sigma P, i = j`, single-hole
contextual equivalence coincides with two-way `FiniteTransfer` (since `FinitePorts P` is
automatic from `hP`). -/
theorem equiv_iff_finiteTransfer_of_one_port {S : Type u} {P : S → Type u} {V : Type u}
    (hP : ∀ i j : Sigma P, i = j) (R : Law P V) (t u : Tree P) :
    Equiv (Possible R) t u ↔
      FiniteTransfer R (Builds R t) (Builds R u) ∧ FiniteTransfer R (Builds R u) (Builds R t) :=
  ⟨fun heq =>
      ⟨finiteTransfer_of_one_port hP R heq,
       finiteTransfer_of_one_port hP R (fun c => (heq c).symm)⟩,
   fun ⟨htu, hut⟩ =>
      equiv_of_finiteTransfer R
        (finitePorts_of_subsingleton (fun _ i j => port_eq_of_one_port hP j i)) htu hut⟩

end Intrinsic.Formation
