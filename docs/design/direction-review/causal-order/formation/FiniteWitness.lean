import OneSourceBoundary
import InfinitePast
import UnboundedPorts
import FiniteUse

/-!
# FiniteWitness: Exact Cross-Law Signature Boundary for Finite Change Witnesses

This compact synthesis connects `OneSourceBoundary`, `InfinitePast`, `UnboundedPorts`,
`FiniteUse`, and `FinitePrior`:

- `universal_incompatible_to_change_iff` / `universal_incompatible_to_finite_iff`: unlike
  `RobustChange R → Incompatible R` (one global port), `Incompatible R` universally implies
  `RobustChange R` (and `FiniteRobustChange R`) iff `Nonempty (Tree P) → FinitePorts P`.
- `universal_finite_change_iff`: across all carriers `V : Type u` and local formation laws
  `R : Law P V`, every `RobustChange R` admits a finitely covered witness
  `FiniteRobustChange R` if and only if `P` has at most one port overall whenever `Tree P`
  is nonempty (`Nonempty (Tree P) → ∀ i j : Sigma P, i = j`).
- `robustChange_imp_finite_iff_reachable_prior`: for a fixed law `R`, rewriting both sides
  through `robustChange_iff_prior` and `finiteRobustChange_iff_reachable_prior` expresses
  `RobustChange R → FiniteRobustChange R` as passing from any well-founded pre-occurrence
  redirection failure (`OpensAfter` with `¬ PriorAvailable`) to another well-founded
  pre-occurrence failure witness that is finitely reachable from the empty cut
  (`ReachableOpening` with `¬ PriorAvailable`).
- `universal_reachable_prior_iff_finite_use`: eliminates the common signature condition
  between `universal_finite_change_iff` and `finite_use_boundary`, showing that the
  universal cross-law boundary for empty-cut-reachable pre-occurrence failure witnesses
  coincides with the universal cross-law boundary from single-hole contextual equivalence
  `Equiv (Possible R)` to finite shared-diagram substitutability `FiniteTransfer`.
  This is an equivalence of universal cross-law signature boundaries over `P`, not a
  pointwise equivalence for a fixed diagram or a fixed law `R`.
- `universal_finite_prior_finiteOutputs_iff`: connects the `FiniteOutputs R`-restricted
  empty-cut-reachable pre-occurrence failure principle back to
  `universal_finite_change_finiteOutputs_iff P` (`Nonempty (Tree P) → FinitePorts P`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem nonempty_tree_of_incompatible {S V : Type u} {P : S → Type u} {R : Law P V}
    (h : Incompatible R) : Nonempty (Tree P) :=
  Classical.byContradiction fun hne =>
    (incompatible_iff_not_free R).mp h fun a _ f _ => False.elim (hne ⟨Tree.node a f⟩)

/-- Across all carriers `V` and laws `R : Law P V`, `Incompatible R` implies `RobustChange R`
iff `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_incompatible_to_change_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Incompatible R → RobustChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) :=
  ⟨fun hall => (universal_robustChange_iff P).mp fun V R hd hgap =>
      hall V R (incompatible_of_localGap hd hgap),
    fun hfin _ _ hinc => hinc.robustChange (hfin (nonempty_tree_of_incompatible hinc))⟩

/-- Across all carriers `V` and laws `R : Law P V`, `Incompatible R` implies
`FiniteRobustChange R` iff `FinitePorts P` holds whenever `Tree P` is nonempty. -/
theorem universal_incompatible_to_finite_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Incompatible R → FiniteRobustChange R) ↔
      (Nonempty (Tree P) → FinitePorts P) :=
  ⟨fun hall => (universal_incompatible_to_change_iff P).mp fun V R hinc => (hall V R hinc).robust,
    fun hfin _ _ hinc => hinc.finiteRobustChange (hfin (nonempty_tree_of_incompatible hinc))⟩

/-- Across all carriers `V` and local laws `R : Law P V`, every `RobustChange R` admits a
finitely covered witness `FiniteRobustChange R` if and only if `P` has at most one port
overall whenever `Tree P` is nonempty. -/
theorem universal_finite_change_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), RobustChange R → FiniteRobustChange R) ↔
      (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) := by
  constructor
  · intro hall ht i j
    apply Classical.byContradiction
    intro hne
    have hdiff : i ≠ j := hne
    rcases exists_infinite_only_change ht hdiff with ⟨R, _, hrob, hnotfin⟩
    exact hnotfin (hall _ R hrob)
  · intro hP V R hrob
    have hne : Nonempty (Tree P) := by
      rcases hrob with ⟨_, U, _, _, _, _, hw, _⟩
      rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
      exact ⟨t U.root⟩
    exact finiteRobustChange_of_one_port (hP hne) hrob

/-- For a fixed law `R`, `RobustChange R → FiniteRobustChange R` holds if and only if every
well-founded pre-occurrence redirection failure (`OpensAfter` with `¬ PriorAvailable`)
yields another well-founded pre-occurrence failure witness whose opening is finitely
reachable from the empty cut (`ReachableOpening` with `¬ PriorAvailable`). -/
theorem robustChange_imp_finite_iff_reachable_prior {S : Type u} {P : S → Type u} {V : Type u}
    (R : Law P V) :
    (RobustChange R → FiniteRobustChange R) ↔
      ∀ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier → OpensAfter U R n p a s → ¬ PriorAvailable U R n p a s →
          ∃ (M' : Type u) (U' : Diagram P M') (n' p' : M') (a' : S) (s' : P a' → M'),
            WellFounded U'.Earlier ∧ ReachableOpening U' R n' p' a' s' ∧
              ¬ PriorAvailable U' R n' p' a' s' := by
  constructor
  · intro h M U n p a s hw hopens hno
    exact (finiteRobustChange_iff_reachable_prior R).mp
      (h ((robustChange_iff_prior R).mpr ⟨M, U, n, p, a, s, hw, hopens, hno⟩))
  · intro h hrob
    rcases (robustChange_iff_prior R).mp hrob with ⟨M, U, n, p, a, s, hw, hopens, hno⟩
    exact (finiteRobustChange_iff_reachable_prior R).mpr (h M U n p a s hw hopens hno)

/-- Cross-law signature-boundary equivalence: passing from any well-founded pre-occurrence
redirection failure to an empty-cut-reachable pre-occurrence failure witness across all
carriers `V` and laws `R` holds for a signature `P` if and only if single-hole contextual
equivalence `Equiv (Possible R)` universally implies finite shared-diagram substitutability
`FiniteTransfer`. Both sides share the exact signature boundary
`Nonempty (Tree P) → ∀ i j : Sigma P, i = j`; this is a cross-law equivalence on `P`, not
a claim about a single fixed diagram or fixed law. -/
theorem universal_reachable_prior_iff_finite_use {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V) (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
      WellFounded U.Earlier → OpensAfter U R n p a s → ¬ PriorAvailable U R n p a s →
        ∃ (M' : Type u) (U' : Diagram P M') (n' p' : M') (a' : S) (s' : P a' → M'),
          WellFounded U'.Earlier ∧ ReachableOpening U' R n' p' a' s' ∧
            ¬ PriorAvailable U' R n' p' a' s') ↔
      (∀ (V : Type u) (R : Law P V) (t u : Tree P), Equiv (Possible R) t u →
        FiniteTransfer R (Builds R t) (Builds R u)) := by
  have hprior :
      (∀ (V : Type u) (R : Law P V) (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier → OpensAfter U R n p a s → ¬ PriorAvailable U R n p a s →
          ∃ (M' : Type u) (U' : Diagram P M') (n' p' : M') (a' : S) (s' : P a' → M'),
            WellFounded U'.Earlier ∧ ReachableOpening U' R n' p' a' s' ∧
              ¬ PriorAvailable U' R n' p' a' s') ↔
        (∀ (V : Type u) (R : Law P V), RobustChange R → FiniteRobustChange R) := by
    constructor
    · intro h V R
      exact (robustChange_imp_finite_iff_reachable_prior R).mpr (h V R)
    · intro h V R
      exact (robustChange_imp_finite_iff_reachable_prior R).mp (h V R)
  exact hprior.trans ((universal_finite_change_iff P).trans (finite_use_boundary P).symm)

/-- Under pointwise finite outputs `FiniteOutputs R`, passing across all carriers `V` and
laws `R` from any well-founded pre-occurrence redirection failure to an empty-cut-reachable
pre-occurrence failure witness holds if and only if `FinitePorts P` holds whenever
`Tree P` is nonempty. -/
theorem universal_finite_prior_finiteOutputs_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), FiniteOutputs R →
      ∀ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier → OpensAfter U R n p a s → ¬ PriorAvailable U R n p a s →
          ∃ (M' : Type u) (U' : Diagram P M') (n' p' : M') (a' : S) (s' : P a' → M'),
            WellFounded U'.Earlier ∧ ReachableOpening U' R n' p' a' s' ∧
              ¬ PriorAvailable U' R n' p' a' s') ↔
      (Nonempty (Tree P) → FinitePorts P) := by
  have hprior :
      (∀ (V : Type u) (R : Law P V), FiniteOutputs R →
        ∀ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
          WellFounded U.Earlier → OpensAfter U R n p a s → ¬ PriorAvailable U R n p a s →
            ∃ (M' : Type u) (U' : Diagram P M') (n' p' : M') (a' : S) (s' : P a' → M'),
              WellFounded U'.Earlier ∧ ReachableOpening U' R n' p' a' s' ∧
                ¬ PriorAvailable U' R n' p' a' s') ↔
        (∀ (V : Type u) (R : Law P V), FiniteOutputs R →
          RobustChange R → FiniteRobustChange R) := by
    constructor
    · intro h V R hfin
      exact (robustChange_imp_finite_iff_reachable_prior R).mpr (h V R hfin)
    · intro h V R hfin
      exact (robustChange_imp_finite_iff_reachable_prior R).mp (h V R hfin)
  exact hprior.trans (universal_finite_change_finiteOutputs_iff P)

end Intrinsic.Formation
