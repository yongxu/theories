import OneSource
import FinitePrior

/-!
# OneSourceBoundary: Exact One-Port Boundaries for Finite Witnesses, Prior Stability, and Incompatibility

This module combines the one-port structural reductions in `OneSource` with the multi-port
separation witnesses in `PortConflict` and `JointFailure` to establish the following results
without assuming `FiniteOutputs R` or diagram finiteness:

- `redirected_failure_restrict_of_one_port`: under at most one port across the entire signature
  (`∀ i j : Sigma P, i = j`), any well-founded opening with failed redirection restricts to any
  downward-closed subset `A` containing `n` and `p` (without requiring `A` to be finite).
- `finiteRobustChange_of_one_port`: specializing `redirected_failure_restrict_of_one_port` to a
  finite downward-closed cover containing `n` and `p` yields `FiniteRobustChange R` without
  needing `FiniteOutputs R`.
- `no_successor_of_failed_redirect_of_one_port`: under a single global port, the failed
  redirection target `p` has no successor in `U` (`∀ m, ¬ U.Earlier p m`).
- `universal_prior_stability_iff`: across all carriers `V`, node types `N`, laws `R`, and
  well-founded openings `OpensAfter U R n p a s`, pre-occurrence availability
  `PriorAvailable U R n p a s` implies post-occurrence redirected feasibility
  `(U.extend a (Diagram.redirect s n p)).Feasible R` if and only if
  `Nonempty (Tree P) → ∀ i j : Sigma P, i = j`.
- `universal_incompatible_iff`: across all carriers `V` and (possibly nondeterministic) laws `R`,
  `RobustChange R → Incompatible R` holds universally if and only if
  `Nonempty (Tree P) → ∀ i j : Sigma P, i = j`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

private theorem nonempty_tree_of_wf {S N : Type u} {P : S → Type u}
    (U : Diagram P N) (hw : WellFounded U.Earlier) : Nonempty (Tree P) := by
  rcases U.unfolds_iff.mpr hw with ⟨t, _⟩
  exact ⟨t U.root⟩

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- Under a signature with at most one port across all constructors, any well-founded opening
whose redirected extension fails restricts to any downward-closed subset `A` containing `n`
and `p` (without requiring `A` to be finite), preserving the opening and the redirected failure
on the same history and occurrence. -/
theorem redirected_failure_restrict_of_one_port (hP : ∀ i j : Sigma P, i = j)
    {N : Type u} {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hbad : ¬ (U.extend a (Diagram.redirect s n p)).Feasible R)
    {A : N → Prop} (hA : U.Closed A) (hn : A n) (hpA : A p) :
    OpensAfter (U.restrict hA ⟨p, hpA⟩) R ⟨n, hn⟩ ⟨p, hpA⟩ a (fun _ => ⟨n, hn⟩) ∧
      ¬ ((U.restrict hA ⟨p, hpA⟩).extend a (fun _ => ⟨p, hpA⟩)).Feasible R := by
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, ⟨i₀, hi₀⟩, hfeas⟩
  have hs_const : ∀ j : P a, s j = n := fun j => by
    rw [port_eq_of_one_port hP i₀ j]
    exact hi₀
  have hred_eq : Diagram.redirect s n p = fun _ => p :=
    funext fun j => Diagram.redirect_eq s p (hs_const j)
  rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, z, hz⟩
  have hU : U.Feasible R := ⟨x, hx⟩
  have hnotpos : ¬ Possible R (.node a (fun _ => t p)) := by
    rw [hred_eq] at hbad
    intro hpos
    exact hbad ((constant_extension_iff_of_one_port hP i₀ ht hU p).mpr hpos)
  let p' : {m // A m} := ⟨p, hpA⟩
  let n' : {m // A m} := ⟨n, hn⟩
  let U' : Diagram P {m // A m} := U.restrict hA p'
  let s' : P a → {m // A m} := fun _ => n'
  have hw' : WellFounded U'.Earlier := U.restrict_wf hA p' hw
  have ht' : U'.Unfolds (fun m => t m.val) := fun m => ht m.val
  have hrun' : U'.Runs R (fun m => x m.val) := fun m => hx m.val
  have hU' : U'.Feasible R := ⟨fun m => x m.val, hrun'⟩
  have hfeas' : (U'.extend a s').Feasible R := by
    refine (U'.extend_feasible_iff a s' R).mpr ⟨fun m => x m.val, hrun', z, ?_⟩
    have hxs : (fun i => x (s i)) = (fun _ : P a => x n) :=
      funext fun i => congrArg x (hs_const i)
    rw [hxs] at hz
    exact hz
  have hopens' : OpensAfter U' R n' p' a s' := by
    refine (opensAfter_iff U' R n' p' a s' hw').mpr ⟨?_, ?_, ⟨i₀, rfl⟩, hfeas'⟩
    · intro m hm
      rcases hm with ⟨i, hi⟩
      exact hmax m.val ⟨i, congrArg Subtype.val hi⟩
    · intro hEq
      exact hpn (congrArg Subtype.val hEq)
  have hnotfeas' : ¬ (U'.extend a (fun _ => p')).Feasible R := by
    intro hok
    exact hnotpos ((constant_extension_iff_of_one_port hP i₀ ht' hU' p').mp hok)
  exact ⟨hopens', hnotfeas'⟩

/-- Under a signature with at most one port across all constructors, any run-robust
redirection failure `RobustChange R` restricts to a finitely covered well-founded witness
`FiniteRobustChange R`, without assuming `FiniteOutputs R`. -/
theorem finiteRobustChange_of_one_port (hP : ∀ i j : Sigma P, i = j) {R : Law P V}
    (h : RobustChange R) : FiniteRobustChange R := by
  rcases (robustChange_iff_opening R).mp h with ⟨M, U, n, p, a, s, hw, ho, hbad⟩
  rcases finite_closed_cover_gen (finitePorts_of_one_port hP) U hw [n, p] with
    ⟨A, hA, hcov, hmem⟩
  have hn : A n := hmem n (List.Mem.head [p])
  have hpA : A p := hmem p (List.Mem.tail n (List.Mem.head []))
  rcases redirected_failure_restrict_of_one_port hP hw ho hbad hA hn hpA with
    ⟨ho', hbad'⟩
  let p' : {m // A m} := ⟨p, hpA⟩
  let n' : {m // A m} := ⟨n, hn⟩
  let s' : P a → {m // A m} := fun _ => n'
  have hred' : Diagram.redirect s' n' p' = fun _ => p' :=
    funext fun j => Diagram.redirect_eq s' p' (rfl : s' j = n')
  refine ⟨{m // A m}, U.restrict hA p', n', p', a, s',
    U.restrict_wf hA p' hw, covered_subtype hcov p', ho', ?_⟩
  rw [hred']
  exact hbad'

/-- Under at most one port across the entire signature, if redirecting `n` to `p` fails across
every valid run of `U`, then `p` has no successor in `U`: any node `m` reading `p` would use
the unique ported constructor `a` on `x p`, making the redirected extension feasible. -/
theorem no_successor_of_failed_redirect_of_one_port (hP : ∀ i j : Sigma P, i = j)
    {N : Type u} {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s)
    (hbad : ¬ (U.extend a (Diagram.redirect s n p)).Feasible R) :
    ∀ m, ¬ U.Earlier p m := by
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨_, _, ⟨i₀, hi₀⟩, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, _⟩
  have hred : Diagram.redirect s n p = fun _ => p :=
    funext fun j => Diagram.redirect_eq s p ((congrArg s (port_eq_of_one_port hP i₀ j)).trans hi₀)
  rw [hred] at hbad
  rintro m ⟨j, hj⟩
  exact hbad ((U.extend_feasible_iff a (fun _ => p) R).mpr
    ⟨x, hx, x m, (congrArg (fun q => R a (fun _ => x q) (x m)) hj).mp
      (law_const_of_port hP i₀ j (hx m))⟩)

end

section

variable {S : Type u}

/-- Exact universal boundary for fixed-occurrence stability between pre-occurrence and
post-occurrence redirection: across all carriers, node types, local laws, and well-founded
openings, `PriorAvailable U R n p a s` implies `(U.extend a (Diagram.redirect s n p)).Feasible R`
if and only if `Sigma P` has at most one element whenever `Tree P` is nonempty. -/
theorem universal_prior_stability_iff (P : S → Type u) :
    (∀ (V N : Type u) (R : Law P V) (U : Diagram P N) (n p : N) (a : S) (s : P a → N),
      WellFounded U.Earlier → OpensAfter U R n p a s → PriorAvailable U R n p a s →
        (U.extend a (Diagram.redirect s n p)).Feasible R) ↔
      (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) := by
  constructor
  · intro hall hne i j
    apply Classical.byContradiction
    intro hij
    rcases exists_prior_conflict hne hij with
      ⟨R, _, _, M, U, n, p, a, s, hw, _, hopens, hprior, hnotfeas⟩
    exact hnotfeas (hall (ULift.{u} Bool) M R U n p a s hw hopens hprior)
  · intro hP _ _ _ U _ _ _ _ hw hopens hprior
    exact (priorAvailable_iff_redirected_of_one_port
      (hP (nonempty_tree_of_wf U hw)) hw hopens).mp hprior

/-- Exact universal boundary for reducing run-robust redirection failure to tree-level
incompatibility: across all carriers and (possibly nondeterministic) local laws,
`RobustChange R → Incompatible R` holds if and only if `Sigma P` has at most one element
whenever `Tree P` is nonempty. -/
theorem universal_incompatible_iff (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), RobustChange R → Incompatible R) ↔
      (Nonempty (Tree P) → ∀ i j : Sigma P, i = j) := by
  constructor
  · intro hall hne i j
    apply Classical.byContradiction
    intro hij
    rcases exists_compatible_robustChange hne hij with ⟨V, R, _, _, hninc, hrc⟩
    exact hninc (hall V R hrc)
  · intro hP _ R hrc
    have hne : Nonempty (Tree P) := by
      rcases hrc with ⟨_, U, _, _, _, _, hw, _⟩
      exact nonempty_tree_of_wf U hw
    exact (robustChange_iff_incompatible_of_one_port (hP hne) R).mp hrc

end

end Intrinsic.Formation
