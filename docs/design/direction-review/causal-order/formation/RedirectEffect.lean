import NextWiring
import SourceChange

/-!
# RedirectEffect: Diagram-Level Source Redirection vs. Value-Level Source Gaps

Given a well-founded past diagram `U`, a maximal node `n` (supplying no inputs to any existing
node of `U`), a distinct existing node `p`, and a new event `a` with wiring `s : P a → M` that
reads `n` on at least one port (possibly repeatedly, with no finiteness assumption on `P a`),
redirecting every `n`-port of `a` to `p` raises two distinct questions:

- `FixedChange R`: keeping a single valid run `x` of `U` fixed, `a` can fire from `s` under `x`
  but cannot fire after redirecting all `n`-reads of `s` to `p`.
- `RobustChange R`: `U.extend a s` is feasible under `R`, whereas `U.extend a (Diagram.redirect s n p)`
  is infeasible even when `U` is allowed to choose an arbitrary valid run.

Main results:
- `redirect_feasible_iff`: for any diagram `U`, constructor `a`, wiring `s`, and nodes `n, p`,
  feasibility of `U.extend a (Diagram.redirect s n p)` is equivalent to existence of a run `x`
  of `U` and a fireable input tuple `g` matching `x p` on `n`-ports and `x (s i)` elsewhere.
- `RobustChange.fixed`: `RobustChange R` always implies `FixedChange R`.
- `robustChange_iff_fixed`: under `Determinate R`, `RobustChange R` and `FixedChange R` coincide.
- `FixedChange.sourceGap`: any `FixedChange R` induces a value-level `SourceGap R` via unfolding
  and reachability of realized values (`U.unfolds_iff`, `U.runs_builds`, `reachableValue_iff`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Fixed-diagram characterization of feasibility after redirecting every `n`-reading port of `s`
to `p`: `U.extend a (Diagram.redirect s n p)` is feasible under `R` if and only if `U` admits a
run `x` and `a` can fire on an input tuple `g` that reads `x p` on ports wired to `n` and
`x (s i)` on all other ports. -/
theorem redirect_feasible_iff (U : Diagram P N) (a : S) (s : P a → N) (n p : N) (R : Law P V) :
    (U.extend a (Diagram.redirect s n p)).Feasible R ↔
      ∃ (x : N → V) (g : P a → V), U.Runs R x ∧
        (∀ i, s i = n → g i = x p) ∧ (∀ i, s i ≠ n → g i = x (s i)) ∧ ∃ z, R a g z := by
  rw [U.extend_feasible_iff a (Diagram.redirect s n p) R]
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨x, fun i => x (Diagram.redirect s n p i), hx,
      fun i hi => congrArg x (Diagram.redirect_eq s p hi),
      fun i hi => congrArg x (Diagram.redirect_ne s p hi),
      hz⟩
  · rintro ⟨x, g, hx, heq, hne, hz⟩
    have hg : g = fun i => x (Diagram.redirect s n p i) := by
      funext i
      rcases Classical.em (s i = n) with hi | hi
      · exact (heq i hi).trans (congrArg x (Diagram.redirect_eq s p hi)).symm
      · exact (hne i hi).trans (congrArg x (Diagram.redirect_ne s p hi)).symm
    rw [hg] at hz
    exact ⟨x, hx, hz⟩

/-- Fixed-run redirection effect: on some well-founded diagram `U` with a maximal node `n` and
distinct node `p`, some valid run `x` of `U` allows a new event `a` wired by `s` (which reads `n`
at least once) to fire, yet blocks `a` once all `n`-ports of `s` are redirected to `p`. -/
def FixedChange (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ (∀ m, ¬ U.Earlier n m) ∧ p ≠ n ∧ (∃ i, s i = n) ∧
    ∃ x : M → V, U.Runs R x ∧
      (∃ z, R a (fun i => x (s i)) z) ∧
      ¬ ∃ z, R a (fun i => x (Diagram.redirect s n p i)) z

/-- Run-robust redirection effect: on some well-founded diagram `U` with a maximal node `n` and
distinct node `p`, extending `U` by `a` wired via `s` (which reads `n` at least once) is feasible,
whereas redirecting all `n`-ports of `s` to `p` renders the extended diagram infeasible across
every valid run of `U`. -/
def RobustChange (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ (∀ m, ¬ U.Earlier n m) ∧ p ≠ n ∧ (∃ i, s i = n) ∧
    (U.extend a s).Feasible R ∧ ¬ (U.extend a (Diagram.redirect s n p)).Feasible R

/-- Any run-robust redirection effect restricts to a fixed-run redirection effect on any witnessing
run of the feasible original extension. -/
theorem RobustChange.fixed {R : Law P V} (h : RobustChange R) : FixedChange R := by
  rcases h with ⟨M, U, n, p, a, s, hwf, hmax, hne, huse, hfeas, hnfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, hz⟩
  refine ⟨M, U, n, p, a, s, hwf, hmax, hne, huse, x, hx, hz, ?_⟩
  intro hzr
  exact hnfeas ((U.extend_feasible_iff a (Diagram.redirect s n p) R).mpr ⟨x, hx, hzr⟩)

/-- Under a determinate law, a well-founded past diagram admits at most one run, so run-robust
and fixed-run redirection effects coincide. -/
theorem robustChange_iff_fixed {R : Law P V} (hR : Determinate R) :
    RobustChange R ↔ FixedChange R := by
  constructor
  · exact RobustChange.fixed
  · rintro ⟨M, U, n, p, a, s, hwf, hmax, hne, huse, x, hx, hz, hnz⟩
    refine ⟨M, U, n, p, a, s, hwf, hmax, hne, huse,
      (U.extend_feasible_iff a s R).mpr ⟨x, hx, hz⟩, ?_⟩
    intro hr
    rcases (U.extend_feasible_iff a (Diagram.redirect s n p) R).mp hr with ⟨y, hy, hzy⟩
    have hyx : y = x := U.runs_unique_of_determinate hwf hR hy hx
    rw [hyx] at hzy
    exact hnz hzy

/-- Every fixed-run redirection effect yields a value-level `SourceGap`: unfolding the well-founded
diagram `U` shows that every value realized by `x` is reachable under `R`, and redirecting `n` to
`p` changes only `x n` to `x p` on ports wired to `n`. -/
theorem FixedChange.sourceGap {R : Law P V} (h : FixedChange R) : SourceGap R := by
  rcases h with ⟨M, U, n, p, a, s, hwf, _, _, _, x, hx, hz, hnz⟩
  rcases U.unfolds_iff.mpr hwf with ⟨t, ht⟩
  have hreach : ∀ m : M, ReachableValue R (x m) := fun m =>
    (reachableValue_iff R (x m)).mpr ⟨t m, U.runs_builds ht hx m⟩
  refine ⟨a, fun i => x (s i), fun i => x (Diagram.redirect s n p i), x n, x p,
    fun i => hreach (s i), fun i => hreach (Diagram.redirect s n p i), ?_, hz, hnz⟩
  intro i
  rcases Classical.em (s i = n) with hi | hi
  · exact Or.inr ⟨congrArg x hi, congrArg x (Diagram.redirect_eq s p hi)⟩
  · exact Or.inl (congrArg x (Diagram.redirect_ne s p hi).symm)

end Intrinsic.Formation
