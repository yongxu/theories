import OpeningUse
import GeneratedChange

/-!
# PriorChange: From Post-Occurrence Redirection Failure to Pre-Occurrence Failure

This module proves an existential equivalence across witnesses between:
- post-occurrence robust redirection failure (`RobustChange R` and its finite-diagram
  variant `FiniteRobustChange R`): `U.extend a s` opens after a maximal occurrence `n`
  while redirecting `n` to `p` fails even when `n` itself remains present in `U`; and
- pre-occurrence redirection failure (`¬ PriorAvailable U R n p a s`): redirecting `n`
  to `p` already fails on `U \ {n}` before `n` occurs.

Scope and distinctions:
- When `n` is maximal in `U` and `p ≠ n`, neither `U.RunsOn R (fun m => m ≠ n) x` nor
  `Diagram.redirect s n p` reads `n`; at the same time, `U.RunsOn R (fun m => m ≠ n) x`
  retains every other constraint of `U`, including all prerequisites required to generate `n`.
- The equivalence is existential **across witnesses**, not an equivalence for a fixed
  occurrence `(U, n, p, a, s)`: the reverse direction (`PriorAvailable.of_redirected`) holds
  for the same diagram without extra hypotheses, whereas the forward direction duplicates `n`'s
  final step as a fresh maximal node `none` in `U.extend (U.op n) (U.src n)` (so the failure
  before `none` in the cloned diagram need not be a failure before the original occurrence `n`
  in `U`).
- Neither direction claims that redirection fails for all alternative choices `p`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Pre-occurrence availability of the redirected step: some assignment `x` obeys `R` on all
nodes of `U` other than `n` and allows `a` to fire after redirecting every `n`-port of `s`
to `p`. When `n` is maximal in `U` and `p ≠ n`, neither condition reads `x n`, while every
other constraint of `U` — including all prerequisites leading up to `n` — is retained. -/
def PriorAvailable (U : Diagram P N) (R : Law P V) (n p : N) (a : S) (s : P a → N) : Prop :=
  ∃ x : N → V, U.RunsOn R (fun m => m ≠ n) x ∧
    ∃ z, R a (fun i => x (Diagram.redirect s n p i)) z

/-- Finite-diagram variant of `RobustChange`: on some well-founded `Covered` diagram `U`,
`a` opens after `n` while `p` is already available, yet redirecting all `n`-ports of `s`
to `p` renders the extended diagram infeasible under `R`. -/
def FiniteRobustChange (R : Law P V) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
    WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧ OpensAfter U R n p a s ∧
      ¬ (U.extend a (Diagram.redirect s n p)).Feasible R

/-- Extending a `Covered` carrier `M` by `none` remains `Covered`. -/
theorem covered_option_of_covered {M : Type u} (h : Covered (fun _ : M => True)) :
    Covered (fun _ : Option M => True) := by
  rcases h with ⟨xs, hxs⟩
  refine ⟨none :: xs.map Option.some, fun o _ => ?_⟩
  cases o with
  | none => exact List.Mem.head (xs.map Option.some)
  | some m => exact List.Mem.tail none (List.mem_map.mpr ⟨m, hxs m True.intro, rfl⟩)

/-- If the redirected extension succeeds while keeping `n` in `U`, then it is already
available before `n` occurs (with no extra hypotheses on `U`, `n`, or `p`). -/
theorem PriorAvailable.of_redirected {U : Diagram P N} {R : Law P V} {n p : N} {a : S}
    {s : P a → N} (h : (U.extend a (Diagram.redirect s n p)).Feasible R) :
    PriorAvailable U R n p a s := by
  rcases (U.extend_feasible_iff a (Diagram.redirect s n p) R).mp h with ⟨x, hx, hz⟩
  exact ⟨x, fun m _ => hx m, hz⟩

/-- Any finite-diagram robust redirection failure is in particular a `RobustChange`. -/
theorem FiniteRobustChange.robust {R : Law P V} (h : FiniteRobustChange R) :
    RobustChange R := by
  rcases h with ⟨M, U, n, p, a, s, hw, _, hopens, hnotfeas⟩
  exact (robustChange_iff_opening R).mpr ⟨M, U, n, p, a, s, hw, hopens, hnotfeas⟩

private noncomputable def cloneWiring {I : Type u} (s : I → N) (n : N) : I → Option N :=
  open Classical in
  fun i => if s i = n then none else some (s i)

private theorem cloneWiring_eq {I : Type u} (s : I → N) {n : N} {i : I}
    (h : s i = n) : cloneWiring s n i = none := by
  unfold cloneWiring
  exact if_pos h

private theorem cloneWiring_ne {I : Type u} (s : I → N) {n : N} {i : I}
    (h : s i ≠ n) : cloneWiring s n i = some (s i) := by
  unfold cloneWiring
  exact if_neg h

private theorem redirect_cloneWiring {I : Type u} (s : I → N) (n p : N) (i : I) :
    Diagram.redirect (cloneWiring s n) none (some p) i = some (Diagram.redirect s n p i) := by
  by_cases h : s i = n
  · have hs' : cloneWiring s n i = none := cloneWiring_eq s h
    rw [Diagram.redirect_eq (cloneWiring s n) (some p) hs', Diagram.redirect_eq s p h]
  · have hs' : cloneWiring s n i = some (s i) := cloneWiring_ne s h
    have hs'_ne : cloneWiring s n i ≠ none := by
      rw [hs']
      intro hEq
      cases hEq
    rw [Diagram.redirect_ne (cloneWiring s n) (some p) hs'_ne, hs',
      Diagram.redirect_ne s p h]

private theorem extendVal_cloneWiring {I : Type u} (x : N → V) (s : I → N) (n : N) (i : I) :
    Diagram.extendVal x (x n) (cloneWiring s n i) = x (s i) := by
  by_cases h : s i = n
  · rw [cloneWiring_eq s h, h]
    rfl
  · rw [cloneWiring_ne s h]
    rfl

/-- Shared cloning construction: duplicating `n`'s final step as a fresh maximal node `none`
in `U.extend (U.op n) (U.src n)` turns post-occurrence infeasibility on `(U, n, p, a, s)` into
pre-occurrence failure `¬ PriorAvailable` at the cloned occurrence `none` on `Option N`. -/
private theorem clone_to_prior {U : Diagram P N} {R : Law P V} {n p : N} {a : S}
    {s : P a → N} (hw : WellFounded U.Earlier) (hopens : OpensAfter U R n p a s)
    (hnotfeas : ¬ (U.extend a (Diagram.redirect s n p)).Feasible R) :
    ∃ (U' : Diagram P (Option N)) (n' p' : Option N) (s' : P a → Option N),
      WellFounded U'.Earlier ∧ OpensAfter U' R n' p' a s' ∧
        ¬ PriorAvailable U' R n' p' a s' := by
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, _, ⟨i₀, hi₀⟩, hfeas⟩
  let U' : Diagram P (Option N) := U.extend (U.op n) (U.src n)
  let s' : P a → Option N := cloneWiring s n
  have hw' : WellFounded U'.Earlier := U.extend_wf (U.op n) (U.src n) hw
  have hfeas' : (U'.extend a s').Feasible R := by
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, z, hz⟩
    refine (U'.extend_feasible_iff a s' R).mpr ⟨Diagram.extendVal x (x n), ?_, z, ?_⟩
    · exact (U.extend_runs (U.op n) (U.src n) x (x n)).mpr ⟨hx, hx n⟩
    · have hxs : (fun i => Diagram.extendVal x (x n) (s' i)) = (fun i => x (s i)) :=
        funext (extendVal_cloneWiring x s n)
      rw [hxs]
      exact hz
  have hopens' : OpensAfter U' R none (some p) a s' :=
    (opensAfter_iff U' R none (some p) a s' hw').mpr
      ⟨extend_not_earlier_none U (U.op n) (U.src n),
       (by intro hEq; cases hEq),
       ⟨i₀, cloneWiring_eq s hi₀⟩,
       hfeas'⟩
  have hnotprior' : ¬ PriorAvailable U' R none (some p) a s' := by
    rintro ⟨y, hy, z, hz⟩
    refine hnotfeas ((U.extend_feasible_iff a (Diagram.redirect s n p) R).mpr
      ⟨fun m => y (some m), ?_, z, ?_⟩)
    · intro m
      exact hy (some m) (by intro hEq; cases hEq)
    · have hred : (fun i => y (Diagram.redirect s' none (some p) i)) =
          (fun i => y (some (Diagram.redirect s n p i))) :=
        funext fun i => congrArg y (redirect_cloneWiring s n p i)
      rw [hred] at hz
      exact hz
  exact ⟨U', none, some p, s', hw', hopens', hnotprior'⟩

/-- Existential equivalence across well-founded witnesses between post-occurrence robust
redirection failure (`RobustChange R`) and pre-occurrence redirection failure
(`¬ PriorAvailable`). The equivalence quantifies across witnesses: duplicating `n` produces
a new occurrence `none` on `Option M` rather than asserting pre-occurrence failure at the
original node `n` in `U`, and does not imply failure for every alternative `p`. -/
theorem robustChange_iff_prior (R : Law P V) :
    RobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧ ¬ PriorAvailable U R n p a s := by
  constructor
  · intro h
    rcases (robustChange_iff_opening R).mp h with ⟨M, U, n, p, a, s, hw, hopens, hnotfeas⟩
    rcases clone_to_prior hw hopens hnotfeas with ⟨U', n', p', s', hw', hopens', hnotprior⟩
    exact ⟨Option M, U', n', p', a, s', hw', hopens', hnotprior⟩
  · rintro ⟨M, U, n, p, a, s, hw, hopens, hnotprior⟩
    exact (robustChange_iff_opening R).mpr
      ⟨M, U, n, p, a, s, hw, hopens, fun hfeas => hnotprior (PriorAvailable.of_redirected hfeas)⟩

/-- Finite-diagram existential equivalence across `Covered` well-founded witnesses between
post-occurrence robust redirection failure (`FiniteRobustChange R`) and pre-occurrence
redirection failure (`¬ PriorAvailable`). As in `robustChange_iff_prior`, the witness passes
to `Option M` via cloning `n` and does not assert failure at the original `n` or for all `p`. -/
theorem finiteRobustChange_iff_prior (R : Law P V) :
    FiniteRobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧
          OpensAfter U R n p a s ∧ ¬ PriorAvailable U R n p a s := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hnotfeas⟩
    rcases clone_to_prior hw hopens hnotfeas with ⟨U', n', p', s', hw', hopens', hnotprior⟩
    exact ⟨Option M, U', n', p', a, s', hw', covered_option_of_covered hcov, hopens', hnotprior⟩
  · rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hnotprior⟩
    exact ⟨M, U, n, p, a, s, hw, hcov, hopens,
      fun hfeas => hnotprior (PriorAvailable.of_redirected hfeas)⟩

end Intrinsic.Formation
