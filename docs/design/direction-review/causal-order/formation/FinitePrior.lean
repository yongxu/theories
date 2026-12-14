import PriorChange
import FiniteOpening
import CutEvents

/-!
# FinitePrior: Equivalence of Finite Diagrams and Empty-Cut Reachable Openings

Connects `RobustChange`, `FiniteRobustChange`, `PriorAvailable`, and finite reachability
from the empty cut in `cutOrder (U.extend a s) R`:

- `robustChange_iff_finiteRobustChange`: under `FinitePorts P` and `FiniteOutputs R`,
  `RobustChange R` coincides with `FiniteRobustChange R`.
- `ReachableOpening U R n p a s`: strengthens `OpensAfter U R n p a s` by requiring the
  pre-`n` live cut `A` to be finitely reachable from the empty cut in
  `(cutOrder (U.extend a s) R).steps`.
- `reachableOpening_iff`: on a well-founded diagram `U`, `ReachableOpening U R n p a s`
  holds if and only if `U`'s node type is finitely covered (`Covered (fun _ : N => True)`)
  and `OpensAfter U R n p a s` holds.
- `finiteRobustChange_iff_reachable_prior`: rewrites `FiniteRobustChange R` directly in
  terms of a well-founded witness with `ReachableOpening U R n p a s` and
  `¬ PriorAvailable U R n p a s`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

/-- Under `FinitePorts P` and `FiniteOutputs R`, `RobustChange R` is equivalent to
`FiniteRobustChange R`. -/
theorem robustChange_iff_finiteRobustChange (R : Law P V) (hp : FinitePorts P)
    (hr : FiniteOutputs R) :
    RobustChange R ↔ FiniteRobustChange R :=
  robustChange_iff_finite_opening R hp hr

/-- A one-step opening `OpensAfter U R n p a s` whose pre-`n` live cut `A` is finitely
reachable from the empty cut in `(cutOrder (U.extend a s) R).steps`. -/
def ReachableOpening (U : Diagram P N) (R : Law P V) (n p : N) (a : S) (s : P a → N) : Prop :=
  ∃ A B : LiveCut (U.extend a s) R,
    (cutOrder (U.extend a s) R).steps.Reach (cutOrder (U.extend a s) R).root A ∧
    (cutOrder (U.extend a s) R).Atom A B ∧ B.holds (some n) ∧ ¬ A.holds (some n) ∧
    A.holds (some p) ∧ (∀ m, B.holds (some m)) ∧ CanStart B none ∧ ¬ CanStart A none

/-- On a well-founded diagram `U`, a one-step opening is finitely reachable from the empty
cut immediately before adding `some n` if and only if `U` has finitely covered node type
and admits `OpensAfter U R n p a s`. -/
theorem reachableOpening_iff {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (hw : WellFounded U.Earlier) :
    ReachableOpening U R n p a s ↔ Covered (fun _ : N => True) ∧ OpensAfter U R n p a s := by
  have hwf : WellFounded (U.extend a s).Earlier := U.extend_wf a s hw
  constructor
  · rintro ⟨A, B, hreach, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩
    rcases (root_reach_iff_covered hwf A).mp hreach with ⟨l, hl⟩
    have hB := (atom_added hwf hAB hBn hAn).2
    refine ⟨⟨n :: l.map (fun o : Option N => o.getD n), fun m _ => ?_⟩,
      ⟨A, B, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩⟩
    rcases (hB (some m)).mp (hBall m) with hAm | hEq
    · exact List.Mem.tail n (List.mem_map.mpr ⟨some m, hl (some m) hAm, rfl⟩)
    · injection hEq with hmn
      cases hmn
      exact List.Mem.head _
  · rintro ⟨hcov, A, B, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩
    refine ⟨A, B, ?_, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩
    exact (root_reach_iff_covered hwf A).mpr
      (FinitePred.subset (covered_option_of_covered hcov) fun _ _ => True.intro)

/-- `FiniteRobustChange R` holds if and only if some well-founded diagram witness has an
empty-cut-reachable opening `ReachableOpening U R n p a s` whose redirected target is not
prior-available (`¬ PriorAvailable U R n p a s`). -/
theorem finiteRobustChange_iff_reachable_prior (R : Law P V) :
    FiniteRobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ ReachableOpening U R n p a s ∧ ¬ PriorAvailable U R n p a s := by
  refine (finiteRobustChange_iff_prior R).trans ?_
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hcov, hopens, hno⟩
    exact ⟨M, U, n, p, a, s, hw, (reachableOpening_iff hw).mpr ⟨hcov, hopens⟩, hno⟩
  · rintro ⟨M, U, n, p, a, s, hw, hreach, hno⟩
    rcases (reachableOpening_iff hw).mp hreach with ⟨hcov, hopens⟩
    exact ⟨M, U, n, p, a, s, hw, hcov, hopens, hno⟩

end Intrinsic.Formation
