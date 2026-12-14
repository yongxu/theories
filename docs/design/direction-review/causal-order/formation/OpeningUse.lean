import Openings
import RedirectEffect

/-!
# OpeningUse: Recovering Diagram Conditions from One-Step Cut Openings

Derives the maximality, distinct-alternative, direct-input, and full-extension feasibility
conditions used in `FixedChange` and `RobustChange` directly from a one-step opening
`OpensAfter` in `cutOrder (U.extend a s) R`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Adding `some n` as the final old node to complete `U` makes the appended step `none`
newly startable while `some p` is already present in the preceding live cut. -/
def OpensAfter (U : Diagram P N) (R : Law P V) (n p : N) (a : S) (s : P a → N) : Prop :=
  ∃ A B : LiveCut (U.extend a s) R,
    (cutOrder (U.extend a s) R).Atom A B ∧ B.holds (some n) ∧ ¬ A.holds (some n) ∧
    A.holds (some p) ∧ (∀ m, B.holds (some m)) ∧ CanStart B none ∧ ¬ CanStart A none

/-- Any `OpensAfter` witness is in particular an opening of `none` by `some n`. -/
theorem OpensAfter.opens {U : Diagram P N} {R : Law P V} {n p : N} {a : S} {s : P a → N}
    (h : OpensAfter U R n p a s) :
    Opens (U.extend a s) R (some n) none := by
  rcases h with ⟨A, B, hAB, hBn, hAn, _, _, hBnone, hAnone⟩
  exact ⟨A, B, hAB, hBn, hAn, hBnone, hAnone⟩

/-- On a well-founded past diagram `U`, `OpensAfter U R n p a s` holds if and only if
`n` is maximal in `U`, `p ≠ n`, `s` reads from `n`, and `U.extend a s` is feasible under `R`. -/
theorem opensAfter_iff (U : Diagram P N) (R : Law P V) (n p : N) (a : S) (s : P a → N)
    (hw : WellFounded U.Earlier) :
    OpensAfter U R n p a s ↔
      (∀ m, ¬ U.Earlier n m) ∧ p ≠ n ∧ (∃ i, s i = n) ∧ (U.extend a s).Feasible R := by
  have hwf : WellFounded (U.extend a s).Earlier := U.extend_wf a s hw
  constructor
  · rintro ⟨A, B, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩
    have hB := (atom_added hwf hAB hBn hAn).2
    have hmax : ∀ m, ¬ U.Earlier n m := by
      intro m hnm
      rcases (hB (some m)).mp (hBall m) with hAm | hEq
      · rcases hnm with ⟨i, hi⟩
        have hsrc : A.holds (some (U.src m i)) := A.closed (some m) hAm i
        rw [hi] at hsrc
        exact hAn hsrc
      · injection hEq with hmn
        rw [hmn] at hnm
        exact earlier_irrefl hw n (Relation.TransGen.single hnm)
    have hpn : p ≠ n := by
      intro hEq
      rw [hEq] at hAp
      exact hAn hAp
    have hsi : ∃ i, s i = n := by
      rcases ((newly_possible_iff hwf hAB hBn hAn none).mp ⟨hBnone, hAnone⟩).2 with ⟨i, hi⟩
      have hi' : some (s i) = some n := hi
      injection hi' with hEq
      exact ⟨i, hEq⟩
    have hfeas : (U.extend a s).Feasible R := by
      rcases hBnone with ⟨_, Y, hBY, hYnone⟩
      have hYall : ∀ k : Option N, Y.holds k := fun k =>
        match k with
        | none => hYnone
        | some m => hBY.1 (some m) (hBall m)
      exact ((U.extend a s).full_atCut R).mp
        (realized_of_subset Y (C := fun _ => True) (fun _ _ _ => True.intro) fun k _ => hYall k)
    exact ⟨hmax, hpn, hsi, hfeas⟩
  · rintro ⟨hmax, hpn, hsi, hfeas⟩
    let Y : LiveCut (U.extend a s) R := {
      holds := fun _ => True
      closed := fun _ _ _ => True.intro
      realized := ((U.extend a s).full_atCut R).mpr hfeas
    }
    have hnoneLast : Last (U.extend a s) Y.holds none := by
      refine ⟨True.intro, fun k _ hk => ?_⟩
      cases k with
      | none =>
        rcases hk with ⟨i, hi⟩
        have hi' : some (s i) = none := hi
        cases hi'
      | some m =>
        rcases hk with ⟨i, hi⟩
        have hi' : some (U.src m i) = none := hi
        cases hi'
    let B : LiveCut (U.extend a s) R := Y.withoutLast hnoneLast
    rcases atom_withoutLast hwf Y hnoneLast with ⟨hBY, hYnone, hnotBnone⟩
    have hBall : ∀ m, B.holds (some m) := fun m => ⟨True.intro, fun h => by cases h⟩
    have hBnone : CanStart B none := ⟨hnotBnone, Y, hBY, hYnone⟩
    have hnLast : Last (U.extend a s) B.holds (some n) := by
      refine ⟨hBall n, fun k hBk hnk => ?_⟩
      cases k with
      | none => exact hnotBnone hBk
      | some m =>
        rcases hnk with ⟨i, hi⟩
        have hi' : some (U.src m i) = some n := hi
        injection hi' with hEq
        exact hmax m ⟨i, hEq⟩
    let A : LiveCut (U.extend a s) R := B.withoutLast hnLast
    rcases atom_withoutLast hwf B hnLast with ⟨hAB, hBn, hAn⟩
    have hAp : A.holds (some p) := ⟨hBall p, fun h => by
      injection h with hEq
      exact hpn hEq⟩
    have hAnone : ¬ CanStart A none := by
      rcases hsi with ⟨i, hi⟩
      have hear : (U.extend a s).Earlier (some n) none := ⟨i, congrArg Option.some hi⟩
      exact ((newly_possible_iff hwf hAB hBn hAn none).mpr ⟨hBnone, hear⟩).2
    exact ⟨A, B, hAB, hBn, hAn, hAp, hBall, hBnone, hAnone⟩

/-- Rewriting `FixedChange` via the one-step cut-opening condition `OpensAfter`. -/
theorem fixedChange_iff_opening (R : Law P V) :
    FixedChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
        ∃ x : M → V, U.Runs R x ∧ (∃ z, R a (fun i => x (s i)) z) ∧
          ¬ ∃ z, R a (fun i => x (Diagram.redirect s n p i)) z := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, x, hrun, hok, hbad⟩
    have hfeas : (U.extend a s).Feasible R :=
      (U.extend_feasible_iff a s R).mpr ⟨x, hrun, hok⟩
    exact ⟨M, U, n, p, a, s, hw,
      (opensAfter_iff U R n p a s hw).mpr ⟨hmax, hpn, hsi, hfeas⟩,
      x, hrun, hok, hbad⟩
  · rintro ⟨M, U, n, p, a, s, hw, hopens, x, hrun, hok, hbad⟩
    rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨hmax, hpn, hsi, _⟩
    exact ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, x, hrun, hok, hbad⟩

/-- Rewriting `RobustChange` via the one-step cut-opening condition `OpensAfter`. -/
theorem robustChange_iff_opening (R : Law P V) :
    RobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
        ¬ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, hfeas, hnotfeas⟩
    exact ⟨M, U, n, p, a, s, hw,
      (opensAfter_iff U R n p a s hw).mpr ⟨hmax, hpn, hsi, hfeas⟩,
      hnotfeas⟩
  · rintro ⟨M, U, n, p, a, s, hw, hopens, hnotfeas⟩
    rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨hmax, hpn, hsi, hfeas⟩
    exact ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, hfeas, hnotfeas⟩

end Intrinsic.Formation
