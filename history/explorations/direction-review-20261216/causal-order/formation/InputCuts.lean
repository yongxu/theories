import OpeningUse

/-!
# InputCuts: Real Frontier Tuples and Cut-Level Startability Before an Appended Step

Connects a single valid run `x` of a past diagram `U : Diagram P N` directly to the realized
frontier cut `U.before a s hf : LiveCut (U.extend a s) R` consisting of all old nodes `some m`
(excluding the appended root `none`):

- `Diagram.beforeCut` selects all old nodes `some m` and excludes `none`; closure under
  `(U.extend a s).Earlier` holds unconditionally without well-foundedness.
- `Diagram.before` packages this cut as a `LiveCut (U.extend a s) R` from any `hf : U.Feasible R`,
  and `eq_before_of_holds` identifies every live cut containing all `some m` and excluding `none`
  (in particular the upper cut `B` of `OpensAfter`) with `U.before a s hf`.
- `Diagram.beforeTuple` restricts any `x : N → V` to the frontier of `U.before a s hf`.
  `before_atCut_iff` shows that realized frontier tuples at `U.before a s hf` are precisely the
  restrictions `U.beforeTuple a s x` of valid runs `U.Runs R x`, and `before_admits_iff` shows
  that `(U.extend a s).Admits R (U.beforeTuple a s x) none` coincides with
  `∃ z, R a (fun i => x (s i)) z`.
- `canStart_before_iff` proves unconditionally (without well-foundedness) that
  `CanStart (U.before a s hf) none ↔ (U.extend a s).Feasible R`.
- Combining these with `fixedChange_iff_opening` and `robustChange_iff_opening` yields
  `fixedChange_iff_cut` and `robustChange_iff_cut`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- The cut of `U.extend a s` holding on every old node `some m` and excluding `none`. -/
def Diagram.beforeCut : Option N → Prop
  | none => False
  | some _ => True

private def oldNode (d : N) : Option N → N
  | none => d
  | some m => m

/-- Restrict an assignment `x : N → V` on `U` to the frontier of the old-node cut
`Diagram.beforeCut` in `U.extend a s`. -/
def Diagram.beforeTuple (U : Diagram P N) (a : S) (s : P a → N) (x : N → V) :
    (U.extend a s).Frontier Diagram.beforeCut → V :=
  fun j => x (oldNode U.root j.val)

private theorem beforeCut_closed (U : Diagram P N) (a : S) (s : P a → N) :
    (U.extend a s).Closed Diagram.beforeCut := by
  intro o ho _
  cases o with
  | none => exact False.elim ho
  | some _ => exact True.intro

private theorem beforeCut_atCut_iff (U : Diagram P N) (a : S) (s : P a → N) (R : Law P V)
    (t : (U.extend a s).Frontier Diagram.beforeCut → V) :
    (U.extend a s).atCut (beforeCut_closed U a s) R t ↔
      ∃ x : N → V, U.Runs R x ∧ t = U.beforeTuple a s x := by
  constructor
  · rintro ⟨f, hf, htf⟩
    refine ⟨fun m => f ⟨some m, True.intro⟩, fun m => hf ⟨some m, True.intro⟩, ?_⟩
    funext j
    rcases j with ⟨o, ho⟩
    cases o with
    | none => exact False.elim ho.1
    | some m => exact htf ⟨some m, ho⟩
  · rintro ⟨x, hx, rfl⟩
    let f : {o : Option N // Diagram.beforeCut o} → V := fun o => x (oldNode U.root o.val)
    refine ⟨f, ?_, fun _ => rfl⟩
    intro o
    rcases o with ⟨o, ho⟩
    cases o with
    | none => exact False.elim ho
    | some m => exact hx m

/-- The live cut of `U.extend a s` containing all old nodes `some m` and excluding `none`,
realized from any feasibility witness `hf : U.Feasible R`. -/
def Diagram.before (U : Diagram P N) (a : S) (s : P a → N) {R : Law P V}
    (hf : U.Feasible R) : LiveCut (U.extend a s) R where
  holds := Diagram.beforeCut
  closed := beforeCut_closed U a s
  realized := by
    rcases hf with ⟨x, hx⟩
    exact ⟨U.beforeTuple a s x,
      (beforeCut_atCut_iff U a s R (U.beforeTuple a s x)).mpr ⟨x, hx, rfl⟩⟩

/-- Realized frontier tuples at `U.before a s hf` are precisely the restrictions
`U.beforeTuple a s x` of valid runs `U.Runs R x`. -/
theorem before_atCut_iff (U : Diagram P N) (a : S) (s : P a → N) {R : Law P V}
    (hf : U.Feasible R)
    (t : (U.extend a s).Frontier (U.before a s hf).holds → V) :
    (U.extend a s).atCut (U.before a s hf).closed R t ↔
      ∃ x : N → V, U.Runs R x ∧ t = U.beforeTuple a s x :=
  beforeCut_atCut_iff U a s R t

/-- The frontier tuple `U.beforeTuple a s x` admits the appended root `none` in
`U.extend a s` if and only if `R` permits some output at `a` from `fun i => x (s i)`. -/
theorem before_admits_iff (U : Diagram P N) (a : S) (s : P a → N) (R : Law P V) (x : N → V) :
    (U.extend a s).Admits R (U.beforeTuple a s x) none ↔ ∃ z, R a (fun i => x (s i)) z := by
  constructor
  · rintro ⟨_, z, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨fun h => h, fun _ => True.intro⟩, z, hz⟩

/-- The appended root `none` can start immediately after `U.before a s hf` if and only if
`U.extend a s` is feasible under `R` (without requiring well-foundedness of `U.Earlier`). -/
theorem canStart_before_iff (U : Diagram P N) (a : S) (s : P a → N) {R : Law P V}
    (hf : U.Feasible R) :
    CanStart (U.before a s hf) none ↔ (U.extend a s).Feasible R := by
  constructor
  · rintro ⟨_, Y, hBY, hYnone⟩
    have hYall : ∀ o : Option N, Y.holds o := fun o =>
      match o with
      | none => hYnone
      | some m => hBY.1 (some m) True.intro
    exact ((U.extend a s).full_atCut R).mp
      (realized_of_subset Y (C := fun _ => True) (fun _ _ _ => True.intro) fun o _ => hYall o)
  · intro hfeas
    let full : LiveCut (U.extend a s) R := {
      holds := fun _ => True
      closed := fun _ _ _ => True.intro
      realized := ((U.extend a s).full_atCut R).mpr hfeas
    }
    have hatom : (cutOrder (U.extend a s) R).Atom (U.before a s hf) full := by
      refine ⟨fun _ _ => True.intro, ?_, ?_⟩
      · intro hEq
        have hnone : full.holds none := True.intro
        rw [← hEq] at hnone
        exact hnone
      · intro Z hBZ _
        by_cases hZnone : Z.holds none
        · refine Or.inr (LiveCut.ext fun o => ⟨fun _ => True.intro, fun _ => ?_⟩)
          cases o with
          | none => exact hZnone
          | some m => exact hBZ (some m) True.intro
        · refine Or.inl (LiveCut.ext fun o => ⟨fun hZo => ?_, hBZ o⟩)
          cases o with
          | none => exact False.elim (hZnone hZo)
          | some _ => exact True.intro
    exact ⟨fun h => h, full, hatom, True.intro⟩

/-- Any live cut of `U.extend a s` containing every old node `some m` and excluding `none`
equals `U.before a s hf`. In particular, the upper cut `B` witnessing `OpensAfter` is
precisely `U.before a s hf`. -/
theorem eq_before_of_holds {U : Diagram P N} {a : S} {s : P a → N} {R : Law P V}
    (hf : U.Feasible R) {B : LiveCut (U.extend a s) R}
    (hall : ∀ m, B.holds (some m)) (hnone : ¬ B.holds none) :
    B = U.before a s hf := by
  apply LiveCut.ext
  intro o
  cases o with
  | none => exact ⟨hnone, False.elim⟩
  | some m => exact ⟨fun _ => True.intro, fun _ => hall m⟩

/-- Rewriting `FixedChange` via `OpensAfter` and cut-level admissibility of the shared run's
frontier tuples `U.beforeTuple a s x` and `U.beforeTuple a (Diagram.redirect s n p) x`
(both realized on their respective `before` cuts by `before_atCut_iff`). -/
theorem fixedChange_iff_cut (R : Law P V) :
    FixedChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
        ∃ x : M → V, U.Runs R x ∧
          (U.extend a s).Admits R (U.beforeTuple a s x) none ∧
          ¬ (U.extend a (Diagram.redirect s n p)).Admits R
            (U.beforeTuple a (Diagram.redirect s n p) x) none := by
  rw [fixedChange_iff_opening R]
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hopens, x, hx, hok, hbad⟩
    refine ⟨M, U, n, p, a, s, hw, hopens, x, hx,
      (before_admits_iff U a s R x).mpr hok, ?_⟩
    intro hbadAdm
    exact hbad ((before_admits_iff U a (Diagram.redirect s n p) R x).mp hbadAdm)
  · rintro ⟨M, U, n, p, a, s, hw, hopens, x, hx, hokAdm, hbadAdm⟩
    refine ⟨M, U, n, p, a, s, hw, hopens, x, hx,
      (before_admits_iff U a s R x).mp hokAdm, ?_⟩
    intro hbad
    exact hbadAdm ((before_admits_iff U a (Diagram.redirect s n p) R x).mpr hbad)

/-- Rewriting `RobustChange` via `OpensAfter` and cut-level non-startability at
`U.before a (Diagram.redirect s n p) hf`. -/
theorem robustChange_iff_cut (R : Law P V) :
    RobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M) (hf : U.Feasible R),
        WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
        ¬ CanStart (U.before a (Diagram.redirect s n p) hf) none := by
  rw [robustChange_iff_opening R]
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hopens, hnotfeas⟩
    have hfeas : (U.extend a s).Feasible R := ((opensAfter_iff U R n p a s hw).mp hopens).2.2.2
    rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, _⟩
    have hf : U.Feasible R := ⟨x, hx⟩
    refine ⟨M, U, n, p, a, s, hf, hw, hopens, ?_⟩
    intro hcan
    exact hnotfeas ((canStart_before_iff U a (Diagram.redirect s n p) hf).mp hcan)
  · rintro ⟨M, U, n, p, a, s, hf, hw, hopens, hnotcan⟩
    refine ⟨M, U, n, p, a, s, hw, hopens, ?_⟩
    intro hfeas
    exact hnotcan ((canStart_before_iff U a (Diagram.redirect s n p) hf).mpr hfeas)

end Intrinsic.Formation
