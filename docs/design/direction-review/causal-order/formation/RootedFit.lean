import CommonTest
import SourceRoot
import SourceDescent
import Identification

/-!
# RootedFit: Exact Dichotomy for Fixed-Diagram Replacement on Rooted Open Diagrams

For a fixed well-founded rooted open diagram `E : Diagram (OpenPorts P) N`,
this module characterizes exactly when single-hole contextual equivalence
`Equiv (Possible R) x y` universally protects replacing source history `x` by
`y` across all laws `R`:

- `fits_of_no_open`: when `E` has no open-input (`none`) nodes, `E.Fits hw x y`
  holds unconditionally for all `x, y`.
- `noSharing_fed_iff`: whenever `E.fed x` is rooted, `(E.fed x).NoSharing`
  coincides with `E.OnePath`.
- `fits_iff_rooted`: when `E` is rooted and has at least one open input,
  `E.Fits hw x y ↔ x = y ∨ E.OnePath`.
- `fixed_rooted_iff`: removing `OnePath`, universal single-hole protection on a
  fixed well-founded rooted `E` holds if and only if `x = y`, `E` has no open
  inputs, or `E` is sharing-free with at most one open-input node.
- `isolates_iff_rooted`: whenever `E` is rooted with an open input and another
  history `y ≠ x` exists, a single tree-complete law `R` (quantified before all
  `y`, depending on `x`, not a single `R` simultaneously isolating every `x`)
  isolates `x` on `E` if and only if `¬ E.OnePath`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

/-- When `E` has no open-input (`none`) nodes, every history `y` fits `x` in `E`. -/
theorem fits_of_no_open (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hno : ∀ n, E.op n ≠ none) (x y : Tree P) : E.Fits hw x y := by
  refine (E.fits_iff_all_trees hw x y).mpr fun V R hall hx => ?_
  rcases hx with ⟨v, _, ⟨g, hg⟩⟩
  rcases hall y with ⟨w, hwy⟩
  refine ⟨w, hwy, ⟨g, (E.runs_pin_iff R w g).mpr ⟨fun n hn => False.elim (hno n hn), ?_⟩⟩⟩
  exact ((E.runs_pin_iff R v g).mp hg).2

/-- Whenever the spliced diagram `E.fed x` is rooted, it is sharing-free if and
only if `E` satisfies `OnePath`. -/
theorem noSharing_fed_iff (E : Diagram (OpenPorts P) N) (x : Tree P) (hr : (E.fed x).Rooted) :
    (E.fed x).NoSharing ↔ E.OnePath := by
  refine (noSharing_iff_address (E.fed x) hr).trans ((E.feasible_fed x (addressLaw P)).trans ?_)
  constructor
  · rintro ⟨q, _, hq⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, builds_addressLaw x q, hq⟩

/-- Exact dichotomy for `Fits` on a well-founded rooted open diagram with at
least one open input: `y` fits `x` in `E` iff either `x = y` or `E.OnePath`. -/
theorem fits_iff_rooted (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (ho : ∃ n, E.op n = none) (x y : Tree P) :
    E.Fits hw x y ↔ x = y ∨ E.OnePath := by
  have hrx : (E.fed x).Rooted := rooted_fed E hr ho x
  have hry : (E.fed y).Rooted := rooted_fed E hr ho y
  have hL : Hereditary (fun _ : Tree P => True) := by
    intro _ _ _ _
    trivial
  have himp :=
    (E.fed y).forall_feasible_imp_iff hL hry (E.unfolds_fed hw y)
      (E.fed x) hrx (E.unfolds_fed hw x) trivial
  constructor
  · intro hfit
    have hAB : ∀ (V : Type u) (R : Law P V),
        (∀ r, Possible R r ↔ True) → (E.fed x).Feasible R → (E.fed y).Feasible R := by
      intro V R hall hA
      exact (E.feasible_fed y R).mpr
        ((E.fits_iff_all_trees hw x y).mp hfit V R (fun r => (hall r).mpr trivial)
          ((E.feasible_fed x R).mp hA))
    rcases himp.mp hAB with ⟨_, hBns⟩ | ⟨f, hf⟩
    · exact Or.inr ((E.noSharing_fed_iff y hry).mp hBns)
    · rcases (E.fed x).eq_root_or_transGen_earlier hrx (f (E.fed y).root) with hroot | hdown
      · rcases ho with ⟨n, hn⟩
        rcases hr n with ⟨p, hp⟩
        exact Or.inl (eq_of_fed_mapsRoot E ⟨n, p, hp, hn⟩ ⟨f, hf, hroot⟩)
      · have hfree : (E.fed x).FreeAt (E.fed x).root :=
          freeAt_of_fed_descent E hw hf hdown
        have hAns : (E.fed x).NoSharing := (freeAt_root_iff (E.fed x) hrx).mp hfree
        exact Or.inr ((E.noSharing_fed_iff x hrx).mp hAns)
  · intro h
    rcases h with hxy | hone
    · rw [hxy]
      exact (E.fits_preorder hw).1 y
    · have hBns : (E.fed y).NoSharing := (E.noSharing_fed_iff y hry).mpr hone
      refine (E.fits_iff_all_trees hw x y).mpr fun V R hall hx => ?_
      have hB : (E.fed y).Feasible R :=
        himp.mpr (Or.inl ⟨trivial, hBns⟩) V R (fun r => ⟨fun _ => trivial, fun _ => hall r⟩)
          ((E.feasible_fed x R).mpr hx)
      exact (E.feasible_fed y R).mp hB

/-- Complete classification on a fixed well-founded rooted open diagram `E`:
single-hole contextual equivalence between `x` and `y` universally protects
replacing `x` by `y` in `E` iff `x = y`, `E` has no open inputs, or `E` has no
sharing and at most one open-input node. -/
theorem fixed_rooted_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (x y : Tree P) :
    (∀ (V : Type u) (R : Law P V), Equiv (Possible R) x y →
        MayUse R (Builds R x) E → MayUse R (Builds R y) E) ↔
      x = y ∨ (∀ n, E.op n ≠ none) ∨
        (E.NoSharing ∧ ∀ m n, E.op m = none → E.op n = none → m = n) := by
  refine (E.fixed_replacement_iff hw x y).trans ?_
  rcases Classical.em (∃ n, E.op n = none) with ho | hno'
  · have hnotno : ¬ ∀ n, E.op n ≠ none := fun hno =>
      let ⟨n, hn⟩ := ho
      hno n hn
    refine (E.fits_iff_rooted hw hr ho x y).trans ?_
    constructor
    · intro h
      rcases h with hxy | hone
      · exact Or.inl hxy
      · exact Or.inr (Or.inr ((onePath_iff E hr).mp hone))
    · intro h
      rcases h with hxy | hno | hns
      · exact Or.inl hxy
      · exact False.elim (hnotno hno)
      · exact Or.inr ((onePath_iff E hr).mpr hns)
  · have hno : ∀ n, E.op n ≠ none := fun n hn => hno' ⟨n, hn⟩
    exact ⟨fun _ => Or.inr (Or.inl hno), fun _ => E.fits_of_no_open hw hno x y⟩

/-- Isolation corollary on a well-founded rooted open diagram with an open input
and a distinct history `y ≠ x`: there exists a single tree-complete law `R`
(chosen for `x`, before all `y`; not one law isolating all `x` at once) under
which `E` accepts `y` iff `x = y`, precisely when `¬ E.OnePath`. -/
theorem isolates_iff_rooted (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (hr : E.Rooted) (ho : ∃ n, E.op n = none) (x : Tree P) (hne : ∃ y, x ≠ y) :
    (∃ (V : Type u) (R : Law P V),
        (∀ t, Possible R t) ∧ ∀ y, MayUse R (Builds R y) E ↔ x = y) ↔
      ¬ E.OnePath := by
  constructor
  · rintro ⟨V, R, hall, hiso⟩ hone
    rcases hne with ⟨y, hxy⟩
    have hfit : E.Fits hw x y := (E.fits_iff_rooted hw hr ho x y).mpr (Or.inr hone)
    have hx : MayUse R (Builds R x) E := (hiso x).mpr rfl
    have hy : MayUse R (Builds R y) E := (E.fits_iff_all_trees hw x y).mp hfit V R hall hx
    exact hxy ((hiso y).mp hy)
  · intro hnot
    rcases E.exists_common_test hw x with ⟨V, R, hall, _, hiff⟩
    refine ⟨V, R, hall, fun y => (hiff y).trans ((E.fits_iff_rooted hw hr ho x y).trans ?_)⟩
    exact ⟨fun h => h.elim id (fun hone => False.elim (hnot hone)), Or.inl⟩

end Intrinsic.Formation.Diagram
