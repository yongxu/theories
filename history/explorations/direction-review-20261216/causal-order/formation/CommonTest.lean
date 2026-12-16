import FixedDiagram

/-!
# CommonTest: Single Common Test Law and Quantifier Exchange for Fixed Open Diagrams

For a fixed well-founded open diagram `E : Diagram (OpenPorts P) N` and an
original history `x : Tree P`, this module establishes a true quantifier
exchange over candidate replacement histories `y : Tree P`:

- `fits_iff_all_trees` characterizes `E.Fits hw x y` by tree-complete laws
  (`∀ t, Possible R t`), eliminating the pair-dependent equivalence premise.
- `fits_preorder` deduces that `E.Fits hw` is a preorder on `Tree P`.
- `exists_common_test` constructs a single (possibly infinite) test law `R`
  before all `y`, using `((E.fed x).withCopies (fun t => t)).incidence`, that
  simultaneously decides `E.Fits hw x y` for every `y : Tree P`.
- `fixed_menu_iff` exchanges quantifiers over any menu `Y : Tree P → Prop`
  (empty, finite, or infinite): guaranteeing some working `y` in `Y` for every
  law where all `y` in `Y` are contextually equivalent to `x` is equivalent to
  pre-selecting one uniform `y` in `Y` with `E.Fits hw x y`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

/-- Tree-complete characterization of `E.Fits hw x y`: `y` fits `x` in `E` if
and only if every tree-complete law (`∀ t, Possible R t`) under which `E` may
use `x` also allows `E` to use `y`. -/
theorem fits_iff_all_trees (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x y : Tree P) :
    E.Fits hw x y ↔
      ∀ (V : Type u) (R : Law P V), (∀ t, Possible R t) →
        MayUse R (Builds R x) E → MayUse R (Builds R y) E := by
  refine (mapsTo_withCopies_iff_all_trees (E.fed x) (E.fed y) (E.wf_fed hw x)
    (E.unfolds_fed hw y)).trans ?_
  constructor
  · intro h V R hall hx
    exact (E.feasible_fed y R).mp (h V R hall ((E.feasible_fed x R).mpr hx))
  · intro h V R hall hx
    exact (E.feasible_fed y R).mpr (h V R hall ((E.feasible_fed x R).mp hx))

/-- `E.Fits hw` is a preorder on `Tree P`. Transitivity requires passing through
`fits_iff_all_trees` because `Equiv (Possible R) x z` does not imply
`Equiv (Possible R) x y` for an intermediate history `y`. -/
theorem fits_preorder (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) :
    (∀ x, E.Fits hw x x) ∧ (∀ x y z, E.Fits hw x y → E.Fits hw y z → E.Fits hw x z) := by
  constructor
  · intro x
    exact (E.fits_iff_all_trees hw x x).mpr fun _ _ _ hx => hx
  · intro x y z hxy hyz
    exact (E.fits_iff_all_trees hw x z).mpr fun V R hall hx =>
      (E.fits_iff_all_trees hw y z).mp hyz V R hall
        ((E.fits_iff_all_trees hw x y).mp hxy V R hall hx)

/-- Existence of a single common test law `R` quantified before all alternatives
`y` (with possibly infinite carrier `WithCopies (E.FedNodes x) (fun t => t)`):
every tree is possible under `R`, `E` may use `x`, and for every `y : Tree P`,
`E` may use `y` under `R` if and only if `E.Fits hw x y`. -/
theorem exists_common_test (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x : Tree P) :
    ∃ (V : Type u) (R : Law P V),
      (∀ t, Possible R t) ∧ MayUse R (Builds R x) E ∧
      (∀ y, MayUse R (Builds R y) E ↔ E.Fits hw x y) := by
  let A := E.fed x
  let W := A.withCopies (fun t : Tree P => t)
  rcases (A.feasible_withCopies (fun t : Tree P => t) W.incidence).mp W.feasible_incidence with
    ⟨hA, hall⟩
  refine ⟨WithCopies (E.FedNodes x) (fun t : Tree P => t), W.incidence, hall,
    (E.feasible_fed x W.incidence).mp hA, fun y => ?_⟩
  constructor
  · intro hy
    have hmap : (E.fed y).MapsTo W := (E.feasible_fed y W.incidence).mpr hy
    refine (E.fits_iff_all_trees hw x y).mpr fun V R hRall hRx => ?_
    have hRW : W.Feasible R :=
      (A.feasible_withCopies (fun t : Tree P => t) R).mpr ⟨(E.feasible_fed x R).mpr hRx, hRall⟩
    exact (E.feasible_fed y R).mp ((E.fed y).feasible_of_mapsTo hmap hRW)
  · intro hfit
    exact (E.fits_iff_all_trees hw x y).mp hfit
      (WithCopies (E.FedNodes x) (fun t : Tree P => t)) W.incidence hall
      ((E.feasible_fed x W.incidence).mp hA)

/-- Quantifier exchange for a menu `Y : Tree P → Prop` (empty or infinite
allowed) on a fixed well-founded open diagram `E`: requiring
`Equiv (Possible R) x y` for all `y` in `Y`, the existence of some usable
`y` in `Y` for every constrained law `R` is equivalent to pre-selecting one
history `y` in `Y` uniformly across all such laws (`E.Fits hw x y`).
This selects a single history `y` rather than a single pre-selected output
value across laws or runs. -/
theorem fixed_menu_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x : Tree P) (Y : Tree P → Prop) :
    (∀ (V : Type u) (R : Law P V),
      (∀ y, Y y → Equiv (Possible R) x y) →
      MayUse R (Builds R x) E →
      ∃ y, Y y ∧ MayUse R (Builds R y) E) ↔
      ∃ y, Y y ∧ E.Fits hw x y := by
  constructor
  · intro h
    rcases E.exists_common_test hw x with ⟨V, R, hall, hx, hiff⟩
    have heqv : ∀ y, Y y → Equiv (Possible R) x y :=
      fun y _ c => ⟨fun _ => hall (plug c y), fun _ => hall (plug c x)⟩
    rcases h V R heqv hx with ⟨y, hYy, hy⟩
    exact ⟨y, hYy, (hiff y).mp hy⟩
  · rintro ⟨y, hYy, hfit⟩ V R heqv hx
    exact ⟨y, hYy, (E.fixed_replacement_iff hw x y).mpr hfit V R (heqv y hYy) hx⟩

end Intrinsic.Formation.Diagram
