import WiringTest
import PathTest
import FiniteImpact

/-!
# FixedDiagram: Structural Criterion for Contextual Replacement on a Fixed Open Diagram

Given a fixed well-founded open diagram `E : Diagram (OpenPorts P) N` and two fixed
formation trees `x, y : Tree P`, this module splices sharing-free realizations of `x`
and `y` into `E` (`E.fed x`, `E.fed y`) and establishes the unified structural
criterion `E.Fits hw x y`:

- `E.feasible_fed` reduces feasibility of `E.fed x` under `R` to `MayUse R (Builds R x) E`.
- `E.support_of_fits` shows via `determinate_of_all_trees` and `literal (ExchangeClosure ...)`
  that the reverse-direction wiring homomorphism `E.Fits hw x y` already forces every
  unfolding tree of `E.fed y` into `ExchangeClosure (E.fedTrees hw x) x y`.
- `E.fixed_replacement_iff` proves that contextual equivalence `Equiv (Possible R) x y`
  and `MayUse R (Builds R x) E` imply `MayUse R (Builds R y) E` across all laws `R`
  if and only if `E.Fits hw x y` (with no `FinitePorts` assumption). Necessity ranges
  over all laws including nondeterministic ones and need not hold for a given law.
- `E.exists_fixed_test` provides a single tree-complete test law on `Option (E.TestNodes hw x y)`
  deciding `E.Fits hw x y`; under `FinitePorts P` and a finite cover of `N`,
  `E.covered_fixed_test` finitely covers its carrier.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N V : Type u} {P : S → Type u}

/-- Node set of the closed diagram obtained by splicing `treeCopy x` into `E`. -/
abbrev FedNodes (E : Diagram (OpenPorts P) N) (x : Tree P) : Type u :=
  Sum (treeCopy x).1 (Body E)

/-- Closed diagram obtained by splicing the sharing-free realization `treeCopy x` into
`E`, giving one shared copy of `x` connected to every open slot of `E`. -/
noncomputable def fed (E : Diagram (OpenPorts P) N) (x : Tree P) : Diagram P (E.FedNodes x) :=
  (treeCopy x).2.splice E

/-- Feasibility of `E.fed x` under `R` coincides with `MayUse R (Builds R x) E`. -/
theorem feasible_fed (E : Diagram (OpenPorts P) N) (x : Tree P) (R : Law P V) :
    (E.fed x).Feasible R ↔ MayUse R (Builds R x) E := by
  have hout : (treeCopy x).2.outputs R = Builds R x :=
    funext fun v => propext ((treeCopy_spec x).2.2.2 V R v)
  have h := (treeCopy x).2.feasible_splice E R
  rw [hout] at h
  exact h

/-- Splicing `treeCopy x` into a well-founded open diagram `E` remains well-founded. -/
theorem wf_fed (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x : Tree P) :
    WellFounded (E.fed x).Earlier :=
  (treeCopy x).2.earlier_wf_splice E (treeCopy_spec x).2.1 hw

/-- Chosen unfolding of the well-founded spliced diagram `E.fed x`. -/
noncomputable def fedTrees (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x : Tree P) :
    E.FedNodes x → Tree P :=
  Classical.choose ((E.fed x).unfolds_iff.mpr (E.wf_fed hw x))

/-- `E.fedTrees hw x` unfolds `E.fed x`. -/
theorem unfolds_fed (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x : Tree P) :
    (E.fed x).Unfolds (E.fedTrees hw x) :=
  Classical.choose_spec ((E.fed x).unfolds_iff.mpr (E.wf_fed hw x))

/-- Node set of the augmented test diagram attaching fresh tree copies of `E.fedTrees hw y`
to `E.fed x`. -/
abbrev TestNodes (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x y : Tree P) :
    Type u :=
  WithCopies (E.FedNodes x) (E.fedTrees hw y)

/-- Structural replacement criterion on a fixed well-founded open diagram `E`: `E.fed y`
admits a reverse-direction wiring homomorphism into `(E.fed x).withCopies (E.fedTrees hw y)`. -/
def Fits (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x y : Tree P) : Prop :=
  (E.fed y).MapsTo ((E.fed x).withCopies (E.fedTrees hw y))

/-- On a fixed well-founded open diagram `E`, the wiring condition `E.Fits hw x y`
already forces every node unfolding of `E.fed y` into `ExchangeClosure (E.fedTrees hw x) x y`. -/
theorem support_of_fits (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x y : Tree P)
    (hfit : E.Fits hw x y) :
    ∀ n, ExchangeClosure (E.fedTrees hw x) x y (E.fedTrees hw y n) := by
  let A := E.fed x
  let B := E.fed y
  let a := E.fedTrees hw x
  let b := E.fedTrees hw y
  have ha : A.Unfolds a := E.unfolds_fed hw x
  have hb : B.Unfolds b := E.unfolds_fed hw y
  have hall : ∀ (C : Type u) (Q : Law P C), (∀ t, Possible Q t) →
      MayUse Q (Builds Q x) E → MayUse Q (Builds Q y) E := fun C Q hpos hx =>
    (E.feasible_fed y Q).mp
      ((mapsTo_withCopies_iff_all_trees A B (E.wf_fed hw x) hb).mp hfit C Q hpos
        ((E.feasible_fed x Q).mpr hx))
  let L : Tree P → Prop := ExchangeClosure a x y
  have hL : Hereditary L := ExchangeClosure.hereditary a x y
  have heqLit : Equiv (Possible (literal L)) x y := fun c =>
    (possible_literal hL (plug c x)).trans
      ((ExchangeClosure.equiv a x y c).trans (possible_literal hL (plug c y)).symm)
  have hA : A.Feasible (literal L) :=
    (A.feasible_literal_iff_all ha hL).mpr (fun m => ExchangeClosure.seed m)
  have hB : B.Feasible (literal L) :=
    (E.feasible_fed y (literal L)).mpr
      (determinate_of_all_trees E hw x y hall (literal L) (determinate_literal L) heqLit
        ((E.feasible_fed x (literal L)).mp hA))
  exact (B.feasible_literal_iff_all hb hL).mp hB

/-- Unified fixed-diagram replacement criterion: across all formation laws `R` where `x`
and `y` are single-hole contextually equivalent, `MayUse R (Builds R x) E` forces
`MayUse R (Builds R y) E` if and only if `E.Fits hw x y`. -/
theorem fixed_replacement_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x y : Tree P) :
    (∀ (V : Type u) (R : Law P V), Equiv (Possible R) x y →
        MayUse R (Builds R x) E → MayUse R (Builds R y) E) ↔ E.Fits hw x y := by
  have himp := fixed_implication_iff (E.fed x) (E.fed y)
    (E.unfolds_fed hw x) (E.unfolds_fed hw y) x y
  constructor
  · intro h
    have hAB : ∀ (V : Type u) (R : Law P V), Equiv (Possible R) x y →
        (E.fed x).Feasible R → (E.fed y).Feasible R := fun V R heq hA =>
      (E.feasible_fed y R).mpr (h V R heq ((E.feasible_fed x R).mp hA))
    exact (himp.mp hAB).2
  · intro hfit V R heq hx
    have hAB := himp.mpr ⟨E.support_of_fits hw x y hfit, hfit⟩
    exact (E.feasible_fed y R).mp (hAB V R heq ((E.feasible_fed x R).mpr hx))

/-- Single tree-complete test law on `Option (E.TestNodes hw x y)` under which `x` succeeds
on `E` while `y` succeeds on `E` if and only if `E.Fits hw x y`. -/
theorem exists_fixed_test (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x y : Tree P) :
    ∃ R : Law P (Option (E.TestNodes hw x y)),
      (∀ t, Possible R t) ∧ MayUse R (Builds R x) E ∧ (MayUse R (Builds R y) E ↔ E.Fits hw x y) := by
  rcases exists_treeComplete_test (E.fed x) (E.fed y) (E.wf_fed hw x) (E.unfolds_fed hw y) with
    ⟨R, hall, hA, hB⟩
  exact ⟨R, hall, (E.feasible_fed x R).mp hA, (E.feasible_fed y R).symm.trans hB⟩

/-- Under `FinitePorts P` and a finite cover of `N`, the carrier `Option (E.TestNodes hw x y)`
of the fixed-diagram test law is finitely covered. -/
theorem covered_fixed_test (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (x y : Tree P) (hp : FinitePorts P) (hc : Covered (fun _ : N => True)) :
    Covered (fun _ : Option (E.TestNodes hw x y) => True) := by
  have hx : Covered (fun _ : E.FedNodes x => True) :=
    (treeCopy x).2.covered_splice E (covered_treeCopy hp x) hc
  have hy : Covered (fun _ : E.FedNodes y => True) :=
    (treeCopy y).2.covered_splice E (covered_treeCopy hp y) hc
  rcases (E.fed x).covered_withCopies (E.fedTrees hw y) hp hx hy with ⟨l, hl⟩
  refine ⟨none :: l.map some, fun o _ => ?_⟩
  cases o with
  | none => exact List.Mem.head (l.map some)
  | some w => exact List.Mem.tail none (List.mem_map.mpr ⟨w, hl w trivial, rfl⟩)

end Intrinsic.Formation.Diagram
