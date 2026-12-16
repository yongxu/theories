import CommonTest
import JointSources

/-!
# UseSets: Exact Characterization of Usable History Sets on a Fixed Open Diagram

For a fixed well-founded open diagram `E : Diagram (OpenPorts P) N`, this module
characterizes which predicates `L : Tree P → Prop` can arise as the whole-diagram
usable history set `fun x => MayUse R (Builds R x) E` of some tree-complete local
law `R` (`∀ t, Possible R t`, under which every single-hole context always agrees):

- `E.Forced hw x` holds when `E.fed x` maps back into
  `(treeCopy x).2.withCopies (E.fedTrees hw x)`, characterizing precisely the
  histories that every tree-complete law must allow `E` to use (`forced_iff`).
- `exists_forced_test` builds a single tree-complete witnessing law realizing the
  minimal usable set `E.Forced hw` (with the vacuous `PUnit.{u+1}` law when
  `Tree P` is empty).
- `possible_use_sets` proves that `L : Tree P → Prop` is realizable as the usable
  history set on `E` of some tree-complete law if and only if `L` contains
  `E.Forced hw` and is upward-closed under `E.Fits hw`. Here usability is
  existential single-run feasibility (`MayUse R (Builds R x) E`), and the
  witnessing tree-complete law `R` is allowed to be nondeterministic (for
  instance, formed from disjoint components via `components`).
- `mayUse_of_all_possible_of_determinate` and `determinate_use_sets` give the
  exact determinate boundary: once `Determinate R` is required alongside
  tree-completeness (`∀ t, Possible R t`), every history becomes usable on `E`,
  so `L` is realizable if and only if `∀ x, L x`. Necessity holds for every
  well-founded open diagram `E`, without assuming `E` is rooted, sharing-free,
  or finite.

These are structural characterization and non-identifiability results: they
delimit what single-hole tree-completeness leaves undetermined on `E`, and
constructing compatible witnessing laws does not claim that any physical system
recognizes or tracks those histories.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

/-- Structural forcing criterion on a fixed well-founded open diagram `E`: `E.fed x`
admits a reverse-direction wiring homomorphism into `(treeCopy x).2.withCopies (E.fedTrees hw x)`. -/
def Forced (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x : Tree P) : Prop :=
  (E.fed x).MapsTo ((treeCopy x).2.withCopies (E.fedTrees hw x))

/-- A history `x` is forced on `E` if and only if every tree-complete law makes `x`
usable on `E`. -/
theorem forced_iff (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) (x : Tree P) :
    E.Forced hw x ↔ ∀ (V : Type u) (R : Law P V), (∀ t, Possible R t) → MayUse R (Builds R x) E := by
  refine (mapsTo_withCopies_iff_all_trees (treeCopy x).2 (E.fed x)
    (treeCopy_spec x).2.1 (E.unfolds_fed hw x)).trans ?_
  constructor
  · intro h V R hall
    exact (E.feasible_fed x R).mp (h V R hall ((feasible_treeCopy x R).mpr (hall x)))
  · intro h V R hall _
    exact (E.feasible_fed x R).mpr (h V R hall)

/-- Existence of a single tree-complete witnessing law realizing the minimal usable
history set `E.Forced hw` on `E`. -/
theorem exists_forced_test (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier) :
    ∃ (V : Type u) (R : Law P V),
      (∀ t, Possible R t) ∧ ∀ x, MayUse R (Builds R x) E ↔ E.Forced hw x := by
  cases Classical.em (Nonempty (Tree P)) with
  | inl hne =>
    rcases hne with ⟨t0⟩
    let A := (treeCopy t0).2
    let W := A.withCopies (fun t : Tree P => t)
    rcases (A.feasible_withCopies (fun t : Tree P => t) W.incidence).mp W.feasible_incidence with
      ⟨_, hall⟩
    refine ⟨WithCopies (treeCopy t0).1 (fun t : Tree P => t), W.incidence, hall, fun x => ?_⟩
    constructor
    · intro hx
      have hmap : (E.fed x).MapsTo W := (E.feasible_fed x W.incidence).mpr hx
      refine (E.forced_iff hw x).mpr fun V R hRall => ?_
      have hRW : W.Feasible R :=
        (A.feasible_withCopies (fun t : Tree P => t) R).mpr
          ⟨(feasible_treeCopy t0 R).mpr (hRall t0), hRall⟩
      exact (E.feasible_fed x R).mp ((E.fed x).feasible_of_mapsTo hmap hRW)
    · intro hforced
      exact (E.forced_iff hw x).mp hforced
        (WithCopies (treeCopy t0).1 (fun t : Tree P => t)) W.incidence hall
  | inr hne =>
    refine ⟨PUnit.{u+1}, fun _ _ _ => True, fun t => False.elim (hne ⟨t⟩),
      fun x => False.elim (hne ⟨x⟩)⟩

/-- Exact characterization of whole-diagram usable history sets on `E` under
tree-complete laws: `L` is realized by some tree-complete law if and only if `L`
contains every forced history `E.Forced hw` and is upward-closed under `E.Fits hw`. -/
theorem possible_use_sets (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (L : Tree P → Prop) :
    (∃ (V : Type u) (R : Law P V), (∀ t, Possible R t) ∧
        (∀ x, MayUse R (Builds R x) E ↔ L x)) ↔
      (∀ x, E.Forced hw x → L x) ∧ (∀ x y, L x → E.Fits hw x y → L y) := by
  constructor
  · rintro ⟨V, R, hall, hiff⟩
    exact ⟨fun x hforced => (hiff x).mp ((E.forced_iff hw x).mp hforced V R hall),
      fun x y hLx hfit =>
        (hiff y).mp ((E.fits_iff_all_trees hw x y).mp hfit V R hall ((hiff x).mpr hLx))⟩
  · rintro ⟨hforced, hclosed⟩
    cases Classical.em (∃ x, L x) with
    | inl hne =>
      rcases hne with ⟨x0, hx0⟩
      let I : Type u := {x : Tree P // L x}
      have htest : ∀ i : I, ∃ p : Σ V : Type u, Law P V,
          (∀ t, Possible p.2 t) ∧ MayUse p.2 (Builds p.2 i.val) E ∧
          (∀ y, MayUse p.2 (Builds p.2 y) E ↔ E.Fits hw i.val y) := by
        intro i
        rcases E.exists_common_test hw i.val with ⟨V, R, hall, hi, hiff⟩
        exact ⟨⟨V, R⟩, hall, hi, hiff⟩
      rcases Classical.axiomOfChoice htest with ⟨fam, hfam⟩
      let V : I → Type u := fun i => (fam i).1
      let R : ∀ i : I, Law P (V i) := fun i => (fam i).2
      have hall : ∀ t, Possible (components R) t :=
        fun t => (possible_components R t).mpr ⟨⟨x0, hx0⟩, (hfam ⟨x0, hx0⟩).1 t⟩
      have hbase : ∀ i : I, ∃ v : V i, E.Feasible (pin (R i) v) := by
        intro i
        rcases (hfam i).2.1 with ⟨v, _, hv⟩
        exact ⟨v, hv⟩
      refine ⟨Sigma V, components R, hall, fun y => (mayUse_components_iff E R hbase y).trans ?_⟩
      constructor
      · rintro ⟨i, hi⟩
        exact hclosed i.val y i.property (((hfam i).2.2 y).mp hi)
      · intro hLy
        exact ⟨⟨y, hLy⟩, (hfam ⟨y, hLy⟩).2.1⟩
    | inr hne =>
      rcases E.exists_forced_test hw with ⟨V, R, hall, hiff⟩
      exact ⟨V, R, hall, fun x =>
        ⟨fun hx => hforced x ((hiff x).mp hx), fun hLx => False.elim (hne ⟨x, hLx⟩)⟩⟩

/-- Under a determinate, tree-complete formation law `R`, every history `x` is
usable on any well-founded open diagram `E` (without assuming `E` is rooted,
sharing-free, or finite). -/
theorem mayUse_of_all_possible_of_determinate (E : Diagram (OpenPorts P) N)
    (hw : WellFounded E.Earlier) {V : Type u} {R : Law P V}
    (hd : Determinate R) (hall : ∀ t, Possible R t) (x : Tree P) :
    MayUse R (Builds R x) E :=
  (E.feasible_fed x R).mp
    ((feasible_iff_all_possible (E.fed x) (E.unfolds_fed hw x) hd).mpr fun _ => hall _)

/-- Exact determinate boundary for whole-diagram usable history sets on a
well-founded open diagram `E`: adding `Determinate R` alongside tree-completeness
collapses realizable usable sets to `∀ x, L x`, without assuming `E` is rooted,
sharing-free, or finite. -/
theorem determinate_use_sets (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    (L : Tree P → Prop) :
    (∃ (V : Type u) (R : Law P V), Determinate R ∧ (∀ t, Possible R t) ∧
        (∀ x, MayUse R (Builds R x) E ↔ L x)) ↔ ∀ x, L x := by
  constructor
  · rintro ⟨V, R, hd, hall, hl⟩ x
    exact (hl x).mp (E.mayUse_of_all_possible_of_determinate hw hd hall x)
  · intro hL
    let R : Law P PUnit.{u+1} := fun _ _ _ => True
    have hd : Determinate R := by
      intro _ _ v w _ _
      cases v
      cases w
      rfl
    have htot : Total R := fun _ _ => ⟨PUnit.unit, trivial⟩
    have hall : ∀ t, Possible R t := possible_of_total htot
    exact ⟨PUnit.{u+1}, R, hd, hall, fun x =>
      ⟨fun _ => hL x, fun _ => E.mayUse_of_all_possible_of_determinate hw hd hall x⟩⟩

end Intrinsic.Formation.Diagram
