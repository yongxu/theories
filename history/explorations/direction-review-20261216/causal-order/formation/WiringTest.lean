import TreeCopies
import TotalTrees
import ExchangeClosure

/-!
# WiringTest: Separating Support and Wiring in Contextual Feasibility Implication

Given two arbitrary well-founded formation diagrams `A : Diagram P M` and
`B : Diagram P N` (not required to be rooted) and two fixed formation trees
`x, y : Tree P`, this module characterizes when contextual equivalence
`Equiv (Possible R) x y` and feasibility of `A` force feasibility of `B` across
all formation laws `R` (`fixed_implication_iff`).

The characterization factors into two independent parts:
- **Support:** every node unfolding `b n` of `B` lies in `ExchangeClosure a x y`.
- **Wiring:** `B.MapsTo (A.withCopies b)`, a *contravariant* (reverse-direction)
  wiring homomorphism from `B` into `A` adjoined with fresh unshared copies of
  the node trees `b n`. In the quantifier `∃ f : N → WithCopies M b`, every
  node of `B` is mapped backward into either a node of `A` or a tree copy of
  some `b n`, preserving constructors and prerequisite ports (without requiring
  injectivity or root preservation), so that runs pull back from `A.withCopies b`
  to `B`.

Note that the tree-completeness condition `∀ t, Possible R t` used in
`exists_treeComplete_test` and `mapsTo_withCopies_iff_all_trees` is strictly
weaker than a total local law (`∀ a g, ∃ v, R a g v`): a total local law would
make every well-founded diagram trivially feasible, whereas a tree-complete law
still distinguishes sharing and wiring constraints and detects
`B.MapsTo (A.withCopies b)`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S M N : Type u} {P : S → Type u}

/-- Universal characterization of a reverse-direction wiring homomorphism
`B.MapsTo (A.withCopies b)`: there exists a structure-preserving map
`f : N → WithCopies M b` if and only if every formation law making `A` feasible
and every tree `b n` possible also makes `B` feasible. -/
theorem mapsTo_withCopies_iff (A : Diagram P M) (B : Diagram P N) (b : N → Tree P) :
    B.MapsTo (A.withCopies b) ↔
      ∀ (V : Type u) (R : Law P V), A.Feasible R → (∀ n, Possible R (b n)) → B.Feasible R := by
  rw [B.mapsTo_iff (A.withCopies b)]
  constructor
  · intro h V R hA hb
    exact h V R ((A.feasible_withCopies b R).mpr ⟨hA, hb⟩)
  · intro h V R hW
    rcases (A.feasible_withCopies b R).mp hW with ⟨hA, hb⟩
    exact h V R hA hb

/-- Existence of a tree-complete test law separating wiring from support:
there is a law `R` under which every tree is possible (which is weaker than a
total local law), `A` is feasible, and `B` is feasible precisely when `B` maps
back into `A.withCopies b`. -/
theorem exists_treeComplete_test (A : Diagram P M) (B : Diagram P N)
    (ha : WellFounded A.Earlier) {b : N → Tree P} (hb : B.Unfolds b) :
    ∃ R : Law P (Option (WithCopies M b)),
      (∀ t, Possible R t) ∧ A.Feasible R ∧ (B.Feasible R ↔ B.MapsTo (A.withCopies b)) := by
  let W := A.withCopies b
  rcases W.unfolds_iff.mpr (A.wf_withCopies b ha) with ⟨w, hw⟩
  rcases A.unfolds_iff.mpr ha with ⟨a, ha_unf⟩
  rcases (A.feasible_withCopies b W.incidence).mp W.feasible_incidence with ⟨hA_inc, hb_inc⟩
  have ha_inc : ∀ m, Possible W.incidence (a m) := by
    rcases hA_inc with ⟨v, hv⟩
    exact fun m => ⟨v m, A.runs_builds ha_unf hv m⟩
  refine ⟨W.treeCompletion w, fun t => W.possible_treeCompletion hw t, ?_, ?_⟩
  · exact (W.feasible_treeCompletion_iff hw A ha_unf ha_inc).mpr hA_inc
  · exact W.feasible_treeCompletion_iff hw B hb hb_inc

/-- Wiring characterization via tree-complete laws: `B` has a reverse-direction
wiring homomorphism into `A.withCopies b` if and only if every tree-complete
law (`∀ t, Possible R t`, not necessarily a total local law) making `A` feasible
also makes `B` feasible. -/
theorem mapsTo_withCopies_iff_all_trees (A : Diagram P M) (B : Diagram P N)
    (ha : WellFounded A.Earlier) {b : N → Tree P} (hb : B.Unfolds b) :
    B.MapsTo (A.withCopies b) ↔
      ∀ (V : Type u) (R : Law P V), (∀ t, Possible R t) → A.Feasible R → B.Feasible R := by
  constructor
  · intro hmap V R hall hA
    exact (mapsTo_withCopies_iff A B b).mp hmap V R hA (fun n => hall (b n))
  · intro h
    rcases exists_treeComplete_test A B ha hb with ⟨R, hall, hA, hiff⟩
    exact hiff.mp (h (Option (WithCopies M b)) R hall hA)

/-- Complete characterization of contextual feasibility implication between any
two well-founded diagrams `A` and `B`: across all laws `R` where `x` and `y`
are contextually equivalent (`Equiv (Possible R) x y`), `A.Feasible R` forces
`B.Feasible R` if and only if every node unfolding `b n` lies in the support
closure `ExchangeClosure a x y` and `B` admits a reverse-direction wiring
homomorphism `B.MapsTo (A.withCopies b)`. -/
theorem fixed_implication_iff (A : Diagram P M) (B : Diagram P N)
    {a : M → Tree P} {b : N → Tree P} (ha : A.Unfolds a) (hb : B.Unfolds b) (x y : Tree P) :
    (∀ (V : Type u) (R : Law P V), Equiv (Possible R) x y → A.Feasible R → B.Feasible R) ↔
      (∀ n, ExchangeClosure a x y (b n)) ∧ B.MapsTo (A.withCopies b) := by
  constructor
  · intro h
    constructor
    · intro n
      refine (exchangeClosure_iff A ha x y (b n)).mpr fun V R heqv hA => ?_
      rcases h V R heqv hA with ⟨v, hv⟩
      exact ⟨v n, B.runs_builds hb hv n⟩
    · refine (mapsTo_withCopies_iff_all_trees A B (A.unfolds_iff.mp ⟨a, ha⟩) hb).mpr ?_
      intro V R hall hA
      exact h V R (fun c => ⟨fun _ => hall (plug c y), fun _ => hall (plug c x)⟩) hA
  · rintro ⟨hsupp, hwire⟩ V R heqv hA
    exact (mapsTo_withCopies_iff A B b).mp hwire V R hA fun n =>
      (exchangeClosure_iff A ha x y (b n)).mp (hsupp n) V R heqv hA

end Intrinsic.Formation.Diagram
