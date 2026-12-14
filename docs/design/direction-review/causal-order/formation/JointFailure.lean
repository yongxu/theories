import ValueClosure
import PortConflict

/-!
# JointFailure: Decomposing Run-Robust Redirection Failure into Tree Incompatibility and Joint Failure

Under a nondeterministic local formation law `R : Law P V`, redirecting an existing shared
source inside a formation diagram (`RobustChange R`) cannot be identified with independently
replacing inputs across separate formation trees (`Incompatible R`):

- `Incompatible R` captures tree-level recombination failure (equivalently, failure of
  `FreeRecombination (Possible R)`): some enabled constructor fails on a tuple of individually
  possible trees.
- `JointFailure R` captures diagram-level failure beyond tree possibility: some well-founded
  diagram unfolds at every node to an individually possible formation tree, yet admits no
  single joint `R`-run across the whole diagram. `FiniteJointFailure R` restricts this to
  finitely covered node sets (`Covered (fun _ : M => True)`).

Main results (with no observers, locked runs, or determinacy presupposed):
- `closedValues_iff_no_failures`: unconditionally, `ClosedValues R` holds if and only if
  neither `Incompatible R` nor `JointFailure R` occurs.
- `jointFailure_iff_finite`: under `FinitePorts P` and `FiniteOutputs R`, any well-founded
  joint failure restricts via `feasible_iff_finite_restrictions` to a finite downward-closed
  joint failure (`FiniteJointFailure R`).
- `robustChange_iff_failures`: under `FinitePorts P` and `FiniteOutputs R`,
  `RobustChange R ↔ Incompatible R ∨ FiniteJointFailure R` (the two disjuncts need not be
  mutually exclusive).
- `exists_compatible_robustChange`: parameterized separation witness via
  `PortConflict.exists_prior_conflict`: whenever `Tree P` is nonempty and the signature has
  two distinct port occurrences (`σ ≠ τ` in `Sigma P`, either on the same constructor or across
  two distinct constructors, with no `FinitePorts P` assumption), there exists a finite-output
  law `R` on `ULift.{u} Bool` making every tree individually possible (hence `¬ Incompatible R`)
  while still exhibiting `RobustChange R`. Before redirection or on separate trees, each branch
  can choose values independently; after redirecting a shared source inside a diagram, all
  references to the same node must agree within a single joint run. Constructing the witness
  directly through `exists_prior_conflict` removes the earlier `FinitePorts P` and
  same-constructor multi-port assumptions (providing a sufficient separation refutation without
  claiming necessity or completeness).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S V : Type u} {P : S → Type u}

/-- Some well-founded formation diagram unfolds at every node to an individually possible tree
under `R`, yet admits no single joint `R`-run across the whole diagram. -/
def JointFailure (R : Law P V) : Prop :=
  ∃ (M : Type u) (D : Diagram P M), WellFounded D.Earlier ∧
    (∃ t : M → Tree P, D.Unfolds t ∧ ∀ n, Possible R (t n)) ∧ ¬ D.Feasible R

/-- Finite-diagram version of `JointFailure`: some well-founded diagram on a finitely covered
node type unfolds at every node to a possible tree under `R`, yet has no joint `R`-run. -/
def FiniteJointFailure (R : Law P V) : Prop :=
  ∃ (M : Type u) (D : Diagram P M), WellFounded D.Earlier ∧
    Covered (fun _ : M => True) ∧
    (∃ t : M → Tree P, D.Unfolds t ∧ ∀ n, Possible R (t n)) ∧ ¬ D.Feasible R

/-- Every finite joint failure is in particular a joint failure. -/
theorem FiniteJointFailure.toJointFailure {R : Law P V} (h : FiniteJointFailure R) :
    JointFailure R := by
  rcases h with ⟨M, D, hw, _, hunf, hnfeas⟩
  exact ⟨M, D, hw, hunf, hnfeas⟩

private theorem builds_in_closed {R : Law P V} {X : V → Prop}
    (hclosed : ∀ a, Enabled (Possible R) a → ∀ g : P a → V, (∀ i, X (g i)) → ∃ w, R a g w ∧ X w)
    {t : Tree P} (ht : AllEnabled (Possible R) t) :
    ∃ v, Builds R t v ∧ X v := by
  induction t with
  | node a f ih =>
    rw [allEnabled_node] at ht
    rcases Classical.axiomOfChoice (fun i => ih i (ht.2 i)) with ⟨g, hg⟩
    rcases hclosed a ht.1 g (fun i => (hg i).2) with ⟨w, hR, hwX⟩
    exact ⟨w, (builds_node R a f w).mpr ⟨g, hR, fun i => (hg i).1⟩, hwX⟩

/-- If a diagram unfolds at every node to an `R`-possible tree, then every node's constructor
is enabled under `Possible R`. -/
theorem enabled_of_unfolds_possible {M : Type u} {D : Diagram P M} {R : Law P V}
    {t : M → Tree P} (ht : D.Unfolds t) (hpos : ∀ n, Possible R (t n)) (m : M) :
    Enabled (Possible R) (D.op m) := by
  have hm : Possible R (t m) := hpos m
  rw [ht m] at hm
  exact ⟨fun i => t (D.src m i), hm⟩

/-- Under `FreeRecombination (Possible R)`, every node of a well-founded diagram using only
enabled constructors unfolds to an `R`-possible tree. -/
theorem possible_of_unfolds_enabled {M : Type u} {D : Diagram P M} {R : Law P V}
    (hw : WellFounded D.Earlier) (hfree : FreeRecombination (Possible R))
    (hen : ∀ m, Enabled (Possible R) (D.op m)) {t : M → Tree P} (ht : D.Unfolds t) (n : M) :
    Possible R (t n) := by
  refine hw.induction (C := fun m => Possible R (t m)) n ?_
  intro m ih
  rw [ht m]
  exact hfree (D.op m) (hen m) (fun i => t (D.src m i)) (fun i => ih (D.src m i) ⟨i, rfl⟩)

/-- Unconditional decomposition of `ClosedValues R`: there exists a set of reachable values
closed under all enabled constructors if and only if `R` has neither tree-level
incompatibility (`Incompatible R`) nor diagram-level joint failure (`JointFailure R`). -/
theorem closedValues_iff_no_failures (R : Law P V) :
    ClosedValues R ↔ ¬ Incompatible R ∧ ¬ JointFailure R := by
  constructor
  · intro hcl
    refine ⟨?_, ?_⟩
    · rcases hcl with ⟨X, _, hclosed⟩
      have hfree : FreeRecombination (Possible R) :=
        (freeRecombination_iff_allEnabled (hereditary_possible R)).mpr fun t =>
          ⟨allEnabled_of_live (hereditary_possible R), fun ht =>
            let ⟨v, hv, _⟩ := builds_in_closed hclosed ht
            ⟨v, hv⟩⟩
      exact fun hinc => (incompatible_iff_not_free R).mp hinc hfree
    · rintro ⟨M, D, hw, ⟨t, ht, hpos⟩, hnfeas⟩
      exact hnfeas ((closedValues_iff_allWirings R).mp hcl M D hw
        (enabled_of_unfolds_possible ht hpos))
  · rintro ⟨hninc, hnjf⟩
    have hfree : FreeRecombination (Possible R) :=
      Classical.byContradiction fun hnf => hninc ((incompatible_iff_not_free R).mpr hnf)
    refine (closedValues_iff_allWirings R).mpr fun M D hw hen => ?_
    rcases D.unfolds_iff.mpr hw with ⟨t, ht⟩
    have hpos : ∀ n, Possible R (t n) := possible_of_unfolds_enabled hw hfree hen ht
    exact Classical.byContradiction fun hnfeas => hnjf ⟨M, D, hw, ⟨t, ht, hpos⟩, hnfeas⟩

/-- Under finite input ports and pointwise finite output branching, an arbitrary well-founded
joint failure restricts to a finitely covered downward-closed joint failure. -/
theorem jointFailure_iff_finite (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    JointFailure R ↔ FiniteJointFailure R := by
  constructor
  · rintro ⟨M, D, hw, ⟨t, ht, hpos⟩, hnfeas⟩
    have hex : ∃ (A : M → Prop) (hc : D.Closed A), Covered A ∧
        ∃ root : {m // A m}, ¬ (D.restrict hc root).Feasible R :=
      Classical.byContradiction fun hno =>
        hnfeas ((feasible_iff_finite_restrictions D R hw hp hr).mpr fun A hc hcov root =>
          Classical.byContradiction fun hnf => hno ⟨A, hc, hcov, root, hnf⟩)
    rcases hex with ⟨A, hc, hcov, root, hnf⟩
    exact ⟨{m // A m}, D.restrict hc root, D.restrict_wf hc root hw, covered_subtype hcov root,
      ⟨fun x => t x.val, fun x => ht x.val, fun x => hpos x.val⟩, hnf⟩
  · exact FiniteJointFailure.toJointFailure

/-- Under finite input ports and pointwise finite output branching, run-robust shared-source
redirection failure holds if and only if either tree-level incompatibility (`Incompatible R`)
or finite diagram-level joint failure (`FiniteJointFailure R`) occurs. The two failure modes
need not be mutually exclusive. -/
theorem robustChange_iff_failures (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    RobustChange R ↔ Incompatible R ∨ FiniteJointFailure R := by
  constructor
  · intro hrc
    have hncl : ¬ ClosedValues R := (robustChange_iff_no_closedValues R hp hr).mp hrc
    by_cases hinc : Incompatible R
    · exact Or.inl hinc
    · refine Or.inr ((jointFailure_iff_finite R hp hr).mp ?_)
      exact Classical.byContradiction fun hnjf =>
        hncl ((closedValues_iff_no_failures R).mpr ⟨hinc, hnjf⟩)
  · intro h
    refine (robustChange_iff_no_closedValues R hp hr).mpr fun hcl => ?_
    rcases (closedValues_iff_no_failures R).mp hcl with ⟨hninc, hnjf⟩
    cases h with
    | inl hinc => exact hninc hinc
    | inr hfjf => exact hnjf hfjf.toJointFailure

end

section

variable {S : Type u}

/-- Parameterized separation witness: whenever `Tree P` is nonempty and the signature has two
distinct port occurrences (`σ ≠ τ` in `Sigma P`, without assuming `FinitePorts P`), there is a
finite-output law making every formation tree possible (hence `¬ Incompatible R`) while still
exhibiting `RobustChange R` (refuting any general equivalence between `RobustChange` and
`Incompatible` under nondeterministic laws, without claiming necessity or completeness). -/
theorem exists_compatible_robustChange {P : S → Type u}
    (hne : Nonempty (Tree P)) {σ τ : Sigma P} (hdiff : σ ≠ τ) :
    ∃ (V : Type u) (R : Law P V),
      FiniteOutputs R ∧ (∀ t, Possible R t) ∧ ¬ Incompatible R ∧ RobustChange R := by
  rcases exists_prior_conflict hne hdiff with
    ⟨R, hfin, hallPos, M, U, n, p, a, s, hw, _, hopens, _, hnfeas⟩
  have hninc : ¬ Incompatible R := by
    intro hinc
    exact (incompatible_iff_not_free R).mp hinc
      (fun b _ f _ => hallPos (.node b f))
  have hrc : RobustChange R :=
    (robustChange_iff_opening R).mpr ⟨M, U, n, p, a, s, hw, hopens, hnfeas⟩
  exact ⟨ULift.{u} Bool, R, hfin, hallPos, hninc, hrc⟩

end

end Intrinsic.Formation
