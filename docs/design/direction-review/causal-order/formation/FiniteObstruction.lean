import FiniteExtension
import JointFailure
import TreeDiagram

/-!
# FiniteObstruction: Finite-Diagram Obstructions Without Finite Outputs

Under `FinitePorts P` alone — without assuming `FiniteOutputs R`, determinacy, totality,
or observers — this module decomposes finite well-founded wiring feasibility (`AllFiniteWirings R`)
and finite-diagram run-robust redirection failure (`FiniteRobustChange R`) into tree-level
incompatibility (`Incompatible R`) and finite diagram-level joint failure (`FiniteJointFailure R`):

- `AllFiniteWirings.possible_of_allEnabled`: via the law-independent faithful realization
  `tree_diagram t` and the auxiliary unit-carrier law `fun a _ _ => Enabled (Possible R) a`,
  every `AllEnabled (Possible R)` formation tree transfers to a rooted, well-founded, finitely
  covered (`Diagram.covered_of_rooted`) diagram whose nodes all use enabled activities, hence
  is feasible under `R` and therefore `Possible R t`.
- `allFiniteWirings_iff_no_finite_failures`: `AllFiniteWirings R ↔ ¬ Incompatible R ∧ ¬ FiniteJointFailure R`.
- `finiteRobustChange_iff_failures`: combining `no_finiteRobustChange_iff_allFiniteWirings` with
  `allFiniteWirings_iff_no_finite_failures`, `FiniteRobustChange R ↔ Incompatible R ∨ FiniteJointFailure R`.
- `Incompatible.finiteRobustChange` and `Incompatible.robustChange`: under `FinitePorts P`,
  offer-level tree incompatibility already produces a finite-diagram robust redirection failure
  (and hence `RobustChange R`), via the finite-wiring criterion, whose proof in FiniteExtension
  uses a finite restriction of the universal catalogue.
- `redirected_locally_realizable`: under `FinitePorts P` and `¬ FiniteRobustChange R`, every
  well-founded one-step opening redirects to a diagram whose node unfoldings are all `R`-possible
  and every finitely covered downward-closed restriction admits a joint `R`-run.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- Under `FinitePorts P`, if every finitely covered well-founded diagram built from enabled
constructors is feasible under `R`, then every formation tree whose constructors are all
enabled under `Possible R` is itself possible under `R`. -/
theorem AllFiniteWirings.possible_of_allEnabled {R : Law P V} (hall : AllFiniteWirings R)
    (hp : FinitePorts P) {t : Tree P} (ht : AllEnabled (Possible R) t) :
    Possible R t := by
  let W : Law P PUnit.{u + 1} := fun a _ _ => Enabled (Possible R) a
  have hbuild : ∀ s : Tree P, AllEnabled (Possible R) s → Builds W s PUnit.unit := by
    intro s
    induction s with
    | node a f ih =>
      intro hs
      rw [allEnabled_node] at hs
      exact (builds_node W a f PUnit.unit).mpr
        ⟨fun _ => PUnit.unit, hs.1, fun i => ih i (hs.2 i)⟩
  rcases tree_diagram t with ⟨N, D, hroot, hw, _, hout⟩
  have hD_W : D.outputs W PUnit.unit := (hout PUnit.{u + 1} W PUnit.unit).mpr (hbuild t ht)
  rcases hD_W with ⟨_, hrunW, _⟩
  have hen : ∀ m : N, Enabled (Possible R) (D.op m) := fun m => hrunW m
  have hcov : Covered (fun _ : N => True) := D.covered_of_rooted hp hroot hw
  have hfeas : D.Feasible R := hall N D hw hcov hen
  rcases (D.feasible_iff_exists_output R).mp hfeas with ⟨v, hv⟩
  exact ⟨v, (hout V R v).mp hv⟩

/-- Under finite input ports (without assuming `FiniteOutputs R`), feasibility of every
finitely covered well-founded enabled diagram holds if and only if neither tree-level
incompatibility (`Incompatible R`) nor finite diagram-level joint failure
(`FiniteJointFailure R`) occurs. -/
theorem allFiniteWirings_iff_no_finite_failures (R : Law P V) (hp : FinitePorts P) :
    AllFiniteWirings R ↔ ¬Incompatible R ∧ ¬FiniteJointFailure R := by
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · have hfree : FreeRecombination (Possible R) := by
        intro a ha f hf
        exact hall.possible_of_allEnabled hp
          ((allEnabled_node (Possible R) a f).mpr
            ⟨ha, fun i => allEnabled_of_live (hereditary_possible R) (hf i)⟩)
      exact fun hinc => (incompatible_iff_not_free R).mp hinc hfree
    · rintro ⟨M, D, hw, hcov, ⟨t, ht, hpos⟩, hnfeas⟩
      exact hnfeas (hall M D hw hcov (enabled_of_unfolds_possible ht hpos))
  · rintro ⟨hninc, hnfjf⟩
    have hfree : FreeRecombination (Possible R) :=
      Classical.byContradiction fun hnf => hninc ((incompatible_iff_not_free R).mpr hnf)
    intro M D hw hcov hen
    rcases D.unfolds_iff.mpr hw with ⟨t, ht⟩
    have hpos : ∀ n, Possible R (t n) := possible_of_unfolds_enabled hw hfree hen ht
    exact Classical.byContradiction fun hnfeas => hnfjf ⟨M, D, hw, hcov, ⟨t, ht, hpos⟩, hnfeas⟩

/-- Under finite input ports (without assuming `FiniteOutputs R`), finite-diagram run-robust
redirection failure holds if and only if either tree-level incompatibility (`Incompatible R`)
or finite diagram-level joint failure (`FiniteJointFailure R`) occurs. The equivalence concerns
existence for a fixed law. The diagram, activity and distinguished occurrence can change in
constructing a witness. -/
theorem finiteRobustChange_iff_failures (R : Law P V) (hp : FinitePorts P) :
    FiniteRobustChange R ↔ Incompatible R ∨ FiniteJointFailure R := by
  have hno : (¬ FiniteRobustChange R) ↔ ¬Incompatible R ∧ ¬FiniteJointFailure R :=
    (no_finiteRobustChange_iff_allFiniteWirings R hp).trans
      (allFiniteWirings_iff_no_finite_failures R hp)
  constructor
  · intro hrc
    by_cases hinc : Incompatible R
    · exact Or.inl hinc
    · exact Or.inr (Classical.byContradiction fun hnfjf => hno.mpr ⟨hinc, hnfjf⟩ hrc)
  · intro h
    exact Classical.byContradiction fun hnrc => by
      rcases hno.mp hnrc with ⟨hninc, hnfjf⟩
      cases h with
      | inl hinc => exact hninc hinc
      | inr hfjf => exact hnfjf hfjf

/-- Under finite input ports, offer-level tree incompatibility `Incompatible R` already yields
a finite-diagram run-robust redirection failure `FiniteRobustChange R`. -/
theorem Incompatible.finiteRobustChange {R : Law P V} (h : Incompatible R) (hp : FinitePorts P) :
    FiniteRobustChange R :=
  (finiteRobustChange_iff_failures R hp).mpr (Or.inl h)

/-- Under finite input ports, offer-level tree incompatibility `Incompatible R` implies
run-robust redirection failure `RobustChange R`, derived directly via `FiniteRobustChange R`. -/
theorem Incompatible.robustChange {R : Law P V} (h : Incompatible R) (hp : FinitePorts P) :
    RobustChange R :=
  (h.finiteRobustChange hp).robust

/-- Under finite input ports (`FinitePorts P`) and the absence of finite-diagram run-robust
redirection failure (`¬ FiniteRobustChange R`), without assuming `FiniteOutputs R` or determinacy,
every well-founded one-step opening `OpensAfter U R n p a s` redirects to a diagram
`D := U.extend a (Diagram.redirect s n p)` whose individual node unfoldings are all `R`-possible
and every finitely covered downward-closed restriction (including empty `A`, without requiring
any particular node to be retained) admits a joint `R`-run. Runs for different restrictions may
be chosen independently, with no common extension promised. Any failure of `D` as a whole must
therefore be a genuinely infinite joint constraint. -/
theorem redirected_locally_realizable {S V M : Type u} {P : S → Type u} {R : Law P V}
    {U : Diagram P M} {n p : M} {a : S} {s : P a → M}
    (hp : FinitePorts P) (hnf : ¬ FiniteRobustChange R)
    (hw : WellFounded U.Earlier) (ho : OpensAfter U R n p a s) :
    let D := U.extend a (Diagram.redirect s n p)
    (∃ t, D.Unfolds t ∧ ∀ m, Possible R (t m)) ∧
      ∀ A, D.Closed A → Covered A → ∃ x, D.RunsOn R A x := by
  intro D
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨_, _, _, hfeas⟩
  have hwf_orig : WellFounded (U.extend a s).Earlier := U.extend_wf a s hw
  have hwD : WellFounded D.Earlier := U.extend_wf a (Diagram.redirect s n p) hw
  have hen : ∀ m : Option M, Enabled (Possible R) (D.op m) := by
    intro m
    cases m with
    | none => exact enabled_op_of_feasible hwf_orig hfeas none
    | some k => exact enabled_op_of_feasible hwf_orig hfeas (some k)
  have hall : AllFiniteWirings R :=
    (no_finiteRobustChange_iff_allFiniteWirings R hp).mp hnf
  have hninc : ¬ Incompatible R :=
    ((allFiniteWirings_iff_no_finite_failures R hp).mp hall).1
  have hfree : FreeRecombination (Possible R) :=
    Classical.byContradiction fun hnf' => hninc ((incompatible_iff_not_free R).mpr hnf')
  constructor
  · rcases D.unfolds_iff.mpr hwD with ⟨t, ht⟩
    exact ⟨t, ht, possible_of_unfolds_enabled hwD hfree hen ht⟩
  · intro A hA hcov
    by_cases hne : ∃ r, A r
    · rcases hne with ⟨r₀, hr₀⟩
      let r : {m // A m} := ⟨r₀, hr₀⟩
      have hfeasA : (D.restrict hA r).Feasible R :=
        hall {m // A m} (D.restrict hA r) (D.restrict_wf hA r hwD)
          (covered_subtype hcov r) (fun x => hen x.val)
      exact (D.restrict_feasible_iff hA r R).mp hfeasA
    · rcases hfeas with ⟨x, _⟩
      exact ⟨x, fun m hm => False.elim (hne ⟨m, hm⟩)⟩

end Intrinsic.Formation
