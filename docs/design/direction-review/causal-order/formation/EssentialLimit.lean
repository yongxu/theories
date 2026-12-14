import EssentialValues
import PortBoundary
import GeneratedChange

/-!
# EssentialLimit: Exact Signature Boundaries Around `Essential`

Knowing that *some* older source fails to substitute for a maximal source (`RobustChange R`)
does not in general upgrade to *no* older source being able to substitute (`Essential R` or
even `FixedEssential R`), not even for determinate laws. Conversely, for general relational
laws, knowing that no older source can substitute for `n` in one fixed succeeding run
(`FixedEssential R`) does not in general upgrade to run-robust irreplaceability allowing
re-selection of runs (`Essential R`, or even single-source `RobustChange R`).

Scope note: both counterexample families (and `RobustChange`, `FixedEssential`, `Essential`)
test *uniform single-source replacement* — redirecting every `n`-reading port of `a` to a
single older node `q ≠ n` while keeping all other wirings of `a` and the earlier diagram
intact. Moreover, by definition the newly appearing maximal node `n` itself may be a
zero-input constructor, so neither notion certifies that generating `n` involved interaction.

Main results:
- `exists_leaf_step_of_builds` and `exists_leaf_step_of_reachableValue`: every value built or
  reachable under a law `R` requires some zero-input constructor to admit a legal output.
- `exists_some_not_all`: over any signature `P` admitting both a well-founded formation tree
  and an activity with at least one input port, the determinate law `oneStepLaw P` on
  `ULift.{u} Bool` (zero-input activities produce only `false`; activities with ports fire iff
  all inputs are `false`, producing only `true`) satisfies `Determinate`, `RobustChange`, and
  `¬ FixedEssential`.
- `universal_some_to_all_determinate_iff` and `universal_some_to_all_iff`: universal upgrade
  from `RobustChange R` to `Essential R` (whether over determinate laws or all relational laws)
  holds if and only if `Nonempty (Tree P) → ∀ a, P a → False` (the vacuous boundary where no
  law on `P` can satisfy `RobustChange`).
- `exists_fixed_not_essential`: over any signature `P` admitting both a well-founded formation
  tree and an activity with at least one input port, the nondeterministic law accepting
  all-`false` inputs and producing arbitrary Boolean outputs satisfies `FixedEssential` and
  `¬ RobustChange` (and hence `¬ Essential`).
- `universal_fixed_to_essential_iff`: universal upgrade from `FixedEssential R` to
  `Essential R` across all relational laws holds if and only if
  `Nonempty (Tree P) → ∀ a, P a → False`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S V : Type u} {P : S → Type u}

/-- Every well-founded tree built under `R` contains a zero-input constructor producing
    a legal output value under `R`. -/
theorem exists_leaf_step_of_builds {R : Law P V} {t : Tree P} {v : V}
    (hb : Builds R t v) : ∃ (d : S) (g : P d → V) (u : V), (P d → False) ∧ R d g u := by
  induction t generalizing v with
  | node d f ih =>
    rw [builds_node] at hb
    rcases hb with ⟨g, hR, hkids⟩
    by_cases h : Nonempty (P d)
    · cases h with
      | intro i => exact ih i (hkids i)
    · exact ⟨d, g, v, fun i => h ⟨i⟩, hR⟩

/-- Every value reachable under `R` requires at least one zero-input constructor to admit
    a legal output value under `R`. -/
theorem exists_leaf_step_of_reachableValue {R : Law P V} {v : V}
    (hv : ReachableValue R v) : ∃ (d : S) (g : P d → V) (u : V), (P d → False) ∧ R d g u := by
  rcases (reachableValue_iff R v).mp hv with ⟨t, hb⟩
  exact exists_leaf_step_of_builds hb

/-- Any run-robust redirection effect requires both a well-founded formation tree and an
    activity with at least one input port. -/
theorem RobustChange.exists_tree_and_port {R : Law P V} (h : RobustChange R) :
    Nonempty (Tree P) ∧ ∃ a : S, Nonempty (P a) := by
  rcases h with ⟨_, U, n, _, a, _, hwf, _, _, ⟨i, _⟩, _, _⟩
  rcases U.unfolds_iff.mpr hwf with ⟨t, _⟩
  exact ⟨⟨t n⟩, a, ⟨i⟩⟩

end

/-- Counterexample law on an arbitrary port signature `P`: every zero-input constructor
    produces only `ULift.up false`, and every constructor with at least one port fires
    precisely when all inputs are `ULift.up false`, producing only `ULift.up true`. -/
private def oneStepLaw {S : Type u} (P : S → Type u) : Law P (ULift.{u} Bool) :=
  fun c g v =>
    ((P c → False) ∧ v = ULift.up false) ∨
    (Nonempty (P c) ∧ (∀ j, g j = ULift.up false) ∧ v = ULift.up true)

private theorem oneStepLaw_determinate {S : Type u} (P : S → Type u) :
    Determinate (oneStepLaw P) := by
  intro c g v w hv hw
  unfold oneStepLaw at hv hw
  rcases hv with ⟨h0, rfl⟩ | ⟨⟨i⟩, _, rfl⟩
  · rcases hw with ⟨_, rfl⟩ | ⟨⟨i⟩, _, _⟩
    · rfl
    · exact False.elim (h0 i)
  · rcases hw with ⟨h0, _⟩ | ⟨_, _, rfl⟩
    · exact False.elim (h0 i)
    · rfl

private theorem oneStepLaw_not_fixedEssential {S : Type u} (P : S → Type u) :
    ¬ FixedEssential (oneStepLaw P) := by
  intro hFE
  rcases (fixedEssential_iff_valueCrossing (oneStepLaw P)).mp hFE with
    ⟨c, W, b, ⟨j, hjW⟩, hb, ⟨v, _, hAcc⟩⟩
  rcases exists_leaf_step_of_reachableValue (hb j) with ⟨d, g, u, hd, hAvoid⟩
  unfold avoiding at hAvoid
  rcases hAvoid with ⟨hTd, hnotAcc⟩
  have hu : u = ULift.up false := by
    unfold oneStepLaw at hTd
    rcases hTd with ⟨_, hu⟩ | ⟨⟨k⟩, _, _⟩
    · exact hu
    · exact False.elim (hd k)
  have hv : v = ULift.up false := by
    unfold Accepts at hAcc
    rcases hAcc with ⟨w, hw⟩
    unfold oneStepLaw at hw
    rcases hw with ⟨h0, _⟩ | ⟨_, hinputs, _⟩
    · exact False.elim (h0 j)
    · exact (fillInputs_of_mem hjW b v).symm.trans (hinputs j)
  rw [hv] at hAcc
  rw [hu] at hnotAcc
  exact hnotAcc hAcc

/-- On any signature admitting both a well-founded formation tree and an activity with at
    least one input port, there exists a determinate law exhibiting `RobustChange` while
    failing `FixedEssential` (and hence `Essential`). -/
theorem exists_some_not_all {S : Type u} {P : S → Type u} (ht : Nonempty (Tree P))
    {a : S} (i : P a) :
    ∃ T : Law P (ULift.{u} Bool), Determinate T ∧ RobustChange T ∧ ¬ FixedEssential T := by
  let ff : ULift.{u} Bool := ULift.up false
  let tt : ULift.{u} Bool := ULift.up true
  have hDet : Determinate (oneStepLaw P) := oneStepLaw_determinate P
  rcases exists_leaf ht with ⟨b, hb⟩
  have hBuildFF : Builds (oneStepLaw P) (leaf b hb) ff := by
    rw [leaf, builds_node]
    exact ⟨fun j => False.elim (hb j), Or.inl ⟨hb, rfl⟩, fun j => False.elim (hb j)⟩
  have hReachFF : ReachableValue (oneStepLaw P) ff :=
    (reachableValue_iff (oneStepLaw P) ff).mpr ⟨leaf b hb, hBuildFF⟩
  have hBuildTT : Builds (oneStepLaw P) (.node a (fun _ => leaf b hb)) tt := by
    rw [builds_node]
    exact ⟨fun _ => ff, Or.inr ⟨⟨i⟩, fun _ => rfl, rfl⟩, fun _ => hBuildFF⟩
  have hReachTT : ReachableValue (oneStepLaw P) tt :=
    (reachableValue_iff (oneStepLaw P) tt).mpr ⟨.node a (fun _ => leaf b hb), hBuildTT⟩
  have hGap : SourceGap (oneStepLaw P) := by
    refine ⟨a, fun _ => ff, fun _ => tt, ff, tt,
      fun _ => hReachFF, fun _ => hReachTT,
      fun _ => Or.inr ⟨rfl, rfl⟩,
      ⟨tt, Or.inr ⟨⟨i⟩, fun _ => rfl, rfl⟩⟩, ?_⟩
    rintro ⟨z, hz⟩
    unfold oneStepLaw at hz
    rcases hz with ⟨h0, _⟩ | ⟨_, hff, _⟩
    · exact h0 i
    · have hEq : true = false := congrArg ULift.down (hff i)
      cases hEq
  have hFixed : FixedChange (oneStepLaw P) :=
    (fixedChange_iff_sourceGap (oneStepLaw P)).mpr hGap
  have hRob : RobustChange (oneStepLaw P) :=
    (robustChange_iff_fixed hDet).mpr hFixed
  exact ⟨oneStepLaw P, hDet, hRob, oneStepLaw_not_fixedEssential P⟩

/-- Universal boundary for upgrading `RobustChange` to `Essential` across all determinate
    laws on `P`: this holds iff whenever `Tree P` is nonempty, no constructor has ports. -/
theorem universal_some_to_all_determinate_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), Determinate R → RobustChange R → Essential R) ↔
      (Nonempty (Tree P) → ∀ a, P a → False) := by
  constructor
  · intro hall ht a i
    rcases exists_some_not_all ht i with ⟨T, hDet, hRob, hNotFE⟩
    have hEssential : Essential T := hall (ULift.{u} Bool) T hDet hRob
    exact hNotFE hEssential.fixed
  · intro hno _ _ _ hRob
    rcases hRob.exists_tree_and_port with ⟨ht, a, ⟨i⟩⟩
    exact False.elim (hno ht a i)

/-- Universal boundary for upgrading `RobustChange` to `Essential` across all relational
    laws on `P`: exact same signature condition as the determinate case. -/
theorem universal_some_to_all_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), RobustChange R → Essential R) ↔
      (Nonempty (Tree P) → ∀ a, P a → False) := by
  constructor
  · intro hall
    exact (universal_some_to_all_determinate_iff P).mp (fun V R _ hRob => hall V R hRob)
  · intro hno _ _ hRob
    rcases hRob.exists_tree_and_port with ⟨ht, a, ⟨i⟩⟩
    exact False.elim (hno ht a i)

/-- On any signature admitting both a well-founded formation tree and an activity with at
    least one input port, there exists a (nondeterministic) law exhibiting `FixedEssential`
    while failing `RobustChange` (and hence `Essential`): every node accepts all-`false`
    inputs and outputs arbitrarily, so any redirected past can re-select an all-`false` run. -/
theorem exists_fixed_not_essential {S : Type u} {P : S → Type u} (ht : Nonempty (Tree P))
    {a : S} (i : P a) :
    ∃ T : Law P (ULift.{u} Bool), FixedEssential T ∧ ¬ RobustChange T := by
  let R : Law P (ULift.{u} Bool) := fun _ f _ => ∀ j, (f j).down = false
  let W : P a → Prop := fun _ => True
  let bg : P a → ULift.{u} Bool := fun _ => ULift.up true
  rcases exists_leaf ht with ⟨d, hd⟩
  have hNotAccTT : ¬ Accepts R a W bg (ULift.up true) := by
    rintro ⟨_, hR⟩
    have htf : true = false :=
      (congrArg ULift.down
        (fillInputs_of_mem (W := W) (i := i) True.intro bg (ULift.up true))).symm.trans (hR i)
    cases htf
  have hReachAvoidTT : ReachableValue (avoiding R (Accepts R a W bg)) (ULift.up true) := by
    refine (reachableValue_iff (avoiding R (Accepts R a W bg)) (ULift.up true)).mpr ⟨leaf d hd, ?_⟩
    rw [leaf, builds_node]
    exact ⟨fun j => False.elim (hd j), ⟨fun j => False.elim (hd j), hNotAccTT⟩,
      fun j => False.elim (hd j)⟩
  have hReachFF : ReachableValue R (ULift.up false) := by
    refine (reachableValue_iff R (ULift.up false)).mpr ⟨leaf d hd, ?_⟩
    rw [leaf, builds_node]
    exact ⟨fun j => False.elim (hd j), fun j => False.elim (hd j), fun j => False.elim (hd j)⟩
  have hAccFF : Accepts R a W bg (ULift.up false) :=
    ⟨ULift.up false, fun j =>
      congrArg ULift.down
        (fillInputs_of_mem (W := W) (i := j) True.intro bg (ULift.up false))⟩
  have hFE : FixedEssential R :=
    (fixedEssential_iff_valueCrossing R).mpr
      ⟨a, W, bg, ⟨i, True.intro⟩, fun _ => hReachAvoidTT, ULift.up false, hReachFF, hAccFF⟩
  have hNotRob : ¬ RobustChange R := by
    rintro ⟨_, U, n, p, a', s, _, _, _, _, _, hnfeas⟩
    have hx : U.Runs R (fun _ => ULift.up false) := fun _ _ => rfl
    exact hnfeas ((U.extend_feasible_iff a' (Diagram.redirect s n p) R).mpr
      ⟨fun _ => ULift.up false, hx, ULift.up false, fun _ => rfl⟩)
  exact ⟨R, hFE, hNotRob⟩

/-- Universal boundary for upgrading `FixedEssential` to `Essential` across all relational
    laws on `P`: this holds iff whenever `Tree P` is nonempty, no constructor has ports. -/
theorem universal_fixed_to_essential_iff {S : Type u} (P : S → Type u) :
    (∀ (V : Type u) (R : Law P V), FixedEssential R → Essential R) ↔
      (Nonempty (Tree P) → ∀ a, P a → False) := by
  constructor
  · intro hall ht a i
    rcases exists_fixed_not_essential ht i with ⟨T, hFE, hNotRob⟩
    have hEssential : Essential T := hall (ULift.{u} Bool) T hFE
    exact hNotRob hEssential.robust
  · intro hno _ R hFE
    rcases hFE with ⟨_, U, n, p, a, s, hwf, hopens, _⟩
    rcases (opensAfter_iff U R n p a s hwf).mp hopens with ⟨_, _, ⟨i, _⟩, _⟩
    rcases U.unfolds_iff.mpr hwf with ⟨t, _⟩
    exact False.elim (hno ⟨t n⟩ a i)

end Intrinsic.Formation
