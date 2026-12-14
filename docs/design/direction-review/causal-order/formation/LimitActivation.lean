import FixedActivity
import ActivityOnset
import InfiniteIndex
import PortBoundary

/-!
# LimitActivation: Exact Universal Boundary for Target Finite-Use Onset

This module shows that finite value-use at the target activity `a` (guaranteed in particular when
`P a` is `Covered`) is a substantive structural condition for the onset characterizations in
`ActivityOnset` and `FixedActivity`:

- **`exists_limit_only`:** whenever `Tree P` is nonempty and `P a` is not `Covered`, there exists
  a local formation law `R : Law P (ULift.{u} Nat)` (whose leaf constructor allows unboundedly many
  output values in `ULift.{u} Nat`) such that `a` is enabled under `Possible R`, rejects the
  constant tuple of a zero-input value `v` (`FewInputValue R 0 v`), cannot start on a single-node
  well-founded feasible diagram `U`, and yet admits no adjacent fixed-run opening
  (`¬ FixedActivity R a`, hence also `¬ ActivityBeyond R a (fun _ => False)`). Removing any single
  maximal node `n` from a run enabling `a` leaves `a` enabled after redirecting `n` to any earlier
  node `p`, because the unbounded threshold at `a` survives dropping one value.
- **`universal_activity_onset_iff` / `universal_fixed_onset_iff`:** quantifying across all value
  carriers `V : Type u` and arbitrary local formation laws `R : Law P V`, the onset implications
  for `ActivityBeyond R a (fun _ => False)` and `FixedActivity R a` hold universally if and only
  if `Nonempty (Tree P) → Covered (fun _ : P a => True)`.

Scope note: these equivalences characterize an exact universal structural boundary across
arbitrary local laws `R` (where the counterexample law permits infinitely many outputs). They do
not claim that on a fixed individual law `R`, an infinite port type `P a` must force an onset
failure or gap.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {a : S}

/-- On any nonempty signature where the target port type `P a` is not `Covered`, a local law
over `ULift.{u} Nat` (allowing infinitely many outputs at a portless leaf constructor) makes `a`
enabled, rejects a constant zero-input seed, and admits a well-founded feasible blocking diagram,
while forbidding `FixedActivity R a` because dropping any single maximal node cannot drop an
unbounded input family below every finite threshold. -/
theorem exists_limit_only (ht : Nonempty (Tree P)) (hi : ¬ Covered (fun _ : P a => True)) :
    ∃ R : Law P (ULift.{u} Nat), Enabled (Possible R) a ∧
      (∃ v, FewInputValue R 0 v ∧ ¬ ∃ w, R a (fun _ => v) w) ∧
      (∃ (N : Type u) (U : Diagram P N), WellFounded U.Earlier ∧ U.Feasible R ∧
        ¬ CanUseOn U R a (fun _ => True)) ∧ ¬ FixedActivity R a := by
  have hinf : ¬ ∃ l : List (P a), ∀ i, i ∈ l := fun ⟨l, hl⟩ =>
    hi ⟨l, fun i _ => hl i⟩
  rcases unbounded_index hinf with ⟨f, hf⟩
  rcases hf 0 with ⟨i₀, _⟩
  rcases exists_leaf ht with ⟨b, hb⟩
  have hba : b ≠ a := fun hEq => hb (Eq.mp (congrArg P hEq.symm) i₀)
  let R : Law P (ULift.{u} Nat) :=
    fun d g _ => d = a → ∀ k : Nat, ∃ i : P d, k < (g i).down
  have hRb : ∀ (g : P b → ULift.{u} Nat) (w : ULift.{u} Nat), R b g w :=
    fun _ _ hEq => False.elim (hba hEq)
  have hreach : ∀ v : ULift.{u} Nat, ReachableValue R v := fun v =>
    (reachableValue_iff R v).mpr
      ⟨leaf b hb, (builds_empty_ports R hb (fun i => False.elim (hb i)) v).mpr
        (hRb (fun i => False.elim (hb i)) v)⟩
  have hena : Enabled (Possible R) a :=
    (canUseValues_iff_enabled R a).mp
      ⟨ULift.up 0, ⟨fun i => ULift.up (f i), fun _ => hf, fun i => hreach (ULift.up (f i))⟩⟩
  have hseed : ∃ v, FewInputValue R 0 v ∧ ¬ ∃ w, R a (fun _ => v) w := by
    refine ⟨ULift.up 0, (fewInputValue_zero_iff R (ULift.up 0)).mpr
      ⟨b, fun i => False.elim (hb i), hb, hRb (fun i => False.elim (hb i)) (ULift.up 0)⟩, ?_⟩
    rintro ⟨_, hw⟩
    rcases hw rfl 0 with ⟨_, hlt⟩
    exact Nat.lt_irrefl 0 hlt
  let U : Diagram P PUnit.{u+1} :=
    { root := PUnit.unit
      op := fun _ => b
      src := fun _ i => False.elim (hb i) }
  have hwU : WellFounded U.Earlier :=
    WellFounded.intro fun u =>
      Acc.intro u fun _ h => by
        rcases h with ⟨i, _⟩
        exact False.elim (hb i)
  have hfeasU : U.Feasible R :=
    ⟨fun _ => ULift.up 0, fun _ => hRb (fun _ => ULift.up 0) (ULift.up 0)⟩
  have hnoU : ¬ CanUseOn U R a (fun _ => True) := by
    rintro ⟨x, _, hcan⟩
    rcases (canUseValues_present_iff R a x (fun _ => True)).mp hcan with ⟨s, _, _, hw⟩
    rcases hw rfl (x PUnit.unit).down with ⟨i, hlt⟩
    have hunit : ∀ u : PUnit.{u+1}, u = PUnit.unit := fun u => by
      cases u
      rfl
    change (x PUnit.unit).down < (x (s i)).down at hlt
    rw [hunit (s i)] at hlt
    exact Nat.lt_irrefl _ hlt
  have hnofix : ¬ FixedActivity R a := by
    rintro ⟨N, D, C, n, x, _, _, _, ⟨p, hpC, hpn⟩, _, hyes, hno⟩
    rcases (canUseValues_present_iff R a x C).mp hyes with ⟨s, hsC, w, hRw⟩
    let g : P a → N := Diagram.redirect s n p
    refine hno ((canUseValues_present_iff R a x (fun m => C m ∧ m ≠ n)).mpr ⟨g, ?_, w, ?_⟩)
    · intro i
      by_cases hsi : s i = n
      · have hgi : g i = p := Diagram.redirect_eq s p hsi
        rw [hgi]
        exact ⟨hpC, hpn⟩
      · have hgi : g i = s i := Diagram.redirect_ne s p hsi
        rw [hgi]
        exact ⟨hsC i, hsi⟩
    · intro _ k
      rcases hRw rfl (k + (x n).down) with ⟨i, hlt⟩
      change k + (x n).down < (x (s i)).down at hlt
      have hsi : s i ≠ n := by
        intro heq
        rw [heq] at hlt
        omega
      have hgi : g i = s i := Diagram.redirect_ne s p hsi
      refine ⟨i, ?_⟩
      change k < (x (g i)).down
      rw [hgi]
      omega
  exact ⟨R, hena, hseed, ⟨PUnit.{u+1}, U, hwU, hfeasU, hnoU⟩, hnofix⟩

/-- Exact universal structural boundary for fresh-run activity onset across all local laws `R`
on arbitrary value carriers `V`: enabledness plus a well-founded feasible blocking diagram
universally implies `ActivityBeyond R a (fun _ => False)` iff `P a` is `Covered` whenever
`Tree P` is nonempty. Does not claim that a fixed law with infinite `P a` must fail onset. -/
theorem universal_activity_onset_iff (P : S → Type u) (a : S) :
    (∀ (V : Type u) (R : Law P V), Enabled (Possible R) a →
      (∃ (N : Type u) (U : Diagram P N), WellFounded U.Earlier ∧ U.Feasible R ∧
        ¬ CanUseOn U R a (fun _ => True)) → ActivityBeyond R a (fun _ => False)) ↔
      (Nonempty (Tree P) → Covered (fun _ : P a => True)) := by
  constructor
  · intro hall ht
    refine Classical.byContradiction fun hi => ?_
    rcases exists_limit_only ht hi with ⟨R, hena, _, hblock, hnofix⟩
    exact hnofix (hall (ULift.{u} Nat) R hena hblock).fixedActivity
  · intro hcov V R hena hblock
    have ht : Nonempty (Tree P) := by
      rcases hena with ⟨ts, _⟩
      exact ⟨.node a ts⟩
    have hf : HasFiniteUse R a := hasFiniteUse_of_ports R (hcov ht)
    exact (activityBeyond_empty_iff R a hf).mpr ⟨hena, hblock⟩

/-- Exact universal structural boundary for fixed-run adjacent activity onset across all local
laws `R` on arbitrary value carriers `V`: enabledness plus a rejected zero-input seed universally
implies `FixedActivity R a` iff `P a` is `Covered` whenever `Tree P` is nonempty. Does not claim
that a fixed law with infinite `P a` must fail onset. -/
theorem universal_fixed_onset_iff (P : S → Type u) (a : S) :
    (∀ (V : Type u) (R : Law P V), Enabled (Possible R) a →
      (∃ v, FewInputValue R 0 v ∧ ¬ ∃ w, R a (fun _ => v) w) → FixedActivity R a) ↔
      (Nonempty (Tree P) → Covered (fun _ : P a => True)) := by
  constructor
  · intro hall ht
    refine Classical.byContradiction fun hi => ?_
    rcases exists_limit_only ht hi with ⟨R, hena, hseed, _, hnofix⟩
    exact hnofix (hall (ULift.{u} Nat) R hena hseed)
  · intro hcov V R hena hseed
    have ht : Nonempty (Tree P) := by
      rcases hena with ⟨ts, _⟩
      exact ⟨.node a ts⟩
    have hf : HasFiniteUse R a := hasFiniteUse_of_ports R (hcov ht)
    exact (fixedActivity_iff_rejected_seed R a hf).mpr ⟨hena, hseed⟩

end Intrinsic.Formation
