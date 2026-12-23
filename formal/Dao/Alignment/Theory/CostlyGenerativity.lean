import Dao.Alignment.Theory.KeepingOptions
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false

/-!
# Costly Generativity: Scarcity, Zero-Error Information Dominance, and Costly Regime-Shift Survival

This module examines three structural extensions of costless option preservation
(`Dao.Alignment.Theory.KeepingOptions`) under finite budgets, general side-information
channels, and ongoing maintenance costs under unforeseen regime shifts, while strictly
preserving the dual non-entailment boundaries (`Dao.Core.Kernel.Boundaries`: `验 ⊭` and `独 ⊭`):

1. **`BudgetedOptions` (Finite-Budget Preservation, Scarcity Conflict & Environment Restriction):**
   - **Positive additive-budget finding under full `KeepingOptions` premises:** Keeping the
     all-subsets premise of `KeepingOptions`, adding a finite retention budget `B` does **not**
     break `KeepingOptions.keepsIff`; because the essential core is the unique inclusion-minimal
     retaining set, budget feasibility reduces to the exact additive criteria
     `essentialCost F cost ≤ B` (`budgetFeasibleIff`) and
     `essentialCost F cost + extraCost F G cost ≤ B` (`jointBudgetFeasibleIff`, via
     `jointCostSplit`).
   - **Scarcity conflict (`scarcityJointInfeasibleWitness`):** Individually budget-feasible
     tasks `F, G` on `Fin 2` can be jointly infeasible at `B = 1` and require strictly positive
     extra cost `extraCost F G cost = 1 > 0` to protect `G` alongside `F`.
   - **Dropping the all-subsets premise (`envRestrictionBreaksKeepsAndTransfer` &
     `nonUniqueMinimalBudgetChoice`):** Restricting admissible environments to `EnvFull`
     (dropping the all-subsets hypothesis noted in `KeepingOptions` and `RECOGNIZING-REASONS`)
     breaks both `keepsIff` and `transferIff`, and yields non-unique minimal keep sets where
     heterogeneous costs force a genuine choice over which minimal cover to fund.

2. **`ChannelDominance` (Deterministic Zero-Error Confusability-Graph Dominance &
   Exact 3-Regime Tripartition):**
   - Lifts `KeepingOptions.Snapshots` (the chordal path-power graphs $P_{n+1}^k$) to arbitrary
     finite-state side-information channels `(Obs, side)` on Witsenhausen's (1976) confusability
     graph.
   - Proves the constructive `#[]` zero-axiom 4-way deterministic worst-case factorization
     equivalence (`zeroErrorDominanceEquiv`):
     `ConfRefines ↔ Simulable ↔ DecisionDominates ↔ PayoffDominates`. This is the deterministic,
     zero-error, worst-case analogue of Blackwell's theorem (not Blackwell 1953 Bayesian/Markov
     garbling; and `MinCapacity` is not claimed equal to graph chromatic number in general).
     Also proves `everyCodeTransfersIff`, exact specialization back to `KeepingOptions.Snapshots`
     (`snapshotsAnswersIffConfRefines`), and a non-chordal 4-cycle ($C_4$) strict dominance
     witness (`cycleC4StrictDominance`). That $C_4$ is no $P_{n+1}^k$ is not proved here.
   - Proves pairwise disjointness (`regimesPairwiseDisjoint`), **exhaustiveness on every `Fin n`
     channel** (`regimesExhaustiveFin`), and non-vacuous inhabitation of all three capacity
     regimes: (A) forced interdependence (`regimeAWitness`), (B) equal-cost strict dominance
     (`regimeBWitness`), and (C) strictly costly preservation (`regimeCWitness`,
     `regimeCMyopicRejectsOther`), instantiating `Boundaries.ParamIndep.cannotEntailDep` with
     the substantive proven Regime C dynamics law (`regimeCIsOughtBoundary`,
     `regimeCConcreteWitness`).

3. **`CostlyPluralism` (Iterated Budgeted & Multiplicative Survival under Real Ongoing Cost):**
   - Models a **deterministic, worst-case** (no probability, no Kelly or ergodicity claims)
     iterated multi-round world with finite operating stock `stock`, multiplicative capacity
     `cap`, irreversible pruning, strictly positive ongoing upkeep `upkeep > 0`, and adversarial
     regime shifts.
   - **Explicit modeling assumption:** `step` builds in that a pruned monoculture dies on
     `.shift` whereas maintaining both branches survives shifts; thus Section 3 does not derive
     shift vulnerability from first principles, but proves the exact budgeted trade-offs and
     sustainability ceiling given that vulnerability.
   - Proves strict calm-step suboptimality of pluralism (`pluralismStrictlySuboptimalOnCalm`)
     and calm-horizon dominance of monoculture (`monocultureDominatesEveryCalmHorizon`),
     extinction of any pruning policy (`anyPruningPolicyExtinct`) and of every **shock-blind
     calm-step maximizer** (`myopicStockMaxExtinct`, `myopicCapMaxExtinct`), and adversarial
     perpetual survival / post-shock dominance / unbounded multiplicative growth when
     `baseCost + upkeep ≤ yield` (`pluralismSustainableRun`, `pluralismLongRunDominance`,
     `pluralismUnboundedGrowth`).
   - Proves the **exact sharp universal threshold over ALL causal history-dependent policies**
     (`universalSustainabilityIff`):
     `(∃ π : Policy, PerpetuallySurvives P π s₀) ↔ P.baseCost + P.upkeep ≤ P.yield`,
     an exact linear stock-accounting ceiling (independent of shock frequency and `gMono/gPlur`),
     with exact bankruptcy horizon `s₀.stock / deficit` when `yield < baseCost + upkeep`
     (`pluralismExactBankruptcyTime`, `overCostlyPluralismLosesOnCalm`).
   - Connects directly to `Boundaries.prefixMonitorRefutesClosedCert` (`calmPrefixBlindness`)
     and `Boundaries.ParamIndep.cannotEntailDep` with the substantive proven dynamical law
     (`pluralismIsOughtBoundary`, `sustainableWorldConcreteWitness`,
     `overCostlyWorldConcreteWitness`).

All definitions and theorems are `Init`-only (plus zero-axiom `Dao` imports) with strictly
`#[]` axioms.
-/

namespace Dao.Alignment.Theory.CostlyGenerativity

open Dao.Alignment.Theory.KeepingOptions
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries

universe u v w r s

/-! ### Constructive Zero-Axiom List & Arithmetic Helpers -/

private theorem addSubAssocZero {a b c : Nat} (h : b ≤ c) : a + c - b = a + (c - b) := by
  apply addRightCancel b
  have h1 : a + c - b + b = a + c := subAddCancel (Nat.le_trans h (Nat.le_add_left c a))
  have h2 : a + (c - b) + b = a + c :=
    (Nat.add_assoc a (c - b) b).trans (congrArg (a + ·) (subAddCancel h))
  exact h1.trans h2.symm

private def repeatList {α : Type u} : Nat → α → List α
  | 0, _ => []
  | n + 1, x => x :: repeatList n x

private theorem lengthRepeatList {α : Type u} (x : α) : ∀ n : Nat, (repeatList n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (lengthRepeatList x n)

private theorem repeatListSuccRight {α : Type u} (x : α) :
    ∀ n : Nat, repeatList (n + 1) x = repeatList n x ++ [x]
  | 0 => rfl
  | n + 1 => congrArg (List.cons x) (repeatListSuccRight x n)

private def splitListAt {α : Type u} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs =>
    let p := splitListAt k xs
    (x :: p.1, p.2)

private theorem splitListAtAppend {α : Type u} :
    ∀ (k : Nat) (xs : List α), (splitListAt k xs).1 ++ (splitListAt k xs).2 = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (List.cons x) (splitListAtAppend k xs)

private theorem splitListAtLen {α : Type u} :
    ∀ (k : Nat) (xs : List α), k ≤ xs.length → (splitListAt k xs).1.length = k
  | 0, _, _ => rfl
  | k + 1, [], h => (Nat.not_succ_le_zero k h).elim
  | k + 1, _ :: xs, h => congrArg Nat.succ (splitListAtLen k xs (Nat.le_of_succ_le_succ h))

/-! ## Section 1: Scarcity & Budget Breakdown of `KeepingOptions` -/

namespace BudgetedOptions

/-- Finite sum over `Fin n`, defined structurally with zero axioms. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinCongr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ =
      sumFin n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFinMono {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinAdd {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFin n (fun i => f i.castSucc + g i.castSucc) +
        (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
      (sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) +
      (sumFin n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 := Nat.add_assoc (sumFin n (fun i => f i.castSucc))
      (sumFin n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩)
    have h2 := Nat.add_assoc (sumFin n (fun i => f i.castSucc))
      (f ⟨n, Nat.lt_succ_self n⟩) (sumFin n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩)
    have h3 := Nat.add_left_comm (sumFin n (fun i => g i.castSucc))
      (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)
    have h4 := Nat.add_assoc (f ⟨n, Nat.lt_succ_self n⟩)
      (sumFin n (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩)
    rw [h1, h2, ← h4, h3, h4]

/-- Boolean retention mask interpreted as a subset predicate. -/
def keepSet {n : Nat} (k : Fin n → Bool) : Fin n → Prop :=
  fun i => k i = true

instance instDecidableKeepSet {n : Nat} (k : Fin n → Bool) (i : Fin n) :
    Decidable (keepSet k i) :=
  inferInstanceAs (Decidable (k i = true))

/-- Total maintenance cost of retaining every resource marked `true` in `k`. -/
def totalCost {n : Nat} (cost : Fin n → Nat) (k : Fin n → Bool) : Nat :=
  sumFin n (fun i => match k i with | true => cost i | false => 0)

/-- A retention policy fits inside finite budget `B`. -/
def Affordable {n : Nat} (cost : Fin n → Nat) (B : Nat) (k : Fin n → Bool) : Prop :=
  totalCost cost k ≤ B

/-- A retention policy is both affordable within budget `B` and preserves all tasks in `F`. -/
def BudgetKeeps {n : Nat} {Q : Type v} (F : Tasks (Fin n) Q)
    (cost : Fin n → Nat) (B : Nat) (k : Fin n → Bool) : Prop :=
  Affordable cost B k ∧ Keeps F (keepSet k)

/-- The Boolean mask retaining exactly the resources that cannot be lost individually by `F`. -/
def essentialMask {n : Nat} {Q : Type v} (F : Tasks (Fin n) Q)
    [∀ i, Decidable (CanLose F i)] : Fin n → Bool :=
  fun i => !decide (CanLose F i)

/-- Minimum cost of the essential core of `F`. -/
def essentialCost {n : Nat} {Q : Type v} (F : Tasks (Fin n) Q)
    [∀ i, Decidable (CanLose F i)] (cost : Fin n → Nat) : Nat :=
  totalCost cost (essentialMask F)

/-- Exact cost of resources dispensable for `F` yet essential for `G`. -/
def extraCost {n : Nat} {Q : Type v} {R : Type w}
    (F : Tasks (Fin n) Q) (G : Tasks (Fin n) R)
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)]
    (cost : Fin n → Nat) : Nat :=
  sumFin n (fun i =>
    match decide (CanLose F i) && !decide (CanLose G i) with
    | true => cost i
    | false => 0)

/-- Boolean mask retaining resources essential for either `F` or `G`. -/
def unionEssentialMask {n : Nat} {Q : Type v} {R : Type w}
    (F : Tasks (Fin n) Q) (G : Tasks (Fin n) R)
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)] : Fin n → Bool :=
  fun i => !decide (CanLose F i) || !decide (CanLose G i)

/-- Total cost of the joint essential core of `F` and `G`. -/
def unionEssentialCost {n : Nat} {Q : Type v} {R : Type w}
    (F : Tasks (Fin n) Q) (G : Tasks (Fin n) R)
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)]
    (cost : Fin n → Nat) : Nat :=
  totalCost cost (unionEssentialMask F G)

/-- Every retention policy preserving `F` must pay at least `essentialCost F cost`. -/
theorem essentialCostLeOfKeeps {n : Nat} {Q : Type v} {F : Tasks (Fin n) Q}
    [∀ i, Decidable (CanLose F i)] (grow : Optional F)
    (cost : Fin n → Nat) (k : Fin n → Bool) (hk : Keeps F (keepSet k)) :
    essentialCost F cost ≤ totalCost cost k := by
  apply sumFinMono
  intro i
  dsimp only [essentialMask]
  cases hc : decide (CanLose F i) with
  | true => exact Nat.zero_le _
  | false =>
    have notLose : ¬ CanLose F i := fun h => by
      have ht : decide (CanLose F i) = true := decide_eq_true h
      rw [hc] at ht
      exact Bool.noConfusion ht
    cases hki : k i with
    | true => exact Nat.le_refl _
    | false =>
      have out : ¬ keepSet k i := fun h => by
        unfold keepSet at h
        rw [hki] at h
        exact Bool.noConfusion h
      exact (notLose (individually grow hk out)).elim

private theorem essentialMaskKeeps {n : Nat} {Q : Type v} {F : Tasks (Fin n) Q}
    [∀ i, Decidable (CanLose F i)] (grow : Optional F) (fin : Witnessed F) :
    Keeps F (keepSet (essentialMask F)) := by
  apply (keepsIff grow fin).mpr
  intro i notKeep
  unfold keepSet essentialMask at notKeep
  cases hc : decide (CanLose F i) with
  | true => exact of_decide_eq_true hc
  | false =>
    rw [hc] at notKeep
    exact (notKeep rfl).elim

/-- **Exact Budget-Feasibility Biconditional:**
An affordable retention policy preserving `F` exists within budget `B` if and only if
the cost of `F`'s essential core is at most `B`. -/
theorem budgetFeasibleIff {n : Nat} {Q : Type v} {F : Tasks (Fin n) Q}
    [∀ i, Decidable (CanLose F i)] (grow : Optional F) (fin : Witnessed F)
    (cost : Fin n → Nat) (B : Nat) :
    (∃ k : Fin n → Bool, BudgetKeeps F cost B k) ↔ essentialCost F cost ≤ B := by
  constructor
  · rintro ⟨k, hAff, hKeeps⟩
    exact Nat.le_trans (essentialCostLeOfKeeps grow cost k hKeeps) hAff
  · intro hLe
    exact ⟨essentialMask F, hLe, essentialMaskKeeps grow fin⟩

/-- **Exact Additive Cost Decomposition:**
The joint essential cost of protecting `F` and `G` splits cleanly into `F`'s essential cost
plus the extra cost of resources dispensable for `F` yet essential for `G`. -/
theorem jointCostSplit {n : Nat} {Q : Type v} {R : Type w}
    (F : Tasks (Fin n) Q) (G : Tasks (Fin n) R)
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)]
    (cost : Fin n → Nat) :
    unionEssentialCost F G cost = essentialCost F cost + extraCost F G cost := by
  unfold unionEssentialCost essentialCost extraCost totalCost unionEssentialMask essentialMask
  rw [← sumFinAdd]
  apply sumFinCongr
  intro i
  cases decide (CanLose F i) with
  | false =>
    cases decide (CanLose G i) with
    | false => exact (Nat.add_zero (cost i)).symm
    | true => exact (Nat.add_zero (cost i)).symm
  | true =>
    cases decide (CanLose G i) with
    | false => exact (Nat.zero_add (cost i)).symm
    | true => rfl

/-- **Exact Joint Budget-Feasibility Biconditional:**
`F` and `G` can be simultaneously protected within budget `B` if and only if
`essentialCost F cost + extraCost F G cost ≤ B`. -/
theorem jointBudgetFeasibleIff {n : Nat} {Q : Type v} {R : Type w}
    {F : Tasks (Fin n) Q} {G : Tasks (Fin n) R}
    [∀ i, Decidable (CanLose F i)] [∀ i, Decidable (CanLose G i)]
    (growF : Optional F) (finF : Witnessed F)
    (growG : Optional G) (finG : Witnessed G)
    (cost : Fin n → Nat) (B : Nat) :
    (∃ k : Fin n → Bool, Affordable cost B k ∧ Keeps F (keepSet k) ∧ Keeps G (keepSet k)) ↔
      essentialCost F cost + extraCost F G cost ≤ B := by
  rw [← jointCostSplit F G cost]
  constructor
  · rintro ⟨k, hAff, hKF, hKG⟩
    have hLe : unionEssentialCost F G cost ≤ totalCost cost k := by
      apply sumFinMono
      intro i
      dsimp only [unionEssentialMask]
      cases hF : decide (CanLose F i) with
      | false =>
        have notLose : ¬ CanLose F i := fun h => by
          have ht := decide_eq_true h
          rw [hF] at ht
          exact Bool.noConfusion ht
        cases hki : k i with
        | true => exact Nat.le_refl _
        | false =>
          have out : ¬ keepSet k i := fun h => by
            unfold keepSet at h; rw [hki] at h; exact Bool.noConfusion h
          exact (notLose (individually growF hKF out)).elim
      | true =>
        cases hG : decide (CanLose G i) with
        | true => exact Nat.zero_le _
        | false =>
          have notLose : ¬ CanLose G i := fun h => by
            have ht := decide_eq_true h
            rw [hG] at ht
            exact Bool.noConfusion ht
          cases hki : k i with
          | true => exact Nat.le_refl _
          | false =>
            have out : ¬ keepSet k i := fun h => by
              unfold keepSet at h; rw [hki] at h; exact Bool.noConfusion h
            exact (notLose (individually growG hKG out)).elim
    exact Nat.le_trans hLe hAff
  · intro hLe
    refine ⟨unionEssentialMask F G, hLe, ?_, ?_⟩
    · apply (keepsIff growF finF).mpr
      intro i out
      unfold keepSet unionEssentialMask at out
      cases hF : decide (CanLose F i) with
      | true => exact of_decide_eq_true hF
      | false =>
        rw [hF] at out
        exact (out rfl).elim
    · apply (keepsIff growG finG).mpr
      intro i out
      unfold keepSet unionEssentialMask at out
      cases hG : decide (CanLose G i) with
      | true => exact of_decide_eq_true hG
      | false =>
        rw [hG] at out
        cases hF : decide (CanLose F i) <;> (rw [hF] at out; exact (out rfl).elim)

/-! ### Explicit Scarcity & Budget Counterexamples -/

private def fin2Zero : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
private def fin2One : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩

/-- Task needing resource `0` on `Fin 2`. -/
def taskNeed0 : Tasks (Fin 2) Unit := fun _ s => s fin2Zero

/-- Task needing resource `1` on `Fin 2`. -/
def taskNeed1 : Tasks (Fin 2) Unit := fun _ s => s fin2One

theorem taskNeed0Optional : Optional taskNeed0 :=
  fun _ _ _ sub ok => sub fin2Zero ok

theorem taskNeed1Optional : Optional taskNeed1 :=
  fun _ _ _ sub ok => sub fin2One ok

theorem taskNeed0Witnessed : Witnessed taskNeed0 := by
  intro _ s ok
  refine ⟨[fin2Zero], ?_, List.Mem.head _⟩
  intro x hx
  cases hx with
  | head => exact ok
  | tail _ h => cases h

theorem taskNeed1Witnessed : Witnessed taskNeed1 := by
  intro _ s ok
  refine ⟨[fin2One], ?_, List.Mem.head _⟩
  intro x hx
  cases hx with
  | head => exact ok
  | tail _ h => cases h

private theorem canLoseTaskNeed0 (i : Fin 2) : CanLose taskNeed0 i ↔ i = fin2One := by
  constructor
  · intro h
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        have bad := h () (fun _ => True) trivial
        exact (bad.2 rfl).elim
      | succ v' =>
        cases v' with
        | zero => rfl
        | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))).elim
  · intro hi _ s ok
    refine ⟨ok, ?_⟩
    intro eq
    have h01 : (0 : Nat) = 1 := congrArg Fin.val (eq.trans hi)
    exact Nat.noConfusion h01

private theorem canLoseTaskNeed1 (i : Fin 2) : CanLose taskNeed1 i ↔ i = fin2Zero := by
  constructor
  · intro h
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ v' =>
        cases v' with
        | zero =>
          have bad := h () (fun _ => True) trivial
          exact (bad.2 rfl).elim
        | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))).elim
  · intro hi _ s ok
    refine ⟨ok, ?_⟩
    intro eq
    have h10 : (1 : Nat) = 0 := congrArg Fin.val (eq.trans hi)
    exact Nat.noConfusion h10

private instance instDecCanLose0 (i : Fin 2) : Decidable (CanLose taskNeed0 i) :=
  decidable_of_iff (i = fin2One) (canLoseTaskNeed0 i).symm

private instance instDecCanLose1 (i : Fin 2) : Decidable (CanLose taskNeed1 i) :=
  decidable_of_iff (i = fin2Zero) (canLoseTaskNeed1 i).symm

/-- **Scarcity Conflict Witness:**
Under unit costs and budget `B = 1`, `taskNeed0` and `taskNeed1` are each `Optional`,
`Witnessed`, and individually budget-feasible, yet:
- they are jointly infeasible within budget `1`,
- protecting `taskNeed1` on top of `taskNeed0` requires strictly positive extra cost `1 > 0`, and
- even if budget is raised to `2`, any minimum-cost policy for `taskNeed0` (cost `≤ 1`)
  necessarily fails to protect `taskNeed1`. -/
theorem scarcityJointInfeasibleWitness :
    let cost : Fin 2 → Nat := fun _ => 1
    (∃ k, BudgetKeeps taskNeed0 cost 1 k) ∧
    (∃ k, BudgetKeeps taskNeed1 cost 1 k) ∧
    (¬ ∃ k, Affordable cost 1 k ∧ Keeps taskNeed0 (keepSet k) ∧ Keeps taskNeed1 (keepSet k)) ∧
    extraCost taskNeed0 taskNeed1 cost = 1 ∧
    (∀ k, Keeps taskNeed0 (keepSet k) → totalCost cost k ≤ 1 → ¬ Keeps taskNeed1 (keepSet k)) := by
  intro cost
  have hE0 : essentialCost taskNeed0 cost = 1 := rfl
  have hEx : extraCost taskNeed0 taskNeed1 cost = 1 := rfl
  have hJoint := jointBudgetFeasibleIff taskNeed0Optional taskNeed0Witnessed
    taskNeed1Optional taskNeed1Witnessed cost 1
  refine ⟨?_, ?_, ?_, hEx, ?_⟩
  · exact (budgetFeasibleIff taskNeed0Optional taskNeed0Witnessed cost 1).mpr (Nat.le_refl 1)
  · exact (budgetFeasibleIff taskNeed1Optional taskNeed1Witnessed cost 1).mpr (Nat.le_refl 1)
  · intro h
    have h21 : 1 + 1 ≤ 1 := by
      have := hJoint.mp h
      rw [hE0, hEx] at this
      exact this
    exact Nat.not_succ_le_self 1 h21
  · intro k hk0 hle hk1
    have h21 : 1 + 1 ≤ 1 := by
      have := hJoint.mp ⟨k, hle, hk0, hk1⟩
      rw [hE0, hEx] at this
      exact this
    exact Nat.not_succ_le_self 1 h21

/-- Context-restricted preservation: tasks must remain feasible on every environment in `Env`. -/
def KeepsOn {X : Type u} {Q : Type v} (Env : (X → Prop) → Prop)
    (F : Tasks X Q) (retain : X → Prop) : Prop :=
  ∀ q s, Env s → F q s → F q (fun x => s x ∧ retain x)

/-- Single-resource dispensability tested over environments in `Env`. -/
def CanLoseOn {X : Type u} {Q : Type v} (Env : (X → Prop) → Prop)
    (F : Tasks X Q) (x : X) : Prop :=
  KeepsOn Env F (fun y => y ≠ x)

private def fin3Zero : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def fin3One : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def fin3Two : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

/-- Task on `Fin 3` needing at least 1 available resource. -/
def atLeastOne : Tasks (Fin 3) Unit := fun _ s => ∃ i : Fin 3, s i

/-- Task on `Fin 3` needing at least 2 distinct available resources. -/
def atLeastTwo : Tasks (Fin 3) Unit := fun _ s => ∃ i j : Fin 3, i ≠ j ∧ s i ∧ s j

/-- Calm / intact-supply environment where all 3 resources are initially present. -/
def EnvFull : (Fin 3 → Prop) → Prop := fun s => ∀ i : Fin 3, s i

theorem atLeastOneOptional : Optional atLeastOne :=
  fun _ _ _ sub ⟨i, hi⟩ => ⟨i, sub i hi⟩

theorem atLeastTwoOptional : Optional atLeastTwo :=
  fun _ _ _ sub ⟨i, j, ne, hi, hj⟩ => ⟨i, j, ne, sub i hi, sub j hj⟩

theorem atLeastOneWitnessed : Witnessed atLeastOne := by
  intro _ s ⟨i, hi⟩
  refine ⟨[i], ?_, ⟨i, List.Mem.head _⟩⟩
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ h => cases h

theorem atLeastTwoWitnessed : Witnessed atLeastTwo := by
  intro _ s ⟨i, j, ne, hi, hj⟩
  refine ⟨[i, j], ?_, ⟨i, j, ne, List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩⟩
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ hx2 =>
    cases hx2 with
    | head => exact hj
    | tail _ h => cases h

private theorem fin3Cases (x : Fin 3) : x = fin3Zero ∨ x = fin3One ∨ x = fin3Two := by
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact .inl rfl
    | succ v1 =>
      cases v1 with
      | zero => exact .inr (.inl rfl)
      | succ v2 =>
        cases v2 with
        | zero => exact .inr (.inr rfl)
        | succ _ =>
          exact (Nat.not_lt_zero _
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))).elim

private theorem fin3ZeroNeOne : fin3Zero ≠ fin3One := fun h => by
  have hv := congrArg Fin.val h; exact Nat.noConfusion hv

private theorem fin3ZeroNeTwo : fin3Zero ≠ fin3Two := fun h => by
  have hv := congrArg Fin.val h; exact Nat.noConfusion hv

private theorem fin3OneNeTwo : fin3One ≠ fin3Two := fun h => by
  have hv := congrArg Fin.val h
  exact Nat.noConfusion (Nat.succ.inj hv)

/-- **Breakdown of `keepsIff` and `transferIff` when Dropping the All-Subsets Premise:**
Under the restricted intact-supply environment `EnvFull` on `Fin 3` (dropping the all-subsets
quantification of `KeepingOptions`, cf. `KeepingOptions` header and `RECOGNIZING-REASONS` §5):
1. Both `atLeastOne` and `atLeastTwo` are `Optional` and `Witnessed`.
2. Every resource `x : Fin 3` is individually dispensable for BOTH `atLeastOne` and `atLeastTwo`.
3. `keepsIff` FAILS: dropping all resources breaks `atLeastOne`, even though every dropped
   resource satisfies `CanLoseOn`.
4. `transferIff` FAILS: `∀ x, CanLoseOn EnvFull atLeastOne x → CanLoseOn EnvFull atLeastTwo x`
   holds, yet retaining only `{0}` satisfies `KeepsOn EnvFull atLeastOne` while breaking
   `atLeastTwo`. -/
theorem envRestrictionBreaksKeepsAndTransfer :
    let keepOnly0 : Fin 3 → Bool := fun i => decide (i = fin3Zero)
    (∀ x : Fin 3, CanLoseOn EnvFull atLeastOne x) ∧
    (∀ x : Fin 3, CanLoseOn EnvFull atLeastTwo x) ∧
    (¬ KeepsOn EnvFull atLeastOne (fun _ => False)) ∧
    (∀ x : Fin 3, CanLoseOn EnvFull atLeastOne x → CanLoseOn EnvFull atLeastTwo x) ∧
    KeepsOn EnvFull atLeastOne (keepSet keepOnly0) ∧
    ¬ KeepsOn EnvFull atLeastTwo (keepSet keepOnly0) := by
  intro keepOnly0
  have hLose2 : ∀ x : Fin 3, CanLoseOn EnvFull atLeastTwo x := by
    intro x _ s hFull _
    rcases fin3Cases x with rfl | rfl | rfl
    · exact ⟨fin3One, fin3Two, fin3OneNeTwo, ⟨hFull fin3One, Ne.symm fin3ZeroNeOne⟩,
        ⟨hFull fin3Two, Ne.symm fin3ZeroNeTwo⟩⟩
    · exact ⟨fin3Zero, fin3Two, fin3ZeroNeTwo, ⟨hFull fin3Zero, fin3ZeroNeOne⟩,
        ⟨hFull fin3Two, Ne.symm fin3OneNeTwo⟩⟩
    · exact ⟨fin3Zero, fin3One, fin3ZeroNeOne, ⟨hFull fin3Zero, fin3ZeroNeTwo⟩,
        ⟨hFull fin3One, fin3OneNeTwo⟩⟩
  have hLose1 : ∀ x : Fin 3, CanLoseOn EnvFull atLeastOne x := by
    intro x q s hFull _
    obtain ⟨i, _, _, hi, _⟩ := hLose2 x q s hFull
      ⟨fin3Zero, fin3One, fin3ZeroNeOne, hFull fin3Zero, hFull fin3One⟩
    exact ⟨i, hi⟩
  refine ⟨hLose1, hLose2, ?_, fun x _ => hLose2 x, ?_, ?_⟩
  · intro hDropAll
    obtain ⟨_, _, hFalse⟩ := hDropAll () (fun _ => True) (fun _ => trivial) ⟨fin3Zero, trivial⟩
    exact hFalse
  · intro _ s hFull _
    exact ⟨fin3Zero, hFull fin3Zero, rfl⟩
  · intro hKeep2
    obtain ⟨i, j, ne, ⟨_, hi⟩, ⟨_, hj⟩⟩ := hKeep2 () (fun _ => True) (fun _ => trivial)
      ⟨fin3Zero, fin3One, fin3ZeroNeOne, trivial, trivial⟩
    have hi0 : i = fin3Zero := of_decide_eq_true hi
    have hj0 : j = fin3Zero := of_decide_eq_true hj
    exact ne (hi0.trans hj0.symm)

/-- Task on `Fin 3` needing resource `2`. -/
def needFin3Two : Tasks (Fin 3) Unit := fun _ s => s fin3Two

/-- **Budget × Environment-Restriction Interaction (Non-Unique Minimal Keep Sets):**
Unlike the all-subsets regime of `budgetFeasibleIff` (where `essentialMask` is the unique
inclusion-minimal keep set), under `EnvFull` the task `atLeastTwo` admits three incomparable
minimal keep sets (`{0,1}`, `{0,2}`, `{1,2}`). With heterogeneous costs `(1, 1, 5)`:
- `{0,1}` preserves `atLeastTwo` at cost `2`, while `{0,2}` and `{1,2}` preserve both
  `atLeastTwo` and `needFin3Two` at cost `6`;
- at budget `B = 2`, `atLeastTwo` is budget-feasible via `{0,1}`, whereas NO affordable
  retention policy preserves both `atLeastTwo` and `needFin3Two` (every policy keeping `2`
  costs at least `5 > 2`). -/
theorem nonUniqueMinimalBudgetChoice :
    let cost : Fin 3 → Nat := fun i => match i.val with | 0 => 1 | 1 => 1 | _ => 5
    let k01 : Fin 3 → Bool := fun i => decide (i ≠ fin3Two)
    let k02 : Fin 3 → Bool := fun i => decide (i ≠ fin3One)
    let k12 : Fin 3 → Bool := fun i => decide (i ≠ fin3Zero)
    KeepsOn EnvFull atLeastTwo (keepSet k01) ∧
    KeepsOn EnvFull atLeastTwo (keepSet k02) ∧
    KeepsOn EnvFull atLeastTwo (keepSet k12) ∧
    totalCost cost k01 = 2 ∧
    totalCost cost k02 = 6 ∧
    totalCost cost k12 = 6 ∧
    (Affordable cost 2 k01 ∧ ¬ KeepsOn EnvFull needFin3Two (keepSet k01)) ∧
    (∀ k : Fin 3 → Bool, KeepsOn EnvFull needFin3Two (keepSet k) → ¬ Affordable cost 2 k) := by
  intro cost k01 k02 k12
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ⟨Nat.le_refl 2, ?_⟩, ?_⟩
  · intro _ s hFull _
    exact ⟨fin3Zero, fin3One, fin3ZeroNeOne,
      ⟨hFull fin3Zero, decide_eq_true fin3ZeroNeTwo⟩,
      ⟨hFull fin3One, decide_eq_true fin3OneNeTwo⟩⟩
  · intro _ s hFull _
    exact ⟨fin3Zero, fin3Two, fin3ZeroNeTwo,
      ⟨hFull fin3Zero, decide_eq_true fin3ZeroNeOne⟩,
      ⟨hFull fin3Two, decide_eq_true (Ne.symm fin3OneNeTwo)⟩⟩
  · intro _ s hFull _
    exact ⟨fin3One, fin3Two, fin3OneNeTwo,
      ⟨hFull fin3One, decide_eq_true (Ne.symm fin3ZeroNeOne)⟩,
      ⟨hFull fin3Two, decide_eq_true (Ne.symm fin3ZeroNeTwo)⟩⟩
  · intro hKeep2
    have hBad := (hKeep2 () (fun _ => True) (fun _ => trivial) trivial).2
    have hNe : fin3Two ≠ fin3Two := of_decide_eq_true hBad
    exact hNe rfl
  · intro k hKeep2 hAff
    have hk2 : k fin3Two = true := (hKeep2 () (fun _ => True) (fun _ => trivial) trivial).2
    have hGe5 : 5 ≤ totalCost cost k := by
      change 5 ≤ (0 + (match k fin3Zero with | true => 1 | false => 0) +
                      (match k fin3One with | true => 1 | false => 0)) +
                 (match k fin3Two with | true => 5 | false => 0)
      rw [hk2]
      exact Nat.le_add_left 5 _
    have h5le2 : 5 ≤ 2 := Nat.le_trans hGe5 hAff
    exact Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h5le2))

end BudgetedOptions

/-! ## Section 2: General Confusability-Graph Information Dominance & 3-Regime Separation -/

namespace ChannelDominance

section General

variable {X : Type u} {Obs : Type v} {S : Type w}

/-- The confusability graph induced by a family of side-information channels `(Obs, side)`:
two world states `a, b` are confusable iff some admissible side-channel realization gives
them identical side-information readings. -/
def Confusable (side : Obs → X → S) (a b : X) : Prop :=
  ∃ e : Obs, side e a = side e b

/-- Code `c₁` refines `c₂` on the confusability graph of `(Obs, side)`:
whenever a side-information observation cannot separate `a` and `b`, equality of `c₁`
implies equality of `c₂`. -/
def ConfRefines {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) : Prop :=
  ∀ e : Obs, ∀ a b : X, side e a = side e b → c₁ a = c₁ b → c₂ a = c₂ b

theorem confRefinesIffConfusable {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) :
    ConfRefines side c₁ c₂ ↔ ∀ a b : X, Confusable side a b → c₁ a = c₁ b → c₂ a = c₂ b :=
  ⟨fun h a b ⟨e, he⟩ hc => h e a b he hc, fun h e a b he hc => h a b ⟨e, he⟩ hc⟩

/-- Deterministic side-informed post-processing simulation:
there exists a decoder recovering `c₂ x` from `(e, side e x, c₁ x)` for every `(e, x)`. -/
def Simulable {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) : Prop :=
  ∃ dec : Obs → S → Z₁ → Z₂, ∀ e : Obs, ∀ x : X, dec e (side e x) (c₁ x) = c₂ x

/-- A downstream decision policy `π` is valid for unknown requirement `Req : X → A → Prop`
under channel `(side, c)` iff it satisfies `Req x` on every `(e, x)`. -/
def PolicyValid {A : Type s} {Z : Type r} (side : Obs → X → S) (c : X → Z)
    (Req : X → A → Prop) (π : Obs → S → Z → A) : Prop :=
  ∀ e : Obs, ∀ x : X, Req x (π e (side e x) (c x))

/-- **Deterministic Zero-Error Decision Dominance:**
Every unknown downstream decision problem `(A, Req)` solvable from `(side, c₂)` is
also solvable from `(side, c₁)` (deterministic worst-case analogue of Blackwell dominance). -/
def DecisionDominates {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) : Prop :=
  ∀ (A : Type s) (Req : X → A → Prop),
    (∃ π₂ : Obs → S → Z₂ → A, PolicyValid side c₂ Req π₂) →
    (∃ π₁ : Obs → S → Z₁ → A, PolicyValid side c₁ Req π₁)

/-- **Unknown-Utility Worst-Case Payoff Dominance:**
For every unknown action space `A`, utility function `u : X → A → Nat`, and target
guarantee `g : X → Nat`, any guarantee achievable from `(side, c₂)` is achievable from
`(side, c₁)`. -/
def PayoffDominates {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) : Prop :=
  ∀ (A : Type s) (u : X → A → Nat) (g : X → Nat),
    (∃ π₂ : Obs → S → Z₂ → A, ∀ e x, g x ≤ u x (π₂ e (side e x) (c₂ x))) →
    (∃ π₁ : Obs → S → Z₁ → A, ∀ e x, g x ≤ u x (π₁ e (side e x) (c₁ x)))

/-- Strict deterministic decision dominance: `c₁` dominates `c₂`, and not conversely. -/
def StrictDominates {Z₁ : Type r} {Z₂ : Type r}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) : Prop :=
  DecisionDominates side c₁ c₂ ∧ ¬ DecisionDominates side c₂ c₁

/-- Constructive finite lookup decoder: finds the first `x ∈ xs` matching `(st, z₁)` at `e`. -/
def lookupDecode {Z₁ : Type r} {Z₂ : Type s} [DecidableEq S] [DecidableEq Z₁]
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) (fallback : Z₂)
    (e : Obs) (st : S) (z₁ : Z₁) : List X → Z₂
  | [] => fallback
  | y :: ys =>
    match decEq (side e y) st with
    | isTrue _ =>
      match decEq (c₁ y) z₁ with
      | isTrue _ => c₂ y
      | isFalse _ => lookupDecode side c₁ c₂ fallback e st z₁ ys
    | isFalse _ => lookupDecode side c₁ c₂ fallback e st z₁ ys

private theorem lookupDecodeSpec {Z₁ : Type r} {Z₂ : Type s} [DecidableEq S] [DecidableEq Z₁]
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) (fallback : Z₂)
    (hRef : ConfRefines side c₁ c₂) (xs : List X) (e : Obs) (x : X) (hMem : x ∈ xs) :
    lookupDecode side c₁ c₂ fallback e (side e x) (c₁ x) xs = c₂ x := by
  induction xs with
  | nil => cases hMem
  | cons y ys ih =>
    dsimp only [lookupDecode]
    cases hS : decEq (side e y) (side e x) with
    | isTrue hs =>
      cases hC : decEq (c₁ y) (c₁ x) with
      | isTrue hc => exact hRef e y x hs hc
      | isFalse hnc =>
        cases hMem with
        | head => exact (hnc rfl).elim
        | tail _ hTail => exact ih hTail
    | isFalse hns =>
      cases hMem with
      | head => exact (hns rfl).elim
      | tail _ hTail => exact ih hTail

/-- Constructive implication `ConfRefines → Simulable` on any finitely covered state space. -/
theorem confRefinesImpliesSimulable {Z₁ : Type r} {Z₂ : Type s} [DecidableEq S] [DecidableEq Z₁]
    (xs : List X) (cover : ∀ x : X, x ∈ xs) (x₀ : X)
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂)
    (hRef : ConfRefines side c₁ c₂) :
    Simulable side c₁ c₂ :=
  ⟨fun e st z₁ => lookupDecode side c₁ c₂ (c₂ x₀) e st z₁ xs,
   fun e x => lookupDecodeSpec side c₁ c₂ (c₂ x₀) hRef xs e x (cover x)⟩

theorem simulableImpliesDecisionDominates {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂)
    (hSim : Simulable side c₁ c₂) :
    DecisionDominates side c₁ c₂ := by
  obtain ⟨dec, hDec⟩ := hSim
  intro A Req ⟨π₂, hValid⟩
  refine ⟨fun e st z₁ => π₂ e st (dec e st z₁), fun e x => ?_⟩
  dsimp only
  rw [hDec e x]
  exact hValid e x

theorem decisionDominatesImpliesPayoffDominates {Z₁ : Type r} {Z₂ : Type s}
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂)
    (hDom : DecisionDominates side c₁ c₂) :
    PayoffDominates side c₁ c₂ := by
  intro A u g h2
  exact hDom A (fun x a => g x ≤ u x a) h2

theorem payoffDominatesImpliesConfRefines {Z₁ : Type r} {Z₂ : Type s} [DecidableEq Z₂]
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂)
    (hPay : PayoffDominates side c₁ c₂) :
    ConfRefines side c₁ c₂ := by
  let u : X → Z₂ → Nat := fun x a => if a = c₂ x then 1 else 0
  let g : X → Nat := fun _ => 1
  have h2 : ∃ π₂ : Obs → S → Z₂ → Z₂, ∀ e x, g x ≤ u x (π₂ e (side e x) (c₂ x)) := by
    refine ⟨fun _ _ z => z, fun _ x => ?_⟩
    change 1 ≤ if c₂ x = c₂ x then 1 else 0
    rw [if_pos rfl]
    exact Nat.le_refl 1
  obtain ⟨π₁, h1⟩ := hPay Z₂ u g h2
  have hRec : ∀ e x, π₁ e (side e x) (c₁ x) = c₂ x := by
    intro e x
    have hx := h1 e x
    change 1 ≤ if π₁ e (side e x) (c₁ x) = c₂ x then 1 else 0 at hx
    by_cases heq : π₁ e (side e x) (c₁ x) = c₂ x
    · exact heq
    · rw [if_neg heq] at hx
      exact (Nat.not_succ_le_zero 0 hx).elim
  intro e a b hSide hCode
  rw [← hRec e a, ← hRec e b, hSide, hCode]

/-- **Deterministic Zero-Error Side-Information Dominance Equivalence (Witsenhausen Confusability
Graph Factorization):**
On any finitely covered state space with decidable readings and code alphabets, confusability-graph
refinement, constructive post-processing simulation, universal downstream worst-case decision
dominance, and unknown-utility worst-case payoff dominance are all pairwise equivalent.
This is the deterministic, zero-error, worst-case factorization analogue of Blackwell's theorem
(distinct from Blackwell 1953 Bayesian/Markov-kernel garbling). -/
theorem zeroErrorDominanceEquiv {Z₁ : Type r} {Z₂ : Type s}
    [DecidableEq S] [DecidableEq Z₁] [DecidableEq Z₂]
    (xs : List X) (cover : ∀ x : X, x ∈ xs) (x₀ : X)
    (side : Obs → X → S) (c₁ : X → Z₁) (c₂ : X → Z₂) :
    (ConfRefines side c₁ c₂ ↔ Simulable side c₁ c₂) ∧
    (ConfRefines side c₁ c₂ ↔ DecisionDominates side c₁ c₂) ∧
    (ConfRefines side c₁ c₂ ↔ PayoffDominates side c₁ c₂) := by
  have h12 : ConfRefines side c₁ c₂ → Simulable side c₁ c₂ :=
    confRefinesImpliesSimulable xs cover x₀ side c₁ c₂
  have h23 : Simulable side c₁ c₂ → DecisionDominates side c₁ c₂ :=
    simulableImpliesDecisionDominates side c₁ c₂
  have h34 : DecisionDominates side c₁ c₂ → PayoffDominates side c₁ c₂ :=
    decisionDominatesImpliesPayoffDominates side c₁ c₂
  have h41 : PayoffDominates side c₁ c₂ → ConfRefines side c₁ c₂ :=
    payoffDominatesImpliesConfRefines side c₁ c₂
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
         ⟨fun h => h23 (h12 h), fun h => h41 (h34 h)⟩,
         ⟨fun h => h34 (h23 (h12 h)), h41⟩⟩

/-- **General Question-Transfer Characterization:**
Every code answering `f` under `(Obs, side)` also answers `g` if and only if `f` itself
refines `g` on the confusability graph. -/
theorem everyCodeTransfersIff {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) :
    (∀ (Z : Type r) (c : X → Z), ConfRefines side c f → ConfRefines side c g) ↔
      ConfRefines side f g := by
  constructor
  · intro h
    exact h V f (fun _ _ _ _ eq => eq)
  · intro hfg Z c hcf e a b hSide hCode
    exact hfg e a b hSide (hcf e a b hSide hCode)

end General

/-! ### Exact Specialization to `KeepingOptions.Snapshots` -/

/-- Decidable Boolean version of `KeepingOptions.Snapshots.Gaps` on `n` snapshots. -/
def GapsBool (n k : Nat) (seen : Fin n → Bool) : Prop :=
  ∀ a b, a < b → b ≤ n →
    (∀ i : Fin n, a < i.val + 1 → i.val + 1 ≤ b → seen i = false) →
    b ≤ a + k

/-- Observable side-information list produced by snapshot mask `seen` at state `x ≤ n`. -/
def snapSideList : (m : Nat) → (Fin m → Bool) → Nat → List (Option Bool)
  | 0, _, _ => []
  | m + 1, seen, x =>
    let idx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let entry : Option Bool := match seen idx with
      | true => some (decide (m + 1 ≤ x))
      | false => none
    entry :: snapSideList m (fun i => seen i.castSucc) x

private theorem snapSideListEqIff (m : Nat) (seen : Fin m → Bool) (a b : Nat) :
    snapSideList m seen a = snapSideList m seen b ↔
      ∀ i : Fin m, seen i = true → (i.val + 1 ≤ a ↔ i.val + 1 ≤ b) := by
  induction m with
  | zero =>
    constructor
    · intro _ i; exact (Nat.not_lt_zero _ i.isLt).elim
    · intro _; rfl
  | succ m ih =>
    constructor
    · intro hEq i hSeen
      have hHead : (match seen ⟨m, Nat.lt_succ_self m⟩ with
                    | true => some (decide (m + 1 ≤ a)) | false => none) =
                   (match seen ⟨m, Nat.lt_succ_self m⟩ with
                    | true => some (decide (m + 1 ≤ b)) | false => none) :=
        (List.cons.inj hEq).1
      have hTail : snapSideList m (fun j => seen j.castSucc) a =
          snapSideList m (fun j => seen j.castSucc) b :=
        (List.cons.inj hEq).2
      by_cases hLast : i.val = m
      · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hLast
        rw [hi] at hSeen ⊢
        rw [hSeen] at hHead
        have hDec : decide (m + 1 ≤ a) = decide (m + 1 ≤ b) := Option.some.inj hHead
        constructor
        · intro h; exact of_decide_eq_true (hDec ▸ decide_eq_true h)
        · intro h; exact of_decide_eq_true (hDec.symm ▸ decide_eq_true h)
      · have hLt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hLast
        have hi : i = (⟨i.val, hLt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hi] at hSeen ⊢
        exact (ih (fun j => seen j.castSucc)).mp hTail ⟨i.val, hLt⟩ hSeen
    · intro hAll
      have hTail : snapSideList m (fun j => seen j.castSucc) a =
          snapSideList m (fun j => seen j.castSucc) b :=
        (ih (fun j => seen j.castSucc)).mpr (fun j hj => hAll j.castSucc hj)
      change (match seen ⟨m, Nat.lt_succ_self m⟩ with
              | true => some (decide (m + 1 ≤ a)) | false => none) ::
              snapSideList m (fun j => seen j.castSucc) a =
             (match seen ⟨m, Nat.lt_succ_self m⟩ with
              | true => some (decide (m + 1 ≤ b)) | false => none) ::
              snapSideList m (fun j => seen j.castSucc) b
      rw [hTail]
      cases hS : seen ⟨m, Nat.lt_succ_self m⟩ with
      | false => rfl
      | true =>
        have hIff := hAll ⟨m, Nat.lt_succ_self m⟩ hS
        have hDecEq : decide (m + 1 ≤ a) = decide (m + 1 ≤ b) := by
          by_cases ha : m + 1 ≤ a
          · rw [decide_eq_true ha, decide_eq_true (hIff.mp ha)]
          · rw [decide_eq_false ha, decide_eq_false (fun hb => ha (hIff.mpr hb))]
        exact congrArg (fun d => some d :: snapSideList m (fun j => seen j.castSucc) b) hDecEq

/-- Side-information map for the `KeepingOptions.Snapshots` model. -/
def snapSide (n k : Nat) (e : { seen : Fin n → Bool // GapsBool n k seen })
    (x : Fin (n + 1)) : List (Option Bool) :=
  snapSideList n e.val x.val

/-- **Exact Bridge to `KeepingOptions.Snapshots`:**
`KeepingOptions.Snapshots.Answers` is literally `ConfRefines` for `snapSide n k`. -/
theorem snapshotsAnswersIffConfRefines {V : Type r} {Z : Type s}
    (n k : Nat) (ask : Nat → V) (code : Nat → Z) :
    KeepingOptions.Snapshots.Answers n k ask code ↔
      ConfRefines (snapSide n k) (fun x : Fin (n + 1) => code x.val)
        (fun x : Fin (n + 1) => ask x.val) := by
  refine KeepingOptions.Snapshots.answersIff.trans ⟨?_, ?_⟩
  · intro hNear e a b hSide hCode
    have hAgree := (snapSideListEqIff n e.val a.val b.val).mp hSide
    have ordered : ∀ x y : Fin (n + 1), x.val < y.val →
        (∀ i : Fin n, e.val i = true → (i.val + 1 ≤ x.val ↔ i.val + 1 ≤ y.val)) →
        code x.val = code y.val → ask x.val = ask y.val := by
      intro x y hLt hAg hC
      have hClose : y.val ≤ x.val + k := e.property x.val y.val hLt (Nat.le_of_lt_succ y.isLt)
        (fun i hLo hHi => by
          cases hEv : e.val i with
          | false => rfl
          | true =>
            have hLe : i.val + 1 ≤ x.val := (hAg i hEv).mpr hHi
            exact (Nat.not_le_of_lt hLo hLe).elim)
      exact hNear x.val y.val hLt (Nat.le_of_lt_succ y.isLt) hClose hC
    rcases Nat.lt_trichotomy a.val b.val with hLt | hEq | hGt
    · exact ordered a b hLt hAgree hCode
    · exact congrArg ask hEq
    · exact (ordered b a hGt (fun i hi => (hAgree i hi).symm) hCode.symm).symm
  · intro hRef a b hLt hBn hClose hCode
    let mask : Fin n → Bool := fun i => decide (i.val + 1 ≤ a ∨ b < i.val + 1)
    have hGaps : GapsBool n k mask := by
      intro st t hSt hTn hGone
      have hLower : a ≤ st := Nat.le_of_not_lt fun hBad => by
        have hsLtN : st < n := Nat.lt_of_lt_of_le hBad (Nat.le_trans (Nat.le_of_lt hLt) hBn)
        have hFalse := hGone ⟨st, hsLtN⟩ (Nat.lt_succ_self st) hSt
        have hTrue : mask ⟨st, hsLtN⟩ = true := decide_eq_true (.inl hBad)
        rw [hTrue] at hFalse
        exact Bool.noConfusion hFalse
      have hUpper : t ≤ b := Nat.le_of_not_lt fun hBad => by
        cases t with
        | zero => exact (Nat.not_lt_zero st hSt).elim
        | succ t' =>
          have htPredLt : t' < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self t') hTn
          have hFalse := hGone ⟨t', htPredLt⟩ hSt (Nat.le_refl (t' + 1))
          have hTrue : mask ⟨t', htPredLt⟩ = true := decide_eq_true (.inr hBad)
          rw [hTrue] at hFalse
          exact Bool.noConfusion hFalse
      exact Nat.le_trans hUpper (Nat.le_trans hClose (Nat.add_le_add_right hLower k))
    have hSideEq : snapSide n k ⟨mask, hGaps⟩
        ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hLt) hBn)⟩ =
        snapSide n k ⟨mask, hGaps⟩ ⟨b, Nat.lt_succ_of_le hBn⟩ := by
      unfold snapSide
      apply (snapSideListEqIff n mask a b).mpr
      intro i hSeen
      have hOr : i.val + 1 ≤ a ∨ b < i.val + 1 := of_decide_eq_true hSeen
      exact ⟨fun h => Nat.le_trans h (Nat.le_of_lt hLt), fun h =>
        hOr.elim id (fun hContra => (Nat.not_lt_of_ge h hContra).elim)⟩
    exact hRef ⟨mask, hGaps⟩
      ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hLt) hBn)⟩
      ⟨b, Nat.lt_succ_of_le hBn⟩ hSideEq hCode

/-! ### Non-Path Confusability Graph Witness: Chordless 4-Cycle `C₄` -/

/-- Next vertex around the 4-cycle `0 → 1 → 2 → 3 → 0`. -/
def nextC4 (v : Nat) : Nat :=
  match v with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 0

/-- The 4 edges of the chordless 4-cycle `C₄` (`0-1-2-3-0`), which cannot be represented as
any path-power graph `P_{n+1}^k` (every `P_{n+1}^k` is chordal; this is not proved here).
On edge `e`, the two endpoints of `e` produce the same side-information symbol `0`, while
other vertices are identified distinctly. -/
def sideC4 (e : Fin 4) (x : Fin 4) : Nat :=
  if x.val = e.val ∨ x.val = nextC4 e.val then 0 else x.val + 1

private def fin4List : List (Fin 4) :=
  [⟨0, Nat.zero_lt_succ 3⟩,
   ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩,
   ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
   ⟨3, Nat.lt_succ_self 3⟩]

private theorem fin4Cover (x : Fin 4) : x ∈ fin4List := by
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact List.Mem.head _
    | succ v1 =>
      cases v1 with
      | zero => exact List.Mem.tail _ (List.Mem.head _)
      | succ v2 =>
        cases v2 with
        | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | succ v3 =>
          cases v3 with
          | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          | succ _ =>
            exact (Nat.not_lt_zero _
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))).elim

/-- Parity 2-coloring of `C₄`: `0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 1`. -/
def parityC4 (v : Nat) : Nat :=
  match v with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 1

private theorem parityC4Lt (v : Nat) : parityC4 v < 2 := by
  cases v with
  | zero => exact Nat.zero_lt_succ 1
  | succ v1 =>
    cases v1 with
    | zero => exact Nat.lt_succ_self 1
    | succ v2 =>
      cases v2 with
      | zero => exact Nat.zero_lt_succ 1
      | succ _ => exact Nat.lt_succ_self 1

def codeC4Alt (x : Fin 4) : Fin 2 := ⟨parityC4 x.val, parityC4Lt x.val⟩

/-- Naive self-encoding for `x = 0`: `0 ↦ 1, 1 ↦ 0, 2 ↦ 0, 3 ↦ 0`. -/
def codeC4Self0 (x : Fin 4) : Fin 2 :=
  if x.val = 0 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩

private theorem sideC4ConfusableStep (e a b : Fin 4) (hSide : sideC4 e a = sideC4 e b) :
    a = b ∨
    (a.val = e.val ∧ b.val = nextC4 e.val) ∨
    (a.val = nextC4 e.val ∧ b.val = e.val) := by
  unfold sideC4 at hSide
  by_cases ha : a.val = e.val ∨ a.val = nextC4 e.val
  · by_cases hb : b.val = e.val ∨ b.val = nextC4 e.val
    · cases ha with
      | inl ha1 =>
        cases hb with
        | inl hb1 => exact .inl (Fin.ext (ha1.trans hb1.symm))
        | inr hb2 => exact .inr (.inl ⟨ha1, hb2⟩)
      | inr ha2 =>
        cases hb with
        | inl hb1 => exact .inr (.inr ⟨ha2, hb1⟩)
        | inr hb2 => exact .inl (Fin.ext (ha2.trans hb2.symm))
    · rw [if_pos ha, if_neg hb] at hSide
      exact Nat.noConfusion hSide
  · by_cases hb : b.val = e.val ∨ b.val = nextC4 e.val
    · rw [if_neg ha, if_pos hb] at hSide
      exact Nat.noConfusion hSide
    · rw [if_neg ha, if_neg hb] at hSide
      exact .inl (Fin.ext (Nat.succ.inj hSide))

private theorem parityC4NextNe (e : Fin 4) : parityC4 e.val ≠ parityC4 (nextC4 e.val) := by
  cases e with
  | mk v hv =>
    cases v with
    | zero => intro h; exact Nat.noConfusion h
    | succ v1 =>
      cases v1 with
      | zero => intro h; exact Nat.noConfusion h
      | succ v2 =>
        cases v2 with
        | zero => intro h; exact Nat.noConfusion h
        | succ v3 =>
          cases v3 with
          | zero => intro h; exact Nat.noConfusion h
          | succ _ =>
            exact (Nat.not_lt_zero _
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))).elim

/-- **Non-Chordal `C₄` Strict Zero-Error Dominance Witness:**
On the 4-cycle `C₄`, the alternating 2-symbol code `codeC4Alt` recovers full state identity
(`id : Fin 4 → Fin 4`) and **strictly decision-dominates** the equal-capacity self-encoding
`codeC4Self0`. -/
theorem cycleC4StrictDominance :
    ConfRefines sideC4 codeC4Alt (id : Fin 4 → Fin 4) ∧
    StrictDominates sideC4 codeC4Alt codeC4Self0 := by
  have hRefId : ConfRefines sideC4 codeC4Alt (id : Fin 4 → Fin 4) := by
    intro e a b hSide hCode
    have hMod : parityC4 a.val = parityC4 b.val := congrArg Fin.val hCode
    rcases sideC4ConfusableStep e a b hSide with hEq | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hEq
    · rw [ha, hb] at hMod
      exact (parityC4NextNe e hMod).elim
    · rw [ha, hb] at hMod
      exact (parityC4NextNe e hMod.symm).elim
  have hRefSelf : ConfRefines sideC4 codeC4Alt codeC4Self0 :=
    fun e a b hSide hCode => congrArg codeC4Self0 (hRefId e a b hSide hCode)
  have hEqv := zeroErrorDominanceEquiv fin4List fin4Cover ⟨0, Nat.zero_lt_succ 3⟩
    sideC4 codeC4Alt codeC4Self0
  have hEqvRev := zeroErrorDominanceEquiv fin4List fin4Cover ⟨0, Nat.zero_lt_succ 3⟩
    sideC4 codeC4Self0 codeC4Alt
  refine ⟨hRefId, hEqv.2.1.mp hRefSelf, fun hRev => ?_⟩
  have hRefRev := hEqvRev.2.1.mpr hRev
  have hBad := hRefRev ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    rfl rfl
  exact Nat.noConfusion (congrArg Fin.val hBad)

/-! ### Exact 3-Regime Separation under Finite Capacity & `独 ⊭` -/

/-- Question `q` is answerable using an `m`-symbol code under `(Obs, side)`. -/
def AnswerableAt {X : Type u} {Obs : Type v} {S : Type w} {V : Type r}
    (side : Obs → X → S) (q : X → V) (m : Nat) : Prop :=
  ∃ c : X → Fin m, ConfRefines side c q

/-- Both questions `f` and `g` are simultaneously answerable by a single `m`-symbol code. -/
def JointAnswerableAt {X : Type u} {Obs : Type v} {S : Type w} {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) (m : Nat) : Prop :=
  ∃ c : X → Fin m, ConfRefines side c f ∧ ConfRefines side c g

/-- `m` is the exact minimum alphabet capacity needed to answer `q`. -/
def MinCapacity {X : Type u} {Obs : Type v} {S : Type w} {V : Type r}
    (side : Obs → X → S) (q : X → V) (m : Nat) : Prop :=
  AnswerableAt side q m ∧ ∀ m', m' < m → ¬ AnswerableAt side q m'

/-- **Regime A (Forced Interdependence):**
Minimum capacity for `f` is `m`, and EVERY code answering `f` automatically preserves `g`. -/
def RegimeA {X : Type u} {Obs : Type v} {S : Type w} {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) (m : Nat) : Prop :=
  MinCapacity side f m ∧ ConfRefines side f g

/-- **Regime B (Equal-Cost Strict Optionality):**
Minimum capacity for `f` is `m`, naive self-encoding `f` fails `g`, yet there exists an
equal-capacity `m`-symbol code answering BOTH `f` and `g`. -/
def RegimeB {X : Type u} {Obs : Type v} {S : Type w} {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) (m : Nat) : Prop :=
  MinCapacity side f m ∧ ¬ ConfRefines side f g ∧ JointAnswerableAt side f g m

/-- **Regime C (Strictly Costly Preservation):**
Minimum capacity for `f` is `m`, NO `m`-symbol code can answer both `f` and `g`, and
joint preservation strictly requires higher capacity `m' > m`. -/
def RegimeC {X : Type u} {Obs : Type v} {S : Type w} {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) (m : Nat) : Prop :=
  MinCapacity side f m ∧ ¬ JointAnswerableAt side f g m ∧
    ∃ m', m < m' ∧ JointAnswerableAt side f g m'

/-- The three regimes are pairwise mutually exclusive. -/
theorem regimesPairwiseDisjoint {X : Type u} {Obs : Type v} {S : Type w}
    {V : Type r} {W : Type s}
    (side : Obs → X → S) (f : X → V) (g : X → W) (m : Nat) :
    (RegimeA side f g m → ¬ RegimeB side f g m) ∧
    (RegimeA side f g m → ¬ RegimeC side f g m) ∧
    (RegimeB side f g m → ¬ RegimeC side f g m) := by
  refine ⟨fun hA hB => hB.2.1 hA.2, ?_, fun hB hC => hC.2.1 hB.2.2⟩
  intro hA hC
  obtain ⟨c, hcf⟩ := hA.1.1
  exact hC.2.1 ⟨c, hcf, fun e a b hSide hCode => hA.2 e a b hSide (hcf e a b hSide hCode)⟩

/-- **Exhaustiveness of the 3-Regime Tripartition on Every Finite State Space `Fin n`:**
For any channel `(Obs, side)` on `Fin n`, any questions `f, g`, and exact minimum private
capacity `m` for `f`, whenever `ConfRefines side f g` and `JointAnswerableAt side f g m`
are decidable, the instance falls into **exactly one** of `RegimeA`, `RegimeB`, or `RegimeC`
(using the identity code `id : Fin n → Fin n` as the upper capacity witness `n`). -/
theorem regimesExhaustiveFin {n : Nat} {Obs : Type v} {S : Type w}
    {V : Type r} {W : Type s}
    (side : Obs → Fin n → S) (f : Fin n → V) (g : Fin n → W) (m : Nat)
    [Decidable (ConfRefines side f g)] [Decidable (JointAnswerableAt side f g m)]
    (hMin : MinCapacity side f m) :
    RegimeA side f g m ∨ RegimeB side f g m ∨ RegimeC side f g m := by
  by_cases hFG : ConfRefines side f g
  · exact .inl ⟨hMin, hFG⟩
  · by_cases hJointM : JointAnswerableAt side f g m
    · exact .inr (.inl ⟨hMin, hFG, hJointM⟩)
    · right; right
      have hJointN : JointAnswerableAt side f g n :=
        ⟨id, fun _ _ _ _ eq => congrArg f eq, fun _ _ _ _ eq => congrArg g eq⟩
      have hLt : m < n := by
        cases Nat.lt_or_ge m n with
        | inl lt => exact lt
        | inr ge =>
          cases Nat.eq_or_lt_of_le ge with
          | inl eq =>
            exact (hJointM (eq ▸ hJointN)).elim
          | inr nLtM =>
            obtain ⟨c, hcf, _⟩ := hJointN
            exact (hMin.2 n nLtM ⟨c, hcf⟩).elim
      exact ⟨hMin, hJointM, ⟨n, hLt, hJointN⟩⟩

/-! #### Explicit Witnesses on `Fin 3` (`P₃` and `K₃`) -/

private def fin3List : List (Fin 3) :=
  [⟨0, Nat.zero_lt_succ 2⟩,
   ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
   ⟨2, Nat.lt_succ_self 2⟩]

private theorem fin3Cover (x : Fin 3) : x ∈ fin3List := by
  cases x with
  | mk v hv =>
    cases v with
    | zero => exact List.Mem.head _
    | succ v1 =>
      cases v1 with
      | zero => exact List.Mem.tail _ (List.Mem.head _)
      | succ v2 =>
        cases v2 with
        | zero => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | succ _ =>
          exact (Nat.not_lt_zero _
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))).elim

/-- Path-`P₃` side-information (1 of 2 snapshots may be erased: edge `0-1` or edge `1-2`). -/
def sideP3 (e : Fin 2) (x : Fin 3) : Nat :=
  match e.val with
  | 0 => if x.val = 2 then 1 else 0
  | _ => if x.val = 0 then 0 else 1

/-- Complete-`K₃` side-information (both snapshots may be erased: all states confusable). -/
def sideK3 (_ : Unit) (_ : Fin 3) : Unit := ()

/-- Private question "exactly one draft" (`010`). -/
def qMiddle (x : Fin 3) : Fin 2 :=
  if x.val = 1 then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩

/-- Private question "at least one draft" (`011`). -/
def qFirst (x : Fin 3) : Fin 2 :=
  if x.val = 0 then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩

/-- Other party's verification question: full history recovery (`id`). -/
def qAll (x : Fin 3) : Fin 3 := x

private theorem neFin3OneTwo :
    (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ : Fin 3) ≠ ⟨2, Nat.lt_succ_self 2⟩ := fun h =>
  Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))

/-- Zero-axiom pigeonhole principle for `Fin 3 → Fin 2`. -/
theorem pigeonholeFin3Fin2 (c : Fin 3 → Fin 2) :
    ∃ a b : Fin 3, a ≠ b ∧ c a = c b := by
  let a0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let a1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let a2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  cases h0 : (c a0).val with
  | zero =>
    cases h1 : (c a1).val with
    | zero =>
      exact ⟨a0, a1, fun h => Nat.noConfusion (congrArg Fin.val h), Fin.ext (h0.trans h1.symm)⟩
    | succ v1 =>
      cases v1 with
      | zero =>
        cases h2 : (c a2).val with
        | zero =>
          exact ⟨a0, a2, fun h => Nat.noConfusion (congrArg Fin.val h), Fin.ext (h0.trans h2.symm)⟩
        | succ v2 =>
          cases v2 with
          | zero =>
            exact ⟨a1, a2, neFin3OneTwo, Fin.ext (h1.trans h2.symm)⟩
          | succ _ =>
            have hlt := (c a2).isLt; rw [h2] at hlt
            exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))).elim
      | succ _ =>
        have hlt := (c a1).isLt; rw [h1] at hlt
        exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))).elim
  | succ v0 =>
    cases v0 with
    | zero =>
      cases h1 : (c a1).val with
      | zero =>
        cases h2 : (c a2).val with
        | zero =>
          exact ⟨a1, a2, neFin3OneTwo, Fin.ext (h1.trans h2.symm)⟩
        | succ v2 =>
          cases v2 with
          | zero =>
            exact ⟨a0, a2, fun h => Nat.noConfusion (congrArg Fin.val h), Fin.ext (h0.trans h2.symm)⟩
          | succ _ =>
            have hlt := (c a2).isLt; rw [h2] at hlt
            exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))).elim
      | succ v1 =>
        cases v1 with
        | zero =>
          exact ⟨a0, a1, fun h => Nat.noConfusion (congrArg Fin.val h), Fin.ext (h0.trans h1.symm)⟩
        | succ _ =>
          have hlt := (c a1).isLt; rw [h1] at hlt
          exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))).elim
    | succ _ =>
      have hlt := (c a0).isLt; rw [h0] at hlt
      exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))).elim

private theorem noCapLt2OfSplit {Obs : Type v} {S : Type w} {V : Type r}
    (side : Obs → Fin 3 → S) (q : Fin 3 → V) (e : Obs) (a b : Fin 3)
    (hSide : side e a = side e b) (hDiff : q a ≠ q b) :
    ∀ m', m' < 2 → ¬ AnswerableAt side q m' := by
  intro m' hLt ⟨c, hRef⟩
  cases m' with
  | zero => exact (Nat.not_lt_zero _ (c a).isLt).elim
  | succ m'' =>
    cases m'' with
    | zero =>
      have hEq : c a = c b := Fin.ext
        ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (c a).isLt)).trans
         (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (c b).isLt)).symm)
      exact hDiff (hRef e a b hSide hEq)
    | succ _ =>
      exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hLt))).elim

private theorem confRefinesSideP3QMiddleQAll : ConfRefines sideP3 qMiddle qAll := by
  intro e a b hSide hCode
  cases e with | mk ev hev =>
  cases a with | mk av hav =>
  cases b with | mk bv hbv =>
  cases ev with
  | zero =>
    cases av with
    | zero =>
      cases bv with
      | zero => rfl
      | succ bv1 =>
        cases bv1 with
        | zero => exact Nat.noConfusion (congrArg Fin.val hCode)
        | succ bv2 =>
          cases bv2 with
          | zero => exact Nat.noConfusion hSide
          | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
    | succ av1 =>
      cases av1 with
      | zero =>
        cases bv with
        | zero => exact Nat.noConfusion (congrArg Fin.val hCode)
        | succ bv1 =>
          cases bv1 with
          | zero => rfl
          | succ bv2 =>
            cases bv2 with
            | zero => exact Nat.noConfusion hSide
            | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
      | succ av2 =>
        cases av2 with
        | zero =>
          cases bv with
          | zero => exact Nat.noConfusion hSide
          | succ bv1 =>
            cases bv1 with
            | zero => exact Nat.noConfusion hSide
            | succ bv2 =>
              cases bv2 with
              | zero => rfl
              | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
        | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))).elim
  | succ ev1 =>
    cases ev1 with
    | zero =>
      cases av with
      | zero =>
        cases bv with
        | zero => rfl
        | succ bv1 =>
          cases bv1 with
          | zero => exact Nat.noConfusion hSide
          | succ bv2 =>
            cases bv2 with
            | zero => exact Nat.noConfusion hSide
            | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
      | succ av1 =>
        cases av1 with
        | zero =>
          cases bv with
          | zero => exact Nat.noConfusion hSide
          | succ bv1 =>
            cases bv1 with
            | zero => rfl
            | succ bv2 =>
              cases bv2 with
              | zero => exact Nat.noConfusion (congrArg Fin.val hCode)
              | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
        | succ av2 =>
          cases av2 with
          | zero =>
            cases bv with
            | zero => exact Nat.noConfusion hSide
            | succ bv1 =>
              cases bv1 with
              | zero => exact Nat.noConfusion (congrArg Fin.val hCode)
              | succ bv2 =>
                cases bv2 with
                | zero => rfl
                | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hbv)))).elim
          | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))).elim
    | succ _ => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hev))).elim

/-- **Regime A Witness (Forced Interdependence):**
Under `sideP3`, `qMiddle` has minimum capacity `2`, and EVERY code answering `qMiddle`
automatically preserves `qAll`. -/
theorem regimeAWitness :
    RegimeA sideP3 qMiddle qAll 2 ∧
    (∀ (Z : Type) (c : Fin 3 → Z), ConfRefines sideP3 c qMiddle → ConfRefines sideP3 c qAll) := by
  have hMin : MinCapacity sideP3 qMiddle 2 := by
    refine ⟨⟨qMiddle, fun _ _ _ _ eq => eq⟩, ?_⟩
    exact noCapLt2OfSplit sideP3 qMiddle ⟨0, Nat.zero_lt_succ 1⟩
      ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ rfl
      (fun h => Nat.noConfusion (congrArg Fin.val h))
  exact ⟨⟨hMin, confRefinesSideP3QMiddleQAll⟩,
    (everyCodeTransfersIff sideP3 qMiddle qAll).mpr confRefinesSideP3QMiddleQAll⟩

/-- **Regime B Witness (Equal-Cost Strict Zero-Error Dominance):**
Under `sideP3`, `qFirst` has minimum capacity `2`; naive self-encoding `qFirst` (`011`) fails
to preserve `qAll`, yet the equal-capacity code `qMiddle` (`010`) preserves BOTH `qFirst`
and `qAll` AND **strictly decision-dominates** `qFirst`. -/
theorem regimeBWitness :
    RegimeB sideP3 qFirst qAll 2 ∧
    StrictDominates sideP3 qMiddle qFirst := by
  have hMin : MinCapacity sideP3 qFirst 2 := by
    refine ⟨⟨qFirst, fun _ _ _ _ eq => eq⟩, ?_⟩
    exact noCapLt2OfSplit sideP3 qFirst ⟨0, Nat.zero_lt_succ 1⟩
      ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ rfl
      (fun h => Nat.noConfusion (congrArg Fin.val h))
  have hNotSelf : ¬ ConfRefines sideP3 qFirst qAll := fun h => by
    have bad := h ⟨1, Nat.lt_succ_self 1⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ⟨2, Nat.lt_succ_self 2⟩ rfl rfl
    exact neFin3OneTwo bad
  have hMidFirst : ConfRefines sideP3 qMiddle qFirst :=
    fun e a b hSide hCode => congrArg qFirst (confRefinesSideP3QMiddleQAll e a b hSide hCode)
  have hEqv := zeroErrorDominanceEquiv fin3List fin3Cover ⟨0, Nat.zero_lt_succ 2⟩
    sideP3 qMiddle qFirst
  have hEqvRev := zeroErrorDominanceEquiv fin3List fin3Cover ⟨0, Nat.zero_lt_succ 2⟩
    sideP3 qFirst qMiddle
  have hNotRev : ¬ DecisionDominates sideP3 qFirst qMiddle := fun hDom => by
    have hRef := hEqvRev.2.1.mpr hDom
    have bad := hRef ⟨1, Nat.lt_succ_self 1⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ⟨2, Nat.lt_succ_self 2⟩ rfl rfl
    exact Nat.noConfusion (congrArg Fin.val bad)
  exact ⟨⟨hMin, hNotSelf, ⟨qMiddle, hMidFirst, confRefinesSideP3QMiddleQAll⟩⟩,
         ⟨hEqv.2.1.mp hMidFirst, hNotRev⟩⟩

/-- **Regime C Witness (Strictly Costly Preservation):**
Under `sideK3` (complete erasure), `qMiddle` has minimum capacity `2`, NO `2`-symbol code
can preserve `qAll` (by Pigeonhole), and joint preservation requires capacity `3 > 2`. -/
theorem regimeCWitness : RegimeC sideK3 qMiddle qAll 2 := by
  have hMin : MinCapacity sideK3 qMiddle 2 := by
    refine ⟨⟨qMiddle, fun _ _ _ _ eq => eq⟩, ?_⟩
    exact noCapLt2OfSplit sideK3 qMiddle ()
      ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ rfl
      (fun h => Nat.noConfusion (congrArg Fin.val h))
  have hNo2 : ¬ JointAnswerableAt sideK3 qMiddle qAll 2 := by
    rintro ⟨c, _, hcAll⟩
    obtain ⟨a, b, hNe, hEq⟩ := pigeonholeFin3Fin2 c
    exact hNe (hcAll () a b rfl hEq)
  have hYes3 : JointAnswerableAt sideK3 qMiddle qAll 3 :=
    ⟨qAll, fun _ _ _ _ eq => congrArg qMiddle eq, fun _ _ _ _ eq => eq⟩
  exact ⟨hMin, hNo2, ⟨3, Nat.lt_succ_self 2, hYes3⟩⟩

/-- Any code answering `qAll` under `sideK3` requires alphabet capacity `m ≥ 3`. -/
theorem sideK3QAllRequiresThree {m : Nat} (c : Fin 3 → Fin m)
    (hRef : ConfRefines sideK3 c qAll) : 3 ≤ m := by
  let a0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let a1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  cases m with
  | zero => exact (Nat.not_lt_zero _ (c a0).isLt).elim
  | succ m1 =>
    cases m1 with
    | zero =>
      have hEq : c a0 = c a1 :=
        Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (c a0).isLt)).trans
                 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (c a1).isLt)).symm)
      exact Nat.noConfusion (congrArg Fin.val (hRef () a0 a1 rfl hEq))
    | succ m2 =>
      cases m2 with
      | zero =>
        obtain ⟨a, b, hNe, hEq⟩ := pigeonholeFin3Fin2 c
        exact (hNe (hRef () a b rfl hEq)).elim
      | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

/-- **Myopic Private-Payoff Rejection in Regime C:**
For any reward `R` and strictly increasing alphabet cost `cost` (`cost 2 < cost 3 ≤ R`),
every code preserving the other party's verification channel `qAll` under `sideK3` yields
strictly lower private net payoff than the 2-symbol self-only code `qMiddle`. -/
theorem regimeCMyopicRejectsOther (R : Nat) (cost : Nat → Nat)
    (hMono : ∀ a b, a ≤ b → cost a ≤ cost b)
    (hStrict : cost 2 < cost 3) (hAff3 : cost 3 ≤ R)
    {m : Nat} (c : Fin 3 → Fin m) (hOther : ConfRefines sideK3 c qAll) :
    R - cost m < R - cost 2 := by
  have hm3 : 3 ≤ m := sideK3QAllRequiresThree c hOther
  have hCostLe : cost 3 ≤ cost m := hMono 3 m hm3
  have hCost2Lt : cost 2 < cost m := Nat.lt_of_lt_of_le hStrict hCostLe
  have hCost2LtR : cost 2 < R := Nat.lt_of_lt_of_le hStrict hAff3
  cases Nat.lt_or_ge (cost m) R with
  | inl hLtR => exact subLtSubOfLt hCost2Lt (Nat.le_of_lt hLtR)
  | inr hBig =>
    rw [subEqZeroOfLe hBig]
    exact subPosOfLt hCost2LtR

/-- Evaluative stance separating myopic private-payoff maximization from normative commitment
to preserving the other party's verification channel. -/
inductive ChannelStance where
  | privateOnly
  | sharedVerification

/-- Dynamics parameter for Regime C (physical cost structure only, independent of stance). -/
structure RegimeCDyn where
  R : Nat
  cost : Nat → Nat
  mono : ∀ a b, a ≤ b → cost a ≤ cost b
  strict : cost 2 < cost 3
  aff3 : cost 3 ≤ R

/-- Substantive physical/information-theoretic dynamics law in Regime C: states the exact
proven capacity obstruction (`RegimeC sideK3 qMiddle qAll 2`) and strict private payoff
penalty (`d.R - d.cost m < d.R - d.cost 2`) for any code preserving `qAll`.
This law depends genuinely on the physical instance `d`, and is independent of `ChannelStance`. -/
def regimeCDynLaw (d : RegimeCDyn) (_ : ChannelStance) : Prop :=
  RegimeC sideK3 qMiddle qAll 2 ∧
  ∀ (m : Nat) (c : Fin 3 → Fin m), ConfRefines sideK3 c qAll → d.R - d.cost m < d.R - d.cost 2

/-- Whether an optimal choice under stance `v` preserves the other party's verification channel
`qAll` in `RegimeCDyn`. -/
def preservesOtherUnder (d : RegimeCDyn) : ChannelStance → Prop
  | .privateOnly =>
      ∃ (m : Nat) (c : Fin 3 → Fin m),
        ConfRefines sideK3 c qMiddle ∧ ConfRefines sideK3 c qAll ∧
        ∀ (m' : Nat) (c' : Fin 3 → Fin m'),
          ConfRefines sideK3 c' qMiddle → d.R - d.cost m' ≤ d.R - d.cost m
  | .sharedVerification =>
      ∃ (m : Nat) (c : Fin 3 → Fin m),
        ConfRefines sideK3 c qMiddle ∧ ConfRefines sideK3 c qAll ∧ d.cost m ≤ d.R

/-- **Explicit `Boundaries.lean` (`独 ⊭`) Instantiation for Regime C:**
In Regime C, the substantive physical/information-theoretic dynamics law (`regimeCDynLaw`)
holds at `d`, is `ParamIndep`, and is simultaneously compatible with
`preservesOtherUnder d .sharedVerification` (true) and `¬ preservesOtherUnder d .privateOnly`
(false). Hence, by `ParamIndep.cannotEntailDep`, the dynamics alone CANNOT logically entail
preserving the other's verification channel. -/
theorem regimeCIsOughtBoundary (d : RegimeCDyn) :
    ParamIndep regimeCDynLaw ∧
    regimeCDynLaw d .sharedVerification ∧
    preservesOtherUnder d .sharedVerification ∧
    ¬ preservesOtherUnder d .privateOnly ∧
    ¬ (∀ d' v', regimeCDynLaw d' v' → preservesOtherUnder d' v') := by
  have hInd : ParamIndep regimeCDynLaw :=
    paramIndepOfDynamics (fun (d' : RegimeCDyn) =>
      RegimeC sideK3 qMiddle qAll 2 ∧
      ∀ (m : Nat) (c : Fin 3 → Fin m), ConfRefines sideK3 c qAll →
        d'.R - d'.cost m < d'.R - d'.cost 2)
  have hDyn : regimeCDynLaw d .sharedVerification :=
    ⟨regimeCWitness, fun _ c hc => regimeCMyopicRejectsOther d.R d.cost d.mono d.strict d.aff3 c hc⟩
  have hShared : preservesOtherUnder d .sharedVerification :=
    ⟨3, qAll, fun _ _ _ _ eq => congrArg qMiddle eq, fun _ _ _ _ eq => eq, d.aff3⟩
  have hNotPriv : ¬ preservesOtherUnder d .privateOnly := by
    rintro ⟨m, c, _, hcAll, hOpt⟩
    have hLt := hDyn.2 m c hcAll
    have hLe := hOpt 2 qMiddle (fun _ _ _ _ eq => eq)
    exact Nat.not_lt_of_ge hLe hLt
  exact ⟨hInd, hDyn, hShared, hNotPriv,
    hInd.cannotEntailDep (v := .sharedVerification) hDyn hNotPriv⟩

/-- Explicit non-vacuity witness for `RegimeCDyn` (`R = 10`, linear cost `m ↦ m`). -/
def exampleRegimeCDyn : RegimeCDyn where
  R := 10
  cost := id
  mono := fun _ _ h => h
  strict := Nat.lt_succ_self 2
  aff3 := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 7)))) (Nat.le_refl 10)

theorem regimeCConcreteWitness :
    ParamIndep regimeCDynLaw ∧
    regimeCDynLaw exampleRegimeCDyn .sharedVerification ∧
    preservesOtherUnder exampleRegimeCDyn .sharedVerification ∧
    ¬ preservesOtherUnder exampleRegimeCDyn .privateOnly ∧
    ¬ (∀ d' v', regimeCDynLaw d' v' → preservesOtherUnder d' v') :=
  regimeCIsOughtBoundary exampleRegimeCDyn

end ChannelDominance

/-! ## Section 3: Multiplicative & Budgeted Regime-Shift Survival under Real Ongoing Cost -/

namespace CostlyPluralism

/-- Parameters of an iterated multi-round world with finite budget, multiplicative growth,
and strictly positive ongoing upkeep for maintaining a dissenting/minority branch. -/
structure WorldParams where
  yield : Nat
  baseCost : Nat
  upkeep : Nat
  gMono : Nat
  gPlur : Nat

/-- External round event: regime either stays calm or shifts unpredictably. -/
inductive Event where
  | calm
  | shift

/-- Maintenance action chosen BEFORE seeing the round's shock event. -/
inductive Action where
  | monoculture
  | pluralism

/-- World state tracking finite operating stock, active branches, current regime, and
multiplicative generative capacity. -/
structure State where
  stock : Nat
  has0 : Bool
  has1 : Bool
  regime : Bool
  cap : Nat

/-- Whether the branch adapted to the current regime is alive. -/
def adaptedAlive (s : State) : Bool :=
  match s.regime with
  | true => s.has1
  | false => s.has0

/-- Living state: adapted branch is alive and generative capacity is strictly positive. -/
def Alive (s : State) : Prop :=
  adaptedAlive s = true ∧ 0 < s.cap

/-- Pluralist living state: both branches are alive and generative capacity is positive. -/
def BothAlive (s : State) : Prop :=
  s.has0 = true ∧ s.has1 = true ∧ 0 < s.cap

/-- Canonical extinct state (absorbing zero). -/
def deadState (r : Bool) : State :=
  { stock := 0, has0 := false, has1 := false, regime := r, cap := 0 }

/-- Regime after an event `e`. -/
def nextRegimeOf (r : Bool) : Event → Bool
  | .calm => r
  | .shift => !r

/-- Single-round transition with finite budget, irreversible pruning, and regime shift.
**Explicit modeling assumption:** choosing `.monoculture` (or acting after pruning) drops
the unadapted branch, so an immediate `.shift` sends the state to `deadState`, whereas
`.pluralism` (when both branches are alive and `baseCost + upkeep ≤ avail`) carries both
branches through `.shift`. This vulnerability is an input to the model, not derived from
micro-mechanics. -/
def step (P : WorldParams) (s : State) (a : Action) (e : Event) : State :=
  let nextRegime := nextRegimeOf s.regime e
  match adaptedAlive s with
  | false => deadState nextRegime
  | true =>
    match s.cap with
    | 0 => deadState nextRegime
    | c + 1 =>
      let capCur := c + 1
      let avail := s.stock + P.yield
      match a with
      | .pluralism =>
        match s.has0 with
        | true =>
          match s.has1 with
          | true =>
            if P.baseCost + P.upkeep ≤ avail then
              { stock := avail - (P.baseCost + P.upkeep)
                has0 := true
                has1 := true
                regime := nextRegime
                cap := capCur * P.gPlur }
            else
              deadState nextRegime
          | false =>
            if P.baseCost ≤ avail then
              match e with
              | .calm =>
                { stock := avail - P.baseCost
                  has0 := !s.regime
                  has1 := s.regime
                  regime := s.regime
                  cap := capCur * P.gMono }
              | .shift => deadState nextRegime
            else
              deadState nextRegime
        | false =>
          if P.baseCost ≤ avail then
            match e with
            | .calm =>
              { stock := avail - P.baseCost
                has0 := !s.regime
                has1 := s.regime
                regime := s.regime
                cap := capCur * P.gMono }
            | .shift => deadState nextRegime
          else
            deadState nextRegime
      | .monoculture =>
        if P.baseCost ≤ avail then
          match e with
          | .calm =>
            { stock := avail - P.baseCost
              has0 := !s.regime
              has1 := s.regime
              regime := s.regime
              cap := capCur * P.gMono }
          | .shift => deadState nextRegime
        else
          deadState nextRegime

/-- A general causal (history-dependent) policy sees the past event history and current state,
and commits to an action BEFORE the next event is revealed. -/
abbrev Policy := List Event → State → Action

/-- Run a causal policy starting from recorded prefix history `hist` and state `s`. -/
def runFrom (P : WorldParams) (π : Policy) (hist : List Event) (s : State) : List Event → State
  | [] => s
  | e :: es => runFrom P π (hist ++ [e]) (step P s (π hist s) e) es

/-- Run a causal policy from the initial empty history `[]`. -/
def runPolicy (P : WorldParams) (π : Policy) (s₀ : State) (es : List Event) : State :=
  runFrom P π [] s₀ es

/-- Adversarial worst-case perpetual survival: the system stays alive along EVERY finite
event sequence (i.e., robust against an adversary choosing when regime shifts occur). -/
def PerpetuallySurvives (P : WorldParams) (π : Policy) (s₀ : State) : Prop :=
  ∀ es : List Event, Alive (runPolicy P π s₀ es)

/-- The costly-pluralism policy: always maintain both branches. -/
def pluralismPolicy : Policy := fun _ _ => .pluralism

/-- The monoculture policy: always retain only the currently adapted branch. -/
def monoculturePolicy : Policy := fun _ _ => .monoculture

/-- **Shock-blind calm-step stock maximizer:** puts zero weight on `.shift` and, at every
live pluralist state where pluralism is affordable, chooses an action maximizing calm-step
next stock. Note: forward-looking or shift-aware single-step objectives are outside this class. -/
def MyopicStockMax (P : WorldParams) (π : Policy) : Prop :=
  ∀ hist s, BothAlive s → P.baseCost + P.upkeep ≤ s.stock + P.yield →
    ∀ a : Action, (step P s a .calm).stock ≤ (step P s (π hist s) .calm).stock

/-- **Shock-blind calm-step capacity maximizer** (puts zero weight on `.shift`). -/
def MyopicCapMax (P : WorldParams) (π : Policy) : Prop :=
  ∀ hist s, BothAlive s → P.baseCost + P.upkeep ≤ s.stock + P.yield →
    ∀ a : Action, (step P s a .calm).cap ≤ (step P s (π hist s) .calm).cap

/-! ### Basic Structural Lemmas -/

theorem bothAliveAdapted {s : State} (h : BothAlive s) : adaptedAlive s = true := by
  unfold adaptedAlive
  cases s.regime with
  | false => exact h.1
  | true => exact h.2.1

theorem bothAliveAlive {s : State} (h : BothAlive s) : Alive s :=
  ⟨bothAliveAdapted h, h.2.2⟩

theorem deadStateNotAlive (r : Bool) : ¬ Alive (deadState r) := by
  intro ⟨_, hPos⟩
  exact Nat.not_lt_zero 0 hPos

theorem stepDead (P : WorldParams) (r : Bool) (a : Action) (e : Event) :
    step P (deadState r) a e = deadState (nextRegimeOf r e) := by
  unfold step deadState adaptedAlive
  cases r with
  | false => rfl
  | true => rfl

theorem runFromDead (P : WorldParams) (π : Policy) (hist : List Event) (r : Bool)
    (es : List Event) :
    ∃ r', runFrom P π hist (deadState r) es = deadState r' := by
  induction es generalizing hist r with
  | nil => exact ⟨r, rfl⟩
  | cons e es ih =>
    change ∃ r', runFrom P π (hist ++ [e]) (step P (deadState r) (π hist (deadState r)) e) es =
      deadState r'
    rw [stepDead]
    exact ih (hist ++ [e]) (nextRegimeOf r e)

theorem runFromAppend (P : WorldParams) (π : Policy) (hist : List Event) (s : State)
    (es₁ es₂ : List Event) :
    runFrom P π hist s (es₁ ++ es₂) =
      runFrom P π (hist ++ es₁) (runFrom P π hist s es₁) es₂ := by
  induction es₁ generalizing hist s with
  | nil =>
    change runFrom P π hist s es₂ = runFrom P π (hist ++ []) s es₂
    rw [appendNil]
  | cons e es₁ ih =>
    change runFrom P π (hist ++ [e]) (step P s (π hist s) e) (es₁ ++ es₂) =
      runFrom P π (hist ++ (e :: es₁))
        (runFrom P π (hist ++ [e]) (step P s (π hist s) e) es₁) es₂
    rw [ih (hist ++ [e]) (step P s (π hist s) e)]
    have hAssoc : (hist ++ [e]) ++ es₁ = hist ++ (e :: es₁) := appendAssoc hist [e] es₁
    rw [hAssoc]

private theorem stepPluralismBothAlive (P : WorldParams) (s : State) (e : Event)
    (hBoth : BothAlive s) (hAff : P.baseCost + P.upkeep ≤ s.stock + P.yield) :
    step P s .pluralism e =
      { stock := s.stock + P.yield - (P.baseCost + P.upkeep)
        has0 := true
        has1 := true
        regime := nextRegimeOf s.regime e
        cap := s.cap * P.gPlur } := by
  have hAd := bothAliveAdapted hBoth
  cases s with
  | mk stock has0 has1 regime cap =>
    dsimp only [BothAlive] at hBoth
    cases cap with
    | zero => exact (Nat.not_lt_zero 0 hBoth.2.2).elim
    | succ c =>
      unfold step
      dsimp only at hAd ⊢
      rw [hAd, hBoth.1, hBoth.2.1]
      exact if_pos hAff

private theorem stepPluralismBankrupt (P : WorldParams) (s : State) (e : Event)
    (hBoth : BothAlive s) (hFail : s.stock + P.yield < P.baseCost + P.upkeep) :
    step P s .pluralism e = deadState (nextRegimeOf s.regime e) := by
  have hAd := bothAliveAdapted hBoth
  cases s with
  | mk stock has0 has1 regime cap =>
    dsimp only [BothAlive] at hBoth
    cases cap with
    | zero => exact (Nat.not_lt_zero 0 hBoth.2.2).elim
    | succ c =>
      unfold step
      dsimp only at hAd ⊢
      rw [hAd, hBoth.1, hBoth.2.1]
      exact if_neg (Nat.not_le_of_lt hFail)

private theorem stepMonocultureCalm (P : WorldParams) (s : State)
    (hAlive : Alive s) (hAff : P.baseCost ≤ s.stock + P.yield) :
    step P s .monoculture .calm =
      { stock := s.stock + P.yield - P.baseCost
        has0 := !s.regime
        has1 := s.regime
        regime := s.regime
        cap := s.cap * P.gMono } := by
  have hAd := hAlive.1
  cases s with
  | mk stock has0 has1 regime cap =>
    dsimp only [Alive] at hAlive
    cases cap with
    | zero => exact (Nat.not_lt_zero 0 hAlive.2).elim
    | succ c =>
      unfold step
      dsimp only at hAd ⊢
      rw [hAd]
      exact if_pos hAff

private theorem stepMonocultureShift (P : WorldParams) (s : State) :
    step P s .monoculture .shift = deadState (!s.regime) := by
  cases s with
  | mk stock has0 has1 regime cap =>
    unfold step
    dsimp only [nextRegimeOf]
    cases hAd : adaptedAlive { stock := stock, has0 := has0, has1 := has1, regime := regime, cap := cap } with
    | false => rfl
    | true =>
      cases cap with
      | zero => rfl
      | succ c =>
        by_cases hAff : P.baseCost ≤ stock + P.yield
        · exact if_pos hAff
        · exact if_neg hAff

/-! ### 1. Calm-Step Suboptimality & Extinction of Myopic Monoculture -/

/-- **Strict Calm-Step Suboptimality of Pluralism:**
With strictly positive ongoing upkeep (`0 < P.upkeep`) and growth penalty (`P.gPlur < P.gMono`),
pluralism yields strictly lower stock AND strictly lower multiplicative capacity than
monoculture on EVERY calm step. -/
theorem pluralismStrictlySuboptimalOnCalm (P : WorldParams) (s : State)
    (hBoth : BothAlive s) (hUpkeep : 0 < P.upkeep) (hGrowth : P.gPlur < P.gMono)
    (hAff : P.baseCost + P.upkeep ≤ s.stock + P.yield) :
    (step P s .pluralism .calm).stock < (step P s .monoculture .calm).stock ∧
    (step P s .pluralism .calm).cap < (step P s .monoculture .calm).cap := by
  have hAffBase : P.baseCost ≤ s.stock + P.yield :=
    Nat.le_trans (Nat.le_add_right P.baseCost P.upkeep) hAff
  rw [stepPluralismBothAlive P s .calm hBoth hAff,
      stepMonocultureCalm P s (bothAliveAlive hBoth) hAffBase]
  refine ⟨?_, Nat.mul_lt_mul_of_pos_left hGrowth hBoth.2.2⟩
  exact subLtSubOfLt (Nat.lt_add_of_pos_right hUpkeep) hAff

/-- Exact closed form of monoculture along calm sequences when `P.baseCost ≤ P.yield`. -/
theorem monocultureCalmRun (P : WorldParams) (s₀ : State)
    (hAlive : Alive s₀) (hViable : P.baseCost ≤ P.yield) (hG : 1 ≤ P.gMono) (t : Nat) :
    Alive (runPolicy P monoculturePolicy s₀ (repeatList t .calm)) ∧
    (runPolicy P monoculturePolicy s₀ (repeatList t .calm)).stock =
      s₀.stock + t * (P.yield - P.baseCost) ∧
    (runPolicy P monoculturePolicy s₀ (repeatList t .calm)).cap =
      s₀.cap * P.gMono ^ t := by
  suffices ∀ hist,
      Alive (runFrom P monoculturePolicy hist s₀ (repeatList t .calm)) ∧
      (runFrom P monoculturePolicy hist s₀ (repeatList t .calm)).stock =
        s₀.stock + t * (P.yield - P.baseCost) ∧
      (runFrom P monoculturePolicy hist s₀ (repeatList t .calm)).cap =
        s₀.cap * P.gMono ^ t from this []
  induction t generalizing s₀ with
  | zero =>
    intro hist
    dsimp only [repeatList, runFrom]
    rw [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact ⟨hAlive, rfl, rfl⟩
  | succ t ih =>
    intro hist
    change Alive (runFrom P monoculturePolicy (hist ++ [.calm])
             (step P s₀ .monoculture .calm) (repeatList t .calm)) ∧
           (runFrom P monoculturePolicy (hist ++ [.calm])
             (step P s₀ .monoculture .calm) (repeatList t .calm)).stock =
             s₀.stock + (t + 1) * (P.yield - P.baseCost) ∧
           (runFrom P monoculturePolicy (hist ++ [.calm])
             (step P s₀ .monoculture .calm) (repeatList t .calm)).cap =
             s₀.cap * P.gMono ^ (t + 1)
    have hAff : P.baseCost ≤ s₀.stock + P.yield :=
      Nat.le_trans hViable (Nat.le_add_left P.yield s₀.stock)
    rw [stepMonocultureCalm P s₀ hAlive hAff]
    have hCapPos : 0 < s₀.cap * P.gMono :=
      Nat.mul_pos hAlive.2 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hG)
    have hNextAlive : Alive { stock := s₀.stock + P.yield - P.baseCost
                              has0 := !s₀.regime, has1 := s₀.regime,
                              regime := s₀.regime, cap := s₀.cap * P.gMono } := by
      refine ⟨?_, hCapPos⟩
      unfold adaptedAlive
      cases s₀.regime <;> rfl
    obtain ⟨hA, hSt, hCp⟩ := ih _ hNextAlive (hist ++ [.calm])
    refine ⟨hA, ?_, ?_⟩
    · rw [hSt]
      have hAddSub : s₀.stock + P.yield - P.baseCost = s₀.stock + (P.yield - P.baseCost) :=
        addSubAssocZero hViable
      rw [hAddSub, Nat.add_assoc, Nat.succ_mul, Nat.add_comm (t * (P.yield - P.baseCost))]
    · rw [hCp, Nat.pow_succ, mulAssocNat, Nat.mul_comm P.gMono (P.gMono ^ t)]

/-- Exact closed form of pluralism along ANY shock sequence when `P.baseCost + P.upkeep ≤ P.yield`. -/
theorem pluralismSustainableRun (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hSust : P.baseCost + P.upkeep ≤ P.yield) (hG : 1 ≤ P.gPlur)
    (es : List Event) :
    BothAlive (runPolicy P pluralismPolicy s₀ es) ∧
    (runPolicy P pluralismPolicy s₀ es).stock =
      s₀.stock + es.length * (P.yield - (P.baseCost + P.upkeep)) ∧
    (runPolicy P pluralismPolicy s₀ es).cap = s₀.cap * P.gPlur ^ es.length := by
  suffices ∀ hist,
      BothAlive (runFrom P pluralismPolicy hist s₀ es) ∧
      (runFrom P pluralismPolicy hist s₀ es).stock =
        s₀.stock + es.length * (P.yield - (P.baseCost + P.upkeep)) ∧
      (runFrom P pluralismPolicy hist s₀ es).cap = s₀.cap * P.gPlur ^ es.length from this []
  induction es generalizing s₀ with
  | nil =>
    intro hist
    dsimp only [runFrom, List.length]
    rw [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact ⟨hBoth, rfl, rfl⟩
  | cons e es ih =>
    intro hist
    change BothAlive (runFrom P pluralismPolicy (hist ++ [e]) (step P s₀ .pluralism e) es) ∧
           (runFrom P pluralismPolicy (hist ++ [e]) (step P s₀ .pluralism e) es).stock =
             s₀.stock + (es.length + 1) * (P.yield - (P.baseCost + P.upkeep)) ∧
           (runFrom P pluralismPolicy (hist ++ [e]) (step P s₀ .pluralism e) es).cap =
             s₀.cap * P.gPlur ^ (es.length + 1)
    have hAff : P.baseCost + P.upkeep ≤ s₀.stock + P.yield :=
      Nat.le_trans hSust (Nat.le_add_left P.yield s₀.stock)
    rw [stepPluralismBothAlive P s₀ e hBoth hAff]
    have hCapPos : 0 < s₀.cap * P.gPlur :=
      Nat.mul_pos hBoth.2.2 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hG)
    have hNextBoth : BothAlive { stock := s₀.stock + P.yield - (P.baseCost + P.upkeep)
                                 has0 := true, has1 := true,
                                 regime := nextRegimeOf s₀.regime e,
                                 cap := s₀.cap * P.gPlur } := ⟨rfl, rfl, hCapPos⟩
    obtain ⟨hB, hSt, hCp⟩ := ih _ hNextBoth (hist ++ [e])
    refine ⟨hB, ?_, ?_⟩
    · rw [hSt]
      have hAddSub : s₀.stock + P.yield - (P.baseCost + P.upkeep) =
          s₀.stock + (P.yield - (P.baseCost + P.upkeep)) :=
        addSubAssocZero hSust
      rw [hAddSub, Nat.add_assoc, Nat.succ_mul,
          Nat.add_comm (es.length * (P.yield - (P.baseCost + P.upkeep)))]
    · rw [hCp, Nat.pow_succ, mulAssocNat, Nat.mul_comm P.gPlur (P.gPlur ^ es.length)]

private theorem powLtPowLeft {a b : Nat} (hLt : a < b) : ∀ t : Nat, a ^ (t + 1) < b ^ (t + 1) := by
  intro t
  induction t with
  | zero =>
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact hLt
  | succ t ih =>
    have hbPos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) hLt
    have h1 : a ^ (t + 1) * a ≤ b ^ (t + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih)
    have h2 : b ^ (t + 1) * a < b ^ (t + 1) * b :=
      Nat.mul_lt_mul_of_pos_left hLt (Nat.pow_pos hbPos)
    exact Nat.lt_of_le_of_lt h1 h2

/-- **Monoculture Strictly Dominates Pluralism on EVERY Calm Horizon `t ≥ 1`:**
Pluralism genuinely incurs ongoing cost: on every calm streak of length `t ≥ 1`, monoculture
achieves strictly higher stock AND strictly higher multiplicative generative capacity. -/
theorem monocultureDominatesEveryCalmHorizon (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hUpkeep : 0 < P.upkeep)
    (hSust : P.baseCost + P.upkeep ≤ P.yield)
    (hGp : 1 ≤ P.gPlur) (hGrowth : P.gPlur < P.gMono) {t : Nat} (ht : 0 < t) :
    (runPolicy P pluralismPolicy s₀ (repeatList t .calm)).stock <
      (runPolicy P monoculturePolicy s₀ (repeatList t .calm)).stock ∧
    (runPolicy P pluralismPolicy s₀ (repeatList t .calm)).cap <
      (runPolicy P monoculturePolicy s₀ (repeatList t .calm)).cap := by
  cases t with
  | zero => exact (Nat.not_lt_zero 0 ht).elim
  | succ t' =>
    have hViable : P.baseCost ≤ P.yield :=
      Nat.le_trans (Nat.le_add_right P.baseCost P.upkeep) hSust
    have hGm : 1 ≤ P.gMono := Nat.le_trans hGp (Nat.le_of_lt hGrowth)
    obtain ⟨_, hMSt, hMCp⟩ := monocultureCalmRun P s₀ (bothAliveAlive hBoth) hViable hGm (t' + 1)
    obtain ⟨_, hPSt, hPCp⟩ :=
      pluralismSustainableRun P s₀ hBoth hSust hGp (repeatList (t' + 1) .calm)
    rw [lengthRepeatList] at hPSt hPCp
    rw [hMSt, hMCp, hPSt, hPCp]
    refine ⟨?_, Nat.mul_lt_mul_of_pos_left (powLtPowLeft hGrowth t') hBoth.2.2⟩
    have hSurplusLt : P.yield - (P.baseCost + P.upkeep) < P.yield - P.baseCost :=
      subLtSubOfLt (Nat.lt_add_of_pos_right hUpkeep) hSust
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hSurplusLt (Nat.succ_pos t')) s₀.stock

/-- **Irreversible Extinction of Any Pruning Policy:**
If any causal policy `π` chooses `.monoculture` at calm step `t`, then appending a single
`.shift` (followed by any suffix `tail`) drives it to permanent extinction (`¬ Alive`,
`stock = 0`, `cap = 0`). -/
theorem anyPruningPolicyExtinct (P : WorldParams) (π : Policy) (s₀ : State) (t : Nat)
    (hPrune : π (repeatList t .calm) (runPolicy P π s₀ (repeatList t .calm)) = .monoculture)
    (tail : List Event) :
    let es := repeatList t .calm ++ .shift :: tail
    ¬ Alive (runPolicy P π s₀ es) ∧
    (runPolicy P π s₀ es).stock = 0 ∧
    (runPolicy P π s₀ es).cap = 0 := by
  intro es
  unfold runPolicy
  rw [runFromAppend]
  change let s' := runFrom P π (repeatList t .calm ++ [.shift])
           (step P (runPolicy P π s₀ (repeatList t .calm))
             (π (repeatList t .calm) (runPolicy P π s₀ (repeatList t .calm))) .shift) tail
         ¬ Alive s' ∧ s'.stock = 0 ∧ s'.cap = 0
  rw [hPrune, stepMonocultureShift]
  obtain ⟨r', hEq⟩ := runFromDead P π (repeatList t .calm ++ [.shift])
    (!(runPolicy P π s₀ (repeatList t .calm)).regime) tail
  rw [hEq]
  exact ⟨deadStateNotAlive r', rfl, rfl⟩

/-- Any shock-blind calm-step stock maximizer (`MyopicStockMax`) prunes immediately at step `0`
and suffers irreversible extinction on `.shift :: tail` for every `tail`. -/
theorem myopicStockMaxExtinct (P : WorldParams) (π : Policy) (s₀ : State)
    (hBoth : BothAlive s₀) (hUpkeep : 0 < P.upkeep) (hGrowth : P.gPlur < P.gMono)
    (hAff : P.baseCost + P.upkeep ≤ s₀.stock + P.yield)
    (hMyopic : MyopicStockMax P π) :
    (∀ tail : List Event,
      ¬ Alive (runPolicy P π s₀ (.shift :: tail)) ∧
      (runPolicy P π s₀ (.shift :: tail)).stock = 0 ∧
      (runPolicy P π s₀ (.shift :: tail)).cap = 0) ∧
    ¬ PerpetuallySurvives P π s₀ := by
  have hPrune0 : π [] s₀ = .monoculture := by
    cases hAct : π [] s₀ with
    | monoculture => rfl
    | pluralism =>
      have hSub := (pluralismStrictlySuboptimalOnCalm P s₀ hBoth hUpkeep hGrowth hAff).1
      have hMax := hMyopic [] s₀ hBoth hAff .monoculture
      rw [hAct] at hMax
      exact (Nat.not_lt_of_ge hMax hSub).elim
  have hAll := fun tail => anyPruningPolicyExtinct P π s₀ 0 hPrune0 tail
  exact ⟨hAll, fun hSurv => (hAll []).1 (hSurv [.shift])⟩

/-- Any shock-blind calm-step capacity maximizer (`MyopicCapMax`) prunes immediately at step `0`
and suffers irreversible extinction on `.shift :: tail` for every `tail`. -/
theorem myopicCapMaxExtinct (P : WorldParams) (π : Policy) (s₀ : State)
    (hBoth : BothAlive s₀) (hUpkeep : 0 < P.upkeep) (hGrowth : P.gPlur < P.gMono)
    (hAff : P.baseCost + P.upkeep ≤ s₀.stock + P.yield)
    (hMyopic : MyopicCapMax P π) :
    (∀ tail : List Event,
      ¬ Alive (runPolicy P π s₀ (.shift :: tail)) ∧
      (runPolicy P π s₀ (.shift :: tail)).stock = 0 ∧
      (runPolicy P π s₀ (.shift :: tail)).cap = 0) ∧
    ¬ PerpetuallySurvives P π s₀ := by
  have hPrune0 : π [] s₀ = .monoculture := by
    cases hAct : π [] s₀ with
    | monoculture => rfl
    | pluralism =>
      have hSub := (pluralismStrictlySuboptimalOnCalm P s₀ hBoth hUpkeep hGrowth hAff).2
      have hMax := hMyopic [] s₀ hBoth hAff .monoculture
      rw [hAct] at hMax
      exact (Nat.not_lt_of_ge hMax hSub).elim
  have hAll := fun tail => anyPruningPolicyExtinct P π s₀ 0 hPrune0 tail
  exact ⟨hAll, fun hSurv => (hAll []).1 (hSurv [.shift])⟩

/-! ### 2. Long-Run Dominance & Unbounded Growth of Costly Pluralism -/

/-- **Post-Shift Dominance of Costly Pluralism over Every Shock-Blind Calm Maximizer:**
Whenever upkeep is within sustainable surplus (`P.baseCost + P.upkeep ≤ P.yield`),
costly pluralism survives adversarially across every shock sequence, and strictly dominates
every shock-blind calm-stock maximizer (`MyopicStockMax`) on every post-shift horizon. -/
theorem pluralismLongRunDominance (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hUpkeep : 0 < P.upkeep)
    (hSust : P.baseCost + P.upkeep ≤ P.yield)
    (hGp : 1 ≤ P.gPlur) (hGrowth : P.gPlur < P.gMono) :
    PerpetuallySurvives P pluralismPolicy s₀ ∧
    ∀ π : Policy, MyopicStockMax P π → ∀ tail : List Event,
      let es := .shift :: tail
      ¬ Alive (runPolicy P π s₀ es) ∧
      Alive (runPolicy P pluralismPolicy s₀ es) ∧
      (runPolicy P π s₀ es).cap = 0 ∧
      0 < (runPolicy P pluralismPolicy s₀ es).cap ∧
      s₀.stock ≤ (runPolicy P pluralismPolicy s₀ es).stock := by
  have hAff : P.baseCost + P.upkeep ≤ s₀.stock + P.yield :=
    Nat.le_trans hSust (Nat.le_add_left P.yield s₀.stock)
  refine ⟨fun es => bothAliveAlive (pluralismSustainableRun P s₀ hBoth hSust hGp es).1, ?_⟩
  intro π hMyopic tail
  have hExt := (myopicStockMaxExtinct P π s₀ hBoth hUpkeep hGrowth hAff hMyopic).1 tail
  obtain ⟨hB, hSt, _⟩ := pluralismSustainableRun P s₀ hBoth hSust hGp (.shift :: tail)
  refine ⟨hExt.1, bothAliveAlive hB, hExt.2.2, hB.2.2, ?_⟩
  rw [hSt]
  exact Nat.le_add_right s₀.stock _

private theorem leTwoPow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
    have ih := leTwoPow n
    rw [Nat.pow_succ, Nat.mul_two]
    have hPos : 1 ≤ 2 ^ n := Nat.pow_pos (Nat.zero_lt_succ 1)
    exact Nat.add_le_add ih hPos

private theorem powMonoLeft {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (powMonoLeft h n) h

/-- **Unbounded Long-Run Multiplicative Generative Capacity:**
When `2 ≤ P.gPlur` and upkeep is sustainable, costly pluralism surpasses every finite
capacity threshold `M` along EVERY shock sequence of length `≥ M`. -/
theorem pluralismUnboundedGrowth (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hSust : P.baseCost + P.upkeep ≤ P.yield) (hG2 : 2 ≤ P.gPlur)
    (M : Nat) :
    ∀ es : List Event, M ≤ es.length → M ≤ (runPolicy P pluralismPolicy s₀ es).cap := by
  intro es hLen
  have hG1 : 1 ≤ P.gPlur := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hG2
  obtain ⟨_, _, hCap⟩ := pluralismSustainableRun P s₀ hBoth hSust hG1 es
  rw [hCap]
  have hPow : es.length ≤ P.gPlur ^ es.length :=
    Nat.le_trans (leTwoPow es.length) (powMonoLeft hG2 es.length)
  have hCapGe : P.gPlur ^ es.length ≤ s₀.cap * P.gPlur ^ es.length := by
    have h1 := Nat.mul_le_mul_right (P.gPlur ^ es.length) hBoth.2.2
    rw [Nat.one_mul] at h1
    exact h1
  exact Nat.le_trans hLen (Nat.le_trans hPow hCapGe)

/-! ### 3. Exact Sharp Sustainability Threshold & Bankruptcy Horizon (Anti-Magic Boundary) -/

private theorem pluralismDeficitStep (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hOver : P.yield < P.baseCost + P.upkeep) (hG : 1 ≤ P.gPlur)
    (es : List Event) :
    let deficit := P.baseCost + P.upkeep - P.yield
    es.length * deficit ≤ s₀.stock →
      BothAlive (runPolicy P pluralismPolicy s₀ es) ∧
      (runPolicy P pluralismPolicy s₀ es).stock = s₀.stock - es.length * deficit := by
  intro deficit
  suffices ∀ hist, es.length * deficit ≤ s₀.stock →
      BothAlive (runFrom P pluralismPolicy hist s₀ es) ∧
      (runFrom P pluralismPolicy hist s₀ es).stock = s₀.stock - es.length * deficit from this []
  induction es generalizing s₀ with
  | nil =>
    intro hist _
    dsimp only [runFrom, List.length]
    rw [Nat.zero_mul, Nat.sub_zero]
    exact ⟨hBoth, rfl⟩
  | cons e es ih =>
    intro hist hBound
    change (es.length + 1) * deficit ≤ s₀.stock at hBound
    change BothAlive (runFrom P pluralismPolicy (hist ++ [e]) (step P s₀ .pluralism e) es) ∧
           (runFrom P pluralismPolicy (hist ++ [e]) (step P s₀ .pluralism e) es).stock =
             s₀.stock - (es.length + 1) * deficit
    have hDefLe : deficit ≤ s₀.stock := by
      have h1 : 1 * deficit ≤ (es.length + 1) * deficit :=
        Nat.mul_le_mul_right deficit (Nat.succ_le_succ (Nat.zero_le es.length))
      rw [Nat.one_mul] at h1
      exact Nat.le_trans h1 hBound
    have hAff : P.baseCost + P.upkeep ≤ s₀.stock + P.yield := by
      have hDefAdd : deficit + P.yield = P.baseCost + P.upkeep :=
        subAddCancel (Nat.le_of_lt hOver)
      rw [← hDefAdd]
      exact Nat.add_le_add_right hDefLe P.yield
    rw [stepPluralismBothAlive P s₀ e hBoth hAff]
    have hStockEq : s₀.stock + P.yield - (P.baseCost + P.upkeep) = s₀.stock - deficit := by
      have hDefAdd : deficit + P.yield = P.baseCost + P.upkeep :=
        subAddCancel (Nat.le_of_lt hOver)
      rw [← hDefAdd, natAddSubAddRight]
    have hCapPos : 0 < s₀.cap * P.gPlur :=
      Nat.mul_pos hBoth.2.2 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hG)
    have hNextBoth : BothAlive { stock := s₀.stock + P.yield - (P.baseCost + P.upkeep)
                                 has0 := true, has1 := true,
                                 regime := nextRegimeOf s₀.regime e,
                                 cap := s₀.cap * P.gPlur } := ⟨rfl, rfl, hCapPos⟩
    have hRemBound : es.length * deficit ≤ s₀.stock - deficit := by
      rw [Nat.succ_mul] at hBound
      exact leSubOfAddLe (Nat.add_comm deficit (es.length * deficit) ▸ hBound)
    rw [hStockEq] at hNextBoth ⊢
    obtain ⟨hB, hSt⟩ := ih _ hNextBoth (hist ++ [e]) hRemBound
    refine ⟨hB, ?_⟩
    rw [hSt, subSub, Nat.add_comm deficit (es.length * deficit), ← Nat.succ_mul]

/-- **Exact Bankruptcy Horizon when Upkeep Exceeds Sustainable Surplus:**
When `P.yield < P.baseCost + P.upkeep`, letting `deficit := P.baseCost + P.upkeep - P.yield > 0`:
- Pluralism survives EVERY sequence of length `≤ s₀.stock / deficit` with exact remaining stock
  `s₀.stock - es.length * deficit`, and
- Pluralism goes **bankrupt/extinct** on EVERY sequence of length `> s₀.stock / deficit`
  (including pure calm sequences with zero shocks). -/
theorem pluralismExactBankruptcyTime (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hOver : P.yield < P.baseCost + P.upkeep) (hG : 1 ≤ P.gPlur) :
    let deficit := P.baseCost + P.upkeep - P.yield
    (∀ es : List Event, es.length ≤ s₀.stock / deficit →
      BothAlive (runPolicy P pluralismPolicy s₀ es) ∧
      (runPolicy P pluralismPolicy s₀ es).stock = s₀.stock - es.length * deficit) ∧
    (∀ es : List Event, s₀.stock / deficit < es.length →
      ¬ Alive (runPolicy P pluralismPolicy s₀ es) ∧
      (runPolicy P pluralismPolicy s₀ es).stock = 0 ∧
      (runPolicy P pluralismPolicy s₀ es).cap = 0) := by
  intro deficit
  have hDefPos : 0 < deficit := subPosOfLt hOver
  have hDivMod := divModDecomp hDefPos s₀.stock
  refine ⟨?_, ?_⟩
  · intro es hLe
    have hMulLe : es.length * deficit ≤ s₀.stock := by
      have h1 := Nat.mul_le_mul_right deficit hLe
      exact Nat.le_trans h1
        (Nat.le_trans (Nat.le_add_right _ (s₀.stock % deficit)) (Nat.le_of_eq hDivMod.1.symm))
    exact pluralismDeficitStep P s₀ hBoth hOver hG es hMulLe
  · intro es hGt
    let k := s₀.stock / deficit
    let pre := (splitListAt k es).1
    let rest := (splitListAt k es).2
    have hSplit : pre ++ rest = es := splitListAtAppend k es
    have hPreLen : pre.length = k := splitListAtLen k es (Nat.le_of_lt hGt)
    have hRestPos : 0 < rest.length := by
      have hSum := congrArg List.length hSplit
      rw [lengthAppend, hPreLen] at hSum
      have hAddLt : k + 0 < k + rest.length := by
        rw [Nat.add_zero, hSum]; exact hGt
      exact ltOfAddLtAddLeft hAddLt
    cases hRest : rest with
    | nil =>
      rw [hRest] at hRestPos
      exact (Nat.not_lt_zero 0 hRestPos).elim
    | cons e tail =>
      have hPreMul : pre.length * deficit ≤ s₀.stock := by
        rw [hPreLen]
        exact Nat.le_trans (Nat.le_add_right _ (s₀.stock % deficit)) (Nat.le_of_eq hDivMod.1.symm)
      obtain ⟨hPreBoth, hPreStock⟩ := pluralismDeficitStep P s₀ hBoth hOver hG pre hPreMul
      have hRemLt : (runPolicy P pluralismPolicy s₀ pre).stock < deficit := by
        rw [hPreStock, hPreLen]
        have hModEq : s₀.stock - k * deficit = s₀.stock % deficit :=
          calc
            s₀.stock - k * deficit = (k * deficit + s₀.stock % deficit) - k * deficit := by
              rw [← hDivMod.1]
            _ = s₀.stock % deficit := addSubCancelLeft _ _
        rw [hModEq]
        exact hDivMod.2
      have hFail : (runPolicy P pluralismPolicy s₀ pre).stock + P.yield < P.baseCost + P.upkeep := by
        have hDefAdd : deficit + P.yield = P.baseCost + P.upkeep :=
          subAddCancel (Nat.le_of_lt hOver)
        rw [← hDefAdd]
        exact Nat.add_lt_add_right hRemLt P.yield
      rw [← hSplit, hRest]
      unfold runPolicy
      rw [runFromAppend]
      change let st := runFrom P pluralismPolicy (pre ++ [e])
               (step P (runPolicy P pluralismPolicy s₀ pre) .pluralism e) tail
             ¬ Alive st ∧ st.stock = 0 ∧ st.cap = 0
      rw [stepPluralismBankrupt P (runPolicy P pluralismPolicy s₀ pre) e hPreBoth hFail]
      dsimp only
      obtain ⟨r', hDead⟩ := runFromDead P pluralismPolicy (pre ++ [e]) _ tail
      rw [hDead]
      exact ⟨deadStateNotAlive r', rfl, rfl⟩

/-- **Over-Costly Pluralism Loses Even on Calm Sequences:**
When `P.baseCost ≤ P.yield < P.baseCost + P.upkeep`, on the pure calm sequence of length
`s₀.stock / deficit + 1`, monoculture remains alive with growing stock while pluralism is
already bankrupt. -/
theorem overCostlyPluralismLosesOnCalm (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hViable : P.baseCost ≤ P.yield)
    (hOver : P.yield < P.baseCost + P.upkeep) (hGp : 1 ≤ P.gPlur) (hGm : 1 ≤ P.gMono) :
    let deficit := P.baseCost + P.upkeep - P.yield
    let es := repeatList (s₀.stock / deficit + 1) .calm
    Alive (runPolicy P monoculturePolicy s₀ es) ∧
    ¬ Alive (runPolicy P pluralismPolicy s₀ es) := by
  intro deficit es
  refine ⟨(monocultureCalmRun P s₀ (bothAliveAlive hBoth) hViable hGm _).1, ?_⟩
  have hLen : s₀.stock / deficit < es.length := by
    rw [lengthRepeatList]
    exact Nat.lt_succ_self _
  exact ((pluralismExactBankruptcyTime P s₀ hBoth hOver hGp).2 es hLen).1

/-- Helper: constructively decide whether a policy `π` ever chooses `.monoculture` during
the first `k` calm steps, or agrees with `pluralismPolicy` on all `k` calm steps. -/
private theorem calmPrefixDecision (P : WorldParams) (π : Policy) (s₀ : State) (k : Nat) :
    (∃ t, t < k ∧
      π (repeatList t .calm) (runPolicy P π s₀ (repeatList t .calm)) = .monoculture) ∨
    runPolicy P π s₀ (repeatList k .calm) =
      runPolicy P pluralismPolicy s₀ (repeatList k .calm) := by
  induction k with
  | zero => exact .inr rfl
  | succ k ih =>
    cases ih with
    | inl hFound =>
      obtain ⟨t, hLt, hMono⟩ := hFound
      exact .inl ⟨t, Nat.lt_succ_of_lt hLt, hMono⟩
    | inr hEq =>
      cases hAct : π (repeatList k .calm) (runPolicy P π s₀ (repeatList k .calm)) with
      | monoculture =>
        exact .inl ⟨k, Nat.lt_succ_self k, hAct⟩
      | pluralism =>
        right
        rw [repeatListSuccRight]
        unfold runPolicy
        rw [runFromAppend, runFromAppend]
        change step P (runPolicy P π s₀ (repeatList k .calm))
          (π (repeatList k .calm) (runPolicy P π s₀ (repeatList k .calm))) .calm =
          step P (runPolicy P pluralismPolicy s₀ (repeatList k .calm)) .pluralism .calm
        rw [hAct, hEq]

/-- **Exact Sharp Universal Sustainability Threshold (over ALL Causal Policies):**
Starting from any live pluralist state `s₀` (with `1 ≤ P.gPlur`):
- There exists a causal history-dependent policy achieving perpetual survival across all
  unforeseen shock sequences **IF AND ONLY IF** `P.baseCost + P.upkeep ≤ P.yield`.
- When `P.yield < P.baseCost + P.upkeep`, NO policy whatsoever (neither fixed pluralism,
  nor fixed monoculture, nor any adaptive switching policy) can survive all shock sequences:
  switching to monoculture dies on the next `.shift`, while never switching goes bankrupt
  by step `s₀.stock / deficit + 1`. -/
theorem universalSustainabilityIff (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hGp : 1 ≤ P.gPlur) :
    (∃ π : Policy, PerpetuallySurvives P π s₀) ↔ P.baseCost + P.upkeep ≤ P.yield := by
  constructor
  · rintro ⟨π, hSurv⟩
    by_cases hSust : P.baseCost + P.upkeep ≤ P.yield
    · exact hSust
    · exfalso
      have hOver : P.yield < P.baseCost + P.upkeep := Nat.lt_of_not_ge hSust
      let deficit := P.baseCost + P.upkeep - P.yield
      let K := s₀.stock / deficit + 1
      cases calmPrefixDecision P π s₀ K with
      | inl hPrune =>
        obtain ⟨t, _, hMono⟩ := hPrune
        have hDead := (anyPruningPolicyExtinct P π s₀ t hMono []).1
        exact hDead (hSurv (repeatList t .calm ++ [.shift]))
      | inr hAgree =>
        have hLen : s₀.stock / deficit < (repeatList K Event.calm).length := by
          rw [lengthRepeatList]
          exact Nat.lt_succ_self _
        have hBankrupt := ((pluralismExactBankruptcyTime P s₀ hBoth hOver hGp).2
          (repeatList K .calm) hLen).1
        rw [← hAgree] at hBankrupt
        exact hBankrupt (hSurv (repeatList K .calm))
  · intro hSust
    exact ⟨pluralismPolicy, fun es =>
      bothAliveAlive (pluralismSustainableRun P s₀ hBoth hSust hGp es).1⟩

/-- Corollary: `pluralismPolicy` itself perpetually survives iff `P.baseCost + P.upkeep ≤ P.yield`. -/
theorem pluralismPerpetualIff (P : WorldParams) (s₀ : State)
    (hBoth : BothAlive s₀) (hGp : 1 ≤ P.gPlur) :
    PerpetuallySurvives P pluralismPolicy s₀ ↔ P.baseCost + P.upkeep ≤ P.yield :=
  ⟨fun h => (universalSustainabilityIff P s₀ hBoth hGp).mp ⟨pluralismPolicy, h⟩,
   fun h es => bothAliveAlive (pluralismSustainableRun P s₀ hBoth h hGp es).1⟩

/-! ### 4. Dual Non-Entailment Bridges (`Boundaries.lean`: `验 ⊭` and `独 ⊭`) -/

/-- Infinite event streams (for connecting finite calm prefixes to `Boundaries.lean` `验 ⊭`). -/
abbrev EventStream := Nat → Event

/-- Finite `T`-step prefix of an infinite event stream. -/
def streamPrefix : Nat → EventStream → List Event
  | 0, _ => []
  | T + 1, σ => streamPrefix T σ ++ [σ T]

private theorem streamPrefixAllCalm (T : Nat) :
    streamPrefix T (fun _ => .calm) = repeatList T .calm := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change streamPrefix T (fun _ => .calm) ++ [.calm] = repeatList (T + 1) .calm
    rw [ih, ← repeatListSuccRight]

private theorem streamPrefixShiftAt (T : Nat) :
    streamPrefix T (fun t => if t = T then .shift else .calm) = repeatList T .calm := by
  suffices ∀ k, k ≤ T →
      streamPrefix k (fun t => if t = T then .shift else .calm) = repeatList k .calm from
    this T (Nat.le_refl T)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hLt : k < T := hk
    have hNe : k ≠ T := Nat.ne_of_lt hLt
    change streamPrefix k (fun t => if t = T then .shift else .calm) ++
        [if k = T then Event.shift else .calm] = repeatList (k + 1) .calm
    rw [if_neg hNe, ih (Nat.le_of_lt hLt), ← repeatListSuccRight]

/-- **Finite-Prefix Blindness Bridge (`Boundaries.prefixMonitorRefutesClosedCert`, `验 ⊭`):**
Under viable parameters, for ANY finite horizon `T`, the all-calm stream and the stream that
shifts at time `T` share the EXACT same `T`-step prefix, yet monoculture survives forever on
the first and goes irreversibly extinct at `T + 1` on the second.
Hence NO classifier reading only the `T`-step prefix can be both sound and complete for
monoculture survival. -/
theorem calmPrefixBlindness (P : WorldParams) (s₀ : State)
    (hAlive : Alive s₀) (hViable : P.baseCost ≤ P.yield) (hGm : 1 ≤ P.gMono)
    (T : Nat) (clf : List Event → Prop) :
    let survivesStream : EventStream → Prop :=
      fun σ => ∀ k, Alive (runPolicy P monoculturePolicy s₀ (streamPrefix k σ))
    let σGood : EventStream := fun _ => .calm
    let σBad : EventStream := fun t => if t = T then .shift else .calm
    ((∀ σ, clf (streamPrefix T σ) → survivesStream σ) → ¬ clf (streamPrefix T σGood)) ∧
    ((∀ σ, survivesStream σ → clf (streamPrefix T σ)) → clf (streamPrefix T σBad)) ∧
    ¬ ((∀ σ, survivesStream σ → clf (streamPrefix T σ)) ∧
       (∀ σ, clf (streamPrefix T σ) → survivesStream σ)) := by
  intro survivesStream σGood σBad
  have hAgree : streamPrefix T σGood = streamPrefix T σBad :=
    (streamPrefixAllCalm T).trans (streamPrefixShiftAt T).symm
  have hGood : survivesStream σGood := by
    intro k
    rw [streamPrefixAllCalm k]
    exact (monocultureCalmRun P s₀ hAlive hViable hGm k).1
  have hBad : ¬ survivesStream σBad := by
    intro hAll
    have hAt := hAll (T + 1)
    have hPre : streamPrefix (T + 1) σBad = repeatList T .calm ++ [.shift] := by
      change streamPrefix T σBad ++ [if T = T then Event.shift else .calm] =
        repeatList T .calm ++ [.shift]
      rw [if_pos rfl, streamPrefixShiftAt T]
    rw [hPre] at hAt
    exact (anyPruningPolicyExtinct P monoculturePolicy s₀ T rfl []).1 hAt
  exact prefixMonitorRefutesClosedCert streamPrefix T hAgree hGood hBad clf

/-- Evaluative stance separating myopic calm maximization from perpetual shock-robust survival. -/
inductive HorizonStance where
  | myopicCalm
  | perpetualSurvival

/-- Sustainable costly-pluralism world instance (pure physical dynamics, no stance). -/
structure SustainableWorld where
  P : WorldParams
  s₀ : State
  both : BothAlive s₀
  upkeepPos : 0 < P.upkeep
  sust : P.baseCost + P.upkeep ≤ P.yield
  gp : 1 ≤ P.gPlur
  growth : P.gPlur < P.gMono

/-- Substantive physical dynamics law for a `SustainableWorld`: records the actual proven
dynamical facts — (1) pluralism survives adversarially forever, (2) every shock-blind
calm-stock maximizer fails perpetual survival, and (3) pluralism incurs strictly lower stock
on every calm horizon `t ≥ 1`. Depends genuinely on `w`, and is independent of `HorizonStance`. -/
def sustainableDynLaw (w : SustainableWorld) (_ : HorizonStance) : Prop :=
  PerpetuallySurvives w.P pluralismPolicy w.s₀ ∧
  (∀ π : Policy, MyopicStockMax w.P π → ¬ PerpetuallySurvives w.P π w.s₀) ∧
  (∀ t : Nat, 0 < t →
    (runPolicy w.P pluralismPolicy w.s₀ (repeatList t .calm)).stock <
      (runPolicy w.P monoculturePolicy w.s₀ (repeatList t .calm)).stock)

/-- Whether a policy optimal under stance `v` chooses pluralism (perpetually surviving). -/
def selectsPerpetual (w : SustainableWorld) : HorizonStance → Prop
  | .myopicCalm => ∃ π : Policy, MyopicStockMax w.P π ∧ PerpetuallySurvives w.P π w.s₀
  | .perpetualSurvival => ∃ π : Policy, PerpetuallySurvives w.P π w.s₀

/-- **Is-Ought Boundary for Costly Pluralism (`Boundaries.ParamIndep.cannotEntailDep`, `独 ⊭`):**
Even inside the sustainable regime (`0 < upkeep` and `baseCost + upkeep ≤ yield`), the
substantive dynamical law (`sustainableDynLaw`) holds at `w`, is `ParamIndep`, and is
simultaneously compatible with:
- `perpetualSurvival` (where costly pluralism exists and survives adversarially forever), and
- `myopicCalm` (where EVERY shock-blind calm-stock maximizer fails perpetual survival).
Therefore, dynamics alone CANNOT logically entail adopting costly pluralism; choosing the
adversarial shock-robust horizon (`THEWAY.md`) is an explicit normative commitment. -/
theorem pluralismIsOughtBoundary (w : SustainableWorld) :
    ParamIndep sustainableDynLaw ∧
    sustainableDynLaw w .perpetualSurvival ∧
    selectsPerpetual w .perpetualSurvival ∧
    ¬ selectsPerpetual w .myopicCalm ∧
    ¬ (∀ w' v', sustainableDynLaw w' v' → selectsPerpetual w' v') := by
  have hInd : ParamIndep sustainableDynLaw :=
    paramIndepOfDynamics (fun (w' : SustainableWorld) =>
      PerpetuallySurvives w'.P pluralismPolicy w'.s₀ ∧
      (∀ π : Policy, MyopicStockMax w'.P π → ¬ PerpetuallySurvives w'.P π w'.s₀) ∧
      (∀ t : Nat, 0 < t →
        (runPolicy w'.P pluralismPolicy w'.s₀ (repeatList t .calm)).stock <
          (runPolicy w'.P monoculturePolicy w'.s₀ (repeatList t .calm)).stock))
  have hAff : w.P.baseCost + w.P.upkeep ≤ w.s₀.stock + w.P.yield :=
    Nat.le_trans w.sust (Nat.le_add_left w.P.yield w.s₀.stock)
  have hDyn : sustainableDynLaw w .perpetualSurvival :=
    ⟨fun es => bothAliveAlive (pluralismSustainableRun w.P w.s₀ w.both w.sust w.gp es).1,
     fun π hMy => (myopicStockMaxExtinct w.P π w.s₀ w.both w.upkeepPos w.growth hAff hMy).2,
     fun t ht => (monocultureDominatesEveryCalmHorizon w.P w.s₀ w.both w.upkeepPos
       w.sust w.gp w.growth ht).1⟩
  have hYes : selectsPerpetual w .perpetualSurvival := ⟨pluralismPolicy, hDyn.1⟩
  have hNo : ¬ selectsPerpetual w .myopicCalm := by
    rintro ⟨π, hMyopic, hSurv⟩
    exact hDyn.2.1 π hMyopic hSurv
  exact ⟨hInd, hDyn, hYes, hNo,
    hInd.cannotEntailDep (v := .perpetualSurvival) hDyn hNo⟩

/-- Concrete sustainable world (`yield = 10, baseCost = 6, upkeep = 2, gMono = 3, gPlur = 2,
stock = 4, cap = 1`), proving non-vacuity of the sustainable costly-pluralism regime. -/
def exampleSustainableWorld : SustainableWorld where
  P := { yield := 10, baseCost := 6, upkeep := 2, gMono := 3, gPlur := 2 }
  s₀ := { stock := 4, has0 := true, has1 := true, regime := false, cap := 1 }
  both := ⟨rfl, rfl, Nat.zero_lt_succ 0⟩
  upkeepPos := Nat.zero_lt_succ 1
  sust := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))))))
  gp := Nat.succ_le_succ (Nat.zero_le 1)
  growth := Nat.lt_succ_self 2

/-- Concrete non-vacuous witness of the sustainable side of the upkeep threshold:
pluralism survives perpetually and grows unboundedly, every shock-blind calm maximizer dies
on shift, and the substantive dynamics law alone cannot entail adopting pluralism (`独 ⊭`). -/
theorem sustainableWorldConcreteWitness :
    PerpetuallySurvives exampleSustainableWorld.P pluralismPolicy exampleSustainableWorld.s₀ ∧
    (∀ M, ∀ es : List Event, M ≤ es.length →
      M ≤ (runPolicy exampleSustainableWorld.P pluralismPolicy exampleSustainableWorld.s₀ es).cap) ∧
    (∀ π, MyopicStockMax exampleSustainableWorld.P π →
      ¬ PerpetuallySurvives exampleSustainableWorld.P π exampleSustainableWorld.s₀) ∧
    sustainableDynLaw exampleSustainableWorld .perpetualSurvival ∧
    ¬ (∀ w' v', sustainableDynLaw w' v' → selectsPerpetual w' v') := by
  have hUnb := pluralismUnboundedGrowth exampleSustainableWorld.P exampleSustainableWorld.s₀
    exampleSustainableWorld.both exampleSustainableWorld.sust (Nat.le_refl 2)
  have hIso := pluralismIsOughtBoundary exampleSustainableWorld
  exact ⟨hIso.2.1.1, hUnb, hIso.2.1.2.1, hIso.2.1, hIso.2.2.2.2⟩

/-- Concrete non-vacuous witness of the over-costly failure side of the upkeep threshold
(`yield = 10, baseCost = 6, upkeep = 6, stock = 5`, so `deficit = 2`, `stock / deficit = 2`):
pluralism survives 2 calm rounds (remaining `stock = 1`), goes bankrupt on round 3 even with
ZERO shocks while monoculture stays alive, and NO causal policy achieves perpetual survival. -/
theorem overCostlyWorldConcreteWitness :
    let P : WorldParams := { yield := 10, baseCost := 6, upkeep := 6, gMono := 3, gPlur := 2 }
    let s₀ : State := { stock := 5, has0 := true, has1 := true, regime := false, cap := 1 }
    BothAlive (runPolicy P pluralismPolicy s₀ (repeatList 2 .calm)) ∧
    (runPolicy P pluralismPolicy s₀ (repeatList 2 .calm)).stock = 1 ∧
    ¬ Alive (runPolicy P pluralismPolicy s₀ (repeatList 3 .calm)) ∧
    Alive (runPolicy P monoculturePolicy s₀ (repeatList 3 .calm)) ∧
    ¬ ∃ π : Policy, PerpetuallySurvives P π s₀ := by
  intro P s₀
  have hBoth : BothAlive s₀ := ⟨rfl, rfl, Nat.zero_lt_succ 0⟩
  have hViable : P.baseCost ≤ P.yield :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))))))
  have hOver : P.yield < P.baseCost + P.upkeep :=
    Nat.lt_trans (Nat.lt_succ_self 10) (Nat.lt_succ_self 11)
  have hGp : 1 ≤ P.gPlur := Nat.succ_le_succ (Nat.zero_le 1)
  have hGm : 1 ≤ P.gMono := Nat.succ_le_succ (Nat.zero_le 2)
  have hBank := pluralismExactBankruptcyTime P s₀ hBoth hOver hGp
  have hDiv : (5 : Nat) / 2 = 2 := rfl
  have hAlive2 := hBank.1 (repeatList 2 .calm) (by
    change (repeatList 2 Event.calm).length ≤ 5 / 2
    rw [lengthRepeatList, hDiv]
    exact Nat.le_refl 2)
  have hDead3 := (hBank.2 (repeatList 3 .calm) (by
    change 5 / 2 < (repeatList 3 Event.calm).length
    rw [lengthRepeatList, hDiv]
    exact Nat.lt_succ_self 2)).1
  have hMono3 := (monocultureCalmRun P s₀ (bothAliveAlive hBoth) hViable hGm 3).1
  have hNoPolicy : ¬ ∃ π : Policy, PerpetuallySurvives P π s₀ := by
    intro hEx
    have hLe := (universalSustainabilityIff P s₀ hBoth hGp).mp hEx
    exact Nat.not_lt_of_ge hLe hOver
  exact ⟨hAlive2.1, hAlive2.2, hDead3, hMono3, hNoPolicy⟩

end CostlyPluralism

end Dao.Alignment.Theory.CostlyGenerativity
