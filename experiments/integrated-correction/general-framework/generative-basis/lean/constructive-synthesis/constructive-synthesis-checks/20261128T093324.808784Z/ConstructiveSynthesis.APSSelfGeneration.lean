import Becoming.EvaluativeIndependence
import ObservationalFidelity
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Guardian-Free Strategic Self-Generation: APS Operator, PPE Extraction, & Anti-Collusion Phase Transition (`ConstructiveSynthesis.APSSelfGeneration`)

AI-written (Wave 3A Crown 2, 28 November 2026). Formalized in Lean 4.30.0-rc2 over `ℝ` using ONLY
Knaster–Tarski fixed points (`Mathlib.Order.FixedPoints`, zero Kakutani/Brouwer fixed-point
machinery), elementary geometric tail convergence (`Mathlib.Analysis.SpecificLimits.Basic`),
finite signal distributions (`ObservationalFidelity.FinDist`), and the universal parameter
independence firewall (`Becoming.EvaluativeIndependence`). Every declaration depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`,
`0` `private`/`lemma`/`class`/unnamed `instance` declarations, and `0` forbidden market words.

## Main Results

1. **Repeated Public-Monitoring Game & Invariant Hypercube (`PublicGame`, `BoxVec`):**
   - `PublicGame n A Y` models an `n`-player discounted repeated game with finite action spaces
     `A i`, finite public signals `Y`, discount factor `δ ∈ (0, 1)`, uniformly bounded stage
     returns (`|stageReturn i a| ≤ bound`), and action-dependent public signal laws
     `sigDist : (∀ i, A i) → ObservationalFidelity.FinDist Y`.
   - Every continuation-evaluated return vector automatically stays inside the fixed invariant
     box `BoxVec n G.bound := { v : Fin n → ℝ // ∀ i, |v i| ≤ G.bound }` (`abs_evalReturn_le`),
     whose power set `Set (BoxVec n G.bound)` forms a complete lattice.
   - Defines unilateral incentive compatibility (`UnilateralIC`) and one-period `k`-strong
     coalition incentive compatibility (`CoalitionStrongIC`, for coalitions `1 ≤ C.card ≤ k`
     evaluated under the deviating profile's own signal distribution), proving exact coincidence
     at `k = 1` (`coalitionStrongIC_one_iff_unilateralIC`) and anti-monotonicity in `k`.

2. **Abreu–Pearce–Stacchetti (1990) Self-Generation Operator (`apsOp`, `SelfGenSet`):**
   - Proves monotonicity `apsOp_mono`, bundles `apsOrderHom`, and defines the greatest
     self-generating set `SelfGenSet G k := OrderHom.gfp (apsOrderHom G k)`.
   - Proves exact fixed-point characterization (`selfGenSet_eq_apsOp`), the APS self-generation
     inclusion (`aps_self_generation_subset : W ⊆ apsOp G k W → W ⊆ SelfGenSet G k`),
     coalition anti-monotonicity (`selfGenSet_anti_coalition`), and static Nash inclusion
     (`static_nash_in_selfGenSet`).

3. **Genuine Repeated-Game PPE Strategy Extraction & One-Shot Deviation Principle:**
   - Defines public strategies `PublicStrategy G := List Y → (∀ i, A i)`, finite-horizon
     discounted expected returns `horizonReturn`, infinite-horizon returns `InfiniteReturn`,
     unilateral Public Perfect Equilibrium `IsPublicPerfectEq`, and one-period `k`-strong
     coalition PPE `IsOnePeriodCoalitionPPE`.
   - Proves the exact geometric tail bound `|horizonReturn G σ h T i - (V h).1 i| ≤ G.bound * G.δ ^ T`
     (`abs_horizonReturn_sub_le_of_bellman`), the **One-Shot Deviation Principle** against
     arbitrary multi-period history-dependent unilateral deviations (`one_shot_deviation_principle`),
     recursive `List.foldl` PPE strategy extraction (`aps_self_generation_extracts_ppe`,
     `aps_self_generation_extracts_coalition_ppe`), the converse (`ppe_values_self_generating`),
     and the exact biconditionals `mem_selfGenSet_iff_ppe` and `mem_selfGenSet_iff_coalition_ppe`.

4. **2-Player Guarded-Commons `(δ, γ)` Phase Transition, Coexistence, & `not_entails` Firewall:**
   - On the explicit 2-player repeated game `gc2Game` with stage returns `(1, 1)`, `(1 + g, -l)`,
     `(-l, 1 + g)`, `(0, 0)` (`0 < g ≤ l`) and correlated monitoring noise `γ ∈ [0, 1)`
     (`P(good | C, C) = 1`, `P(good | D, C) = P(good | C, D) = γ`):
     - Proves individual rationality (`0 ≤ v.1 i`) and efficiency (`v.1 0 + v.1 1 ≤ 2`) for
       EVERY `v ∈ SelfGenSet G 1` directly from the game without ad-hoc continuation restrictions.
     - Proves unconditional capture persistence (`always_defect_in_selfGenSet`: `(0, 0) ∈ SelfGenSet G 1`)
       and honest grand-coalition capture escape (`always_defect_not_in_grand_coalition_selfGenSet`:
       `(0, 0) ∉ SelfGenSet G 2`).
     - Proves the **exact sharp cooperation threshold** `coop_in_selfGenSet_iff`:
       `gc2CoopVec ∈ SelfGenSet G 1 ↔ (1 - δ) * g ≤ δ * (1 - γ)` (equivalently
       `δ ≥ g / (g + 1 - γ)`, recovering `δ ≥ g / (1 + g)` at `γ = 0`), with universal
       impossibility of full efficiency `v 0 + v 1 = 2` for EVERY PPE below threshold
       (`coop_impossible_below_threshold`).
     - Proves coexistence above threshold and couples directly to
       `Becoming.EvaluativeIndependence` (`coexistence_preserves_not_entails`): guardian-free
       self-generation dynamics never entail selecting wide cooperation over capture.

5. **3-Player Guarded-Commons Pairwise Anti-Collusion Coexistence (`GuardedCommons3Spec`):**
   - Exhibits proper-coalition (`k = 2 < n = 3`) self-generating coexistence: BOTH wide
     cooperation `(1, 1, 1)` and capture `(0, 0, 0)` belong to `SelfGenSet G3 2` above the exact
     same `(1 - δ) * g ≤ δ * (1 - γ)` threshold, with extracted 2-coalition-strong PPE strategies.

What is not shown (`Rule 2`): mixed/correlated stage strategies, multi-period coordinated
coalitional deviations (renegotiation-proofness / coalition-proof equilibrium beyond one-period
`k`-strong IC), private monitoring, or empirical estimation of `δ`, `γ`, `g`, `l`.
-/

namespace ConstructiveSynthesis.APS

open scoped BigOperators
open Classical

/-! ## Part 1: Repeated Public-Monitoring Game & Invariant Box -/

/-- Invariant hypercube `[-M, M]^n` of bounded discounted return vectors. -/
abbrev BoxVec (n : ℕ) (M : ℝ) : Type :=
  { v : Fin n → ℝ // ∀ i : Fin n, |v i| ≤ M }

/-- Finite repeated game with imperfect public monitoring and uniform stage bound `bound`. -/
structure PublicGame (n : ℕ) (A : Fin n → Type) (Y : Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y] where
  /-- Discount factor `δ ∈ (0, 1)`. -/
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  /-- Uniform stage return bound `bound ≥ 0`, defining the invariant box `[-bound, bound]^n`. -/
  bound : ℝ
  hbound : 0 ≤ bound
  /-- Stage return `stageReturn i a` for player `i` under action profile `a`. -/
  stageReturn : Fin n → (∀ i, A i) → ℝ
  hstageBound : ∀ i a, |stageReturn i a| ≤ bound
  /-- Public signal distribution induced by action profile `a`. -/
  sigDist : (∀ i, A i) → ObservationalFidelity.FinDist Y

/-- Continuation-evaluated discounted return for player `i` under action profile `a` and
    continuation map `w : Y → BoxVec n G.bound`, evaluated under `a`'s own signal law. -/
noncomputable def evalReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) : ℝ :=
  (1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i

/-- Every continuation-evaluated return vector remains inside the invariant box `[-bound, bound]^n`. -/
theorem abs_evalReturn_le {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) :
    |evalReturn G a w i| ≤ G.bound := by
  unfold evalReturn
  have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
  have hδ0 : 0 ≤ G.δ := le_of_lt G.hδ0
  have hsum : |∑ y : Y, (G.sigDist a).w y * (w y).1 i| ≤ G.bound := by
    calc |∑ y : Y, (G.sigDist a).w y * (w y).1 i|
        ≤ ∑ y : Y, |(G.sigDist a).w y * (w y).1 i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, (G.sigDist a).w y * |(w y).1 i| := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_of_nonneg ((G.sigDist a).nonneg y)]
      _ ≤ ∑ y : Y, (G.sigDist a).w y * G.bound :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left ((w y).2 i) ((G.sigDist a).nonneg y)
      _ = (∑ y : Y, (G.sigDist a).w y) * G.bound := (Finset.sum_mul _ _ _).symm
      _ = G.bound := by rw [(G.sigDist a).sum_eq_one, one_mul]
  calc |(1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i|
      ≤ |(1 - G.δ) * G.stageReturn i a| + |G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i| :=
        abs_add_le _ _
    _ = (1 - G.δ) * |G.stageReturn i a| + G.δ * |∑ y : Y, (G.sigDist a).w y * (w y).1 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1δ, abs_of_nonneg hδ0]
    _ ≤ (1 - G.δ) * G.bound + G.δ * G.bound :=
        add_le_add (mul_le_mul_of_nonneg_left (G.hstageBound i a) h1δ)
          (mul_le_mul_of_nonneg_left hsum hδ0)
    _ = G.bound := by ring

/-- Packaged `BoxVec` return produced by `(a, w)`. -/
noncomputable def evalReturnBox {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : BoxVec n G.bound :=
  ⟨fun i => evalReturn G a w i, abs_evalReturn_le G a w⟩

/-- Unilateral one-period incentive compatibility: no single player `i` can strictly improve
    by switching to any alternative action `a' : A i`, evaluated under `Function.update a i a'`'s
    own public signal distribution. -/
def UnilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (i : Fin n) (a' : A i),
    evalReturn G (Function.update a i a') w i ≤ evalReturn G a w i

/-- One-period `k`-strong coalition incentive compatibility: no nonempty coalition `C` with
    `1 ≤ C.card ≤ k` can deviate to an action profile `a'` agreeing with `a` outside `C` such
    that every member of `C` strictly improves under `a'`'s own public signal distribution. -/
def CoalitionStrongIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (C : Finset (Fin n)), 1 ≤ C.card → C.card ≤ k →
    ∀ (a' : ∀ i, A i), (∀ j, j ∉ C → a' j = a j) →
      ¬ (∀ i ∈ C, evalReturn G a w i < evalReturn G a' w i)

/-- Coalition IC is anti-monotone in the maximum coalition size `k`. -/
theorem coalitionStrongIC_of_le {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    {G : PublicGame n A Y} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {a : ∀ i, A i} {w : Y → BoxVec n G.bound}
    (h : CoalitionStrongIC G k₂ a w) : CoalitionStrongIC G k₁ a w :=
  fun C h1 hle => h C h1 (le_trans hle hk)

/-- At coalition size `k = 1`, one-period `1`-strong coalition IC coincides with `UnilateralIC`. -/
theorem coalitionStrongIC_one_iff_unilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) :
    CoalitionStrongIC G 1 a w ↔ UnilateralIC G a w := by
  constructor
  · intro hC i a'
    by_contra hlt
    replace hlt : evalReturn G a w i < evalReturn G (Function.update a i a') w i :=
      lt_of_not_ge hlt
    have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    refine hC {i} (le_of_eq hcard.symm) (le_of_eq hcard) (Function.update a i a') ?_ ?_
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact Function.update_of_ne hne a' a
    · intro j hj
      have hji : j = i := by simpa using hj
      subst hji
      exact hlt
  · intro hU C h1 hle a' hagree hstrict
    have hcard : C.card = 1 := le_antisymm hle h1
    rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    have ha' : a' = Function.update a i (a' i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hagree j (by simpa using hji)
    have hlt : evalReturn G a w i < evalReturn G (Function.update a i (a' i)) w i := by
      rw [← ha']
      exact hstrict i (Finset.mem_singleton_self i)
    exact not_lt_of_ge (hU i (a' i)) hlt

/-- Any `k`-strong coalition IC with `1 ≤ k` implies unilateral IC. -/
theorem unilateralIC_of_coalitionStrongIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    {G : PublicGame n A Y} {k : ℕ} (hk : 1 ≤ k)
    {a : ∀ i, A i} {w : Y → BoxVec n G.bound}
    (h : CoalitionStrongIC G k a w) : UnilateralIC G a w :=
  (coalitionStrongIC_one_iff_unilateralIC G a w).mp (coalitionStrongIC_of_le hk h)

/-! ## Part 2: APS Self-Generation Operator & Knaster–Tarski Fixed Point -/

/-- Abreu–Pearce–Stacchetti (1990) decomposability operator `B_k(W)` on subsets of the
    invariant box `BoxVec n G.bound`. -/
def apsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) (W : Set (BoxVec n G.bound)) : Set (BoxVec n G.bound) :=
  { v | ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, w y ∈ W) ∧
      (∀ i, v.1 i = evalReturn G α w i) ∧
      UnilateralIC G α w ∧
      (1 ≤ k → CoalitionStrongIC G k α w) }

/-- Monotonicity of the APS operator `W₁ ⊆ W₂ → B_k(W₁) ⊆ B_k(W₂)`. -/
theorem apsOp_mono {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) : Monotone (apsOp G k) := by
  intro W₁ W₂ hsub v ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, fun y => hsub (hw y), heq, hU, hC⟩

/-- Bundled monotone order homomorphism on the complete lattice `Set (BoxVec n G.bound)`. -/
def apsOrderHom {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) :
    Set (BoxVec n G.bound) →o Set (BoxVec n G.bound) where
  toFun := apsOp G k
  monotone' := apsOp_mono G k

/-- Greatest self-generating value set `E_k(G) := gfp(B_k)` via Knaster–Tarski (`OrderHom.gfp`). -/
def SelfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) : Set (BoxVec n G.bound) :=
  OrderHom.gfp (apsOrderHom G k)

/-- Fixed-point equation `SelfGenSet G k = apsOp G k (SelfGenSet G k)`. -/
theorem selfGenSet_eq_apsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) :
    SelfGenSet G k = apsOp G k (SelfGenSet G k) :=
  (apsOrderHom G k).map_gfp.symm

/-- **APS Self-Generation Inclusion:** every postfixed (self-generating) set `W ⊆ B_k(W)` is
    contained in the greatest self-generating set `SelfGenSet G k`. -/
theorem aps_self_generation_subset {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) : W ⊆ SelfGenSet G k :=
  (apsOrderHom G k).le_gfp hW

/-- `SelfGenSet G k` is the greatest postfixed point of `apsOp G k`. -/
theorem selfGenSet_isGreatest_postfixed {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) :
    IsGreatest { W : Set (BoxVec n G.bound) | W ⊆ apsOp G k W } (SelfGenSet G k) :=
  (apsOrderHom G k).isGreatest_gfp_le

/-- `SelfGenSet G k` is the greatest fixed point of `apsOp G k`. -/
theorem selfGenSet_isGreatest_fixed {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) :
    IsGreatest (Function.fixedPoints (apsOp G k)) (SelfGenSet G k) :=
  (apsOrderHom G k).isGreatest_gfp

/-- Increasing the protected coalition size shrinks `apsOp G k W`. -/
theorem apsOp_anti_coalition {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (W : Set (BoxVec n G.bound)) :
    apsOp G k₂ W ⊆ apsOp G k₁ W := by
  intro v ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, hw, heq, hU, fun _ => coalitionStrongIC_of_le hk (hC (le_trans hk1 hk))⟩

/-- Increasing the protected coalition size shrinks `SelfGenSet G k`. -/
theorem selfGenSet_anti_coalition {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    SelfGenSet G k₂ ⊆ SelfGenSet G k₁ := by
  refine aps_self_generation_subset G k₁ ?_
  calc SelfGenSet G k₂
      = apsOp G k₂ (SelfGenSet G k₂) := selfGenSet_eq_apsOp G k₂
    _ ⊆ apsOp G k₁ (SelfGenSet G k₂) := apsOp_anti_coalition G hk1 hk (SelfGenSet G k₂)

/-- Every static pure Nash equilibrium stage return vector belongs to `SelfGenSet G 1`. -/
theorem static_nash_in_selfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (α : ∀ i, A i)
    (hnash : ∀ i a', G.stageReturn i (Function.update α i a') ≤ G.stageReturn i α) :
    (⟨fun i => G.stageReturn i α, fun i => G.hstageBound i α⟩ : BoxVec n G.bound) ∈
      SelfGenSet G 1 := by
  let v : BoxVec n G.bound := ⟨fun i => G.stageReturn i α, fun i => G.hstageBound i α⟩
  have hW : ({v} : Set (BoxVec n G.bound)) ⊆ apsOp G 1 {v} := by
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    have heval : ∀ a i, evalReturn G a (fun _ => v) i =
        (1 - G.δ) * G.stageReturn i a + G.δ * G.stageReturn i α := by
      intro a i
      unfold evalReturn
      rw [← Finset.sum_mul, (G.sigDist a).sum_eq_one, one_mul]
    have hU : UnilateralIC G α (fun _ => v) := by
      intro i a'
      rw [heval (Function.update α i a') i, heval α i]
      have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
      linarith [mul_le_mul_of_nonneg_left (hnash i a') h1δ]
    refine ⟨α, fun _ => v, fun _ => Set.mem_singleton v, fun i => ?_, hU,
      fun _ => (coalitionStrongIC_one_iff_unilateralIC G α (fun _ => v)).mpr hU⟩
    rw [heval α i]
    ring
  exact aps_self_generation_subset G 1 hW (Set.mem_singleton v)

/-! ## Part 3: Genuine Repeated-Game PPE Strategy Extraction & Exact Equivalence -/

/-- A public strategy profile assigns an action profile to every finite public signal history. -/
abbrev PublicStrategy {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (_G : PublicGame n A Y) : Type :=
  List Y → (∀ i, A i)

/-- Discounted `T`-horizon expected return from public history `h` under public strategy `σ`. -/
noncomputable def horizonReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G)
    (h : List Y) (T : ℕ) (i : Fin n) : ℝ :=
  Nat.rec (motive := fun _ => List Y → Fin n → ℝ)
    (fun _ _ => 0)
    (fun _ rec h' i' =>
      (1 - G.δ) * G.stageReturn i' (σ h') +
        G.δ * ∑ y : Y, (G.sigDist (σ h')).w y * rec (h' ++ [y]) i')
    T h i

theorem horizonReturn_zero {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (h : List Y) (i : Fin n) :
    horizonReturn G σ h 0 i = 0 := rfl

theorem horizonReturn_succ {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (h : List Y) (T : ℕ) (i : Fin n) :
    horizonReturn G σ h (T + 1) i =
      (1 - G.δ) * G.stageReturn i (σ h) +
        G.δ * ∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i := rfl

/-- Every finite-horizon expected return stays inside `[-bound, bound]`. -/
theorem abs_horizonReturn_le {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) :
    ∀ (T : ℕ) (h : List Y) (i : Fin n), |horizonReturn G σ h T i| ≤ G.bound
  | 0, _, _ => by
      rw [horizonReturn_zero, abs_zero]
      exact G.hbound
  | T + 1, h, i => by
      rw [horizonReturn_succ]
      have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
      have hδ0 : 0 ≤ G.δ := le_of_lt G.hδ0
      have hsum : |∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i| ≤
          G.bound := by
        calc |∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i|
            ≤ ∑ y : Y, |(G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : Y, (G.sigDist (σ h)).w y * |horizonReturn G σ (h ++ [y]) T i| := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [abs_mul, abs_of_nonneg ((G.sigDist (σ h)).nonneg y)]
          _ ≤ ∑ y : Y, (G.sigDist (σ h)).w y * G.bound :=
                Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (abs_horizonReturn_le G σ T (h ++ [y]) i)
                    ((G.sigDist (σ h)).nonneg y)
          _ = (∑ y : Y, (G.sigDist (σ h)).w y) * G.bound := (Finset.sum_mul _ _ _).symm
          _ = G.bound := by rw [(G.sigDist (σ h)).sum_eq_one, one_mul]
      calc |(1 - G.δ) * G.stageReturn i (σ h) +
              G.δ * ∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i|
          ≤ |(1 - G.δ) * G.stageReturn i (σ h)| +
              |G.δ * ∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i| :=
            abs_add_le _ _
        _ = (1 - G.δ) * |G.stageReturn i (σ h)| +
              G.δ * |∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1δ, abs_of_nonneg hδ0]
        _ ≤ (1 - G.δ) * G.bound + G.δ * G.bound :=
            add_le_add (mul_le_mul_of_nonneg_left (G.hstageBound i (σ h)) h1δ)
              (mul_le_mul_of_nonneg_left hsum hδ0)
        _ = G.bound := by ring

/-- Infinite-horizon discounted return `v` from public history `h` under strategy `σ`. -/
def InfiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (h : List Y) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, Filter.Tendsto (fun T => horizonReturn G σ h T i) Filter.atTop (nhds (v i))

/-- Genuine Public Perfect Equilibrium (PPE) `(σ, V)`: `V h` is the infinite-horizon discounted
    expected return of `σ` from EVERY public history `h` (on- and off-path), and `σ h` satisfies
    unilateral incentive compatibility with continuation map `y ↦ V (h ++ [y])` after EVERY `h`. -/
def IsPublicPerfectEq {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) : Prop :=
  (∀ h, InfiniteReturn G σ h (V h).1) ∧
  (∀ h, UnilateralIC G (σ h) (fun y => V (h ++ [y])))

/-- One-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)`: a PPE additionally
    obeying one-period `k`-strong coalition IC after every public history `h`. -/
def IsOnePeriodCoalitionPPE {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) (σ : PublicStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  IsPublicPerfectEq G σ V ∧
  (∀ h, 1 ≤ k → CoalitionStrongIC G k (σ h) (fun y => V (h ++ [y])))

/-- At `k = 1`, `IsOnePeriodCoalitionPPE G 1` coincides with `IsPublicPerfectEq G`. -/
theorem isOnePeriodCoalitionPPE_one_iff {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) :
    IsOnePeriodCoalitionPPE G 1 σ V ↔ IsPublicPerfectEq G σ V := by
  constructor
  · exact And.left
  · intro hPPE
    exact ⟨hPPE, fun h _ => (coalitionStrongIC_one_iff_unilateralIC G _ _).mpr (hPPE.2 h)⟩

/-- **Exact Geometric Tail Bound:** whenever `V` satisfies the one-step Bellman decomposition
    along `σ` at every public history `h`, the `T`-horizon truncation error is at most
    `G.bound * G.δ ^ T`. -/
theorem abs_horizonReturn_sub_le_of_bellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = evalReturn G (σ h) (fun y => V (h ++ [y])) i) :
    ∀ (T : ℕ) (h : List Y) (i : Fin n),
      |horizonReturn G σ h T i - (V h).1 i| ≤ G.bound * G.δ ^ T
  | 0, h, i => by
      rw [horizonReturn_zero, zero_sub, abs_neg, pow_zero, mul_one]
      exact (V h).2 i
  | T + 1, h, i => by
      have hdiff :
          horizonReturn G σ h (T + 1) i - (V h).1 i =
            G.δ * ∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
        rw [hBell h i, horizonReturn_succ]
        unfold evalReturn
        dsimp only
        have hsub :
            (∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i) -
              (∑ y : Y, (G.sigDist (σ h)).w y * (V (h ++ [y])).1 i) =
              ∑ y : Y, (G.sigDist (σ h)).w y *
                (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
        rw [← hsub]
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
      have hsum :
          |∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| ≤
            G.bound * G.δ ^ T := by
        calc |∑ y : Y, (G.sigDist (σ h)).w y *
                (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
            ≤ ∑ y : Y, |(G.sigDist (σ h)).w y *
                (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : Y, (G.sigDist (σ h)).w y *
                |horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i| := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [abs_mul, abs_of_nonneg ((G.sigDist (σ h)).nonneg y)]
          _ ≤ ∑ y : Y, (G.sigDist (σ h)).w y * (G.bound * G.δ ^ T) :=
                Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left
                    (abs_horizonReturn_sub_le_of_bellman G σ V hBell T (h ++ [y]) i)
                    ((G.sigDist (σ h)).nonneg y)
          _ = (∑ y : Y, (G.sigDist (σ h)).w y) * (G.bound * G.δ ^ T) :=
                (Finset.sum_mul _ _ _).symm
          _ = G.bound * G.δ ^ T := by rw [(G.sigDist (σ h)).sum_eq_one, one_mul]
      calc G.δ * |∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
          ≤ G.δ * (G.bound * G.δ ^ T) := mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
        _ = G.bound * G.δ ^ (T + 1) := by rw [pow_succ]; ring

/-- Any Bellman-consistent value map `V` equals the infinite-horizon return of `σ` at every history. -/
theorem infiniteReturn_of_bellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = evalReturn G (σ h) (fun y => V (h ++ [y])) i)
    (h : List Y) : InfiniteReturn G σ h (V h).1 := by
  intro i
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => G.bound * G.δ ^ T) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul G.bound
  have hlo : Filter.Tendsto (fun T : ℕ => (V h).1 i - G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub htail
  have hhi : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [add_zero] using tendsto_const_nhds.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro T
    have hb := abs_sub_le_iff.mp (abs_horizonReturn_sub_le_of_bellman G σ V hBell T h i)
    linarith [hb.2]
  · intro T
    have hb := abs_sub_le_iff.mp (abs_horizonReturn_sub_le_of_bellman G σ V hBell T h i)
    linarith [hb.1]

/-- Conversely, infinite-horizon returns satisfy the one-step Bellman identity at every history. -/
theorem bellman_of_infiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hInf : ∀ h, InfiniteReturn G σ h (V h).1) (h : List Y) (i : Fin n) :
    (V h).1 i = evalReturn G (σ h) (fun y => V (h ++ [y])) i := by
  have hL : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds ((V h).1 i)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (hInf h i)
  have hR : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds (evalReturn G (σ h) (fun y => V (h ++ [y])) i)) := by
    simp_rw [horizonReturn_succ]
    unfold evalReturn
    refine tendsto_const_nhds.add ?_
    refine Filter.Tendsto.const_mul G.δ ?_
    refine tendsto_finsetSum Finset.univ fun y _ => ?_
    exact (hInf (h ++ [y]) i).const_mul ((G.sigDist (σ h)).w y)
  exact tendsto_nhds_unique hL hR

/-- Finite-horizon bound for any arbitrary history-dependent unilateral deviation `σ'` of player `i`
    against a Public Perfect Equilibrium `(σ, V)`. -/
theorem horizonReturn_le_of_unilateral_dev {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPPE : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j) :
    ∀ (T : ℕ) (h : List Y),
      horizonReturn G σ' h T i ≤ (V h).1 i + G.bound * G.δ ^ T
  | 0, h => by
      rw [horizonReturn_zero, pow_zero, mul_one]
      have hneg := (abs_le.mp ((V h).2 i)).1
      linarith
  | T + 1, h => by
      rw [horizonReturn_succ]
      have hupd : σ' h = Function.update (σ h) i (σ' h i) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hdev h j hji
      have hsum :
          ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
            (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
        calc ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i
            ≤ ∑ y : Y, (G.sigDist (σ' h)).w y * ((V (h ++ [y])).1 i + G.bound * G.δ ^ T) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left
                  (horizonReturn_le_of_unilateral_dev G σ σ' V hPPE i hdev T (h ++ [y]))
                  ((G.sigDist (σ' h)).nonneg y)
          _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) +
                (∑ y : Y, (G.sigDist (σ' h)).w y) * (G.bound * G.δ ^ T) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
              rw [(G.sigDist (σ' h)).sum_eq_one, one_mul]
      have hIC : evalReturn G (σ' h) (fun y => V (h ++ [y])) i ≤ (V h).1 i := by
        rw [bellman_of_infiniteReturn G σ V hPPE.1 h i, hupd]
        exact hPPE.2 h i (σ' h i)
      have hmul :
          G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
            G.δ * ((∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
      have hev : evalReturn G (σ' h) (fun y => V (h ++ [y])) i =
          (1 - G.δ) * G.stageReturn i (σ' h) +
            G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i := rfl
      have hpow : G.δ * (G.bound * G.δ ^ T) = G.bound * G.δ ^ (T + 1) := by
        rw [pow_succ]; ring
      linarith

/-- **One-Shot Deviation Principle:** in any Public Perfect Equilibrium `(σ, V)`, NO arbitrary
    multi-period history-dependent unilateral deviation `σ'` of any player `i` can achieve a
    strictly higher infinite-horizon return from ANY public history `h`. -/
theorem one_shot_deviation_principle {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPPE : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j)
    (h : List Y) (v' : Fin n → ℝ) (hInf' : InfiniteReturn G σ' h v') :
    v' i ≤ (V h).1 i := by
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul G.bound)
  exact le_of_tendsto_of_tendsto' (hInf' i) htail
    (fun T => horizonReturn_le_of_unilateral_dev G σ σ' V hPPE i hdev T h)

/-- **APS Self-Generation Strategy Extraction (General `k`):** for ANY postfixed set
    `W ⊆ apsOp G k W` and ANY `v₀ ∈ W`, there exists a repeated-game public strategy profile `σ`
    and continuation value map `V : List Y → BoxVec n G.bound` with `V [] = v₀`, `∀ h, V h ∈ W`,
    and `IsOnePeriodCoalitionPPE G k σ V`. -/
theorem aps_self_generation_extracts_coalition_ppe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) {v₀ : BoxVec n G.bound} (hv₀ : v₀ ∈ W) :
    ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
      V [] = v₀ ∧ (∀ h, V h ∈ W) ∧ IsOnePeriodCoalitionPPE G k σ V := by
  let S := { v : BoxVec n G.bound // v ∈ W }
  let actOf : S → (∀ i, A i) := fun x => Classical.choose (hW x.2)
  let contOf : S → (Y → BoxVec n G.bound) :=
    fun x => Classical.choose (Classical.choose_spec (hW x.2))
  have hSpec : ∀ x : S,
      (∀ y, contOf x y ∈ W) ∧
      (∀ i, x.1.1 i = evalReturn G (actOf x) (contOf x) i) ∧
      UnilateralIC G (actOf x) (contOf x) ∧
      (1 ≤ k → CoalitionStrongIC G k (actOf x) (contOf x)) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hW x.2))
  let stepState : S → Y → S := fun x y => ⟨contOf x y, (hSpec x).1 y⟩
  let stateAt : List Y → S := fun h => h.foldl stepState ⟨v₀, hv₀⟩
  let σ : PublicStrategy G := fun h => actOf (stateAt h)
  let V : List Y → BoxVec n G.bound := fun h => (stateAt h).1
  have hStep : ∀ h y, V (h ++ [y]) = contOf (stateAt h) y := by
    intro h y
    show ((h ++ [y]).foldl stepState ⟨v₀, hv₀⟩).1 = contOf (stateAt h) y
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hBell : ∀ h i, (V h).1 i = evalReturn G (σ h) (fun y => V (h ++ [y])) i := by
    intro h i
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.1 i
  refine ⟨σ, V, rfl, fun h => (stateAt h).2, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact infiniteReturn_of_bellman G σ V hBell h
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.1
  · intro h hk
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.2 hk

/-- **Flagship APS Self-Generation Extraction Theorem:** every postfixed set `W ⊆ apsOp G 1 W`
    extracts a genuine repeated-game Public Perfect Equilibrium `(σ, V)` from any `v₀ ∈ W` with
    `V [] = v₀` and `∀ h, V h ∈ W`. -/
theorem aps_self_generation_extracts_ppe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G 1 W) {v₀ : BoxVec n G.bound} (hv₀ : v₀ ∈ W) :
    ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
      V [] = v₀ ∧ (∀ h, V h ∈ W) ∧ IsPublicPerfectEq G σ V := by
  rcases aps_self_generation_extracts_coalition_ppe G 1 hW hv₀ with ⟨σ, V, h0, hmem, hCPPE⟩
  exact ⟨σ, V, h0, hmem, hCPPE.1⟩

/-- Converse (general `k`): the image `{ V h | h : List Y }` of any one-period `k`-strong PPE
    is self-generating, hence `V [] ∈ SelfGenSet G k`. -/
theorem coalition_ppe_values_self_generating {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hCPPE : IsOnePeriodCoalitionPPE G k σ V) :
    let W : Set (BoxVec n G.bound) := { u | ∃ h : List Y, V h = u }
    W ⊆ apsOp G k W ∧ V [] ∈ SelfGenSet G k := by
  intro W
  have hW : W ⊆ apsOp G k W := by
    intro u ⟨h, hu⟩
    subst hu
    refine ⟨σ h, fun y => V (h ++ [y]), fun y => ⟨h ++ [y], rfl⟩, ?_, hCPPE.1.2 h, hCPPE.2 h⟩
    exact fun i => bellman_of_infiniteReturn G σ V hCPPE.1.1 h i
  exact ⟨hW, aps_self_generation_subset G k hW ⟨[], rfl⟩⟩

/-- Converse (unilateral PPE): the continuation values of any `IsPublicPerfectEq G σ V` form a
    self-generating set, hence `V [] ∈ SelfGenSet G 1`. -/
theorem ppe_values_self_generating {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPPE : IsPublicPerfectEq G σ V) :
    let W : Set (BoxVec n G.bound) := { u | ∃ h : List Y, V h = u }
    W ⊆ apsOp G 1 W ∧ V [] ∈ SelfGenSet G 1 :=
  coalition_ppe_values_self_generating G 1 σ V
    ((isOnePeriodCoalitionPPE_one_iff G σ V).mpr hPPE)

/-- **Exact APS Characterization (General `k`):** `v₀ ∈ SelfGenSet G k` iff `v₀` is realized as
    the initial value of a one-period `k`-strong coalition PPE `(σ, V)`. -/
theorem mem_selfGenSet_iff_coalition_ppe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G k ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsOnePeriodCoalitionPPE G k σ V := by
  constructor
  · intro hv₀
    have hW : SelfGenSet G k ⊆ apsOp G k (SelfGenSet G k) := (selfGenSet_eq_apsOp G k).subset
    rcases aps_self_generation_extracts_coalition_ppe G k hW hv₀ with ⟨σ, V, h0, _, hCPPE⟩
    exact ⟨σ, V, h0, hCPPE⟩
  · rintro ⟨σ, V, h0, hCPPE⟩
    rw [← h0]
    exact (coalition_ppe_values_self_generating G k σ V hCPPE).2

/-- **Exact APS Characterization (Unilateral PPE):** `v₀ ∈ SelfGenSet G 1` iff `v₀` is the
    initial value of a genuine repeated-game Public Perfect Equilibrium `(σ, V)`. -/
theorem mem_selfGenSet_iff_ppe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G 1 ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsPublicPerfectEq G σ V := by
  rw [mem_selfGenSet_iff_coalition_ppe G 1 v₀]
  constructor
  · rintro ⟨σ, V, h0, hCPPE⟩
    exact ⟨σ, V, h0, hCPPE.1⟩
  · rintro ⟨σ, V, h0, hPPE⟩
    exact ⟨σ, V, h0, (isOnePeriodCoalitionPPE_one_iff G σ V).mpr hPPE⟩

/-! ## Part 4: Explicit 2-Player Guarded-Commons `(δ, γ)` Phase Transition & Coexistence -/

/-- Bernoulli distribution on `Bool`: probability `p` on `true` (`good`), `1 - p` on `false` (`bad`). -/
noncomputable def boolDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ObservationalFidelity.FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by
    cases b
    · dsimp; linarith
    · dsimp; exact hp0
  sum_eq_one := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

theorem sum_boolDist_mul (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∑ y : Bool, (boolDist p hp0 hp1).w y * f y = p * f true + (1 - p) * f false := by
  rw [Fintype.sum_bool]
  rfl

/-- Construct a 2-player action profile from `(a0, a1)`. -/
def pairAct (a0 a1 : Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then a0 else a1

theorem eq_pairAct (a : Fin 2 → Bool) : a = pairAct (a 0) (a 1) := by
  funext i
  fin_cases i <;> rfl

theorem update_pairAct_zero (a0 a1 a0' : Bool) :
    Function.update (pairAct a0 a1) 0 a0' = pairAct a0' a1 := by
  funext i
  fin_cases i <;> simp [pairAct]

theorem update_pairAct_one (a0 a1 a1' : Bool) :
    Function.update (pairAct a0 a1) 1 a1' = pairAct a0 a1' := by
  funext i
  fin_cases i <;> simp [pairAct]

/-- Parameter bundle for the 2-player Guarded-Commons repeated game with correlated monitoring
    noise `γ ∈ [0, 1)`, temptation gain `g > 0`, and sucker loss `l ≥ g` (so mutual cooperation
    strictly maximizes total stage return `2 > 1 + g - l`). -/
structure GuardedCommons2Spec where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1
  g : ℝ
  hg : 0 < g
  l : ℝ
  hgl : g ≤ l

/-- Stage return of the 2-player Guarded-Commons game:
    `(C, C) ↦ (1, 1)`, `(D, C) ↦ (1 + g, -l)`, `(C, D) ↦ (-l, 1 + g)`, `(D, D) ↦ (0, 0)`. -/
def gc2StageReturn (P : GuardedCommons2Spec) (i : Fin 2) (a : Fin 2 → Bool) : ℝ :=
  match a i, a (1 - i) with
  | true, true => 1
  | false, true => 1 + P.g
  | true, false => -P.l
  | false, false => 0

/-- Correlated monitoring channel: `(C, C)` emits `good` with probability `1`; any defection emits
    `good` with noise probability `γ` and `bad` with detection probability `1 - γ`. -/
noncomputable def gc2SigDist (P : GuardedCommons2Spec) (a : Fin 2 → Bool) :
    ObservationalFidelity.FinDist Bool :=
  if a 0 = true ∧ a 1 = true then
    boolDist 1 (by norm_num) (by norm_num)
  else
    boolDist P.γ P.hγ0 (le_of_lt P.hγ1)

/-- Explicit `PublicGame` instance for the 2-player Guarded-Commons game, with invariant box bound
    `1 + g + l`. -/
noncomputable def gc2Game (P : GuardedCommons2Spec) : PublicGame 2 (fun _ => Bool) Bool where
  δ := P.δ
  hδ0 := P.hδ0
  hδ1 := P.hδ1
  bound := 1 + P.g + P.l
  hbound := by linarith [P.hg, P.hgl]
  stageReturn := gc2StageReturn P
  hstageBound := by
    intro i a
    unfold gc2StageReturn
    cases a i <;> cases a (1 - i) <;> rw [abs_le] <;> constructor <;> linarith [P.hg, P.hgl]
  sigDist := gc2SigDist P

/-- Wide-cooperation value vector `(1, 1)` inside the invariant box of `gc2Game P`. -/
def gc2CoopVec (P : GuardedCommons2Spec) : BoxVec 2 (gc2Game P).bound :=
  ⟨fun _ => 1, fun _ => by
    change |(1 : ℝ)| ≤ 1 + P.g + P.l
    rw [abs_of_nonneg (by norm_num)]
    linarith [P.hg, P.hgl]⟩

/-- Capture / always-defect value vector `(0, 0)` inside the invariant box of `gc2Game P`. -/
def gc2DefectVec (P : GuardedCommons2Spec) : BoxVec 2 (gc2Game P).bound :=
  ⟨fun _ => 0, fun _ => by
    change |(0 : ℝ)| ≤ 1 + P.g + P.l
    rw [abs_zero]
    linarith [P.hg, P.hgl]⟩

/-- Exact critical discount threshold `δ_crit(g, γ) := g / (g + 1 - γ)` separating collapse from
    guardian-free cooperation. At perfect monitoring `γ = 0`, this equals `g / (1 + g)`. -/
noncomputable def gc2DeltaCrit (g γ : ℝ) : ℝ :=
  g / (g + 1 - γ)

/-- Exact critical monitoring-noise ceiling `γ_crit(δ, g) := 1 - g * (1 - δ) / δ`. -/
noncomputable def gc2NoiseCrit (δ g : ℝ) : ℝ :=
  1 - g * (1 - δ) / δ

theorem gc2_deltaCrit_zero_noise (g : ℝ) : gc2DeltaCrit g 0 = g / (1 + g) := by
  unfold gc2DeltaCrit
  ring

theorem gc2_threshold_iff_deltaCrit (P : GuardedCommons2Spec) :
    (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) ↔ gc2DeltaCrit P.g P.γ ≤ P.δ := by
  unfold gc2DeltaCrit
  have hden : 0 < P.g + 1 - P.γ := by linarith [P.hg, P.hγ1]
  rw [div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem gc2_threshold_iff_noiseCrit (P : GuardedCommons2Spec) :
    (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) ↔ P.γ ≤ gc2NoiseCrit P.δ P.g := by
  unfold gc2NoiseCrit
  have hδ0 : 0 < P.δ := P.hδ0
  constructor
  · intro h
    have hdiv : P.g * (1 - P.δ) / P.δ ≤ 1 - P.γ := by
      rw [div_le_iff₀ hδ0]
      linarith
    linarith
  · intro h
    have hdiv : P.g * (1 - P.δ) / P.δ ≤ 1 - P.γ := by linarith
    have hmul : P.g * (1 - P.δ) ≤ (1 - P.γ) * P.δ := (div_le_iff₀ hδ0).mp hdiv
    linarith

/-- Total stage return in `gc2Game P` is at most `2` under every action profile. -/
theorem gc2_stageReturn_sum_le_two (P : GuardedCommons2Spec) (a : Fin 2 → Bool) :
    gc2StageReturn P 0 a + gc2StageReturn P 1 a ≤ 2 := by
  unfold gc2StageReturn
  have h01 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h01, h11]
  cases a 0 <;> cases a 1 <;> dsimp <;> linarith [P.hg, P.hgl]

/-- Any action profile other than mutual cooperation `(true, true)` yields total stage return `< 2`. -/
theorem gc2_stageReturn_sum_lt_two_of_ne_coop (P : GuardedCommons2Spec) (a : Fin 2 → Bool)
    (hne : a ≠ pairAct true true) :
    gc2StageReturn P 0 a + gc2StageReturn P 1 a < 2 := by
  unfold gc2StageReturn
  have h01 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h01, h11]
  cases ha0 : a 0 <;> cases ha1 : a 1
  · dsimp; norm_num
  · dsimp; linarith [P.hg, P.hgl]
  · dsimp; linarith [P.hg, P.hgl]
  · exfalso
    apply hne
    rw [eq_pairAct a, ha0, ha1]

/-- Playing `false` (defect) guarantees nonnegative stage return against any opponent action. -/
theorem gc2_stageReturn_defect_nonneg (P : GuardedCommons2Spec) (i : Fin 2) (a : Fin 2 → Bool)
    (hD : a i = false) : 0 ≤ gc2StageReturn P i a := by
  unfold gc2StageReturn
  rw [hD]
  cases a (1 - i) <;> dsimp <;> linarith [P.hg]

/-- **Endogenous Individual Rationality:** EVERY self-generating PPE value vector `v ∈ SelfGenSet G 1`
    satisfies `0 ≤ v.1 i` for both players (proved directly from the game via the One-Shot
    Deviation Principle against the always-defect deviation, with zero ad-hoc value bounds). -/
theorem gc2_selfGenSet_nonneg (P : GuardedCommons2Spec)
    {v : BoxVec 2 (gc2Game P).bound} (hv : v ∈ SelfGenSet (gc2Game P) 1) (i : Fin 2) :
    0 ≤ v.1 i := by
  rcases (mem_selfGenSet_iff_ppe (gc2Game P) v).mp hv with ⟨σ, V, h0, hPPE⟩
  let σ' : PublicStrategy (gc2Game P) := fun h => Function.update (σ h) i false
  have hdev : ∀ h j, j ≠ i → σ' h j = σ h j := by
    intro h j hne
    exact Function.update_of_ne hne false (σ h)
  have hnonneg : ∀ (T : ℕ) (h : List Bool), 0 ≤ horizonReturn (gc2Game P) σ' h T i := by
    intro T
    induction T with
    | zero =>
        intro h
        rw [horizonReturn_zero]
    | succ T ih =>
        intro h
        rw [horizonReturn_succ]
        have hstage : 0 ≤ (gc2Game P).stageReturn i (σ' h) :=
          gc2_stageReturn_defect_nonneg P i (σ' h) (by simp [σ'])
        have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hsum : 0 ≤ ∑ y : Bool, ((gc2Game P).sigDist (σ' h)).w y *
            horizonReturn (gc2Game P) σ' (h ++ [y]) T i :=
          Finset.sum_nonneg fun y _ =>
            mul_nonneg (((gc2Game P).sigDist (σ' h)).nonneg y) (ih (h ++ [y]))
        exact add_nonneg (mul_nonneg h1δ hstage) (mul_nonneg (le_of_lt P.hδ0) hsum)
  have hbound : ∀ T : ℕ, 0 ≤ (V []).1 i + (gc2Game P).bound * P.δ ^ T :=
    fun T => le_trans (hnonneg T [])
      (horizonReturn_le_of_unilateral_dev (gc2Game P) σ σ' V hPPE i hdev T [])
  have hpow : Filter.Tendsto (fun T : ℕ => P.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt P.hδ0) P.hδ1
  have hlim : Filter.Tendsto (fun T : ℕ => (V []).1 i + (gc2Game P).bound * P.δ ^ T)
      Filter.atTop (nhds ((V []).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul (gc2Game P).bound)
  rw [← h0]
  exact ge_of_tendsto' hlim hbound

/-- **Endogenous Efficiency Ceiling:** EVERY self-generating PPE value vector `v ∈ SelfGenSet G 1`
    satisfies `v.1 0 + v.1 1 ≤ 2` (proved directly from the game without ad-hoc bounds). -/
theorem gc2_selfGenSet_sum_le_two (P : GuardedCommons2Spec)
    {v : BoxVec 2 (gc2Game P).bound} (hv : v ∈ SelfGenSet (gc2Game P) 1) :
    v.1 0 + v.1 1 ≤ 2 := by
  rcases (mem_selfGenSet_iff_ppe (gc2Game P) v).mp hv with ⟨σ, V, h0, hPPE⟩
  have hfin : ∀ (T : ℕ) (h : List Bool),
      horizonReturn (gc2Game P) σ h T 0 + horizonReturn (gc2Game P) σ h T 1 ≤ 2 := by
    intro T
    induction T with
    | zero =>
        intro h
        rw [horizonReturn_zero, horizonReturn_zero]
        norm_num
    | succ T ih =>
        intro h
        rw [horizonReturn_succ, horizonReturn_succ]
        have hstage : (gc2Game P).stageReturn 0 (σ h) + (gc2Game P).stageReturn 1 (σ h) ≤ 2 :=
          gc2_stageReturn_sum_le_two P (σ h)
        have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hsum :
            (∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y *
                horizonReturn (gc2Game P) σ (h ++ [y]) T 0) +
              (∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y *
                horizonReturn (gc2Game P) σ (h ++ [y]) T 1) ≤ 2 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ y : Bool, (((gc2Game P).sigDist (σ h)).w y *
                  horizonReturn (gc2Game P) σ (h ++ [y]) T 0 +
                ((gc2Game P).sigDist (σ h)).w y *
                  horizonReturn (gc2Game P) σ (h ++ [y]) T 1)
              = ∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y *
                  (horizonReturn (gc2Game P) σ (h ++ [y]) T 0 +
                    horizonReturn (gc2Game P) σ (h ++ [y]) T 1) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  ring
            _ ≤ ∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y * 2 :=
                  Finset.sum_le_sum fun y _ =>
                    mul_le_mul_of_nonneg_left (ih (h ++ [y])) (((gc2Game P).sigDist (σ h)).nonneg y)
            _ = (∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y) * 2 := (Finset.sum_mul _ _ _).symm
            _ = 2 := by rw [((gc2Game P).sigDist (σ h)).sum_eq_one, one_mul]
        have hm1 : (1 - P.δ) * ((gc2Game P).stageReturn 0 (σ h) +
            (gc2Game P).stageReturn 1 (σ h)) ≤ (1 - P.δ) * 2 :=
          mul_le_mul_of_nonneg_left hstage h1δ
        have hm2 : P.δ * ((∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y *
            horizonReturn (gc2Game P) σ (h ++ [y]) T 0) +
            (∑ y : Bool, ((gc2Game P).sigDist (σ h)).w y *
            horizonReturn (gc2Game P) σ (h ++ [y]) T 1)) ≤ P.δ * 2 :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt P.hδ0)
        have hδeq : (gc2Game P).δ = P.δ := rfl
        rw [hδeq]
        linarith
  have hlim : Filter.Tendsto
      (fun T => horizonReturn (gc2Game P) σ [] T 0 + horizonReturn (gc2Game P) σ [] T 1)
      Filter.atTop (nhds ((V []).1 0 + (V []).1 1)) :=
    (hPPE.1 [] 0).add (hPPE.1 [] 1)
  rw [← h0]
  exact le_of_tendsto' hlim (fun T => hfin T [])

/-- **Result 1A (Unconditional Capture Persistence):** `(0, 0)` belongs to `SelfGenSet (gc2Game P) 1`
    for EVERY `δ ∈ (0, 1)` and EVERY monitoring noise `γ ∈ [0, 1)`. -/
theorem always_defect_in_selfGenSet (P : GuardedCommons2Spec) :
    gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 := by
  have hnash : ∀ i a',
      (gc2Game P).stageReturn i (Function.update (pairAct false false) i a') ≤
        (gc2Game P).stageReturn i (pairAct false false) := by
    intro i a'
    fin_cases i
    · change (gc2Game P).stageReturn 0 (Function.update (pairAct false false) 0 a') ≤
        (gc2Game P).stageReturn 0 (pairAct false false)
      rw [update_pairAct_zero]
      dsimp only [gc2Game]
      cases a'
      · simp [gc2StageReturn, pairAct]
      · simp [gc2StageReturn, pairAct]; linarith [P.hg, P.hgl]
    · change (gc2Game P).stageReturn 1 (Function.update (pairAct false false) 1 a') ≤
        (gc2Game P).stageReturn 1 (pairAct false false)
      rw [update_pairAct_one]
      dsimp only [gc2Game]
      cases a'
      · simp [gc2StageReturn, pairAct]
      · simp [gc2StageReturn, pairAct]; linarith [P.hg, P.hgl]
  have hmem := static_nash_in_selfGenSet (gc2Game P) (pairAct false false) hnash
  have heq : (⟨fun i => (gc2Game P).stageReturn i (pairAct false false),
      fun i => (gc2Game P).hstageBound i (pairAct false false)⟩ :
      BoxVec 2 (gc2Game P).bound) = gc2DefectVec P := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rwa [heq] at hmem

/-- **Result 1B (Honest Grand-Coalition Capture Escape):** `(0, 0)` NEVER belongs to
    `SelfGenSet (gc2Game P) 2`, because the grand coalition `{0, 1}` can always jointly deviate to
    `(C, C)` and strictly improve both players (`evalReturn (C, C) w i ≥ 1 - δ > 0`). -/
theorem always_defect_not_in_grand_coalition_selfGenSet (P : GuardedCommons2Spec) :
    gc2DefectVec P ∉ SelfGenSet (gc2Game P) 2 := by
  intro hmem
  have hsub : SelfGenSet (gc2Game P) 2 ⊆ SelfGenSet (gc2Game P) 1 :=
    selfGenSet_anti_coalition (gc2Game P) (by decide) (by decide)
  have haps : gc2DefectVec P ∈ apsOp (gc2Game P) 2 (SelfGenSet (gc2Game P) 2) := by
    rwa [← selfGenSet_eq_apsOp (gc2Game P) 2]
  rcases haps with ⟨α, w, hw, heq, _, hC⟩
  have hC2 := hC (by decide) Finset.univ (by decide) (by decide) (pairAct true true)
    (fun j hj => False.elim (hj (Finset.mem_univ j)))
  apply hC2
  intro i _
  have h0 : evalReturn (gc2Game P) α w i = 0 := (heq i).symm
  rw [h0]
  have hwpos : 0 ≤ (w true).1 i := gc2_selfGenSet_nonneg P (hsub (hw true)) i
  have hsig : (gc2Game P).sigDist (pairAct true true) =
      boolDist 1 (by norm_num) (by norm_num) := by
    dsimp only [gc2Game, gc2SigDist]
    exact if_pos ⟨rfl, rfl⟩
  have hstage : (gc2Game P).stageReturn i (pairAct true true) = 1 := by
    fin_cases i <;> rfl
  unfold evalReturn
  have hδeq : (gc2Game P).δ = P.δ := rfl
  rw [hsig, hstage, sum_boolDist_mul, hδeq]
  have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
  nlinarith [P.hδ0]

/-- **Result 2A (Exact Sufficiency Above Threshold + On-Path 2-Coalition IC):** whenever
    `(1 - δ) * g ≤ δ * (1 - γ)`, grim-trigger continuation `w true = (1, 1)`, `w false = (0, 0)`
    places `(1, 1)` into `apsOp (gc2Game P) 2 {(1, 1), (0, 0)}`, hence into `SelfGenSet (gc2Game P) 1`. -/
theorem coop_grim_trigger_coalition2_step (P : GuardedCommons2Spec)
    (hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)) :
    gc2CoopVec P ∈ apsOp (gc2Game P) 2 {gc2CoopVec P, gc2DefectVec P} := by
  let w : Bool → BoxVec 2 (gc2Game P).bound :=
    fun y => if y then gc2CoopVec P else gc2DefectVec P
  have hw : ∀ y, w y ∈ ({gc2CoopVec P, gc2DefectVec P} : Set (BoxVec 2 (gc2Game P).bound)) := by
    intro y
    cases y
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hEvalCoop : ∀ i : Fin 2, evalReturn (gc2Game P) (pairAct true true) w i = 1 := by
    intro i
    have hsig : (gc2Game P).sigDist (pairAct true true) =
        boolDist 1 (by norm_num) (by norm_num) := by
      dsimp only [gc2Game, gc2SigDist]
      exact if_pos ⟨rfl, rfl⟩
    have hstage : (gc2Game P).stageReturn i (pairAct true true) = 1 := by
      fin_cases i <;> rfl
    unfold evalReturn
    rw [hsig, hstage, sum_boolDist_mul]
    simp [w, gc2CoopVec, gc2DefectVec]
  have hU : UnilateralIC (gc2Game P) (pairAct true true) w := by
    intro i a'
    rw [hEvalCoop i]
    have hδeq : (gc2Game P).δ = P.δ := rfl
    fin_cases i
    · change evalReturn (gc2Game P) (Function.update (pairAct true true) 0 a') w 0 ≤ 1
      rw [update_pairAct_zero]
      cases a'
      · have hsig : (gc2Game P).sigDist (pairAct false true) =
            boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
          dsimp only [gc2Game, gc2SigDist]
          exact if_neg (by decide)
        have hstage : (gc2Game P).stageReturn 0 (pairAct false true) = 1 + P.g := rfl
        unfold evalReturn
        rw [hsig, hstage, sum_boolDist_mul, hδeq]
        simp only [w, ↓reduceIte, Bool.false_eq_true, gc2CoopVec, gc2DefectVec]
        linarith
      · rw [hEvalCoop 0]
    · change evalReturn (gc2Game P) (Function.update (pairAct true true) 1 a') w 1 ≤ 1
      rw [update_pairAct_one]
      cases a'
      · have hsig : (gc2Game P).sigDist (pairAct true false) =
            boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
          dsimp only [gc2Game, gc2SigDist]
          exact if_neg (by decide)
        have hstage : (gc2Game P).stageReturn 1 (pairAct true false) = 1 + P.g := rfl
        unfold evalReturn
        rw [hsig, hstage, sum_boolDist_mul, hδeq]
        simp only [w, ↓reduceIte, Bool.false_eq_true, gc2CoopVec, gc2DefectVec]
        linarith
      · rw [hEvalCoop 1]
  have hC2 : CoalitionStrongIC (gc2Game P) 2 (pairAct true true) w := by
    intro C h1 hle a' hagree hstrict
    by_cases hcard : C.card = 1
    · exact ((coalitionStrongIC_one_iff_unilateralIC (gc2Game P) (pairAct true true) w).mpr hU)
        C h1 (le_of_eq hcard) a' hagree hstrict
    · have hcard2 : C.card = 2 := by omega
      have hCuniv : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hcard2)
      subst hCuniv
      have hlt0 : 1 < evalReturn (gc2Game P) a' w 0 := by
        simpa [hEvalCoop 0] using hstrict 0 (Finset.mem_univ 0)
      have hlt1 : 1 < evalReturn (gc2Game P) a' w 1 := by
        simpa [hEvalCoop 1] using hstrict 1 (Finset.mem_univ 1)
      have hsumStage : (gc2Game P).stageReturn 0 a' + (gc2Game P).stageReturn 1 a' ≤ 2 :=
        gc2_stageReturn_sum_le_two P a'
      have hsumCont :
          (∑ y : Bool, ((gc2Game P).sigDist a').w y * (w y).1 0) +
            (∑ y : Bool, ((gc2Game P).sigDist a').w y * (w y).1 1) ≤ 2 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ y : Bool, (((gc2Game P).sigDist a').w y * (w y).1 0 +
                ((gc2Game P).sigDist a').w y * (w y).1 1)
            = ∑ y : Bool, ((gc2Game P).sigDist a').w y * ((w y).1 0 + (w y).1 1) := by
                refine Finset.sum_congr rfl fun y _ => ?_; ring
          _ ≤ ∑ y : Bool, ((gc2Game P).sigDist a').w y * 2 := by
                refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
                  (((gc2Game P).sigDist a').nonneg y)
                cases y
                · simp [w, gc2CoopVec, gc2DefectVec]
                · simp [w, gc2CoopVec, gc2DefectVec]; norm_num
          _ = (∑ y : Bool, ((gc2Game P).sigDist a').w y) * 2 := (Finset.sum_mul _ _ _).symm
          _ = 2 := by rw [((gc2Game P).sigDist a').sum_eq_one, one_mul]
      have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
      have hsumEval : evalReturn (gc2Game P) a' w 0 + evalReturn (gc2Game P) a' w 1 ≤ 2 := by
        unfold evalReturn
        have hδeq : (gc2Game P).δ = P.δ := rfl
        rw [hδeq]
        have hm1 : (1 - P.δ) * ((gc2Game P).stageReturn 0 a' + (gc2Game P).stageReturn 1 a') ≤
            (1 - P.δ) * 2 := mul_le_mul_of_nonneg_left hsumStage h1δ
        have hm2 : P.δ * ((∑ y : Bool, ((gc2Game P).sigDist a').w y * (w y).1 0) +
            (∑ y : Bool, ((gc2Game P).sigDist a').w y * (w y).1 1)) ≤ P.δ * 2 :=
          mul_le_mul_of_nonneg_left hsumCont (le_of_lt P.hδ0)
        linarith
      linarith
  exact ⟨pairAct true true, w, hw, fun i => (hEvalCoop i).symm, hU, fun _ => hC2⟩

/-- **Result 2B (Cooperation Self-Generation Above Threshold):** whenever
    `(1 - δ) * g ≤ δ * (1 - γ)`, `(1, 1) ∈ SelfGenSet (gc2Game P) 1`. -/
theorem coop_in_selfGenSet_of_threshold (P : GuardedCommons2Spec)
    (hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)) :
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 := by
  let W : Set (BoxVec 2 (gc2Game P).bound) :=
    insert (gc2CoopVec P) (SelfGenSet (gc2Game P) 1)
  have hW : W ⊆ apsOp (gc2Game P) 1 W := by
    intro u hu
    rcases hu with rfl | hself
    · have hstep2 := coop_grim_trigger_coalition2_step P hth
      have hstep1 := apsOp_anti_coalition (gc2Game P) (k₁ := 1) (k₂ := 2) (by decide) (by decide)
        {gc2CoopVec P, gc2DefectVec P} hstep2
      refine apsOp_mono (gc2Game P) 1 ?_ hstep1
      intro z hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (always_defect_in_selfGenSet P)
    · have haps : u ∈ apsOp (gc2Game P) 1 (SelfGenSet (gc2Game P) 1) := by
        rwa [← selfGenSet_eq_apsOp (gc2Game P) 1]
      exact apsOp_mono (gc2Game P) 1 (fun z hz => Or.inr hz) haps
  exact aps_self_generation_subset (gc2Game P) 1 hW (Or.inl rfl)

/-- **Result 3 (Universal Impossibility Below Threshold):** whenever
    `δ * (1 - γ) < (1 - δ) * g` (equivalently `δ < gc2DeltaCrit g γ`), NO PPE in
    `SelfGenSet (gc2Game P) 1` — symmetric or asymmetric, using ANY continuation profile — can
    achieve full cooperative efficiency `v.1 0 + v.1 1 = 2`. In particular `(1, 1) ∉ SelfGenSet`. -/
theorem coop_impossible_below_threshold (P : GuardedCommons2Spec)
    (hbelow : P.δ * (1 - P.γ) < (1 - P.δ) * P.g) :
    (∀ v ∈ SelfGenSet (gc2Game P) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec P ∉ SelfGenSet (gc2Game P) 1 := by
  have hall : ∀ v ∈ SelfGenSet (gc2Game P) 1, v.1 0 + v.1 1 < 2 := by
    intro v hv
    have hle : v.1 0 + v.1 1 ≤ 2 := gc2_selfGenSet_sum_le_two P hv
    by_contra hnotlt
    have heq2 : v.1 0 + v.1 1 = 2 := le_antisymm hle (not_lt.mp hnotlt)
    have haps : v ∈ apsOp (gc2Game P) 1 (SelfGenSet (gc2Game P) 1) := by
      rwa [← selfGenSet_eq_apsOp (gc2Game P) 1]
    rcases haps with ⟨α, w, hw, heval, hU, _⟩
    have hwsum : ∀ y : Bool, (w y).1 0 + (w y).1 1 ≤ 2 :=
      fun y => gc2_selfGenSet_sum_le_two P (hw y)
    have hw0 : 0 ≤ (w false).1 0 := gc2_selfGenSet_nonneg P (hw false) 0
    have hw1 : 0 ≤ (w false).1 1 := gc2_selfGenSet_nonneg P (hw false) 1
    have hδeq : (gc2Game P).δ = P.δ := rfl
    have hsumCont :
        (∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 0) +
          (∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 1) ≤ 2 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ y : Bool, (((gc2Game P).sigDist α).w y * (w y).1 0 +
              ((gc2Game P).sigDist α).w y * (w y).1 1)
          = ∑ y : Bool, ((gc2Game P).sigDist α).w y * ((w y).1 0 + (w y).1 1) := by
              refine Finset.sum_congr rfl fun y _ => ?_; ring
        _ ≤ ∑ y : Bool, ((gc2Game P).sigDist α).w y * 2 :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hwsum y) (((gc2Game P).sigDist α).nonneg y)
        _ = (∑ y : Bool, ((gc2Game P).sigDist α).w y) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 := by rw [((gc2Game P).sigDist α).sum_eq_one, one_mul]
    have hα : α = pairAct true true := by
      by_contra hne
      have hltStage : (gc2Game P).stageReturn 0 α + (gc2Game P).stageReturn 1 α < 2 :=
        gc2_stageReturn_sum_lt_two_of_ne_coop P α hne
      have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
      have hsumV : v.1 0 + v.1 1 =
          (1 - P.δ) * ((gc2Game P).stageReturn 0 α + (gc2Game P).stageReturn 1 α) +
            P.δ * ((∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 0) +
              (∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 1)) := by
        rw [heval 0, heval 1]
        unfold evalReturn
        rw [hδeq]
        ring
      have hm1 : (1 - P.δ) * ((gc2Game P).stageReturn 0 α + (gc2Game P).stageReturn 1 α) <
          (1 - P.δ) * 2 := mul_lt_mul_of_pos_left hltStage h1δ
      have hm2 : P.δ * ((∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 0) +
          (∑ y : Bool, ((gc2Game P).sigDist α).w y * (w y).1 1)) ≤ P.δ * 2 :=
        mul_le_mul_of_nonneg_left hsumCont (le_of_lt P.hδ0)
      linarith
    subst hα
    have hsigCC : (gc2Game P).sigDist (pairAct true true) =
        boolDist 1 (by norm_num) (by norm_num) := by
      dsimp only [gc2Game, gc2SigDist]
      exact if_pos ⟨rfl, rfl⟩
    have hsigDC : (gc2Game P).sigDist (pairAct false true) =
        boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
      dsimp only [gc2Game, gc2SigDist]
      exact if_neg (by decide)
    have hsigCD : (gc2Game P).sigDist (pairAct true false) =
        boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
      dsimp only [gc2Game, gc2SigDist]
      exact if_neg (by decide)
    have hIC0 := hU 0 false
    rw [update_pairAct_zero] at hIC0
    have hIC1 := hU 1 false
    rw [update_pairAct_one] at hIC1
    have hstCC0 : (gc2Game P).stageReturn 0 (pairAct true true) = 1 := rfl
    have hstCC1 : (gc2Game P).stageReturn 1 (pairAct true true) = 1 := rfl
    have hstDC0 : (gc2Game P).stageReturn 0 (pairAct false true) = 1 + P.g := rfl
    have hstCD1 : (gc2Game P).stageReturn 1 (pairAct true false) = 1 + P.g := rfl
    unfold evalReturn at hIC0 hIC1
    rw [hsigDC, hsigCC, hstDC0, hstCC0, sum_boolDist_mul, sum_boolDist_mul, hδeq] at hIC0
    rw [hsigCD, hsigCC, hstCD1, hstCC1, sum_boolDist_mul, sum_boolDist_mul, hδeq] at hIC1
    have hgap0 : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) * ((w true).1 0 - (w false).1 0) := by
      linarith
    have hgap1 : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) * ((w true).1 1 - (w false).1 1) := by
      linarith
    have hsumGap : 2 * ((1 - P.δ) * P.g) ≤
        P.δ * (1 - P.γ) * (((w true).1 0 + (w true).1 1) - ((w false).1 0 + (w false).1 1)) := by
      linarith
    have hboundDiff : ((w true).1 0 + (w true).1 1) - ((w false).1 0 + (w false).1 1) ≤ 2 := by
      linarith [hwsum true]
    have hpos : 0 ≤ P.δ * (1 - P.γ) := mul_nonneg (le_of_lt P.hδ0) (by linarith [P.hγ1])
    have hmul : P.δ * (1 - P.γ) *
        (((w true).1 0 + (w true).1 1) - ((w false).1 0 + (w false).1 1)) ≤
        P.δ * (1 - P.γ) * 2 := mul_le_mul_of_nonneg_left hboundDiff hpos
    linarith
  refine ⟨hall, fun hmem => ?_⟩
  have hlt := hall (gc2CoopVec P) hmem
  change (1 : ℝ) + 1 < 2 at hlt
  linarith

/-- **Exact Cooperation Phase-Transition Biconditional:** `(1, 1) ∈ SelfGenSet (gc2Game P) 1`
    iff `(1 - δ) * g ≤ δ * (1 - γ)`. -/
theorem coop_in_selfGenSet_iff (P : GuardedCommons2Spec) :
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ↔ (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
  constructor
  · intro hmem
    by_contra hnot
    exact (coop_impossible_below_threshold P (lt_of_not_ge hnot)).2 hmem
  · exact coop_in_selfGenSet_of_threshold P

/-- **Exact Critical Discount Threshold Biconditional:** `(1, 1) ∈ SelfGenSet (gc2Game P) 1`
    iff `gc2DeltaCrit g γ ≤ δ` (where `gc2DeltaCrit g γ = g / (g + 1 - γ)`). -/
theorem coop_in_selfGenSet_iff_ge_crit (P : GuardedCommons2Spec) :
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ↔ gc2DeltaCrit P.g P.γ ≤ P.δ :=
  (coop_in_selfGenSet_iff P).trans (gc2_threshold_iff_deltaCrit P)

/-- **Result 4 (Coexistence & `not_entails` Firewall):** above the threshold
    `(1 - δ) * g ≤ δ * (1 - γ)`, BOTH wide cooperation `(1, 1)` AND capture `(0, 0)` belong to
    `SelfGenSet (gc2Game P) 1` (each extracting a genuine repeated-game PPE), AND coupling with
    `Becoming.EvaluativeIndependence` proves that the dynamics-only self-generation coexistence law
    entails NEITHER selecting `(1, 1)` over `(0, 0)` NOR selecting `(0, 0)` over `(1, 1)`. -/
theorem coexistence_preserves_not_entails (P : GuardedCommons2Spec)
    (hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)) :
    let law : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
      fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                 gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
    (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1) ∧
    (∃ σC VC, VC [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σC VC) ∧
    (∃ σD VD, VD [] = gc2DefectVec P ∧ IsPublicPerfectEq (gc2Game P) σD VD) ∧
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ Q v, law Q v →
        (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
        v = fun _ => 1) ∧
    ¬ (∀ Q v, law Q v →
        (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
        v = fun _ => 0) := by
  intro law
  have hCoop : gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 := coop_in_selfGenSet_of_threshold P hth
  have hDef : gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 := always_defect_in_selfGenSet P
  have hInd : Becoming.EvaluativeIndependence.Independent law :=
    Becoming.EvaluativeIndependence.independent_of_dynamics
      (fun Q => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1)
  have hNotCoop :
      ¬ (∀ Q v, law Q v →
          (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
          v = fun _ => 1) := by
    have hfails : ¬ ((∃ hv, (⟨fun _ => 0, hv⟩ : BoxVec 2 (gc2Game P).bound) ∈
        SelfGenSet (gc2Game P) 1) → (fun _ : Fin 2 => (0 : ℝ)) = fun _ => 1) := by
      intro imp
      have heq01 : (fun _ : Fin 2 => (0 : ℝ)) = fun _ => 1 :=
        imp ⟨(gc2DefectVec P).2, hDef⟩
      have h01 : (0 : ℝ) = 1 := congrFun heq01 0
      norm_num at h01
    exact hInd.cannot_entail_dep (d := P) (v := fun _ => 1) ⟨hCoop, hDef⟩ (v₀ := fun _ => 0) hfails
  have hNotDef :
      ¬ (∀ Q v, law Q v →
          (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
          v = fun _ => 0) := by
    have hfails : ¬ ((∃ hv, (⟨fun _ => 1, hv⟩ : BoxVec 2 (gc2Game P).bound) ∈
        SelfGenSet (gc2Game P) 1) → (fun _ : Fin 2 => (1 : ℝ)) = fun _ => 0) := by
      intro imp
      have heq10 : (fun _ : Fin 2 => (1 : ℝ)) = fun _ => 0 :=
        imp ⟨(gc2CoopVec P).2, hCoop⟩
      have h10 : (1 : ℝ) = 0 := congrFun heq10 0
      norm_num at h10
    exact hInd.cannot_entail_dep (d := P) (v := fun _ => 0) ⟨hCoop, hDef⟩ (v₀ := fun _ => 1) hfails
  exact ⟨⟨hCoop, hDef⟩,
    (mem_selfGenSet_iff_ppe (gc2Game P) (gc2CoopVec P)).mp hCoop,
    (mem_selfGenSet_iff_ppe (gc2Game P) (gc2DefectVec P)).mp hDef,
    hInd, hNotCoop, hNotDef⟩

/-! ## Part 5: 3-Player Guarded-Commons Proper-Coalition (`k = 2 < n = 3`) Anti-Collusion Coexistence -/

/-- Parameter bundle for the 3-player threshold Guarded-Commons repeated game exhibiting genuine
    pairwise (`k = 2`) coalition-strong coexistence of wide cooperation and capture. -/
structure GuardedCommons3Spec where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1
  g : ℝ
  hg : 0 < g
  l : ℝ
  hl : 0 < l

/-- Number of cooperating players in a 3-player action profile. -/
def coopCount3 (a : Fin 3 → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin 3 => a j = true).card

/-- Stage return of the 3-player threshold Guarded-Commons game:
    all 3 cooperating yields `1` each; a lone defector against 2 cooperators gets `1 + g` while
    the 2 cooperators suffer `-l`; with `≤ 1` cooperator, cooperators get `-l` and defectors `0`. -/
def gc3StageReturn (P : GuardedCommons3Spec) (i : Fin 3) (a : Fin 3 → Bool) : ℝ :=
  if coopCount3 a = 3 then 1
  else if coopCount3 a = 2 then (if a i = true then -P.l else 1 + P.g)
  else (if a i = true then -P.l else 0)

/-- Public signal distribution for the 3-player game: `good` with probability `1` iff all 3
    cooperate, and probability `γ` otherwise. -/
noncomputable def gc3SigDist (P : GuardedCommons3Spec) (a : Fin 3 → Bool) :
    ObservationalFidelity.FinDist Bool :=
  if coopCount3 a = 3 then
    boolDist 1 (by norm_num) (by norm_num)
  else
    boolDist P.γ P.hγ0 (le_of_lt P.hγ1)

/-- Explicit 3-player `PublicGame` instance with uniform stage bound `1 + g + l`. -/
noncomputable def gc3Game (P : GuardedCommons3Spec) : PublicGame 3 (fun _ => Bool) Bool where
  δ := P.δ
  hδ0 := P.hδ0
  hδ1 := P.hδ1
  bound := 1 + P.g + P.l
  hbound := by linarith [P.hg, P.hl]
  stageReturn := gc3StageReturn P
  hstageBound := by
    intro i a
    unfold gc3StageReturn
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [P.hg, P.hl]
  sigDist := gc3SigDist P

/-- Wide-cooperation value vector `(1, 1, 1)` for `gc3Game P`. -/
def gc3CoopVec (P : GuardedCommons3Spec) : BoxVec 3 (gc3Game P).bound :=
  ⟨fun _ => 1, fun _ => by
    change |(1 : ℝ)| ≤ 1 + P.g + P.l
    rw [abs_of_nonneg (by norm_num)]
    linarith [P.hg, P.hl]⟩

/-- Capture / defection value vector `(0, 0, 0)` for `gc3Game P`. -/
def gc3DefectVec (P : GuardedCommons3Spec) : BoxVec 3 (gc3Game P).bound :=
  ⟨fun _ => 0, fun _ => by
    change |(0 : ℝ)| ≤ 1 + P.g + P.l
    rw [abs_zero]
    linarith [P.hg, P.hl]⟩

/-- In the 3-player threshold commons, `(0, 0, 0)` is immune to all 1- and 2-player coalition
    deviations (`∈ SelfGenSet (gc3Game P) 2`) for ALL `δ ∈ (0, 1)` and `γ ∈ [0, 1)`. -/
theorem gc3_always_defect_in_coalition2_selfGenSet (P : GuardedCommons3Spec) :
    gc3DefectVec P ∈ SelfGenSet (gc3Game P) 2 := by
  let α : Fin 3 → Bool := fun _ => false
  let w : Bool → BoxVec 3 (gc3Game P).bound := fun _ => gc3DefectVec P
  have heval : ∀ a i, evalReturn (gc3Game P) a w i = (1 - P.δ) * gc3StageReturn P i a := by
    intro a i
    unfold evalReturn
    have hsum0 : ∑ y : Bool, ((gc3Game P).sigDist a).w y * (w y).1 i = 0 := by
      simp [w, gc3DefectVec]
    rw [hsum0, mul_zero, add_zero]
    rfl
  have hα0 : coopCount3 α = 0 := by decide
  have hEvalα : ∀ i, evalReturn (gc3Game P) α w i = 0 := by
    intro i
    rw [heval α i]
    simp [gc3StageReturn, hα0, α]
  have hC2 : CoalitionStrongIC (gc3Game P) 2 α w := by
    intro C h1 hle a' hagree hstrict
    have hcard_lt : C.card < Fintype.card (Fin 3) := by
      simpa using (Nat.lt_of_le_of_lt hle (by decide : 2 < 3))
    have hne_univ : C ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hexOut : ∃ j : Fin 3, j ∉ C := by
      by_contra hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr fun j =>
        Classical.byContradiction fun hj => hall ⟨j, hj⟩)
    rcases hexOut with ⟨j₀, hj₀⟩
    have ha'j₀ : a' j₀ = false := hagree j₀ hj₀
    have hnot3 : coopCount3 a' ≠ 3 := by
      intro h3
      have hallTrue : ∀ j : Fin 3, a' j = true := by
        have hfilt : Finset.univ.filter (fun j : Fin 3 => a' j = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [coopCount3] using h3)
        intro j
        have hj : j ∈ Finset.univ.filter (fun j : Fin 3 => a' j = true) := by
          rw [hfilt]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      have htf := hallTrue j₀
      rw [ha'j₀] at htf
      exact Bool.noConfusion htf
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨i₀, hi₀⟩
    have hlt0 : 0 < evalReturn (gc3Game P) a' w i₀ := by
      simpa [hEvalα i₀] using hstrict i₀ hi₀
    rw [heval a' i₀] at hlt0
    have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
    have hstPos : 0 < gc3StageReturn P i₀ a' := by nlinarith
    unfold gc3StageReturn at hstPos
    rw [if_neg hnot3] at hstPos
    by_cases h2 : coopCount3 a' = 2
    · rw [if_pos h2] at hstPos
      have ha'i₀ : a' i₀ = false := by
        cases hval : a' i₀
        · rfl
        · rw [if_pos hval] at hstPos; linarith [P.hl]
      have hsub : Finset.univ.filter (fun j : Fin 3 => a' j = true) ⊆ ({j₀, i₀} : Finset (Fin 3))ᶜ := by
        intro x hx
        have hxt : a' x = true := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro rfl; rw [ha'j₀] at hxt; exact Bool.noConfusion hxt
        · rintro rfl; rw [ha'i₀] at hxt; exact Bool.noConfusion hxt
      have hj₀ne : j₀ ≠ i₀ := fun heq => hj₀ (heq ▸ hi₀)
      have hcardPair : ({j₀, i₀} : Finset (Fin 3)).card = 2 := Finset.card_pair hj₀ne
      have hcardCompl : (({j₀, i₀} : Finset (Fin 3))ᶜ).card = 1 := by
        rw [Finset.card_compl, hcardPair]; decide
      have hle1 : coopCount3 a' ≤ 1 := by
        unfold coopCount3
        calc (Finset.univ.filter fun j : Fin 3 => a' j = true).card
            ≤ (({j₀, i₀} : Finset (Fin 3))ᶜ).card := Finset.card_le_card hsub
          _ = 1 := hcardCompl
      omega
    · rw [if_neg h2] at hstPos
      split_ifs at hstPos <;> linarith [P.hl]
  have hU : UnilateralIC (gc3Game P) α w :=
    unilateralIC_of_coalitionStrongIC (by decide) hC2
  have hW : ({gc3DefectVec P} : Set (BoxVec 3 (gc3Game P).bound)) ⊆
      apsOp (gc3Game P) 2 {gc3DefectVec P} := by
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact ⟨α, w, fun _ => Set.mem_singleton _, fun i => (hEvalα i).symm, hU, fun _ => hC2⟩
  exact aps_self_generation_subset (gc3Game P) 2 hW (Set.mem_singleton _)

/-- **Proper-Coalition (`k = 2 < n = 3`) Anti-Collusion Coexistence:** above the exact same
    `(1 - δ) * g ≤ δ * (1 - γ)` threshold, BOTH wide cooperation `(1, 1, 1)` AND capture `(0, 0, 0)`
    belong to `SelfGenSet (gc3Game P) 2`, and `(1, 1, 1)` extracts a genuine 2-coalition-strong PPE
    strategy profile. -/
theorem gc3_coalition2_coexistence (P : GuardedCommons3Spec)
    (hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ)) :
    gc3CoopVec P ∈ SelfGenSet (gc3Game P) 2 ∧
    gc3DefectVec P ∈ SelfGenSet (gc3Game P) 2 ∧
    (∃ σ V, V [] = gc3CoopVec P ∧ IsOnePeriodCoalitionPPE (gc3Game P) 2 σ V) := by
  let α : Fin 3 → Bool := fun _ => true
  let w : Bool → BoxVec 3 (gc3Game P).bound :=
    fun y => if y then gc3CoopVec P else gc3DefectVec P
  have hα3 : coopCount3 α = 3 := by decide
  have hEvalα : ∀ i : Fin 3, evalReturn (gc3Game P) α w i = 1 := by
    intro i
    have hsig : (gc3Game P).sigDist α = boolDist 1 (by norm_num) (by norm_num) := by
      dsimp only [gc3Game, gc3SigDist]
      exact if_pos hα3
    have hst : (gc3Game P).stageReturn i α = 1 := by
      dsimp only [gc3Game]
      simp [gc3StageReturn, hα3]
    unfold evalReturn
    rw [hsig, hst, sum_boolDist_mul]
    simp [w, gc3CoopVec, gc3DefectVec]
  have hEvalOther : ∀ (a' : Fin 3 → Bool) (i : Fin 3),
      coopCount3 a' ≠ 3 →
      evalReturn (gc3Game P) a' w i = (1 - P.δ) * gc3StageReturn P i a' + P.δ * P.γ := by
    intro a' i hne3
    have hsig : (gc3Game P).sigDist a' = boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
      dsimp only [gc3Game, gc3SigDist]
      exact if_neg hne3
    unfold evalReturn
    rw [hsig, sum_boolDist_mul]
    simp only [w, ↓reduceIte, Bool.false_eq_true, gc3CoopVec, gc3DefectVec, mul_one, mul_zero,
      add_zero]
    rfl
  have hC2 : CoalitionStrongIC (gc3Game P) 2 α w := by
    intro C h1 hle a' _ hstrict
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨i₀, hi₀⟩
    by_cases h3 : coopCount3 a' = 3
    · have hsig : (gc3Game P).sigDist a' = boolDist 1 (by norm_num) (by norm_num) := by
        dsimp only [gc3Game, gc3SigDist]
        exact if_pos h3
      have hst : (gc3Game P).stageReturn i₀ a' = 1 := by
        dsimp only [gc3Game]
        simp [gc3StageReturn, h3]
      have hev1 : evalReturn (gc3Game P) a' w i₀ = 1 := by
        unfold evalReturn
        rw [hsig, hst, sum_boolDist_mul]
        simp [w, gc3CoopVec, gc3DefectVec]
      have hlt := hstrict i₀ hi₀
      rw [hEvalα i₀, hev1] at hlt
      exact lt_irrefl 1 hlt
    · have hlt := hstrict i₀ hi₀
      rw [hEvalα i₀, hEvalOther a' i₀ h3] at hlt
      by_cases h2 : coopCount3 a' = 2
      · by_cases ha't : a' i₀ = true
        · have hst : gc3StageReturn P i₀ a' = -P.l := by
            simp [gc3StageReturn, h2, ha't]
          rw [hst] at hlt
          have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
          nlinarith [P.hl, P.hδ0, P.hγ1]
        · have hst : gc3StageReturn P i₀ a' = 1 + P.g := by
            simp [gc3StageReturn, h2, ha't]
          rw [hst] at hlt
          linarith
      · have hstLe : gc3StageReturn P i₀ a' ≤ 0 := by
          unfold gc3StageReturn
          rw [if_neg h3, if_neg h2]
          split_ifs <;> linarith [P.hl]
        have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
        have hm1 : (1 - P.δ) * gc3StageReturn P i₀ a' ≤ 0 := by nlinarith
        have hm2 : P.δ * P.γ ≤ P.δ * 1 := mul_le_mul_of_nonneg_left (le_of_lt P.hγ1) (le_of_lt P.hδ0)
        linarith [P.hδ1]
  have hU : UnilateralIC (gc3Game P) α w :=
    unilateralIC_of_coalitionStrongIC (by decide) hC2
  let W : Set (BoxVec 3 (gc3Game P).bound) :=
    insert (gc3CoopVec P) (SelfGenSet (gc3Game P) 2)
  have hDef : gc3DefectVec P ∈ SelfGenSet (gc3Game P) 2 :=
    gc3_always_defect_in_coalition2_selfGenSet P
  have hW : W ⊆ apsOp (gc3Game P) 2 W := by
    intro u hu
    rcases hu with rfl | hself
    · refine ⟨α, w, ?_, fun i => (hEvalα i).symm, hU, fun _ => hC2⟩
      intro y
      cases y
      · exact Or.inr hDef
      · exact Or.inl rfl
    · have haps : u ∈ apsOp (gc3Game P) 2 (SelfGenSet (gc3Game P) 2) := by
        rwa [← selfGenSet_eq_apsOp (gc3Game P) 2]
      exact apsOp_mono (gc3Game P) 2 (fun z hz => Or.inr hz) haps
  have hCoop : gc3CoopVec P ∈ SelfGenSet (gc3Game P) 2 :=
    aps_self_generation_subset (gc3Game P) 2 hW (Or.inl rfl)
  exact ⟨hCoop, hDef, (mem_selfGenSet_iff_coalition_ppe (gc3Game P) 2 (gc3CoopVec P)).mp hCoop⟩

/-! ## Part 6: Bundled Flagship Phase-Transition & Coexistence Theorem -/

/-- **Wave 3A Crown 2 Flagship Summary (`aps_phase_transition_and_coexistence`):**
    On the 2-player Guarded-Commons repeated game `gc2Game P`:
    1. Capture `(0, 0)` always persists in `SelfGenSet G 1` yet fails grand-coalition `SelfGenSet G 2`.
    2. Wide cooperation `(1, 1)` belongs to `SelfGenSet G 1` iff `(1 - δ) * g ≤ δ * (1 - γ)`
       (equivalently `δ ≥ g / (g + 1 - γ)`, specializing to `δ ≥ g / (1 + g)` at `γ = 0`).
    3. Strictly below threshold, NO PPE in `SelfGenSet G 1` attains full efficiency `v 0 + v 1 = 2`.
    4. At or above threshold, `(1, 1)` satisfies on-path 2-coalition IC, both `(1, 1)` and `(0, 0)`
       coexist as genuine repeated-game PPEs, and dynamics alone never entails selecting `(1, 1)`
       over `(0, 0)` (`Becoming.EvaluativeIndependence`). -/
theorem aps_phase_transition_and_coexistence (P : GuardedCommons2Spec) :
    (gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      gc2DefectVec P ∉ SelfGenSet (gc2Game P) 2) ∧
    (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ↔ gc2DeltaCrit P.g P.γ ≤ P.δ) ∧
    (P.δ < gc2DeltaCrit P.g P.γ →
      ∀ v ∈ SelfGenSet (gc2Game P) 1, v.1 0 + v.1 1 < 2) ∧
    (gc2DeltaCrit P.g P.γ ≤ P.δ →
      gc2CoopVec P ∈ apsOp (gc2Game P) 2 {gc2CoopVec P, gc2DefectVec P} ∧
      (∃ σC VC, VC [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σC VC) ∧
      (∃ σD VD, VD [] = gc2DefectVec P ∧ IsPublicPerfectEq (gc2Game P) σD VD)) := by
  refine ⟨⟨always_defect_in_selfGenSet P, always_defect_not_in_grand_coalition_selfGenSet P⟩,
    coop_in_selfGenSet_iff_ge_crit P, ?_, ?_⟩
  · intro hlt
    have hbelow : P.δ * (1 - P.γ) < (1 - P.δ) * P.g := by
      have hnot : ¬ (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
        intro hge
        exact not_le_of_gt hlt ((gc2_threshold_iff_deltaCrit P).mp hge)
      exact lt_of_not_ge hnot
    exact (coop_impossible_below_threshold P hbelow).1
  · intro hge
    have hth : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := (gc2_threshold_iff_deltaCrit P).mpr hge
    have hcoex := coexistence_preserves_not_entails P hth
    exact ⟨coop_grim_trigger_coalition2_step P hth, hcoex.2.1, hcoex.2.2.1⟩

/-- Concrete non-vacuity witness above threshold (`δ = 3/4, γ = 1/2, g = 1, l = 1`):
    `gc2DeltaCrit 1 (1/2) = 2/3 < 3/4`, so cooperation AND capture coexist in `SelfGenSet G 1`
    (even though `δ * (1 - γ) = 3/8 < 1/2 = g / (1 + g)`, demonstrating sharpness of the exact
    threshold `g / (g + 1 - γ)`). -/
noncomputable def gc2WitnessAbove : GuardedCommons2Spec where
  δ := 3 / 4
  hδ0 := by norm_num
  hδ1 := by norm_num
  γ := 1 / 2
  hγ0 := by norm_num
  hγ1 := by norm_num
  g := 1
  hg := by norm_num
  l := 1
  hgl := by norm_num

/-- Concrete non-vacuity witness below threshold (`δ = 1/2, γ = 1/2, g = 1, l = 1`):
    `1/2 < 2/3 = gc2DeltaCrit 1 (1/2)`, so cooperation is impossible across all PPEs while
    capture `(0, 0)` persists. -/
noncomputable def gc2WitnessBelow : GuardedCommons2Spec where
  δ := 1 / 2
  hδ0 := by norm_num
  hδ1 := by norm_num
  γ := 1 / 2
  hγ0 := by norm_num
  hγ1 := by norm_num
  g := 1
  hg := by norm_num
  l := 1
  hgl := by norm_num

/-- Concrete 3-player non-vacuity witness (`δ = 3/4, γ = 1/2, g = 1, l = 1`) for proper-coalition
    (`k = 2 < n = 3`) anti-collusion coexistence. -/
noncomputable def gc3WitnessAbove : GuardedCommons3Spec where
  δ := 3 / 4
  hδ0 := by norm_num
  hδ1 := by norm_num
  γ := 1 / 2
  hγ0 := by norm_num
  hγ1 := by norm_num
  g := 1
  hg := by norm_num
  l := 1
  hl := by norm_num

/-- **Non-Vacuity & Sharpness Witness Theorem:** explicitly inhabits both sides of the
    `(δ, γ)` phase transition (`gc2WitnessAbove` vs `gc2WitnessBelow` at `g = l = 1, γ = 1/2`,
    critical threshold `2/3`) and the 3-player `k = 2` coexistence regime (`gc3WitnessAbove`). -/
theorem concrete_phase_transition_witnesses :
    (gc2CoopVec gc2WitnessAbove ∈ SelfGenSet (gc2Game gc2WitnessAbove) 1 ∧
      gc2DefectVec gc2WitnessAbove ∈ SelfGenSet (gc2Game gc2WitnessAbove) 1 ∧
      gc2WitnessAbove.δ * (1 - gc2WitnessAbove.γ) <
        gc2WitnessAbove.g / (1 + gc2WitnessAbove.g)) ∧
    (gc2CoopVec gc2WitnessBelow ∉ SelfGenSet (gc2Game gc2WitnessBelow) 1 ∧
      gc2DefectVec gc2WitnessBelow ∈ SelfGenSet (gc2Game gc2WitnessBelow) 1 ∧
      ∀ v ∈ SelfGenSet (gc2Game gc2WitnessBelow) 1, v.1 0 + v.1 1 < 2) ∧
    (gc3CoopVec gc3WitnessAbove ∈ SelfGenSet (gc3Game gc3WitnessAbove) 2 ∧
      gc3DefectVec gc3WitnessAbove ∈ SelfGenSet (gc3Game gc3WitnessAbove) 2) := by
  have hAbove : (1 - gc2WitnessAbove.δ) * gc2WitnessAbove.g ≤
      gc2WitnessAbove.δ * (1 - gc2WitnessAbove.γ) := by
    dsimp only [gc2WitnessAbove]; norm_num
  have hBelow : gc2WitnessBelow.δ * (1 - gc2WitnessBelow.γ) <
      (1 - gc2WitnessBelow.δ) * gc2WitnessBelow.g := by
    dsimp only [gc2WitnessBelow]; norm_num
  have hAbove3 : (1 - gc3WitnessAbove.δ) * gc3WitnessAbove.g ≤
      gc3WitnessAbove.δ * (1 - gc3WitnessAbove.γ) := by
    dsimp only [gc3WitnessAbove]; norm_num
  have hImp := coop_impossible_below_threshold gc2WitnessBelow hBelow
  have h3 := gc3_coalition2_coexistence gc3WitnessAbove hAbove3
  refine ⟨⟨coop_in_selfGenSet_of_threshold gc2WitnessAbove hAbove,
      always_defect_in_selfGenSet gc2WitnessAbove, by dsimp only [gc2WitnessAbove]; norm_num⟩,
    ⟨hImp.2, always_defect_in_selfGenSet gc2WitnessBelow, hImp.1⟩,
    ⟨h3.1, h3.2.1⟩⟩

end ConstructiveSynthesis.APS
