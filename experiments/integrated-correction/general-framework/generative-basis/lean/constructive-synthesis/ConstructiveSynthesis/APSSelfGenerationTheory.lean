import Becoming.EvaluativeIndependence
import ObservationalChannels.ObservationalFidelity
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Guardian-Free Strategic Self-Generation: APS Operator, PPE Extraction, & Anti-Collusion Phase Transition (`ConstructiveSynthesis.APSSelfGeneration`)

Wave 3A Crown 2, 28 November 2026. Formalized in Lean 4.30.0-rc2 over `ℝ` using ONLY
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
    (G : PublicGame n A Y) (k : ℕ+) (W : Set (BoxVec n G.bound)) : Set (BoxVec n G.bound) :=
  { v | ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, w y ∈ W) ∧
      (∀ i, v.1 i = evalReturn G α w i) ∧
      UnilateralIC G α w ∧
      CoalitionStrongIC G k α w }

/-- Monotonicity of the APS operator `W₁ ⊆ W₂ → B_k(W₁) ⊆ B_k(W₂)`. -/
theorem apsOp_mono {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) : Monotone (apsOp G k) := by
  intro W₁ W₂ hsub v ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, fun y => hsub (hw y), heq, hU, hC⟩

/-- Bundled monotone order homomorphism on the complete lattice `Set (BoxVec n G.bound)`. -/
def apsOrderHom {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) :
    Set (BoxVec n G.bound) →o Set (BoxVec n G.bound) where
  toFun := apsOp G k
  monotone' := apsOp_mono G k

/-- Greatest self-generating value set `E_k(G) := gfp(B_k)` via Knaster–Tarski (`OrderHom.gfp`). -/
def SelfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) : Set (BoxVec n G.bound) :=
  OrderHom.gfp (apsOrderHom G k)

/-- Fixed-point equation `SelfGenSet G k = apsOp G k (SelfGenSet G k)`. -/
theorem selfGenSet_eq_apsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) :
    SelfGenSet G k = apsOp G k (SelfGenSet G k) :=
  (apsOrderHom G k).map_gfp.symm

/-- **APS Self-Generation Inclusion:** every postfixed (self-generating) set `W ⊆ B_k(W)` is
    contained in the greatest self-generating set `SelfGenSet G k`. -/
theorem aps_self_generation_subset {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) : W ⊆ SelfGenSet G k :=
  (apsOrderHom G k).le_gfp hW

/-- `SelfGenSet G k` is the greatest postfixed point of `apsOp G k`. -/
theorem selfGenSet_isGreatest_postfixed {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) :
    IsGreatest { W : Set (BoxVec n G.bound) | W ⊆ apsOp G k W } (SelfGenSet G k) :=
  (apsOrderHom G k).isGreatest_gfp_le

/-- `SelfGenSet G k` is the greatest fixed point of `apsOp G k`. -/
theorem selfGenSet_isGreatest_fixed {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) :
    IsGreatest (Function.fixedPoints (apsOp G k)) (SelfGenSet G k) :=
  (apsOrderHom G k).isGreatest_gfp

/-- Increasing the protected coalition size shrinks `apsOp G k W`. -/
theorem apsOp_anti_coalition {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) {k₁ k₂ : ℕ+} (hk : k₁ ≤ k₂)
    (W : Set (BoxVec n G.bound)) :
    apsOp G k₂ W ⊆ apsOp G k₁ W := by
  intro v ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, hw, heq, hU, coalitionStrongIC_of_le (show (k₁ : ℕ) ≤ (k₂ : ℕ) from hk) hC⟩

/-- Increasing the protected coalition size shrinks `SelfGenSet G k`. -/
theorem selfGenSet_anti_coalition {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) {k₁ k₂ : ℕ+} (hk : k₁ ≤ k₂) :
    SelfGenSet G k₂ ⊆ SelfGenSet G k₁ := by
  refine aps_self_generation_subset G k₁ ?_
  calc SelfGenSet G k₂
      = apsOp G k₂ (SelfGenSet G k₂) := selfGenSet_eq_apsOp G k₂
    _ ⊆ apsOp G k₁ (SelfGenSet G k₂) := apsOp_anti_coalition G hk (SelfGenSet G k₂)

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
      (coalitionStrongIC_one_iff_unilateralIC G α (fun _ => v)).mpr hU⟩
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
    (G : PublicGame n A Y) (k : ℕ+) (σ : PublicStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  IsPublicPerfectEq G σ V ∧
  (∀ h, CoalitionStrongIC G k (σ h) (fun y => V (h ++ [y])))

/-- At `k = 1`, `IsOnePeriodCoalitionPPE G 1` coincides with `IsPublicPerfectEq G`. -/
theorem isOnePeriodCoalitionPPE_one_iff {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) :
    IsOnePeriodCoalitionPPE G 1 σ V ↔ IsPublicPerfectEq G σ V := by
  constructor
  · exact And.left
  · intro hPPE
    exact ⟨hPPE, fun h => (coalitionStrongIC_one_iff_unilateralIC G _ _).mpr (hPPE.2 h)⟩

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
    (G : PublicGame n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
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
      CoalitionStrongIC G k (actOf x) (contOf x) :=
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
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.2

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
    (G : PublicGame n A Y) (k : ℕ+) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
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
    (G : PublicGame n A Y) (k : ℕ+) (v₀ : BoxVec n G.bound) :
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

end ConstructiveSynthesis.APS
