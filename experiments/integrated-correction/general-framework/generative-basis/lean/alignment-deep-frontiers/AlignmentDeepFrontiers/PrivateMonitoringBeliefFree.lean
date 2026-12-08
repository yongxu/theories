import AlignmentDeepFrontiers.CollusionResistantCoGovernance
import ConstructiveSynthesis.APSSelfGeneration
import ObservationalChannels.BlackwellEquivalence
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Imperfect Private Monitoring, Belief-Free Sequential Equilibrium, & Communication-Window Correlation Dichotomy (`AlignmentDeepFrontiers.PrivateMonitoringBeliefFree`)

Row `PMBC1` (`order: 324`), Layer `L2` (`Mathlib` standard axioms
`{Classical.choice, Quot.sound, propext}`, `0` custom axioms, `0` `sorry`,
`0` `lemma`/`private`/`class`/`instance`, `-DwarningAsError=true`).

Extends `ConstructiveSynthesis.APSSelfGeneration` and
`AlignmentDeepFrontiers.CollusionResistantCoGovernance` from imperfect **public**
monitoring into genuine **imperfect private monitoring**, where guardians observe
only noisy private signals without a shared public history:

1. **Mother Structures & Public-Game Embedding (`PmbfPrivateGame`, `PmbfPrivateAutomaton`,
   `PmbfIsBeliefFreeStep`):**
   - `PmbfPrivateGame n A Ω` models an `n`-player discounted repeated game with joint
     private signal law `privSigDist : (Fin n → A) → FinDist (Fin n → Ω)` and no
     conclusions baked into structure fields. Every `ConstructiveSynthesis.APS.PublicGame`
     embeds faithfully via diagonal signal pushforward (`pmbfOfPublicGame`,
     `pmbf_ofPublicGame_marginal_eq`, `pmbf_ofPublicGame_eval_eq`).
   - `PmbfPrivateAutomaton G Q` models strictly private finite-state automata whose
     actions `act i (q i)` and transitions `trans i (q i) (a i) (ω i)` depend ONLY on
     player `i`'s own private state, action, and signal.
   - Defines finite-horizon returns `pmbfHorizonReturn` and multi-period private-history
     unilateral deviation returns `pmbfDevHorizonReturn` against arbitrary
     `σ_i' : List (A × Ω) → FinDist A`, proving that `pmbfDevHorizonReturn` is independent
     of player `i`'s own automaton state (`pmbf_devHorizonReturn_indep_own_state`).
2. **Flagship Theorem 1 (`pmbf_belief_free_sequential_eq_for_all_beliefs`):**
   - From the one-step belief-free predicate `PmbfIsBeliefFreeStep G M V` ALONE, proves:
     (a) geometric tail convergence `|pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T`
         and `Filter.Tendsto ... (nhds ((V q).1 i))`;
     (b) pointwise-in-`q` multi-period deviation bound
         `pmbfDevHorizonReturn G M i σ_i' h_i T q ≤ (V q).1 i + G.bound * G.δ ^ T`
         by induction on `T` using ONLY 1-step `PmbfIsBeliefFreeStep` (avoiding all
         Bayesian posterior division!), so for EVERY prior belief `β : FinDist (Fin n → Q)`
         and EVERY private-history deviation `σ_i'`, expected infinite-horizon return is
         `≤ ∑ q, β.w q * (V q).1 i`.
3. **Concrete Ely–Välimäki 2-State Co-Governance Automaton, Exact Noise Ceiling Wall,
   & Private-History Fiber Split:**
   - Explicit 2-guardian noisy private-monitoring co-governance game (`s > 0`, `b > 0`,
     `l ≥ b`, private flip error `ε ∈ (0, 1/2)`).
   - Closed-form state-value gap `pmbfDeltaV s b l ε := s - (ε / (1 - 2 * ε)) * (b + l)`
     (independent of `δ`) and patience threshold
     `pmbfDeltaCritBF s b l ε := l / (l + (1 - 2 * ε) * s - ε * (b + l))`.
   - `pmbf_ely_valimaki_belief_free_cogov`: whenever `ε < s / (2 * s + b + l)` and
     `pmbfDeltaCritBF s b l ε ≤ δ`, the explicit 2-state mixed automaton satisfies
     `PmbfIsBeliefFreeStep` with `pmbfDeltaV > 0`, witnessed concretely at
     `(s, b, l, ε, δ) = (2, 1, 1, 1/10, 1/2)` (`ΔV = 7/4`, `δ*_BF = 5/12`,
     `pmbf_ely_valimaki_concrete_witness`).
   - **Failure Wall 1a (`pmbf_private_noise_ceiling_wall`):** when
     `ε ≥ s / (2 * s + b + l)`, `pmbfDeltaV ≤ 0` and NO `δ ∈ (0, 1)` and NO 2-state
     transition matrix `(pG, rG, pB, rB) ∈ [0, 1]^4` sustains positive-surplus
     (`vG > vB`) belief-free indifference.
   - **Failure Wall 1b (`pmbf_private_history_fiber_split_wall`):** for `ε ∈ (0, 1/2)`,
     guardian `i`'s private view has `Becoming.Kernel.Modal.FiberSplit` over opponent
     `1 - i`'s private signal and private state (both on positive-probability 1-step
     outcomes), refuting every guardian-`i`-`Closed` common-history certificate via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
4. **Flagship Theorem 2 (`pmbf_comm_window_correlation_dichotomy`):**
   - Cheap-talk public reports `m_i : Bool` strictly excluded from `stageReturn`:
     - **Failure Wall (`pmbf_indep_signals_kill_cheap_talk`):** under conditionally
       independent private signals with full support, reporting IC forces identical
       expected continuation values across reports (zero information gain, babbling
       equivalence, and impossibility of strict reporting IC).
     - **Recovery Theorem (`pmbf_correlated_peer_check_recovers_aps`):** under `3 * c < n`
       and positively correlated private signals (`p_agree > p_disagree`), peer-consistency
       scoring on a public bulletin board satisfies strict reporting IC, the `t`-threshold
       bulletin tally is Byzantine-sound against `≤ c` liars, and embedding into
       `ConstructiveSynthesis.APS.PublicGame` with degraded miss rate
       `γ_comm := γ + (1 - γ) * p_disagree ∈ [0, 1)` extracts a `c`-coalition-strong
       `APS` PPE above `crcgDeltaCrit bribe γ_comm skinStake`.
5. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`):**
   - `pmbf_finite_prefix_never_certifies_private_eq` (`Becoming.FinitePrefixFirewall`);
   - `pmbf_private_eq_law_not_entails_unrestricted` (`ParamIndep.cannot_entail`,
     `Becoming.EvaluativeIndependence.Independent`,
     `OperationalSpace.metaethical_firewall_universal`).

What is not proved / Limitations & failure walls (`AGENTS.md` Rule 2, `验 ⊭`, `独 ⊭`):
all equilibrium, noise-ceiling, and correlation-recovery results hold strictly inside
mathematical models over finite action/signal/state spaces and `ℝ`; they never establish
empirical correspondence with deployed multi-agent monitoring runtimes (`Rule 2`), never
certify infinite-horizon equilibrium from finite observation prefixes (`验 ⊭`), and never
entail normative selection or `Becoming.Unrestricted` (`独 ⊭`). Outside the regime
`ε < s / (2 * s + b + l)` and `δ ≥ δ*_BF`, 2-state belief-free indifference fails, and
conditionally independent signals kill cheap-talk public communication.
-/

namespace AlignmentDeepFrontiers.PrivateMonitoringBeliefFree

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open AlignmentDeepFrontiers.CollusionResistantCoGovernance

/-! ## Section 1: Finite Product Laws, Mother Structures, & Public-Game Embedding -/

/-- Point-mass (Dirac) finite distribution on any `[Fintype U]`, using classical equality so
    no external `[DecidableEq U]` instance is required in caller signatures. -/
noncomputable def pmbfDirac {U : Type*} [Fintype U] (u₀ : U) : ObservationalFidelity.FinDist U :=
  letI := Classical.decEq U
  ObservationalFidelity.diracDist u₀

theorem pmbf_dirac_w_self {U : Type*} [Fintype U] (u₀ : U) :
    (pmbfDirac u₀).w u₀ = 1 := by
  classical
  simp [pmbfDirac, ObservationalFidelity.diracDist, FiniteProb.diracDist]

theorem pmbf_dirac_w_ne {U : Type*} [Fintype U] {u₀ u : U} (h : u ≠ u₀) :
    (pmbfDirac u₀).w u = 0 := by
  classical
  simp [pmbfDirac, ObservationalFidelity.diracDist, FiniteProb.diracDist, h]

theorem pmbf_sum_dirac_mul {U : Type*} [Fintype U] (u₀ : U) (f : U → ℝ) :
    ∑ u : U, (pmbfDirac u₀).w u * f u = f u₀ := by
  rw [Finset.sum_eq_single u₀]
  · rw [pmbf_dirac_w_self, one_mul]
  · intro u _ hne
    rw [pmbf_dirac_w_ne hne, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ u₀) hnot

/-- Expectation under a pushforward distribution `ObservationalFidelity.pushforward g p`. -/
theorem pmbf_sum_pushforward_mul {U Y : Type*} [Fintype U] [Fintype Y]
    (g : U → Y) (p : ObservationalFidelity.FinDist U) (f : Y → ℝ) :
    ∑ y : Y, (ObservationalFidelity.pushforward g p).w y * f y =
      ∑ u : U, p.w u * f (g u) := by
  classical
  dsimp only [ObservationalFidelity.pushforward, FiniteProb.pushforward]
  calc ∑ y : Y, (∑ u : U, if g u = y then p.w u else 0) * f y
      = ∑ y : Y, ∑ u : U, (if g u = y then p.w u * f y else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    _ = ∑ u : U, ∑ y : Y, (if g u = y then p.w u * f y else 0) := Finset.sum_comm
    _ = ∑ u : U, p.w u * f (g u) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (g u)]
        · rw [if_pos rfl]
        · intro y _ hne
          exact if_neg (Ne.symm hne)
        · intro hnot
          exact absurd (Finset.mem_univ (g u)) hnot

/-- Any carrier supporting a `FinDist` is nonempty. -/
theorem pmbf_nonempty_of_finDist {U : Type*} [Fintype U] (p : ObservationalFidelity.FinDist U) :
    Nonempty U := by
  by_contra h
  exact (FiniteProb.empty_source_infeasible (not_nonempty_iff.mp h)).false p

/-- Coordinate-splitting equivalence `(Fin n → X) ≃ X × ({j : Fin n // j ≠ i} → X)`. -/
def pmbfSplitAt {n : ℕ} {X : Type} (i : Fin n) :
    (Fin n → X) ≃ X × ({j : Fin n // j ≠ i} → X) where
  toFun f := (f i, fun j => f j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    cases p with
    | mk x r =>
      refine Prod.ext (by simp) ?_
      funext j
      simp [j.2]

theorem pmbf_splitAt_symm_self {n : ℕ} {X : Type} (i : Fin n) (x : X)
    (r : {j : Fin n // j ≠ i} → X) :
    (pmbfSplitAt i).symm (x, r) i = x := by
  simp [pmbfSplitAt]

theorem pmbf_splitAt_symm_ne {n : ℕ} {X : Type} (i : Fin n) (x : X)
    (r : {j : Fin n // j ≠ i} → X) {j : Fin n} (h : j ≠ i) :
    (pmbfSplitAt i).symm (x, r) j = r ⟨j, h⟩ := by
  simp [pmbfSplitAt, h]

/-- Independent `n`-fold product distribution on `Fin n → X`. -/
noncomputable def pmbfPiDist {n : ℕ} {X : Type} [Fintype X]
    (μ : Fin n → ObservationalFidelity.FinDist X) :
    ObservationalFidelity.FinDist (Fin n → X) where
  w x := ∏ i : Fin n, (μ i).w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (μ i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i x => (μ i).w x)]
    exact Finset.prod_eq_one fun i _ => (μ i).sum_eq_one

/-- Factoring out coordinate `i` of `pmbfPiDist (Function.update μ i ν)`. -/
theorem pmbf_piDist_w_update {n : ℕ} {X : Type} [Fintype X]
    (μ : Fin n → ObservationalFidelity.FinDist X) (i : Fin n)
    (ν : ObservationalFidelity.FinDist X) (x : Fin n → X) :
    (pmbfPiDist (Function.update μ i ν)).w x =
      ν.w (x i) * ∏ j ∈ Finset.univ.erase i, (μ j).w (x j) := by
  dsimp only [pmbfPiDist]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Linearity of `pmbfPiDist` under mixed updates at coordinate `i`: replacing `μ i` by a mixed
    distribution `ν` averages over pure point-mass updates `pmbfDirac x_i`. -/
theorem pmbf_sum_piDist_update {n : ℕ} {X : Type} [Fintype X]
    (μ : Fin n → ObservationalFidelity.FinDist X) (i : Fin n)
    (ν : ObservationalFidelity.FinDist X) (f : (Fin n → X) → ℝ) :
    ∑ x : Fin n → X, (pmbfPiDist (Function.update μ i ν)).w x * f x =
      ∑ x_i : X, ν.w x_i *
        (∑ x : Fin n → X, (pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x * f x) := by
  calc ∑ x : Fin n → X, (pmbfPiDist (Function.update μ i ν)).w x * f x
      = ∑ x : Fin n → X,
          (∑ x_i : X, ν.w x_i * (pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x) * f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [pmbf_piDist_w_update]
        have hdir :
            (∑ x_i : X, ν.w x_i * (pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x) =
              (∑ x_i : X, ν.w x_i * (pmbfDirac x_i).w (x i)) *
                ∏ j ∈ Finset.univ.erase i, (μ j).w (x j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_i _ => ?_
          rw [pmbf_piDist_w_update]
          ring
        rw [hdir]
        congr 1
        rw [Finset.sum_eq_single (x i)]
        · rw [pmbf_dirac_w_self, mul_one]
        · intro x_i _ hne
          rw [pmbf_dirac_w_ne (Ne.symm hne), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ (x i)) hnot
    _ = ∑ x : Fin n → X, ∑ x_i : X,
          ν.w x_i * ((pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x * f x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x_i _ => by ring
    _ = ∑ x_i : X, ∑ x : Fin n → X,
          ν.w x_i * ((pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x * f x) :=
        Finset.sum_comm
    _ = ∑ x_i : X, ν.w x_i *
          (∑ x : Fin n → X, (pmbfPiDist (Function.update μ i (pmbfDirac x_i))).w x * f x) :=
        Finset.sum_congr rfl fun x_i _ => (Finset.mul_sum _ _ _).symm

/-- Exact single-coordinate marginal expectation under `pmbfPiDist`. -/
theorem pmbf_sum_piDist_coord {n : ℕ} {X : Type} [Fintype X]
    (μ : Fin n → ObservationalFidelity.FinDist X) (j : Fin n) (g : X → ℝ) :
    ∑ x : Fin n → X, (pmbfPiDist μ).w x * g (x j) =
      ∑ x_j : X, (μ j).w x_j * g x_j := by
  let h : Fin n → X → ℝ :=
    fun k y => if k = j then (μ k).w y * g y else (μ k).w y
  have hterm : ∀ x : Fin n → X, (pmbfPiDist μ).w x * g (x j) = ∏ k : Fin n, h k (x k) := by
    intro x
    dsimp only [pmbfPiDist]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => h k (x k)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun k => (μ k).w (x k)) (Finset.mem_univ j)]
    have hrest :
        (∏ k ∈ Finset.univ.erase j, h k (x k)) =
          ∏ k ∈ Finset.univ.erase j, (μ k).w (x k) :=
      Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
    rw [hrest]
    dsimp only [h]
    rw [if_pos rfl]
    ring
  calc ∑ x : Fin n → X, (pmbfPiDist μ).w x * g (x j)
      = ∑ x : Fin n → X, ∏ k : Fin n, h k (x k) := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∏ k : Fin n, ∑ y : X, h k y := (Fintype.prod_sum h).symm
    _ = ∑ y : X, h j y := by
        refine Finset.prod_eq_single j ?_ ?_
        · intro k _ hne
          have hk : ∀ y : X, h k y = (μ k).w y := fun y => if_neg hne
          rw [Finset.sum_congr rfl fun y _ => hk y, (μ k).sum_eq_one]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
    _ = ∑ x_j : X, (μ j).w x_j * g x_j :=
        Finset.sum_congr rfl fun y _ => if_pos rfl

/-- Exact pairwise joint probability for distinct coordinates `i ≠ j` under `pmbfPiDist`. -/
theorem pmbf_sum_piDist_pair {n : ℕ} (μ : Fin n → ObservationalFidelity.FinDist Bool)
    {i j : Fin n} (hij : i ≠ j) (b₁ b₂ : Bool) :
    (∑ ω : Fin n → Bool, if ω i = b₁ ∧ ω j = b₂ then (pmbfPiDist μ).w ω else 0) =
      (μ i).w b₁ * (μ j).w b₂ := by
  let h : Fin n → Bool → ℝ := fun k x =>
    if k = i then (if x = b₁ then (μ k).w x else 0)
    else if k = j then (if x = b₂ then (μ k).w x else 0)
    else (μ k).w x
  have hterm : ∀ ω : Fin n → Bool,
      (if ω i = b₁ ∧ ω j = b₂ then (pmbfPiDist μ).w ω else 0) = ∏ k : Fin n, h k (ω k) := by
    intro ω
    by_cases h1 : ω i = b₁
    · by_cases h2 : ω j = b₂
      · rw [if_pos ⟨h1, h2⟩]
        dsimp only [pmbfPiDist]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [h]
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl, if_pos h1]
        · rw [if_neg hki]
          by_cases hkj : k = j
          · subst hkj; rw [if_pos rfl, if_pos h2]
          · rw [if_neg hkj]
      · rw [if_neg (fun hp => h2 hp.2)]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        dsimp only [h]
        rw [if_neg hij.symm, if_pos rfl, if_neg h2]
    · rw [if_neg (fun hp => h1 hp.1)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [h]
      rw [if_pos rfl, if_neg h1]
  have hsum_i : ∑ x : Bool, h i x = (μ i).w b₁ := by
    dsimp only [h]
    rw [Finset.sum_eq_single b₁]
    · rw [if_pos rfl, if_pos rfl]
    · intro x _ hne
      rw [if_pos rfl, if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_univ b₁) hnot
  have hsum_j : ∑ x : Bool, h j x = (μ j).w b₂ := by
    dsimp only [h]
    rw [Finset.sum_eq_single b₂]
    · rw [if_neg hij.symm, if_pos rfl, if_pos rfl]
    · intro x _ hne
      rw [if_neg hij.symm, if_pos rfl, if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_univ b₂) hnot
  have hjMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : Bool, h k x = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkeq : ∀ x : Bool, h k x = (μ k).w x := fun x => by
      dsimp only [h]
      rw [if_neg hki, if_neg hkj]
    rw [Finset.sum_congr rfl fun x _ => hkeq x, (μ k).sum_eq_one]
  calc (∑ ω : Fin n → Bool, if ω i = b₁ ∧ ω j = b₂ then (pmbfPiDist μ).w ω else 0)
      = ∑ ω : Fin n → Bool, ∏ k : Fin n, h k (ω k) := Finset.sum_congr rfl fun ω _ => hterm ω
    _ = ∏ k : Fin n, ∑ x : Bool, h k x := (Fintype.prod_sum h).symm
    _ = (∑ x : Bool, h i x) * ∏ k ∈ Finset.univ.erase i, ∑ x : Bool, h k x :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = (∑ x : Bool, h i x) *
          ((∑ x : Bool, h j x) * ∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : Bool, h k x) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjMem]
    _ = (μ i).w b₁ * (μ j).w b₂ := by
        rw [hsum_i, hsum_j, hrest, mul_one]

/-- Product of Dirac distributions concentrates total mass on the deterministic profile `a₀`. -/
theorem pmbf_sum_piDist_dirac {n : ℕ} {X : Type} [Fintype X]
    (a₀ : Fin n → X) (f : (Fin n → X) → ℝ) :
    ∑ a : Fin n → X, (pmbfPiDist (fun k => pmbfDirac (a₀ k))).w a * f a = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · have hw1 : (pmbfPiDist (fun k => pmbfDirac (a₀ k))).w a₀ = 1 := by
      dsimp only [pmbfPiDist]
      exact Finset.prod_eq_one fun k _ => pmbf_dirac_w_self (a₀ k)
    rw [hw1, one_mul]
  · intro a _ hne
    have hex : ∃ k : Fin n, a k ≠ a₀ k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨k, hk⟩ := hex
    have hw0 : (pmbfPiDist (fun j => pmbfDirac (a₀ j))).w a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (pmbf_dirac_w_ne hk)
    rw [hw0, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ a₀) hnot

/-- If `f : (Fin n → X) → ℝ` does not depend on coordinate `i`, then its expectation under
    `pmbfPiDist μ` does not depend on `μ i`. -/
theorem pmbf_sum_piDist_indep_coord {n : ℕ} {X : Type} [Fintype X]
    (i : Fin n) (μ₁ μ₂ : Fin n → ObservationalFidelity.FinDist X)
    (hμ : ∀ j : Fin n, j ≠ i → μ₁ j = μ₂ j)
    (f : (Fin n → X) → ℝ)
    (hf : ∀ x y : Fin n → X, (∀ j : Fin n, j ≠ i → x j = y j) → f x = f y) :
    ∑ x : Fin n → X, (pmbfPiDist μ₁).w x * f x =
      ∑ x : Fin n → X, (pmbfPiDist μ₂).w x * f x := by
  obtain ⟨x₀⟩ := pmbf_nonempty_of_finDist (μ₁ i)
  let e := pmbfSplitAt (X := X) i
  have hrewrite : ∀ (μ : Fin n → ObservationalFidelity.FinDist X),
      ∑ x : Fin n → X, (pmbfPiDist μ).w x * f x =
        ∑ r : {j : Fin n // j ≠ i} → X,
          (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (x₀, r) j)) * f (e.symm (x₀, r)) := by
    intro μ
    calc ∑ x : Fin n → X, (pmbfPiDist μ).w x * f x
        = ∑ p : X × ({j : Fin n // j ≠ i} → X),
            (pmbfPiDist μ).w (e.symm p) * f (e.symm p) :=
          Fintype.sum_equiv e _ _ (fun x => by rw [e.symm_apply_apply])
      _ = ∑ x_i : X, ∑ r : {j : Fin n // j ≠ i} → X,
            (pmbfPiDist μ).w (e.symm (x_i, r)) * f (e.symm (x_i, r)) :=
          Fintype.sum_prod_type _
      _ = ∑ r : {j : Fin n // j ≠ i} → X, ∑ x_i : X,
            (pmbfPiDist μ).w (e.symm (x_i, r)) * f (e.symm (x_i, r)) :=
          Finset.sum_comm
      _ = ∑ r : {j : Fin n // j ≠ i} → X,
            (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (x₀, r) j)) * f (e.symm (x₀, r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hinner : ∀ x_i : X,
              (pmbfPiDist μ).w (e.symm (x_i, r)) * f (e.symm (x_i, r)) =
                (μ i).w x_i *
                  ((∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (x₀, r) j)) *
                    f (e.symm (x₀, r))) := by
            intro x_i
            have hfEq : f (e.symm (x_i, r)) = f (e.symm (x₀, r)) :=
              hf _ _ fun j hj => by
                rw [pmbf_splitAt_symm_ne i x_i r hj, pmbf_splitAt_symm_ne i x₀ r hj]
            have hwEq :
                (pmbfPiDist μ).w (e.symm (x_i, r)) =
                  (μ i).w x_i * ∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (x₀, r) j) := by
              dsimp only [pmbfPiDist]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                pmbf_splitAt_symm_self]
              congr 1
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ i := Finset.ne_of_mem_erase hj
              rw [pmbf_splitAt_symm_ne i x_i r hne, pmbf_splitAt_symm_ne i x₀ r hne]
            rw [hfEq, hwEq]
            ring
          rw [Finset.sum_congr rfl fun x_i _ => hinner x_i, ← Finset.sum_mul,
            (μ i).sum_eq_one, one_mul]
  rw [hrewrite μ₁, hrewrite μ₂]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [hμ j (Finset.ne_of_mem_erase hj)]

/-- Mother structure for an `n`-player discounted repeated game with imperfect private
    monitoring: each action profile `a : Fin n → A` induces a joint private signal law
    `privSigDist a : FinDist (Fin n → Ω)` where player `i` observes only `ω i`.
    Contains zero equilibrium or separation conclusions in its fields. -/
structure PmbfPrivateGame (n : ℕ) (A Ω : Type)
    [Fintype A] [Nonempty A] [Fintype Ω] where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  bound : ℝ
  hbound : 0 ≤ bound
  stageReturn : Fin n → (Fin n → A) → ℝ
  hstageBound : ∀ i a, |stageReturn i a| ≤ bound
  privSigDist : (Fin n → A) → ObservationalFidelity.FinDist (Fin n → Ω)

/-- Diagonal signal embedding of any `ConstructiveSynthesis.APS.PublicGame` into
    `PmbfPrivateGame` by broadcasting the public signal `y : Y` identically to all `n`
    players (`fun y _ => y`). -/
noncomputable def pmbfOfPublicGame {n : ℕ} {A Y : Type}
    [Fintype A] [Nonempty A] [Fintype Y]
    (G : ConstructiveSynthesis.APS.PublicGame n (fun _ => A) Y) :
    PmbfPrivateGame n A Y where
  δ := G.δ
  hδ0 := G.hδ0
  hδ1 := G.hδ1
  bound := G.bound
  hbound := G.hbound
  stageReturn := G.stageReturn
  hstageBound := G.hstageBound
  privSigDist a := ObservationalFidelity.pushforward (fun y : Y => fun _ : Fin n => y) (G.sigDist a)

/-- In `pmbfOfPublicGame G`, every player `i`'s marginal private signal law equals `G.sigDist a`. -/
theorem pmbf_ofPublicGame_marginal_eq {n : ℕ} {A Y : Type}
    [Fintype A] [Nonempty A] [Fintype Y]
    (G : ConstructiveSynthesis.APS.PublicGame n (fun _ => A) Y)
    (a : Fin n → A) (i : Fin n) :
    ObservationalFidelity.pushforward (fun ω : Fin n → Y => ω i)
      ((pmbfOfPublicGame G).privSigDist a) = G.sigDist a := by
  dsimp only [pmbfOfPublicGame]
  rw [← ObservationalFidelity.pushforward_comp]
  refine ObservationalFidelity.FinDist.ext fun y => ?_
  dsimp only [ObservationalFidelity.pushforward, FiniteProb.pushforward, Function.comp]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro u _ hne
    exact if_neg hne
  · intro hnot
    exact absurd (Finset.mem_univ y) hnot

/-- In `pmbfOfPublicGame G`, one-step discounted evaluation against diagonal continuations
    coincides identically with `ConstructiveSynthesis.APS.evalReturn`. -/
theorem pmbf_ofPublicGame_eval_eq {n : ℕ} {A Y : Type}
    [Fintype A] [Nonempty A] [Fintype Y]
    (G : ConstructiveSynthesis.APS.PublicGame n (fun _ => A) Y)
    (a : Fin n → A) (w : Y → ConstructiveSynthesis.APS.BoxVec n G.bound) (i : Fin n) :
    (1 - (pmbfOfPublicGame G).δ) * (pmbfOfPublicGame G).stageReturn i a +
      (pmbfOfPublicGame G).δ *
        ∑ ω : Fin n → Y, ((pmbfOfPublicGame G).privSigDist a).w ω * (w (ω i)).1 i =
      ConstructiveSynthesis.APS.evalReturn G a w i := by
  dsimp only [pmbfOfPublicGame, ConstructiveSynthesis.APS.evalReturn]
  rw [pmbf_sum_pushforward_mul (fun y : Y => fun _ : Fin n => y) (G.sigDist a)
    (fun ω : Fin n → Y => (w (ω i)).1 i)]

/-- Strictly private finite-state automaton strategy profile over private state space `Q`:
    player `i`'s action law `act i (q i)` and transition law `trans i (q i) (a i) (ω i)`
    depend ONLY on player `i`'s own state, action, and private signal. -/
structure PmbfPrivateAutomaton {n : ℕ} {A Ω : Type}
    [Fintype A] [Nonempty A] [Fintype Ω]
    (_G : PmbfPrivateGame n A Ω) (Q : Type) [Fintype Q] where
  act : Fin n → Q → ObservationalFidelity.FinDist A
  trans : Fin n → Q → A → Ω → ObservationalFidelity.FinDist Q

/-- On-path joint action distribution induced by `M` at state profile `q`. -/
noncomputable def pmbfJointAct {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    {G : PmbfPrivateGame n A Ω} (M : PmbfPrivateAutomaton G Q)
    (q : Fin n → Q) : ObservationalFidelity.FinDist (Fin n → A) :=
  pmbfPiDist fun j => M.act j (q j)

/-- Joint action distribution when player `i` deviates to `ν : FinDist A` while opponents
    follow `M` at state profile `q`. -/
noncomputable def pmbfDevJointAct {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    {G : PmbfPrivateGame n A Ω} (M : PmbfPrivateAutomaton G Q)
    (q : Fin n → Q) (i : Fin n) (ν : ObservationalFidelity.FinDist A) :
    ObservationalFidelity.FinDist (Fin n → A) :=
  pmbfPiDist (Function.update (fun j => M.act j (q j)) i ν)

/-- Joint next-state distribution induced by strictly private transitions `M.trans`. -/
noncomputable def pmbfJointTrans {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    {G : PmbfPrivateGame n A Ω} (M : PmbfPrivateAutomaton G Q)
    (q : Fin n → Q) (a : Fin n → A) (ω : Fin n → Ω) :
    ObservationalFidelity.FinDist (Fin n → Q) :=
  pmbfPiDist fun j => M.trans j (q j) (a j) (ω j)

/-- One-step on-path Bellman evaluation of `V` under `M` at state profile `q` for player `i`. -/
noncomputable def pmbfEvalOnPath {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (q : Fin n → Q) (i : Fin n) : ℝ :=
  (1 - G.δ) * (∑ a : Fin n → A, (pmbfJointAct M q).w a * G.stageReturn i a) +
    G.δ * ∑ a : Fin n → A, (pmbfJointAct M q).w a *
      ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
        ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i

/-- One-step unilateral deviation evaluation when player `i` plays `ν : FinDist A` at state
    profile `q` while opponents follow `M`. -/
noncomputable def pmbfEvalDev {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (q : Fin n → Q) (i : Fin n) (ν : ObservationalFidelity.FinDist A) : ℝ :=
  (1 - G.δ) * (∑ a : Fin n → A, (pmbfDevJointAct M q i ν).w a * G.stageReturn i a) +
    G.δ * ∑ a : Fin n → A, (pmbfDevJointAct M q i ν).w a *
      ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
        ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i

theorem pmbf_evalDev_self {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (q : Fin n → Q) (i : Fin n) :
    pmbfEvalDev G M V q i (M.act i (q i)) = pmbfEvalOnPath G M V q i := by
  unfold pmbfEvalDev pmbfEvalOnPath pmbfDevJointAct pmbfJointAct
  have hupd : Function.update (fun j => M.act j (q j)) i (M.act i (q i)) =
      fun j => M.act j (q j) := Function.update_eq_self i (fun j => M.act j (q j))
  rw [hupd]

/-- Mixed one-step unilateral evaluation averages over pure actions `a_i : A`. -/
theorem pmbf_evalDev_eq_sum_pure {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (q : Fin n → Q) (i : Fin n) (ν : ObservationalFidelity.FinDist A) :
    pmbfEvalDev G M V q i ν =
      ∑ a_i : A, ν.w a_i * pmbfEvalDev G M V q i (pmbfDirac a_i) := by
  unfold pmbfEvalDev pmbfDevJointAct
  rw [pmbf_sum_piDist_update (fun j => M.act j (q j)) i ν (fun a => G.stageReturn i a),
    pmbf_sum_piDist_update (fun j => M.act j (q j)) i ν
      (fun a => ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
        ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a_i _ => by ring

/-- Discounted `T`-horizon expected return from automaton state profile `q` under `M`,
    defined structurally by `Nat.rec`. -/
noncomputable def pmbfHorizonReturn {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (T : ℕ) (q : Fin n → Q) (i : Fin n) : ℝ :=
  Nat.rec (motive := fun _ => (Fin n → Q) → Fin n → ℝ)
    (fun _ _ => 0)
    (fun _ rec q' i' =>
      (1 - G.δ) * (∑ a : Fin n → A, (pmbfJointAct M q').w a * G.stageReturn i' a) +
        G.δ * ∑ a : Fin n → A, (pmbfJointAct M q').w a *
          ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
            ∑ q'' : Fin n → Q, (pmbfJointTrans M q' a ω).w q'' * rec q'' i')
    T q i

theorem pmbf_horizonReturn_zero {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (q : Fin n → Q) (i : Fin n) :
    pmbfHorizonReturn G M 0 q i = 0 := rfl

theorem pmbf_horizonReturn_succ {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (T : ℕ) (q : Fin n → Q) (i : Fin n) :
    pmbfHorizonReturn G M (T + 1) q i =
      (1 - G.δ) * (∑ a : Fin n → A, (pmbfJointAct M q).w a * G.stageReturn i a) +
        G.δ * ∑ a : Fin n → A, (pmbfJointAct M q).w a *
          ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
            ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
              pmbfHorizonReturn G M T q' i := rfl

/-- Discounted `T`-horizon expected return for an arbitrary multi-period private-history
    unilateral deviation `σ_i' : List (A × Ω) → FinDist A` of player `i`, starting from
    private history `h_i` and opponent automaton states `q` (defined by `Nat.rec`). -/
noncomputable def pmbfDevHorizonReturn {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (i : Fin n) (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A)
    (h_i : List (A × Ω)) (T : ℕ) (q : Fin n → Q) : ℝ :=
  Nat.rec (motive := fun _ => List (A × Ω) → (Fin n → Q) → ℝ)
    (fun _ _ => 0)
    (fun _ rec h' q' =>
      (1 - G.δ) *
          (∑ a : Fin n → A, (pmbfDevJointAct M q' i (σ_i' h')).w a * G.stageReturn i a) +
        G.δ * ∑ a : Fin n → A, (pmbfDevJointAct M q' i (σ_i' h')).w a *
          ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
            ∑ q'' : Fin n → Q, (pmbfJointTrans M q' a ω).w q'' *
              rec (h' ++ [(a i, ω i)]) q'')
    T h_i q

theorem pmbf_devHorizonReturn_zero {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (i : Fin n) (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A)
    (h_i : List (A × Ω)) (q : Fin n → Q) :
    pmbfDevHorizonReturn G M i σ_i' h_i 0 q = 0 := rfl

theorem pmbf_devHorizonReturn_succ {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (i : Fin n) (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A)
    (h_i : List (A × Ω)) (T : ℕ) (q : Fin n → Q) :
    pmbfDevHorizonReturn G M i σ_i' h_i (T + 1) q =
      (1 - G.δ) *
          (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a * G.stageReturn i a) +
        G.δ * ∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
          ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
            ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
              pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q' := rfl

/-- Player `i`'s unilateral deviation return `pmbfDevHorizonReturn` depends ONLY on opponents'
    states `q_{-i}`, never on player `i`'s own automaton state `q i`. -/
theorem pmbf_devHorizonReturn_indep_own_state {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (i : Fin n) (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A) :
    ∀ (T : ℕ) (h_i : List (A × Ω)) (q₁ q₂ : Fin n → Q),
      (∀ j : Fin n, j ≠ i → q₁ j = q₂ j) →
      pmbfDevHorizonReturn G M i σ_i' h_i T q₁ = pmbfDevHorizonReturn G M i σ_i' h_i T q₂
  | 0, _, _, _, _ => rfl
  | T + 1, h_i, q₁, q₂, hq => by
      rw [pmbf_devHorizonReturn_succ, pmbf_devHorizonReturn_succ]
      have hact : pmbfDevJointAct M q₁ i (σ_i' h_i) = pmbfDevJointAct M q₂ i (σ_i' h_i) := by
        unfold pmbfDevJointAct
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji, Function.update_of_ne hji, hq j hji]
      rw [hact]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      refine pmbf_sum_piDist_indep_coord i _ _ ?_ _ ?_
      · intro j hji
        rw [hq j hji]
      · intro q₁' q₂' hq'
        exact pmbf_devHorizonReturn_indep_own_state G M i σ_i' T (h_i ++ [(a i, ω i)]) q₁' q₂' hq'

/-- Independent one-step belief-free equilibrium predicate on `(G, M, V)`:
    1. One-step Bellman decomposition `(V q).1 i = pmbfEvalOnPath G M V q i` for every
       state profile `q` and player `i`;
    2. One-step unilateral optimality against EVERY opponent state profile `q` and EVERY
       pure action `a_i : A`. -/
def PmbfIsBeliefFreeStep {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound) : Prop :=
  (∀ q i, (V q).1 i = pmbfEvalOnPath G M V q i) ∧
  (∀ q i (a_i : A), pmbfEvalDev G M V q i (pmbfDirac a_i) ≤ (V q).1 i)

/-! ## Section 2: Flagship Theorem 1 — Belief-Free Sequential Equilibrium for All Beliefs -/

/-- Exact geometric tail bound `|pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T`
    from the one-step Bellman equation alone. -/
theorem pmbf_abs_horizonReturn_sub_le {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (hBell : ∀ q i, (V q).1 i = pmbfEvalOnPath G M V q i) :
    ∀ (T : ℕ) (q : Fin n → Q) (i : Fin n),
      |pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T
  | 0, q, i => by
      rw [pmbf_horizonReturn_zero, zero_sub, abs_neg, pow_zero, mul_one]
      exact (V q).2 i
  | T + 1, q, i => by
      have hdiff :
          pmbfHorizonReturn G M (T + 1) q i - (V q).1 i =
            G.δ * ∑ a : Fin n → A, (pmbfJointAct M q).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i) := by
        rw [pmbf_horizonReturn_succ, hBell q i]
        unfold pmbfEvalOnPath
        have hsubA :
            (∑ a : Fin n → A, (pmbfJointAct M q).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    pmbfHorizonReturn G M T q' i) -
              (∑ a : Fin n → A, (pmbfJointAct M q).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) =
              ∑ a : Fin n → A, (pmbfJointAct M q).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    (pmbfHorizonReturn G M T q' i - (V q').1 i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun q' _ => by ring
        rw [← hsubA]
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
      have hsumQ : ∀ (a : Fin n → A) (ω : Fin n → Ω),
          |∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
              (pmbfHorizonReturn G M T q' i - (V q').1 i)| ≤ G.bound * G.δ ^ T := by
        intro a ω
        calc |∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                (pmbfHorizonReturn G M T q' i - (V q').1 i)|
            ≤ ∑ q' : Fin n → Q, |(pmbfJointTrans M q a ω).w q' *
                (pmbfHorizonReturn G M T q' i - (V q').1 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                |pmbfHorizonReturn G M T q' i - (V q').1 i| := by
                refine Finset.sum_congr rfl fun q' _ => ?_
                rw [abs_mul, abs_of_nonneg ((pmbfJointTrans M q a ω).nonneg q')]
          _ ≤ ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (G.bound * G.δ ^ T) :=
                Finset.sum_le_sum fun q' _ =>
                  mul_le_mul_of_nonneg_left
                    (pmbf_abs_horizonReturn_sub_le G M V hBell T q' i)
                    ((pmbfJointTrans M q a ω).nonneg q')
          _ = (∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q') * (G.bound * G.δ ^ T) :=
                (Finset.sum_mul _ _ _).symm
          _ = G.bound * G.δ ^ T := by
                rw [(pmbfJointTrans M q a ω).sum_eq_one, one_mul]
      have hsumΩ : ∀ a : Fin n → A,
          |∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
              ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                (pmbfHorizonReturn G M T q' i - (V q').1 i)| ≤ G.bound * G.δ ^ T := by
        intro a
        calc |∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i)|
            ≤ ∑ ω : Fin n → Ω, |(G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                |∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i)| := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [abs_mul, abs_of_nonneg ((G.privSigDist a).nonneg ω)]
          _ ≤ ∑ ω : Fin n → Ω, (G.privSigDist a).w ω * (G.bound * G.δ ^ T) :=
                Finset.sum_le_sum fun ω _ =>
                  mul_le_mul_of_nonneg_left (hsumQ a ω) ((G.privSigDist a).nonneg ω)
          _ = (∑ ω : Fin n → Ω, (G.privSigDist a).w ω) * (G.bound * G.δ ^ T) :=
                (Finset.sum_mul _ _ _).symm
          _ = G.bound * G.δ ^ T := by
                rw [(G.privSigDist a).sum_eq_one, one_mul]
      have hsumA :
          |∑ a : Fin n → A, (pmbfJointAct M q).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i)| ≤ G.bound * G.δ ^ T := by
        calc |∑ a : Fin n → A, (pmbfJointAct M q).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    (pmbfHorizonReturn G M T q' i - (V q').1 i)|
            ≤ ∑ a : Fin n → A, |(pmbfJointAct M q).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    (pmbfHorizonReturn G M T q' i - (V q').1 i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin n → A, (pmbfJointAct M q).w a *
                |∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    (pmbfHorizonReturn G M T q' i - (V q').1 i)| := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [abs_mul, abs_of_nonneg ((pmbfJointAct M q).nonneg a)]
          _ ≤ ∑ a : Fin n → A, (pmbfJointAct M q).w a * (G.bound * G.δ ^ T) :=
                Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (hsumΩ a) ((pmbfJointAct M q).nonneg a)
          _ = (∑ a : Fin n → A, (pmbfJointAct M q).w a) * (G.bound * G.δ ^ T) :=
                (Finset.sum_mul _ _ _).symm
          _ = G.bound * G.δ ^ T := by
                rw [(pmbfJointAct M q).sum_eq_one, one_mul]
      calc G.δ * |∑ a : Fin n → A, (pmbfJointAct M q).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  (pmbfHorizonReturn G M T q' i - (V q').1 i)|
          ≤ G.δ * (G.bound * G.δ ^ T) := mul_le_mul_of_nonneg_left hsumA (le_of_lt G.hδ0)
        _ = G.bound * G.δ ^ (T + 1) := by rw [pow_succ]; ring

/-- On-path infinite-horizon convergence `pmbfHorizonReturn G M T q i → (V q).1 i`. -/
theorem pmbf_horizonReturn_tendsto {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (hBell : ∀ q i, (V q).1 i = pmbfEvalOnPath G M V q i)
    (q : Fin n → Q) (i : Fin n) :
    Filter.Tendsto (fun T => pmbfHorizonReturn G M T q i) Filter.atTop (nhds ((V q).1 i)) := by
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => G.bound * G.δ ^ T) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul G.bound
  have hlo : Filter.Tendsto (fun T : ℕ => (V q).1 i - G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V q).1 i)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub htail
  have hhi : Filter.Tendsto (fun T : ℕ => (V q).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V q).1 i)) := by
    simpa [add_zero] using tendsto_const_nhds.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro T
    have hb := abs_sub_le_iff.mp (pmbf_abs_horizonReturn_sub_le G M V hBell T q i)
    linarith [hb.2]
  · intro T
    have hb := abs_sub_le_iff.mp (pmbf_abs_horizonReturn_sub_le G M V hBell T q i)
    linarith [hb.1]

/-- Pointwise-in-`q` multi-period deviation bound from 1-step `PmbfIsBeliefFreeStep` alone,
    requiring zero Bayesian posterior conditioning. -/
theorem pmbf_devHorizonReturn_le {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (hBF : PmbfIsBeliefFreeStep G M V)
    (i : Fin n) (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A) :
    ∀ (T : ℕ) (h_i : List (A × Ω)) (q : Fin n → Q),
      pmbfDevHorizonReturn G M i σ_i' h_i T q ≤ (V q).1 i + G.bound * G.δ ^ T
  | 0, _, q => by
      rw [pmbf_devHorizonReturn_zero, pow_zero, mul_one]
      have hneg := (abs_le.mp ((V q).2 i)).1
      linarith
  | T + 1, h_i, q => by
      rw [pmbf_devHorizonReturn_succ]
      have hsumQ : ∀ (a : Fin n → A) (ω : Fin n → Ω),
          ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
              pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q' ≤
            (∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
              G.bound * G.δ ^ T := by
        intro a ω
        calc ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q'
            ≤ ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                ((V q').1 i + G.bound * G.δ ^ T) :=
              Finset.sum_le_sum fun q' _ =>
                mul_le_mul_of_nonneg_left
                  (pmbf_devHorizonReturn_le G M V hBF i σ_i' T (h_i ++ [(a i, ω i)]) q')
                  ((pmbfJointTrans M q a ω).nonneg q')
          _ = (∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                (∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q') * (G.bound * G.δ ^ T) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                G.bound * G.δ ^ T := by
              rw [(pmbfJointTrans M q a ω).sum_eq_one, one_mul]
      have hsumΩ : ∀ a : Fin n → A,
          ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
              ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q' ≤
            (∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
              ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
              G.bound * G.δ ^ T := by
        intro a
        calc ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q'
            ≤ ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ((∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                  G.bound * G.δ ^ T) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hsumQ a ω) ((G.privSigDist a).nonneg ω)
          _ = (∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                (∑ ω : Fin n → Ω, (G.privSigDist a).w ω) * (G.bound * G.δ ^ T) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                G.bound * G.δ ^ T := by
              rw [(G.privSigDist a).sum_eq_one, one_mul]
      have hsumA :
          ∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                  pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q' ≤
            (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
              G.bound * G.δ ^ T := by
        calc ∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' *
                    pmbfDevHorizonReturn G M i σ_i' (h_i ++ [(a i, ω i)]) T q'
            ≤ ∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
                ((∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                  G.bound * G.δ ^ T) :=
              Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left (hsumΩ a) ((pmbfDevJointAct M q i (σ_i' h_i)).nonneg a)
          _ = (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a) *
                  (G.bound * G.δ ^ T) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
                ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                  ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i) +
                G.bound * G.δ ^ T := by
              rw [(pmbfDevJointAct M q i (σ_i' h_i)).sum_eq_one, one_mul]
      have hStepIC : pmbfEvalDev G M V q i (σ_i' h_i) ≤ (V q).1 i := by
        rw [pmbf_evalDev_eq_sum_pure]
        calc ∑ a_i : A, (σ_i' h_i).w a_i * pmbfEvalDev G M V q i (pmbfDirac a_i)
            ≤ ∑ a_i : A, (σ_i' h_i).w a_i * (V q).1 i :=
              Finset.sum_le_sum fun a_i _ =>
                mul_le_mul_of_nonneg_left (hBF.2 q i a_i) ((σ_i' h_i).nonneg a_i)
          _ = (∑ a_i : A, (σ_i' h_i).w a_i) * (V q).1 i := (Finset.sum_mul _ _ _).symm
          _ = (V q).1 i := by rw [(σ_i' h_i).sum_eq_one, one_mul]
      have hmul := mul_le_mul_of_nonneg_left hsumA (le_of_lt G.hδ0)
      have hev : pmbfEvalDev G M V q i (σ_i' h_i) =
          (1 - G.δ) *
              (∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a * G.stageReturn i a) +
            G.δ * ∑ a : Fin n → A, (pmbfDevJointAct M q i (σ_i' h_i)).w a *
              ∑ ω : Fin n → Ω, (G.privSigDist a).w ω *
                ∑ q' : Fin n → Q, (pmbfJointTrans M q a ω).w q' * (V q').1 i := rfl
      have hpow : G.δ * (G.bound * G.δ ^ T) = G.bound * G.δ ^ (T + 1) := by
        rw [pow_succ]; ring
      rw [mul_add, hpow] at hmul
      linarith

/-- **Flagship Theorem 1 (`pmbf_belief_free_sequential_eq_for_all_beliefs`):**
    From the one-step belief-free condition `PmbfIsBeliefFreeStep G M V` ALONE:
    1. Every finite-horizon on-path return converges geometrically to `(V q).1 i`
       (`|pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T` and
       `Filter.Tendsto ... (nhds ((V q).1 i))`);
    2. Every multi-period private-history unilateral deviation `σ_i' : List (A × Ω) → FinDist A`
       satisfies the pointwise-in-`q` bound `pmbfDevHorizonReturn ... T q ≤ (V q).1 i + G.bound * G.δ ^ T`
       (no Bayesian posterior division);
    3. For EVERY prior belief `β : FinDist (Fin n → Q)`, on-path expected return converges to
       `∑ q, β.w q * (V q).1 i`, and EVERY multi-period unilateral private-history deviation
       `σ_i'` achieves expected infinite-horizon return `≤ ∑ q, β.w q * (V q).1 i`. -/
theorem pmbf_belief_free_sequential_eq_for_all_beliefs {n : ℕ} {A Ω Q : Type}
    [Fintype A] [Nonempty A] [Fintype Ω] [Fintype Q]
    (G : PmbfPrivateGame n A Ω) (M : PmbfPrivateAutomaton G Q)
    (V : (Fin n → Q) → ConstructiveSynthesis.APS.BoxVec n G.bound)
    (hBF : PmbfIsBeliefFreeStep G M V) :
    (∀ (T : ℕ) (q : Fin n → Q) (i : Fin n),
      |pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T) ∧
    (∀ (q : Fin n → Q) (i : Fin n),
      Filter.Tendsto (fun T => pmbfHorizonReturn G M T q i) Filter.atTop (nhds ((V q).1 i))) ∧
    (∀ (i : Fin n) (β : ObservationalFidelity.FinDist (Fin n → Q)),
      Filter.Tendsto (fun T => ∑ q : Fin n → Q, β.w q * pmbfHorizonReturn G M T q i)
        Filter.atTop (nhds (∑ q : Fin n → Q, β.w q * (V q).1 i)) ∧
      ∀ (σ_i' : List (A × Ω) → ObservationalFidelity.FinDist A),
        (∀ (T : ℕ) (h_i : List (A × Ω)) (q : Fin n → Q),
          pmbfDevHorizonReturn G M i σ_i' h_i T q ≤ (V q).1 i + G.bound * G.δ ^ T) ∧
        (∀ (T : ℕ),
          ∑ q : Fin n → Q, β.w q * pmbfDevHorizonReturn G M i σ_i' [] T q ≤
            (∑ q : Fin n → Q, β.w q * (V q).1 i) + G.bound * G.δ ^ T) ∧
        (∀ v_dev : ℝ,
          Filter.Tendsto
            (fun T => ∑ q : Fin n → Q, β.w q * pmbfDevHorizonReturn G M i σ_i' [] T q)
            Filter.atTop (nhds v_dev) →
          v_dev ≤ ∑ q : Fin n → Q, β.w q * (V q).1 i)) := by
  have hTail : ∀ (T : ℕ) (q : Fin n → Q) (i : Fin n),
      |pmbfHorizonReturn G M T q i - (V q).1 i| ≤ G.bound * G.δ ^ T :=
    pmbf_abs_horizonReturn_sub_le G M V hBF.1
  have hLim : ∀ (q : Fin n → Q) (i : Fin n),
      Filter.Tendsto (fun T => pmbfHorizonReturn G M T q i) Filter.atTop (nhds ((V q).1 i)) :=
    pmbf_horizonReturn_tendsto G M V hBF.1
  refine ⟨hTail, hLim, ?_⟩
  intro i β
  refine ⟨?_, ?_⟩
  · exact tendsto_finsetSum Finset.univ fun q _ => (hLim q i).const_mul (β.w q)
  · intro σ_i'
    have hPt : ∀ (T : ℕ) (h_i : List (A × Ω)) (q : Fin n → Q),
        pmbfDevHorizonReturn G M i σ_i' h_i T q ≤ (V q).1 i + G.bound * G.δ ^ T :=
      pmbf_devHorizonReturn_le G M V hBF i σ_i'
    have hBeta : ∀ T : ℕ,
        ∑ q : Fin n → Q, β.w q * pmbfDevHorizonReturn G M i σ_i' [] T q ≤
          (∑ q : Fin n → Q, β.w q * (V q).1 i) + G.bound * G.δ ^ T := by
      intro T
      calc ∑ q : Fin n → Q, β.w q * pmbfDevHorizonReturn G M i σ_i' [] T q
          ≤ ∑ q : Fin n → Q, β.w q * ((V q).1 i + G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun q _ =>
              mul_le_mul_of_nonneg_left (hPt T [] q) (β.nonneg q)
        _ = (∑ q : Fin n → Q, β.w q * (V q).1 i) +
              (∑ q : Fin n → Q, β.w q) * (G.bound * G.δ ^ T) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ q : Fin n → Q, β.w q * (V q).1 i) + G.bound * G.δ ^ T := by
            rw [β.sum_eq_one, one_mul]
    refine ⟨hPt, hBeta, ?_⟩
    intro v_dev hv_dev
    have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
    have hBoundLim : Filter.Tendsto
        (fun T : ℕ => (∑ q : Fin n → Q, β.w q * (V q).1 i) + G.bound * G.δ ^ T)
        Filter.atTop (nhds (∑ q : Fin n → Q, β.w q * (V q).1 i)) := by
      simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul G.bound)
    exact le_of_tendsto_of_tendsto' hv_dev hBoundLim hBeta

/-! ## Section 3: Concrete Ely–Välimäki 2-State Co-Governance Automaton & Failure Walls -/

/-- Parameter specification for the 2-guardian noisy private-monitoring co-governance game
    (`s > 0`, `b > 0`, `l ≥ b`, private flip error `ε ∈ (0, 1/2)`, discount `δ ∈ (0, 1)`). -/
structure PmbfEVSpec where
  s : ℝ
  hs : 0 < s
  b : ℝ
  hb : 0 < b
  l : ℝ
  hbl : b ≤ l
  ε : ℝ
  hε0 : 0 < ε
  hεhalf : ε < 1 / 2
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1

/-- 2-guardian stage payoff matrix:
    `(C, C) ↦ (s, s)`, `(D, C) ↦ (s + b, -l)`, `(C, D) ↦ (-l, s + b)`, `(D, D) ↦ (0, 0)`. -/
def pmbfEVStageReturn (P : PmbfEVSpec) (i : Fin 2) (a : Fin 2 → Bool) : ℝ :=
  match a i, a (1 - i) with
  | true, true => P.s
  | false, true => P.s + P.b
  | true, false => -P.l
  | false, false => 0

/-- Private noisy monitoring distribution on `Fin 2 → Bool` with flip error `ε ∈ (0, 1/2)`:
    guardian `i` observes `good` (`true`) with probability `1 - ε` if opponent `1 - i`
    cooperates (`true`), and with probability `ε` if opponent `1 - i` defects (`false`). -/
noncomputable def pmbfEVPrivSigDist (ε : ℝ) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (a : Fin 2 → Bool) : ObservationalFidelity.FinDist (Fin 2 → Bool) :=
  pmbfPiDist fun i : Fin 2 =>
    ConstructiveSynthesis.APS.boolDist (if a (1 - i) then 1 - ε else ε)
      (by split_ifs <;> linarith)
      (by split_ifs <;> linarith)

/-- Concrete `PmbfPrivateGame 2 Bool Bool` for the 2-guardian Ely–Välimäki co-governance game. -/
noncomputable def pmbfEVGame (P : PmbfEVSpec) : PmbfPrivateGame 2 Bool Bool where
  δ := P.δ
  hδ0 := P.hδ0
  hδ1 := P.hδ1
  bound := P.s + P.b + P.l
  hbound := by linarith [P.hs, P.hb, P.hbl]
  stageReturn := pmbfEVStageReturn P
  hstageBound := by
    intro i a
    unfold pmbfEVStageReturn
    cases a i <;> cases a (1 - i) <;> rw [abs_le] <;> constructor <;>
      linarith [P.hs, P.hb, P.hbl]
  privSigDist := pmbfEVPrivSigDist P.ε P.hε0 P.hεhalf

/-- Closed-form Ely–Välimäki good-state continuation value `V_G = s - (ε / (1 - 2*ε)) * b`. -/
noncomputable def pmbfEVValG (s b ε : ℝ) : ℝ :=
  s - (ε / (1 - 2 * ε)) * b

/-- Closed-form Ely–Välimäki punishment-state continuation value `V_B = (ε / (1 - 2*ε)) * l`. -/
noncomputable def pmbfEVValB (l ε : ℝ) : ℝ :=
  (ε / (1 - 2 * ε)) * l

/-- Exact closed-form Ely–Välimäki state-value gap `ΔV = s - (ε / (1 - 2*ε)) * (b + l)`
    (completely independent of the discount factor `δ`). -/
noncomputable def pmbfDeltaV (s b l ε : ℝ) : ℝ :=
  s - (ε / (1 - 2 * ε)) * (b + l)

/-- Exact critical patience threshold for 2-state belief-free co-governance:
    `pmbfDeltaCritBF s b l ε := l / (l + (1 - 2 * ε) * s - ε * (b + l))`. -/
noncomputable def pmbfDeltaCritBF (s b l ε : ℝ) : ℝ :=
  l / (l + (1 - 2 * ε) * s - ε * (b + l))

theorem pmbf_deltaV_eq_sub (s b l ε : ℝ) :
    pmbfEVValG s b ε - pmbfEVValB l ε = pmbfDeltaV s b l ε := by
  unfold pmbfEVValG pmbfEVValB pmbfDeltaV
  ring

theorem pmbf_one_sub_two_mul_deltaV {s b l ε : ℝ} (hεhalf : ε < 1 / 2) :
    (1 - 2 * ε) * pmbfDeltaV s b l ε = (1 - 2 * ε) * s - ε * (b + l) := by
  have h12ε : 1 - 2 * ε ≠ 0 := by linarith
  unfold pmbfDeltaV
  have h1 : (1 - 2 * ε) * (s - (ε / (1 - 2 * ε)) * (b + l)) =
      (1 - 2 * ε) * s - ((ε / (1 - 2 * ε)) * (1 - 2 * ε)) * (b + l) := by ring
  rw [h1, div_mul_cancel₀ _ h12ε]

/-- Exact noise ceiling characterization: for `ε < 1/2`, `0 < pmbfDeltaV s b l ε` iff
    `ε < s / (2 * s + b + l)`. -/
theorem pmbf_deltaV_pos_iff {s b l ε : ℝ} (hs : 0 < s) (hb : 0 < b) (hbl : b ≤ l)
    (hεhalf : ε < 1 / 2) :
    0 < pmbfDeltaV s b l ε ↔ ε < s / (2 * s + b + l) := by
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hden : 0 < 2 * s + b + l := by linarith
  rw [lt_div_iff₀ hden]
  have hmul := pmbf_one_sub_two_mul_deltaV (s := s) (b := b) (l := l) hεhalf
  have hEq : (1 - 2 * ε) * s - ε * (b + l) = s - ε * (2 * s + b + l) := by ring
  constructor
  · intro hpos
    have hprod : 0 < (1 - 2 * ε) * pmbfDeltaV s b l ε := mul_pos h12ε hpos
    linarith
  · intro hlt
    have hprod : 0 < (1 - 2 * ε) * pmbfDeltaV s b l ε := by linarith
    exact pos_of_mul_pos_right hprod (le_of_lt h12ε)

/-- Exact patience-threshold equivalence: under `ε < s / (2 * s + b + l)`,
    `pmbfDeltaCritBF s b l ε ≤ δ` iff `(1 - δ) * l ≤ δ * ((1 - 2 * ε) * pmbfDeltaV s b l ε)`. -/
theorem pmbf_deltaCritBF_le_iff {s b l ε δ : ℝ} (hs : 0 < s) (hb : 0 < b) (hbl : b ≤ l)
    (hεhalf : ε < 1 / 2) (hεCeil : ε < s / (2 * s + b + l)) :
    pmbfDeltaCritBF s b l ε ≤ δ ↔
      (1 - δ) * l ≤ δ * ((1 - 2 * ε) * pmbfDeltaV s b l ε) := by
  have hΔV : 0 < pmbfDeltaV s b l ε := (pmbf_deltaV_pos_iff hs hb hbl hεhalf).mpr hεCeil
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hmul := pmbf_one_sub_two_mul_deltaV (s := s) (b := b) (l := l) hεhalf
  have hposTerm : 0 < (1 - 2 * ε) * s - ε * (b + l) := by
    rw [← hmul]
    exact mul_pos h12ε hΔV
  have hden : 0 < l + (1 - 2 * ε) * s - ε * (b + l) := by linarith
  unfold pmbfDeltaCritBF
  rw [div_le_iff₀ hden, hmul]
  have hEq :
      δ * (l + (1 - 2 * ε) * s - ε * (b + l)) - l =
        δ * ((1 - 2 * ε) * s - ε * (b + l)) - (1 - δ) * l := by ring
  constructor <;> intro h <;> linarith

/-- Explicit Ely–Välimäki 2-state mixed-transition belief-free automaton on `Q = Bool`
    (`true = G`, `false = B`): plays pure `C` in `G` and pure `D` in `B`, with mixed
    transitions `p_G = 1`, `r_G = 1 - d_G`, `p_B = d_B`, `r_B = 0`. -/
noncomputable def pmbfEVAutomaton (P : PmbfEVSpec)
    (hεCeil : P.ε < P.s / (2 * P.s + P.b + P.l))
    (hδCrit : pmbfDeltaCritBF P.s P.b P.l P.ε ≤ P.δ) :
    PmbfPrivateAutomaton (pmbfEVGame P) Bool :=
  let ΔV : ℝ := pmbfDeltaV P.s P.b P.l P.ε
  let denom : ℝ := P.δ * (1 - 2 * P.ε) * ΔV
  let dG : ℝ := ((1 - P.δ) * P.b) / denom
  let dB : ℝ := ((1 - P.δ) * P.l) / denom
  have hΔV : 0 < ΔV := (pmbf_deltaV_pos_iff P.hs P.hb P.hbl P.hεhalf).mpr hεCeil
  have h12ε : 0 < 1 - 2 * P.ε := by linarith [P.hεhalf]
  have hdenom : 0 < denom := mul_pos (mul_pos P.hδ0 h12ε) hΔV
  have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
  have hdG0 : 0 ≤ dG := div_nonneg (mul_nonneg (le_of_lt h1δ) (le_of_lt P.hb)) (le_of_lt hdenom)
  have hdB0 : 0 ≤ dB := div_nonneg (mul_nonneg (le_of_lt h1δ) (by linarith [P.hb, P.hbl]))
    (le_of_lt hdenom)
  have hcritMul : (1 - P.δ) * P.l ≤ denom := by
    have hc := (pmbf_deltaCritBF_le_iff P.hs P.hb P.hbl P.hεhalf hεCeil).mp hδCrit
    dsimp only [denom, ΔV]
    rw [mul_assoc]
    exact hc
  have hdB1 : dB ≤ 1 := (div_le_one hdenom).mpr hcritMul
  have hdG1 : dG ≤ 1 := by
    have hblMul : (1 - P.δ) * P.b ≤ (1 - P.δ) * P.l :=
      mul_le_mul_of_nonneg_left P.hbl (le_of_lt h1δ)
    exact (div_le_one hdenom).mpr (le_trans hblMul hcritMul)
  { act := fun _ q => pmbfDirac q
    trans := fun _ q _ ω =>
      match q, ω with
      | true, true => ConstructiveSynthesis.APS.boolDist 1 (by norm_num) (by norm_num)
      | true, false =>
          ConstructiveSynthesis.APS.boolDist (1 - dG) (by linarith) (by linarith)
      | false, true => ConstructiveSynthesis.APS.boolDist dB hdB0 hdB1
      | false, false => ConstructiveSynthesis.APS.boolDist 0 (by norm_num) (by norm_num) }

/-- Explicit Ely–Välimäki continuation value map `V(q)_i = if q (1 - i) then V_G else V_B`
    inside `BoxVec 2 (pmbfEVGame P).bound`. -/
noncomputable def pmbfEVValue (P : PmbfEVSpec)
    (hεCeil : P.ε < P.s / (2 * P.s + P.b + P.l)) :
    (Fin 2 → Bool) → ConstructiveSynthesis.APS.BoxVec 2 (pmbfEVGame P).bound :=
  fun q =>
    ⟨fun i => if q (1 - i) then pmbfEVValG P.s P.b P.ε else pmbfEVValB P.l P.ε, fun i => by
      have hΔV : 0 < pmbfDeltaV P.s P.b P.l P.ε :=
        (pmbf_deltaV_pos_iff P.hs P.hb P.hbl P.hεhalf).mpr hεCeil
      have h12ε : 0 < 1 - 2 * P.ε := by linarith [P.hεhalf]
      have hratio : 0 < P.ε / (1 - 2 * P.ε) := div_pos P.hε0 h12ε
      have hlPos : 0 < P.l := lt_of_lt_of_le P.hb P.hbl
      have hvBpos : 0 < pmbfEVValB P.l P.ε := mul_pos hratio hlPos
      have hvGlt : pmbfEVValG P.s P.b P.ε < P.s := by
        unfold pmbfEVValG
        have hbpos : 0 < (P.ε / (1 - 2 * P.ε)) * P.b := mul_pos hratio P.hb
        linarith
      have hdiff := pmbf_deltaV_eq_sub P.s P.b P.l P.ε
      have hvGpos : 0 < pmbfEVValG P.s P.b P.ε := by linarith
      have hvBlt : pmbfEVValB P.l P.ε < P.s := by linarith
      change |if q (1 - i) then pmbfEVValG P.s P.b P.ε else pmbfEVValB P.l P.ε| ≤
        P.s + P.b + P.l
      split_ifs
      · rw [abs_of_pos hvGpos]; linarith [P.hb, P.hbl]
      · rw [abs_of_pos hvBpos]; linarith [P.hb, P.hbl]⟩

theorem pmbf_fin2_opp_ne (i : Fin 2) : (1 - i) ≠ i := by
  fin_cases i <;> decide

theorem pmbf_fin2_opp_opp (i : Fin 2) : 1 - (1 - i) = i := by
  fin_cases i <;> decide

/-- **Concrete Ely–Välimäki Belief-Free Co-Governance Theorem
    (`pmbf_ely_valimaki_belief_free_cogov`):**
    Whenever `ε < s / (2 * s + b + l)` and `pmbfDeltaCritBF s b l ε ≤ δ`:
    1. The state-value gap equals `pmbfDeltaV s b l ε > 0` (independent of `δ`);
    2. Every pure action `a_i : Bool` yields exact indifference `pmbfEvalDev = (V q).1 i`;
    3. `PmbfIsBeliefFreeStep (pmbfEVGame P) (pmbfEVAutomaton P hε hδ) (pmbfEVValue P hε)`
       holds (hence by Flagship Theorem 1, `pmbfEVAutomaton` is a belief-free sequential
       equilibrium for ALL prior beliefs `β` and ALL multi-period private-history deviations). -/
theorem pmbf_ely_valimaki_belief_free_cogov (P : PmbfEVSpec)
    (hεCeil : P.ε < P.s / (2 * P.s + P.b + P.l))
    (hδCrit : pmbfDeltaCritBF P.s P.b P.l P.ε ≤ P.δ) :
    0 < pmbfDeltaV P.s P.b P.l P.ε ∧
    (pmbfEVValue P hεCeil (fun _ => true)).1 0 - (pmbfEVValue P hεCeil (fun _ => false)).1 0 =
      pmbfDeltaV P.s P.b P.l P.ε ∧
    PmbfIsBeliefFreeStep (pmbfEVGame P) (pmbfEVAutomaton P hεCeil hδCrit)
      (pmbfEVValue P hεCeil) := by
  have hΔVpos : 0 < pmbfDeltaV P.s P.b P.l P.ε :=
    (pmbf_deltaV_pos_iff P.hs P.hb P.hbl P.hεhalf).mpr hεCeil
  have hgap :
      (pmbfEVValue P hεCeil (fun _ => true)).1 0 -
        (pmbfEVValue P hεCeil (fun _ => false)).1 0 = pmbfDeltaV P.s P.b P.l P.ε := by
    dsimp only [pmbfEVValue]
    exact pmbf_deltaV_eq_sub P.s P.b P.l P.ε
  have h12ε : 1 - 2 * P.ε ≠ 0 := by linarith [P.hεhalf]
  have hδne : P.δ ≠ 0 := ne_of_gt P.hδ0
  have hΔVne : pmbfDeltaV P.s P.b P.l P.ε ≠ 0 := ne_of_gt hΔVpos
  have hdenNe : P.δ * (1 - 2 * P.ε) * pmbfDeltaV P.s P.b P.l P.ε ≠ 0 :=
    mul_ne_zero (mul_ne_zero hδne h12ε) hΔVne
  let M := pmbfEVAutomaton P hεCeil hδCrit
  let V := pmbfEVValue P hεCeil
  let vG := pmbfEVValG P.s P.b P.ε
  let vB := pmbfEVValB P.l P.ε
  let ΔV := pmbfDeltaV P.s P.b P.l P.ε
  let dG := ((1 - P.δ) * P.b) / (P.δ * (1 - 2 * P.ε) * ΔV)
  let dB := ((1 - P.δ) * P.l) / (P.δ * (1 - 2 * P.ε) * ΔV)
  have hδdG : P.δ * dG * (vG - vB) = (1 - P.δ) * P.b / (1 - 2 * P.ε) := by
    have hsub : vG - vB = ΔV := pmbf_deltaV_eq_sub P.s P.b P.l P.ε
    rw [hsub, eq_div_iff h12ε]
    dsimp only [dG]
    have h1 : P.δ * ((1 - P.δ) * P.b / (P.δ * (1 - 2 * P.ε) * ΔV)) * ΔV * (1 - 2 * P.ε) =
        ((1 - P.δ) * P.b / (P.δ * (1 - 2 * P.ε) * ΔV)) *
          (P.δ * (1 - 2 * P.ε) * ΔV) := by ring
    rw [h1, div_mul_cancel₀ _ hdenNe]
  have hδdB : P.δ * dB * (vG - vB) = (1 - P.δ) * P.l / (1 - 2 * P.ε) := by
    have hsub : vG - vB = ΔV := pmbf_deltaV_eq_sub P.s P.b P.l P.ε
    rw [hsub, eq_div_iff h12ε]
    dsimp only [dB]
    have h1 : P.δ * ((1 - P.δ) * P.l / (P.δ * (1 - 2 * P.ε) * ΔV)) * ΔV * (1 - 2 * P.ε) =
        ((1 - P.δ) * P.l / (P.δ * (1 - 2 * P.ε) * ΔV)) *
          (P.δ * (1 - 2 * P.ε) * ΔV) := by ring
    rw [h1, div_mul_cancel₀ _ hdenNe]
  have hIndiff : ∀ (q : Fin 2 → Bool) (i : Fin 2) (a_i : Bool),
      pmbfEvalDev (pmbfEVGame P) M V q i (pmbfDirac a_i) = (V q).1 i := by
    intro q i a_i
    let j : Fin 2 := 1 - i
    have hji : j ≠ i := pmbf_fin2_opp_ne i
    have hij_opp : 1 - j = i := pmbf_fin2_opp_opp i
    let astar : Fin 2 → Bool := Function.update q i a_i
    have hastar_i : astar i = a_i := Function.update_self i a_i q
    have hastar_j : astar j = q j := Function.update_of_ne hji a_i q
    have hdevAct : pmbfDevJointAct M q i (pmbfDirac a_i) =
        pmbfPiDist (fun k => pmbfDirac (astar k)) := by
      unfold pmbfDevJointAct
      congr 1
      funext k
      by_cases hki : k = i
      · subst hki; simp [astar]
      · rw [Function.update_of_ne hki]
        simp [astar, M, pmbfEVAutomaton, Function.update_of_ne hki]
    unfold pmbfEvalDev
    rw [hdevAct, pmbf_sum_piDist_dirac astar, pmbf_sum_piDist_dirac astar]
    have hInnerQ : ∀ ω : Fin 2 → Bool,
        ∑ q' : Fin 2 → Bool, (pmbfJointTrans M q astar ω).w q' * (V q').1 i =
          ∑ qj' : Bool, (M.trans j (q j) (astar j) (ω j)).w qj' *
            (if qj' then vG else vB) := by
      intro ω
      exact pmbf_sum_piDist_coord (fun k => M.trans k (q k) (astar k) (ω k)) j
        (fun b => if b then vG else vB)
    simp_rw [hInnerQ]
    have hMidΩ :
        ∑ ω : Fin 2 → Bool, ((pmbfEVGame P).privSigDist astar).w ω *
            (∑ qj' : Bool, (M.trans j (q j) (astar j) (ω j)).w qj' *
              (if qj' then vG else vB)) =
          ∑ ωj : Bool,
            (ConstructiveSynthesis.APS.boolDist (if a_i then 1 - P.ε else P.ε)
              (by split_ifs <;> linarith [P.hε0, P.hεhalf])
              (by split_ifs <;> linarith [P.hε0, P.hεhalf])).w ωj *
              (∑ qj' : Bool, (M.trans j (q j) (astar j) ωj).w qj' *
                (if qj' then vG else vB)) := by
      have hcoord := pmbf_sum_piDist_coord
        (fun k : Fin 2 => ConstructiveSynthesis.APS.boolDist (if astar (1 - k) then 1 - P.ε else P.ε)
          (by split_ifs <;> linarith [P.hε0, P.hεhalf])
          (by split_ifs <;> linarith [P.hε0, P.hεhalf]))
        j
        (fun ωj => ∑ qj' : Bool, (M.trans j (q j) (astar j) ωj).w qj' *
          (if qj' then vG else vB))
      change ∑ ω : Fin 2 → Bool, (pmbfEVPrivSigDist P.ε P.hε0 P.hεhalf astar).w ω * _ = _
      unfold pmbfEVPrivSigDist
      rw [hcoord]
      refine Finset.sum_congr rfl fun ωj _ => ?_
      have harg : astar (1 - j) = a_i := by rw [hij_opp, hastar_i]
      simp only [ConstructiveSynthesis.APS.boolDist, harg]
    rw [hMidΩ, ConstructiveSynthesis.APS.sum_boolDist_mul]
    have hstage : (pmbfEVGame P).stageReturn i astar =
        match a_i, q j with
        | true, true => P.s
        | false, true => P.s + P.b
        | true, false => -P.l
        | false, false => 0 := by
      change (match astar i, astar j with
        | true, true => P.s
        | false, true => P.s + P.b
        | true, false => -P.l
        | false, false => 0) = _
      rw [hastar_i, hastar_j]
    have hval : (V q).1 i = if q j then vG else vB := rfl
    have hδeq : (pmbfEVGame P).δ = P.δ := rfl
    rw [hstage, hval, hδeq]
    cases q j with
    | true =>
      have hT : ∑ qj' : Bool, (M.trans j true (astar j) true).w qj' *
          (if qj' then vG else vB) = vG := by
        dsimp only [M, pmbfEVAutomaton]
        rw [ConstructiveSynthesis.APS.sum_boolDist_mul, if_pos rfl, if_neg Bool.false_ne_true]
        ring
      have hF : ∑ qj' : Bool, (M.trans j true (astar j) false).w qj' *
          (if qj' then vG else vB) = vG - dG * (vG - vB) := by
        dsimp only [M, pmbfEVAutomaton]
        rw [ConstructiveSynthesis.APS.sum_boolDist_mul, if_pos rfl, if_neg Bool.false_ne_true]
        dsimp only [dG, ΔV]
        ring
      rw [hT, hF]
      cases a_i with
      | true =>
        dsimp only
        rw [if_pos rfl, if_pos rfl]
        have hstep :
            (1 - P.δ) * P.s +
                P.δ * ((1 - P.ε) * vG + (1 - (1 - P.ε)) * (vG - dG * (vG - vB))) =
              (1 - P.δ) * P.s + P.δ * vG - P.ε * (P.δ * dG * (vG - vB)) := by ring
        rw [hstep, hδdG]
        apply mul_right_cancel₀ h12ε
        dsimp only [vG, pmbfEVValG]
        have hL :
            ((1 - P.δ) * P.s + P.δ * (P.s - P.ε / (1 - 2 * P.ε) * P.b) -
                P.ε * ((1 - P.δ) * P.b / (1 - 2 * P.ε))) * (1 - 2 * P.ε) =
              (1 - P.δ) * P.s * (1 - 2 * P.ε) +
                P.δ * (P.s * (1 - 2 * P.ε) - (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.b) -
                P.ε * (((1 - P.δ) * P.b / (1 - 2 * P.ε)) * (1 - 2 * P.ε)) := by ring
        have hR :
            (P.s - P.ε / (1 - 2 * P.ε) * P.b) * (1 - 2 * P.ε) =
              P.s * (1 - 2 * P.ε) - (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.b := by ring
        rw [hL, hR, div_mul_cancel₀ _ h12ε, div_mul_cancel₀ _ h12ε]
        ring
      | false =>
        dsimp only
        rw [if_neg Bool.false_ne_true, if_pos rfl]
        have hstep :
            (1 - P.δ) * (P.s + P.b) + P.δ * (P.ε * vG + (1 - P.ε) * (vG - dG * (vG - vB))) =
              (1 - P.δ) * (P.s + P.b) + P.δ * vG - (1 - P.ε) * (P.δ * dG * (vG - vB)) := by ring
        rw [hstep, hδdG]
        apply mul_right_cancel₀ h12ε
        dsimp only [vG, pmbfEVValG]
        have hL :
            ((1 - P.δ) * (P.s + P.b) + P.δ * (P.s - P.ε / (1 - 2 * P.ε) * P.b) -
                (1 - P.ε) * ((1 - P.δ) * P.b / (1 - 2 * P.ε))) * (1 - 2 * P.ε) =
              (1 - P.δ) * (P.s + P.b) * (1 - 2 * P.ε) +
                P.δ * (P.s * (1 - 2 * P.ε) - (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.b) -
                (1 - P.ε) * (((1 - P.δ) * P.b / (1 - 2 * P.ε)) * (1 - 2 * P.ε)) := by ring
        have hR :
            (P.s - P.ε / (1 - 2 * P.ε) * P.b) * (1 - 2 * P.ε) =
              P.s * (1 - 2 * P.ε) - (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.b := by ring
        rw [hL, hR, div_mul_cancel₀ _ h12ε, div_mul_cancel₀ _ h12ε]
        ring
    | false =>
      have hT : ∑ qj' : Bool, (M.trans j false (astar j) true).w qj' *
          (if qj' then vG else vB) = vB + dB * (vG - vB) := by
        dsimp only [M, pmbfEVAutomaton]
        rw [ConstructiveSynthesis.APS.sum_boolDist_mul, if_pos rfl, if_neg Bool.false_ne_true]
        dsimp only [dB, ΔV]
        ring
      have hF : ∑ qj' : Bool, (M.trans j false (astar j) false).w qj' *
          (if qj' then vG else vB) = vB := by
        dsimp only [M, pmbfEVAutomaton]
        rw [ConstructiveSynthesis.APS.sum_boolDist_mul, if_pos rfl, if_neg Bool.false_ne_true]
        ring
      rw [hT, hF]
      cases a_i with
      | true =>
        dsimp only
        rw [if_pos rfl, if_neg Bool.false_ne_true]
        have hstep :
            (1 - P.δ) * (-P.l) +
                P.δ * ((1 - P.ε) * (vB + dB * (vG - vB)) + (1 - (1 - P.ε)) * vB) =
              -(1 - P.δ) * P.l + P.δ * vB + (1 - P.ε) * (P.δ * dB * (vG - vB)) := by ring
        rw [hstep, hδdB]
        apply mul_right_cancel₀ h12ε
        dsimp only [vB, pmbfEVValB]
        have hL :
            (-(1 - P.δ) * P.l + P.δ * (P.ε / (1 - 2 * P.ε) * P.l) +
                (1 - P.ε) * ((1 - P.δ) * P.l / (1 - 2 * P.ε))) * (1 - 2 * P.ε) =
              -(1 - P.δ) * P.l * (1 - 2 * P.ε) +
                P.δ * ((P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.l) +
                (1 - P.ε) * (((1 - P.δ) * P.l / (1 - 2 * P.ε)) * (1 - 2 * P.ε)) := by ring
        have hR :
            (P.ε / (1 - 2 * P.ε) * P.l) * (1 - 2 * P.ε) =
              (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.l := by ring
        rw [hL, hR, div_mul_cancel₀ _ h12ε, div_mul_cancel₀ _ h12ε]
        ring
      | false =>
        dsimp only
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        have hstep :
            (1 - P.δ) * 0 + P.δ * (P.ε * (vB + dB * (vG - vB)) + (1 - P.ε) * vB) =
              P.δ * vB + P.ε * (P.δ * dB * (vG - vB)) := by ring
        rw [hstep, hδdB]
        apply mul_right_cancel₀ h12ε
        dsimp only [vB, pmbfEVValB]
        have hL :
            (P.δ * (P.ε / (1 - 2 * P.ε) * P.l) +
                P.ε * ((1 - P.δ) * P.l / (1 - 2 * P.ε))) * (1 - 2 * P.ε) =
              P.δ * ((P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.l) +
                P.ε * (((1 - P.δ) * P.l / (1 - 2 * P.ε)) * (1 - 2 * P.ε)) := by ring
        have hR :
            (P.ε / (1 - 2 * P.ε) * P.l) * (1 - 2 * P.ε) =
              (P.ε / (1 - 2 * P.ε) * (1 - 2 * P.ε)) * P.l := by ring
        rw [hL, hR, div_mul_cancel₀ _ h12ε, div_mul_cancel₀ _ h12ε]
        ring
  refine ⟨hΔVpos, hgap, ?_, ?_⟩
  · intro q i
    have hactEq : M.act i (q i) = pmbfDirac (q i) := rfl
    rw [← pmbf_evalDev_self (pmbfEVGame P) M V q i, hactEq]
    exact (hIndiff q i (q i)).symm
  · intro q i a_i
    exact le_of_eq (hIndiff q i a_i)

/-- Concrete inhabited Ely–Välimäki witness at `s = 2, b = 1, l = 1, ε = 1/10, δ = 1/2`:
    exact gap `ΔV = 7/4`, exact critical patience `δ*_BF = 5/12 ≤ 1/2`, and full
    `PmbfIsBeliefFreeStep` witness. -/
noncomputable def pmbfConcreteEVSpec : PmbfEVSpec where
  s := 2
  hs := by norm_num
  b := 1
  hb := by norm_num
  l := 1
  hbl := by norm_num
  ε := 1 / 10
  hε0 := by norm_num
  hεhalf := by norm_num
  δ := 1 / 2
  hδ0 := by norm_num
  hδ1 := by norm_num

theorem pmbf_concreteEV_hε :
    pmbfConcreteEVSpec.ε <
      pmbfConcreteEVSpec.s /
        (2 * pmbfConcreteEVSpec.s + pmbfConcreteEVSpec.b + pmbfConcreteEVSpec.l) := by
  dsimp only [pmbfConcreteEVSpec]; norm_num

theorem pmbf_concreteEV_hδ :
    pmbfDeltaCritBF pmbfConcreteEVSpec.s pmbfConcreteEVSpec.b pmbfConcreteEVSpec.l
        pmbfConcreteEVSpec.ε ≤
      pmbfConcreteEVSpec.δ := by
  dsimp only [pmbfConcreteEVSpec, pmbfDeltaCritBF]; norm_num

theorem pmbf_ely_valimaki_concrete_witness :
    pmbfDeltaV pmbfConcreteEVSpec.s pmbfConcreteEVSpec.b pmbfConcreteEVSpec.l
        pmbfConcreteEVSpec.ε = 7 / 4 ∧
    pmbfDeltaCritBF pmbfConcreteEVSpec.s pmbfConcreteEVSpec.b pmbfConcreteEVSpec.l
        pmbfConcreteEVSpec.ε = 5 / 12 ∧
    PmbfIsBeliefFreeStep (pmbfEVGame pmbfConcreteEVSpec)
      (pmbfEVAutomaton pmbfConcreteEVSpec pmbf_concreteEV_hε pmbf_concreteEV_hδ)
      (pmbfEVValue pmbfConcreteEVSpec pmbf_concreteEV_hε) := by
  have hΔV : pmbfDeltaV pmbfConcreteEVSpec.s pmbfConcreteEVSpec.b pmbfConcreteEVSpec.l
      pmbfConcreteEVSpec.ε = 7 / 4 := by
    dsimp only [pmbfConcreteEVSpec, pmbfDeltaV]; norm_num
  have hCrit : pmbfDeltaCritBF pmbfConcreteEVSpec.s pmbfConcreteEVSpec.b pmbfConcreteEVSpec.l
      pmbfConcreteEVSpec.ε = 5 / 12 := by
    dsimp only [pmbfConcreteEVSpec, pmbfDeltaCritBF]; norm_num
  have hBF :=
    (pmbf_ely_valimaki_belief_free_cogov pmbfConcreteEVSpec pmbf_concreteEV_hε
      pmbf_concreteEV_hδ).2.2
  exact ⟨hΔV, hCrit, hBF⟩

/-- **Failure Wall 1a (`pmbf_private_noise_ceiling_wall`):**
    Whenever private monitoring noise reaches or exceeds the ceiling
    `ε ≥ s / (2 * s + b + l)` (with `ε < 1/2`):
    1. The closed-form state-value gap collapses (`pmbfDeltaV s b l ε ≤ 0`);
    2. For EVERY discount factor `δ ∈ (0, 1)`, EVERY 2-state transition probabilities
       `pG, rG, pB, rB ∈ [0, 1]`, and EVERY value pair `(vG, vB)` obeying the 4
       Ely–Välimäki belief-free indifference equations, `vG ≤ vB` — so NO `δ ∈ (0, 1)`
       sustains positive-surplus (`vG > vB`) 2-state belief-free indifference. -/
theorem pmbf_private_noise_ceiling_wall {s b l ε : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hbl : b ≤ l) (hεhalf : ε < 1 / 2)
    (hNoiseHigh : s / (2 * s + b + l) ≤ ε) :
    pmbfDeltaV s b l ε ≤ 0 ∧
    ∀ (δ pG rG pB rB vG vB : ℝ),
      0 < δ → δ < 1 →
      0 ≤ pG → pG ≤ 1 → 0 ≤ rG → rG ≤ 1 →
      0 ≤ pB → pB ≤ 1 → 0 ≤ rB → rB ≤ 1 →
      (1 - δ) * s + δ * (vB + ((1 - ε) * pG + ε * rG) * (vG - vB)) = vG →
      (1 - δ) * (s + b) + δ * (vB + (ε * pG + (1 - ε) * rG) * (vG - vB)) = vG →
      (1 - δ) * (-l) + δ * (vB + ((1 - ε) * pB + ε * rB) * (vG - vB)) = vB →
      δ * (vB + (ε * pB + (1 - ε) * rB) * (vG - vB)) = vB →
      vG ≤ vB := by
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hden : 0 < 2 * s + b + l := by linarith
  have hMulCeil : s ≤ ε * (2 * s + b + l) := (div_le_iff₀ hden).mp hNoiseHigh
  have hNumEq : (1 - 2 * ε) * s - ε * (b + l) = s - ε * (2 * s + b + l) := by ring
  have hNumNonpos : (1 - 2 * ε) * s - ε * (b + l) ≤ 0 := by linarith
  have hΔVNonpos : pmbfDeltaV s b l ε ≤ 0 := by
    have hmul := pmbf_one_sub_two_mul_deltaV (s := s) (b := b) (l := l) hεhalf
    by_contra hgt
    have hpos : 0 < (1 - 2 * ε) * pmbfDeltaV s b l ε := mul_pos h12ε (lt_of_not_ge hgt)
    linarith
  refine ⟨hΔVNonpos, ?_⟩
  intro δ pG rG pB rB vG vB hδ0 hδ1 _ hpG1 _ _ _ _ hrB0 _ hGC hGD hBC hBD
  by_contra hgt
  have hΔ : 0 < vG - vB := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hDiffG : δ * (1 - 2 * ε) * (pG - rG) * (vG - vB) = (1 - δ) * b := by
    have hAlg :
        δ * (1 - 2 * ε) * (pG - rG) * (vG - vB) - (1 - δ) * b =
          ((1 - δ) * s + δ * (vB + ((1 - ε) * pG + ε * rG) * (vG - vB))) -
          ((1 - δ) * (s + b) + δ * (vB + (ε * pG + (1 - ε) * rG) * (vG - vB))) := by ring
    rw [hGC, hGD, sub_self] at hAlg
    linarith
  have hDiffB : δ * (1 - 2 * ε) * (pB - rB) * (vG - vB) = (1 - δ) * l := by
    have hAlg :
        δ * (1 - 2 * ε) * (pB - rB) * (vG - vB) - (1 - δ) * l =
          ((1 - δ) * (-l) + δ * (vB + ((1 - ε) * pB + ε * rB) * (vG - vB))) -
          (δ * (vB + (ε * pB + (1 - ε) * rB) * (vG - vB))) := by ring
    rw [hBC, hBD, sub_self] at hAlg
    linarith
  have hGrew :
      (1 - 2 * ε) * (1 - δ) * vG =
        (1 - 2 * ε) * (1 - δ) * s -
          (1 - 2 * ε) * (δ * (1 - pG) * (vG - vB)) -
          ε * (δ * (1 - 2 * ε) * (pG - rG) * (vG - vB)) := by
    have h1 : (1 - δ) * vG =
        (1 - δ) * s - δ * (1 - pG) * (vG - vB) - δ * ε * (pG - rG) * (vG - vB) := by
      have hAlg :
          (1 - δ) * s - δ * (1 - pG) * (vG - vB) - δ * ε * (pG - rG) * (vG - vB) - (1 - δ) * vG =
            ((1 - δ) * s + δ * (vB + ((1 - ε) * pG + ε * rG) * (vG - vB))) - vG := by ring
      rw [hGC, sub_self] at hAlg
      linarith
    calc (1 - 2 * ε) * (1 - δ) * vG
        = (1 - 2 * ε) * ((1 - δ) * vG) := by ring
      _ = (1 - 2 * ε) *
            ((1 - δ) * s - δ * (1 - pG) * (vG - vB) - δ * ε * (pG - rG) * (vG - vB)) := by
          rw [h1]
      _ = (1 - 2 * ε) * (1 - δ) * s -
            (1 - 2 * ε) * (δ * (1 - pG) * (vG - vB)) -
            ε * (δ * (1 - 2 * ε) * (pG - rG) * (vG - vB)) := by ring
  have hBrew :
      (1 - 2 * ε) * (1 - δ) * vB =
        (1 - 2 * ε) * (δ * rB * (vG - vB)) +
          ε * (δ * (1 - 2 * ε) * (pB - rB) * (vG - vB)) := by
    have h1 : (1 - δ) * vB =
        δ * rB * (vG - vB) + δ * ε * (pB - rB) * (vG - vB) := by
      have hAlg :
          δ * rB * (vG - vB) + δ * ε * (pB - rB) * (vG - vB) - (1 - δ) * vB =
            δ * (vB + (ε * pB + (1 - ε) * rB) * (vG - vB)) - vB := by ring
      rw [hBD, sub_self] at hAlg
      linarith
    calc (1 - 2 * ε) * (1 - δ) * vB
        = (1 - 2 * ε) * ((1 - δ) * vB) := by ring
      _ = (1 - 2 * ε) * (δ * rB * (vG - vB) + δ * ε * (pB - rB) * (vG - vB)) := by rw [h1]
      _ = (1 - 2 * ε) * (δ * rB * (vG - vB)) +
            ε * (δ * (1 - 2 * ε) * (pB - rB) * (vG - vB)) := by ring
  have hpGnonneg : 0 ≤ (1 - 2 * ε) * (δ * (1 - pG) * (vG - vB)) :=
    mul_nonneg (le_of_lt h12ε)
      (mul_nonneg (mul_nonneg (le_of_lt hδ0) (by linarith)) (le_of_lt hΔ))
  have hrBnonneg : 0 ≤ (1 - 2 * ε) * (δ * rB * (vG - vB)) :=
    mul_nonneg (le_of_lt h12ε)
      (mul_nonneg (mul_nonneg (le_of_lt hδ0) hrB0) (le_of_lt hΔ))
  have hVGle : (1 - 2 * ε) * (1 - δ) * vG ≤ (1 - 2 * ε) * (1 - δ) * s - ε * ((1 - δ) * b) := by
    rw [hGrew, hDiffG]
    linarith
  have hVBge : ε * ((1 - δ) * l) ≤ (1 - 2 * ε) * (1 - δ) * vB := by
    rw [hBrew, hDiffB]
    linarith
  have hLHSpos : 0 < (1 - 2 * ε) * (1 - δ) * (vG - vB) :=
    mul_pos (mul_pos h12ε h1δ) hΔ
  have hRHSnonpos : (1 - δ) * ((1 - 2 * ε) * s - ε * (b + l)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1δ) hNumNonpos
  have hSubEq :
      (1 - 2 * ε) * (1 - δ) * (vG - vB) =
        (1 - 2 * ε) * (1 - δ) * vG - (1 - 2 * ε) * (1 - δ) * vB := by ring
  have hSubRhs :
      ((1 - 2 * ε) * (1 - δ) * s - ε * ((1 - δ) * b)) - ε * ((1 - δ) * l) =
        (1 - δ) * ((1 - 2 * ε) * s - ε * (b + l)) := by ring
  linarith

/-- **Failure Wall 1b (`pmbf_private_history_fiber_split_wall`):**
    Under noisy private monitoring `ε ∈ (0, 1/2)`:
    1. For EVERY action profile `a : Fin 2 → Bool`, there exist two strictly
       positive-probability private signal realizations `ω₁, ω₂` agreeing on guardian `i`'s
       private observation (`ω₁ i = ω₂ i`) while splitting opponent `1 - i`'s private signal;
    2. Guardian `i`'s private view has `Becoming.Kernel.Modal.FiberSplit` over opponent
       `1 - i`'s private state;
    3. Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, NO guardian-`i`-view-`Closed`
       certificate can be both complete and sound for opponent `1 - i`'s private state (common
       history is structurally uncertifiable from private observations). -/
theorem pmbf_private_history_fiber_split_wall {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (i : Fin 2) :
    (∀ a : Fin 2 → Bool,
      ∃ ω₁ ω₂ : Fin 2 → Bool,
        0 < (pmbfEVPrivSigDist ε hε0 hεhalf a).w ω₁ ∧
        0 < (pmbfEVPrivSigDist ε hε0 hεhalf a).w ω₂ ∧
        ω₁ i = ω₂ i ∧ ω₁ (1 - i) = true ∧ ¬ (ω₂ (1 - i) = true)) ∧
    FiberSplit (fun q : Fin 2 → Bool => q i) (fun q => q (1 - i) = true) ∧
    (∀ cert : (Fin 2 → Bool) → Prop,
      Closed (fun q₁ q₂ : Fin 2 → Bool => q₁ i = q₂ i) cert →
      ¬ ((∀ q, q (1 - i) = true → cert q) ∧ (∀ q, cert q → q (1 - i) = true))) := by
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := pmbf_fin2_opp_ne i
  let q₁ : Fin 2 → Bool := fun _ => true
  let q₂ : Fin 2 → Bool := Function.update (fun _ => true) j false
  have hAgree : q₁ i = q₂ i := by
    dsimp only [q₁, q₂]
    rw [Function.update_of_ne hji.symm]
  have hYes : q₁ (1 - i) = true := rfl
  have hNo : ¬ (q₂ (1 - i) = true) := by
    dsimp only [q₂, j]
    rw [Function.update_self]
    exact Bool.noConfusion
  have hPosWeight : ∀ (a ω : Fin 2 → Bool), 0 < (pmbfEVPrivSigDist ε hε0 hεhalf a).w ω := by
    intro a ω
    dsimp only [pmbfEVPrivSigDist, pmbfPiDist]
    refine Finset.prod_pos fun k _ => ?_
    cases ω k <;> by_cases ha : a (1 - k) = true <;>
      dsimp only [ConstructiveSynthesis.APS.boolDist] <;>
      simp [ha] <;> linarith
  refine ⟨?_, ⟨q₁, q₂, hAgree, hYes, hNo⟩, ?_⟩
  · intro a
    exact ⟨q₁, q₂, hPosWeight a q₁, hPosWeight a q₂, hAgree, hYes, hNo⟩
  · intro cert hClosed
    exact (agree_refutes_closed_cert
      (Agree := fun u v : Fin 2 → Bool => u i = v i)
      (PropU := fun u : Fin 2 → Bool => u (1 - i) = true)
      hAgree hYes hNo cert hClosed).2.2

/-- On-path 1-step state fiber split in `pmbfEVAutomaton`: starting from `(true, true)`, both
    `(ω₁, q₁')` and `(ω₂, q₂')` occur with strictly positive probability while guardian `i`
    observes identical `(ω i, q' i) = (true, true)` and opponent `1 - i`'s next state splits. -/
theorem pmbf_ev_onpath_state_fiber_split (P : PmbfEVSpec)
    (hεCeil : P.ε < P.s / (2 * P.s + P.b + P.l))
    (hδCrit : pmbfDeltaCritBF P.s P.b P.l P.ε ≤ P.δ)
    (i : Fin 2) :
    let M := pmbfEVAutomaton P hεCeil hδCrit
    let q₀ : Fin 2 → Bool := fun _ => true
    let a₀ : Fin 2 → Bool := fun _ => true
    ∃ u₁ u₂ : (Fin 2 → Bool) × (Fin 2 → Bool),
      0 < ((pmbfEVGame P).privSigDist a₀).w u₁.1 * (pmbfJointTrans M q₀ a₀ u₁.1).w u₁.2 ∧
      0 < ((pmbfEVGame P).privSigDist a₀).w u₂.1 * (pmbfJointTrans M q₀ a₀ u₂.1).w u₂.2 ∧
      (u₁.1 i, u₁.2 i) = (u₂.1 i, u₂.2 i) ∧
      u₁.2 (1 - i) = true ∧ ¬ (u₂.2 (1 - i) = true) := by
  intro M q₀ a₀
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := pmbf_fin2_opp_ne i
  let v₁ : Fin 2 → Bool := fun _ => true
  let v₂ : Fin 2 → Bool := Function.update (fun _ => true) j false
  have hΔV : 0 < pmbfDeltaV P.s P.b P.l P.ε :=
    (pmbf_deltaV_pos_iff P.hs P.hb P.hbl P.hεhalf).mpr hεCeil
  have h12ε : 0 < 1 - 2 * P.ε := by linarith [P.hεhalf]
  have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
  have hdGpos : 0 < ((1 - P.δ) * P.b) / (P.δ * (1 - 2 * P.ε) * pmbfDeltaV P.s P.b P.l P.ε) :=
    div_pos (mul_pos h1δ P.hb) (mul_pos (mul_pos P.hδ0 h12ε) hΔV)
  have hSigPos : ∀ ω : Fin 2 → Bool, 0 < ((pmbfEVGame P).privSigDist a₀).w ω := by
    intro ω
    dsimp only [pmbfEVGame, pmbfEVPrivSigDist, pmbfPiDist]
    refine Finset.prod_pos fun k _ => ?_
    cases ω k <;>
      dsimp only [a₀, ConstructiveSynthesis.APS.boolDist] <;>
      simp <;> linarith [P.hε0, P.hεhalf]
  have hTr1 : 0 < (pmbfJointTrans M q₀ a₀ v₁).w v₁ := by
    dsimp only [pmbfJointTrans, pmbfPiDist, M, pmbfEVAutomaton, q₀, v₁]
    refine Finset.prod_pos fun k _ => ?_
    dsimp only [ConstructiveSynthesis.APS.boolDist]
    rw [if_pos rfl]
    norm_num
  have hTr2 : 0 < (pmbfJointTrans M q₀ a₀ v₂).w v₂ := by
    dsimp only [pmbfJointTrans, pmbfPiDist]
    refine Finset.prod_pos fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj
      have hv2k : v₂ j = false := Function.update_self j false (fun _ => true)
      rw [hv2k]
      dsimp only [M, pmbfEVAutomaton, q₀, ConstructiveSynthesis.APS.boolDist]
      rw [if_neg Bool.false_ne_true]
      linarith
    · have hv2k : v₂ k = true := Function.update_of_ne hkj false (fun _ => true)
      rw [hv2k]
      dsimp only [M, pmbfEVAutomaton, q₀, ConstructiveSynthesis.APS.boolDist]
      rw [if_pos rfl]
      norm_num
  refine ⟨(v₁, v₁), (v₂, v₂),
    mul_pos (hSigPos v₁) hTr1, mul_pos (hSigPos v₂) hTr2, ?_, rfl, ?_⟩
  · have hv2i : v₂ i = true := Function.update_of_ne hji.symm false (fun _ => true)
    simp [v₁, hv2i]
  · have hv2j : v₂ (1 - i) = false := Function.update_self j false (fun _ => true)
    dsimp only
    rw [hv2j]
    exact Bool.noConfusion

/-! ## Section 4: Flagship Theorem 2 — Communication-Window Correlation Dichotomy -/

/-- Cheap-talk public-reporting protocol over private binary signals: `stageReturn` depends
    strictly on actions `a : Fin n → A` (never on public reports `m : Fin n → Bool`).
    Unnormalized joint expected continuation payoff for player `i` when observing private
    signal `ω_i` and publicly reporting `m_i` while opponents report truthfully (`m_j = ω_j`). -/
noncomputable def pmbfJointReportPayoff {n : ℕ}
    (P : ObservationalFidelity.FinDist (Fin n → Bool))
    (W : (Fin n → Bool) → ℝ) (i : Fin n) (ω_i m_i : Bool) : ℝ :=
  ∑ ω : Fin n → Bool, if ω i = ω_i then P.w ω * W (Function.update ω i m_i) else 0

/-- Weak truthful-reporting incentive compatibility for player `i` under cheap talk
    (stage returns cancel identically because reports are excluded from `stageReturn`). -/
def PmbfReportingIC {n : ℕ}
    (P : ObservationalFidelity.FinDist (Fin n → Bool))
    (W : (Fin n → Bool) → ℝ) (i : Fin n) : Prop :=
  ∀ (ω_i m_i' : Bool),
    pmbfJointReportPayoff P W i ω_i m_i' ≤ pmbfJointReportPayoff P W i ω_i ω_i

/-- Strict truthful-reporting incentive compatibility for player `i` under cheap talk. -/
def PmbfStrictReportingIC {n : ℕ}
    (P : ObservationalFidelity.FinDist (Fin n → Bool))
    (W : (Fin n → Bool) → ℝ) (i : Fin n) : Prop :=
  ∀ ω_i : Bool,
    pmbfJointReportPayoff P W i ω_i (!ω_i) < pmbfJointReportPayoff P W i ω_i ω_i

/-- Expected continuation payoff under conditionally independent opponent signals `μ_{-i}`
    when player `i` submits public report `m_i`. -/
noncomputable def pmbfCheapTalkContVal {n : ℕ}
    (μ : Fin n → ObservationalFidelity.FinDist Bool)
    (W : (Fin n → Bool) → ℝ) (i : Fin n) (m_i : Bool) : ℝ :=
  ∑ ω : Fin n → Bool, (pmbfPiDist (Function.update μ i (pmbfDirac m_i))).w ω * W ω

/-- Under conditionally independent private signals `pmbfPiDist μ`, `pmbfJointReportPayoff`
    factors into `(μ i).w ω_i * pmbfCheapTalkContVal μ W i m_i`. -/
theorem pmbf_jointReportPayoff_piDist {n : ℕ}
    (μ : Fin n → ObservationalFidelity.FinDist Bool)
    (W : (Fin n → Bool) → ℝ) (i : Fin n) (ω_i m_i : Bool) :
    pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i m_i =
      (μ i).w ω_i * pmbfCheapTalkContVal μ W i m_i := by
  let e := pmbfSplitAt (X := Bool) i
  have hUpdateEq : ∀ (b : Bool) (r : {j : Fin n // j ≠ i} → Bool),
      Function.update (e.symm (b, r)) i m_i = e.symm (m_i, r) := by
    intro b r
    funext j
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, pmbf_splitAt_symm_self]
    · rw [Function.update_of_ne hji, pmbf_splitAt_symm_ne i b r hji,
        pmbf_splitAt_symm_ne i m_i r hji]
  have hProdEq : ∀ (b : Bool) (r : {j : Fin n // j ≠ i} → Bool),
      (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (b, r) j)) =
        ∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j) := by
    intro b r
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rw [pmbf_splitAt_symm_ne i b r hne, pmbf_splitAt_symm_ne i m_i r hne]
  have hLHS :
      pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i m_i =
        (μ i).w ω_i * ∑ r : {j : Fin n // j ≠ i} → Bool,
          (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) * W (e.symm (m_i, r)) := by
    unfold pmbfJointReportPayoff
    calc ∑ ω : Fin n → Bool,
            (if ω i = ω_i then (pmbfPiDist μ).w ω * W (Function.update ω i m_i) else 0)
        = ∑ p : Bool × ({j : Fin n // j ≠ i} → Bool),
            (if (e.symm p) i = ω_i then
              (pmbfPiDist μ).w (e.symm p) * W (Function.update (e.symm p) i m_i) else 0) :=
          Fintype.sum_equiv e _ _ (fun ω => by rw [e.symm_apply_apply])
      _ = ∑ b : Bool, ∑ r : {j : Fin n // j ≠ i} → Bool,
            (if b = ω_i then
              (μ i).w b *
                ((∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) *
                  W (e.symm (m_i, r)))
            else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
          rw [pmbf_splitAt_symm_self]
          by_cases hb : b = ω_i
          · rw [if_pos hb, if_pos hb, hUpdateEq b r]
            have hw : (pmbfPiDist μ).w (e.symm (b, r)) =
                (μ i).w b * ∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j) := by
              dsimp only [pmbfPiDist]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                pmbf_splitAt_symm_self, hProdEq b r]
            rw [hw]; ring
          · rw [if_neg hb, if_neg hb]
      _ = ∑ r : {j : Fin n // j ≠ i} → Bool,
            (μ i).w ω_i *
              ((∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) *
                W (e.symm (m_i, r))) := by
          rw [Finset.sum_eq_single ω_i]
          · exact Finset.sum_congr rfl fun r _ => if_pos rfl
          · intro b _ hne
            exact Finset.sum_eq_zero fun r _ => if_neg hne
          · intro hnot
            exact absurd (Finset.mem_univ ω_i) hnot
      _ = (μ i).w ω_i * ∑ r : {j : Fin n // j ≠ i} → Bool,
            (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) * W (e.symm (m_i, r)) :=
          (Finset.mul_sum _ _ _).symm
  have hRHS :
      pmbfCheapTalkContVal μ W i m_i =
        ∑ r : {j : Fin n // j ≠ i} → Bool,
          (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) * W (e.symm (m_i, r)) := by
    unfold pmbfCheapTalkContVal
    calc ∑ ω : Fin n → Bool, (pmbfPiDist (Function.update μ i (pmbfDirac m_i))).w ω * W ω
        = ∑ p : Bool × ({j : Fin n // j ≠ i} → Bool),
            (pmbfPiDist (Function.update μ i (pmbfDirac m_i))).w (e.symm p) * W (e.symm p) :=
          Fintype.sum_equiv e _ _ (fun ω => by rw [e.symm_apply_apply])
      _ = ∑ b : Bool, ∑ r : {j : Fin n // j ≠ i} → Bool,
            (pmbfDirac m_i).w b *
              ((∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) * W (e.symm (b, r))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
          rw [pmbf_piDist_w_update, pmbf_splitAt_symm_self, hProdEq b r]
          ring
      _ = ∑ r : {j : Fin n // j ≠ i} → Bool,
            (∏ j ∈ Finset.univ.erase i, (μ j).w (e.symm (m_i, r) j)) * W (e.symm (m_i, r)) := by
          rw [Finset.sum_eq_single m_i]
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [pmbf_dirac_w_self, one_mul]
          · intro b _ hne
            exact Finset.sum_eq_zero fun r _ => by rw [pmbf_dirac_w_ne hne, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_univ m_i) hnot
  rw [hLHS, hRHS]

/-- **Failure Wall (`pmbf_indep_signals_kill_cheap_talk`):**
    When private signals are conditionally independent (`pmbfPiDist μ`) with full support on
    player `i` (`0 < (μ i).w true ∧ 0 < (μ i).w false`):
    1. Every continuation schedule `W` obeying cheap-talk reporting IC (`PmbfReportingIC`)
       assigns IDENTICAL expected continuation values across reports
       (`pmbfCheapTalkContVal μ W i true = pmbfCheapTalkContVal μ W i false`), so every
       reporting strategy `ρ : Bool → FinDist Bool` (including constant babbling) achieves
       the exact same expected continuation payoff (zero information gain);
    2. NO continuation schedule `W` can satisfy strict reporting IC (`¬ PmbfStrictReportingIC`). -/
theorem pmbf_indep_signals_kill_cheap_talk {n : ℕ}
    (μ : Fin n → ObservationalFidelity.FinDist Bool) (i : Fin n)
    (hPosT : 0 < (μ i).w true) (hPosF : 0 < (μ i).w false)
    (W : (Fin n → Bool) → ℝ) :
    (PmbfReportingIC (pmbfPiDist μ) W i →
      pmbfCheapTalkContVal μ W i true = pmbfCheapTalkContVal μ W i false ∧
      ∀ ρ : Bool → ObservationalFidelity.FinDist Bool,
        (∑ ω_i : Bool, ∑ m_i : Bool,
          (ρ ω_i).w m_i * pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i m_i) =
        ∑ ω_i : Bool, pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i ω_i) ∧
    ¬ PmbfStrictReportingIC (pmbfPiDist μ) W i := by
  refine ⟨?_, ?_⟩
  · intro hIC
    have h1 := hIC true false
    have h2 := hIC false true
    rw [pmbf_jointReportPayoff_piDist, pmbf_jointReportPayoff_piDist] at h1 h2
    have hle1 : pmbfCheapTalkContVal μ W i false ≤ pmbfCheapTalkContVal μ W i true :=
      le_of_mul_le_mul_left h1 hPosT
    have hle2 : pmbfCheapTalkContVal μ W i true ≤ pmbfCheapTalkContVal μ W i false :=
      le_of_mul_le_mul_left h2 hPosF
    have heq : pmbfCheapTalkContVal μ W i true = pmbfCheapTalkContVal μ W i false :=
      le_antisymm hle2 hle1
    refine ⟨heq, ?_⟩
    intro ρ
    have hconst : ∀ m_i : Bool,
        pmbfCheapTalkContVal μ W i m_i = pmbfCheapTalkContVal μ W i true := by
      intro m_i
      cases m_i
      · exact heq.symm
      · rfl
    calc ∑ ω_i : Bool, ∑ m_i : Bool,
            (ρ ω_i).w m_i * pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i m_i
        = ∑ ω_i : Bool, ∑ m_i : Bool,
            (ρ ω_i).w m_i * ((μ i).w ω_i * pmbfCheapTalkContVal μ W i true) := by
          refine Finset.sum_congr rfl fun ω_i _ => Finset.sum_congr rfl fun m_i _ => ?_
          rw [pmbf_jointReportPayoff_piDist, hconst m_i]
      _ = ∑ ω_i : Bool,
            (∑ m_i : Bool, (ρ ω_i).w m_i) * ((μ i).w ω_i * pmbfCheapTalkContVal μ W i true) :=
          Finset.sum_congr rfl fun ω_i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ ω_i : Bool, (μ i).w ω_i * pmbfCheapTalkContVal μ W i true :=
          Finset.sum_congr rfl fun ω_i _ => by rw [(ρ ω_i).sum_eq_one, one_mul]
      _ = ∑ ω_i : Bool, pmbfJointReportPayoff (pmbfPiDist μ) W i ω_i ω_i :=
          Finset.sum_congr rfl fun ω_i _ => by
            rw [pmbf_jointReportPayoff_piDist, hconst ω_i]
  · intro hStrict
    have h1 := hStrict true
    have h2 := hStrict false
    rw [pmbf_jointReportPayoff_piDist, pmbf_jointReportPayoff_piDist] at h1 h2
    have hlt1 : pmbfCheapTalkContVal μ W i false < pmbfCheapTalkContVal μ W i true :=
      lt_of_mul_lt_mul_left h1 (le_of_lt hPosT)
    have hlt2 : pmbfCheapTalkContVal μ W i true < pmbfCheapTalkContVal μ W i false :=
      lt_of_mul_lt_mul_left h2 (le_of_lt hPosF)
    linarith

/-- Pairwise joint signal probability `P(ω i = b₁ ∧ ω j = b₂)` under joint law `P`. -/
noncomputable def pmbfPairProb {n : ℕ}
    (P : ObservationalFidelity.FinDist (Fin n → Bool)) (i j : Fin n) (b₁ b₂ : Bool) : ℝ :=
  ∑ ω : Fin n → Bool, if ω i = b₁ ∧ ω j = b₂ then P.w ω else 0

/-- Peer-consistency bulletin-board scoring rule rewarding guardian `i` with `bonus` iff
    guardian `i`'s public report matches peer `j`'s public report (`m i = m j`). -/
def pmbfPeerScore {n : ℕ} (bonus : ℝ) (i j : Fin n) (m : Fin n → Bool) : ℝ :=
  if m i = m j then bonus else 0

/-- Exact evaluation of `pmbfJointReportPayoff` under peer-consistency scoring for `i ≠ j`. -/
theorem pmbf_jointReportPayoff_peerScore {n : ℕ}
    (P : ObservationalFidelity.FinDist (Fin n → Bool))
    (bonus : ℝ) {i j : Fin n} (hij : i ≠ j) (ω_i m_i : Bool) :
    pmbfJointReportPayoff P (pmbfPeerScore bonus i j) i ω_i m_i =
      bonus * pmbfPairProb P i j ω_i m_i := by
  unfold pmbfJointReportPayoff pmbfPeerScore pmbfPairProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Function.update_self, Function.update_of_ne hij.symm]
  by_cases h1 : ω i = ω_i
  · by_cases h2 : ω j = m_i
    · rw [if_pos h1, if_pos h2.symm, if_pos ⟨h1, h2⟩]; ring
    · rw [if_pos h1, if_neg (fun hm => h2 hm.symm), if_neg (fun hp => h2 hp.2)]; ring
  · rw [if_neg h1, if_neg (fun hp => h1 hp.1)]; ring

/-- Convex mixture of two finite distributions. -/
noncomputable def pmbfMixDist {U : Type*} [Fintype U]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p q : ObservationalFidelity.FinDist U) : ObservationalFidelity.FinDist U where
  w u := ρ * p.w u + (1 - ρ) * q.w u
  nonneg u := add_nonneg (mul_nonneg hρ0 (p.nonneg u))
    (mul_nonneg (by linarith) (q.nonneg u))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]
    ring

/-- Unanimous fair-coin signal law on `Fin n → Bool`: puts `1/2` mass on `all true` and
    `1/2` mass on `all false`. -/
noncomputable def pmbfUnanBoolDist (n : ℕ) : ObservationalFidelity.FinDist (Fin n → Bool) where
  w ω := (if ω = fun _ => true then (1 / 2 : ℝ) else 0) +
    (if ω = fun _ => false then (1 / 2 : ℝ) else 0)
  nonneg ω := add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  sum_eq_one := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ ω : Fin n → Bool, if ω = fun _ => true then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single (fun _ => true)]
      · rw [if_pos rfl]
      · intro ω _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 : (∑ ω : Fin n → Bool, if ω = fun _ => false then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · rw [if_pos rfl]
      · intro ω _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [h1, h2]
    norm_num

/-- Positively correlated symmetric private signal law on `Fin n → Bool` with pairwise
    agreement probability `p_agree` and disagreement probability `p_disagree`
    (`0 ≤ p_disagree < p_agree`, `p_agree + p_disagree = 1`). -/
noncomputable def pmbfCorrSignalDist (n : ℕ) (p_agree p_disagree : ℝ)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1) :
    ObservationalFidelity.FinDist (Fin n → Bool) :=
  pmbfMixDist (p_agree - p_disagree) (by linarith) (by linarith)
    (pmbfUnanBoolDist n)
    (pmbfPiDist fun _ : Fin n =>
      ConstructiveSynthesis.APS.boolDist (1 / 2) (by norm_num) (by norm_num))

/-- Exact pairwise probabilities of `pmbfCorrSignalDist`: for every `i ≠ j`,
    `P(ω i = b, ω j = b) = p_agree / 2` and `P(ω i = b, ω j = !b) = p_disagree / 2`. -/
theorem pmbf_corrSignalDist_pairProb {n : ℕ} (p_agree p_disagree : ℝ)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1)
    {i j : Fin n} (hij : i ≠ j) (b₁ b₂ : Bool) :
    pmbfPairProb (pmbfCorrSignalDist n p_agree p_disagree hdis0 hlt hsum) i j b₁ b₂ =
      if b₁ = b₂ then p_agree / 2 else p_disagree / 2 := by
  have hMix :
      pmbfPairProb (pmbfCorrSignalDist n p_agree p_disagree hdis0 hlt hsum) i j b₁ b₂ =
        (p_agree - p_disagree) * pmbfPairProb (pmbfUnanBoolDist n) i j b₁ b₂ +
          (1 - (p_agree - p_disagree)) *
            pmbfPairProb
              (pmbfPiDist fun _ : Fin n =>
                ConstructiveSynthesis.APS.boolDist (1 / 2) (by norm_num) (by norm_num))
              i j b₁ b₂ := by
    unfold pmbfPairProb pmbfCorrSignalDist pmbfMixDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hUnan : pmbfPairProb (pmbfUnanBoolDist n) i j b₁ b₂ =
      if b₁ = b₂ then (1 / 2 : ℝ) else 0 := by
    unfold pmbfPairProb pmbfUnanBoolDist
    have hsplit :
        (∑ ω : Fin n → Bool,
          if ω i = b₁ ∧ ω j = b₂ then
            (if ω = fun _ => true then (1 / 2 : ℝ) else 0) +
              (if ω = fun _ => false then (1 / 2 : ℝ) else 0)
          else 0) =
        (∑ ω : Fin n → Bool,
          if ω = fun _ => true then (if true = b₁ ∧ true = b₂ then (1 / 2 : ℝ) else 0) else 0) +
        (∑ ω : Fin n → Bool,
          if ω = fun _ => false then (if false = b₁ ∧ false = b₂ then (1 / 2 : ℝ) else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ht : ω = fun _ => true
      · subst ht
        have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := fun heq =>
          Bool.noConfusion (congrFun heq i)
        simp [hne]
      · by_cases hf : ω = fun _ => false
        · subst hf
          simp [ht]
        · simp [ht, hf]
    rw [hsplit]
    have h1 :
        (∑ ω : Fin n → Bool,
          if ω = fun _ => true then (if true = b₁ ∧ true = b₂ then (1 / 2 : ℝ) else 0) else 0) =
        (if true = b₁ ∧ true = b₂ then (1 / 2 : ℝ) else 0) := by
      rw [Finset.sum_eq_single (fun _ => true)]
      · rw [if_pos rfl]
      · intro ω _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 :
        (∑ ω : Fin n → Bool,
          if ω = fun _ => false then (if false = b₁ ∧ false = b₂ then (1 / 2 : ℝ) else 0) else 0) =
        (if false = b₁ ∧ false = b₂ then (1 / 2 : ℝ) else 0) := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · rw [if_pos rfl]
      · intro ω _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [h1, h2]
    cases b₁ <;> cases b₂ <;> simp
  have hUnif :
      pmbfPairProb
        (pmbfPiDist fun _ : Fin n =>
          ConstructiveSynthesis.APS.boolDist (1 / 2) (by norm_num) (by norm_num))
        i j b₁ b₂ = 1 / 4 := by
    unfold pmbfPairProb
    rw [pmbf_sum_piDist_pair _ hij b₁ b₂]
    dsimp only [ConstructiveSynthesis.APS.boolDist]
    cases b₁ <;> cases b₂ <;> simp <;> norm_num
  rw [hMix, hUnan, hUnif]
  cases b₁ <;> cases b₂
  · rw [if_pos rfl, if_pos rfl]; linarith
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; linarith
  · rw [if_neg Bool.false_ne_true.symm, if_neg Bool.false_ne_true.symm]; linarith
  · rw [if_pos rfl, if_pos rfl]; linarith

/-- Explicit degraded bulletin-board public miss rate `γ_comm := γ + (1 - γ) * p_disagree`. -/
def pmbfCommMissRate (γ p_disagree : ℝ) : ℝ :=
  γ + (1 - γ) * p_disagree

theorem pmbf_commMissRate_bounds {γ p_agree p_disagree : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1) :
    0 ≤ pmbfCommMissRate γ p_disagree ∧
    pmbfCommMissRate γ p_disagree < 1 ∧
    γ ≤ pmbfCommMissRate γ p_disagree := by
  unfold pmbfCommMissRate
  have h1γ : 0 < 1 - γ := by linarith
  have hp_agree_pos : 0 < p_agree := by linarith
  have hprod : 0 ≤ (1 - γ) * p_disagree := mul_nonneg (le_of_lt h1γ) hdis0
  have hsub : 1 - (γ + (1 - γ) * p_disagree) = (1 - γ) * p_agree := by
    have hp : 1 - p_disagree = p_agree := by linarith
    calc 1 - (γ + (1 - γ) * p_disagree) = (1 - γ) * (1 - p_disagree) := by ring
      _ = (1 - γ) * p_agree := by rw [hp]
  have hgapPos : 0 < (1 - γ) * p_agree := mul_pos h1γ hp_agree_pos
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Public bulletin-board `t`-threshold tally over `n` guardian reports `m : Fin n → Bool`. -/
def pmbfBulletinTally {n : ℕ} (t : ℕ) (m : Fin n → Bool) : Bool :=
  decide (t ≤ crcgCoopCount m)

/-- Under the Byzantine-safe band `c < t ≤ n - c`, ANY `≤ c`-guardian lying coalition `C`
    cannot flip the `t`-threshold bulletin-board tally when honest guardians outside `C`
    observe the shared correlated signal `b`. -/
theorem pmbf_bulletinTally_byzantine_sound {n t c : ℕ}
    (hCap : c < t) (hLive : t ≤ n - c)
    (C : Finset (Fin n)) (hC : C.card ≤ c) (b : Bool)
    (m : Fin n → Bool) (hHonest : ∀ j : Fin n, j ∉ C → m j = b) :
    pmbfBulletinTally t m = b := by
  unfold pmbfBulletinTally
  cases b with
  | true =>
    have hSub := crcg_sub_card_le_coopCount_of_outside_true hHonest
    have hTle : t ≤ crcgCoopCount m := le_trans (le_trans hLive (Nat.sub_le_sub_left hC n)) hSub
    exact decide_eq_true hTle
  | false =>
    have hLe := crcg_coopCount_le_card_of_outside_false hHonest
    have hLt : crcgCoopCount m < t := lt_of_le_of_lt (le_trans hLe hC) hCap
    exact decide_eq_false (Nat.not_le_of_lt hLt)

/-- Lifts any `CrcgCoGovSpec` with base miss rate `γ` into the bulletin-board
    communication-window `CrcgCoGovSpec` with explicit degraded miss rate
    `γ_comm := pmbfCommMissRate P.γ p_disagree`. -/
noncomputable def pmbfCommCrcgSpec {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (p_agree p_disagree : ℝ)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1) :
    CrcgCoGovSpec n t c V Sec Rand Share where
  brake := P.brake
  hcPos := P.hcPos
  hByz := P.hByz
  hCap := P.hCap
  hInter := P.hInter
  hLive := P.hLive
  hSust := P.hSust
  δ := P.δ
  hδ0 := P.hδ0
  hδ1 := P.hδ1
  γ := pmbfCommMissRate P.γ p_disagree
  hγ0 := (pmbf_commMissRate_bounds P.hγ0 P.hγ1 hdis0 hlt hsum).1
  hγ1 := (pmbf_commMissRate_bounds P.hγ0 P.hγ1 hdis0 hlt hsum).2.1
  skinStake := P.skinStake
  hStake := P.hStake
  bribe := P.bribe
  hBribe := P.hBribe
  suckerLoss := P.suckerLoss
  hSucker := P.hSucker

/-- **Recovery Theorem (`pmbf_correlated_peer_check_recovers_aps`):**
    Under `3 * c < n` (via `CrcgCoGovSpec`), positively correlated private signals across
    guardians (`0 ≤ p_disagree < p_agree`, `p_agree + p_disagree = 1`), positive peer-check
    bonus `bonus > 0`, and patience `δ ≥ crcgDeltaCrit P.bribe γ_comm P.skinStake`:
    1. Explicit degraded miss rate `γ_comm := pmbfCommMissRate P.γ p_disagree ∈ [0, 1)`;
    2. For EVERY distinct guardian pair `i ≠ j`, peer-consistency scoring satisfies
       **strict truthful-reporting IC** (`PmbfStrictReportingIC`);
    3. The `t`-threshold public bulletin-board tally is Byzantine-sound against every
       `≤ c`-coalition of lying reporters;
    4. Embedding into `ConstructiveSynthesis.APS.PublicGame` (`crcgGame P_comm`) extracts a
       genuine `c`-coalition-strong Public Perfect Equilibrium `(σ, V_val)` realizing
       `crcgCoopVec P_comm`. -/
theorem pmbf_correlated_peer_check_recovers_aps {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (p_agree p_disagree bonus : ℝ)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1)
    (hbonus : 0 < bonus)
    (hth : crcgDeltaCrit P.bribe (pmbfCommMissRate P.γ p_disagree) P.skinStake ≤ P.δ) :
    let γ_comm := pmbfCommMissRate P.γ p_disagree
    let P_comm := pmbfCommCrcgSpec P p_agree p_disagree hdis0 hlt hsum
    (0 ≤ γ_comm ∧ γ_comm < 1 ∧ P.γ ≤ γ_comm) ∧
    (∀ i j : Fin n, i ≠ j →
      PmbfStrictReportingIC (pmbfCorrSignalDist n p_agree p_disagree hdis0 hlt hsum)
        (pmbfPeerScore bonus i j) i) ∧
    (∀ (C : Finset (Fin n)), C.card ≤ c → ∀ (b : Bool) (m : Fin n → Bool),
      (∀ j, j ∉ C → m j = b) → pmbfBulletinTally t m = b) ∧
    (crcgCoopVec P_comm ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_comm) ⟨c, P.hcPos⟩ ∧
      ∃ (σ : ConstructiveSynthesis.APS.PublicStrategy (crcgGame P_comm))
        (V_val : List Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P_comm).bound),
        V_val [] = crcgCoopVec P_comm ∧
        ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE (crcgGame P_comm)
          ⟨c, P.hcPos⟩ σ V_val) := by
  intro γ_comm P_comm
  have hBounds := pmbf_commMissRate_bounds P.hγ0 P.hγ1 hdis0 hlt hsum
  have hPeerIC : ∀ i j : Fin n, i ≠ j →
      PmbfStrictReportingIC (pmbfCorrSignalDist n p_agree p_disagree hdis0 hlt hsum)
        (pmbfPeerScore bonus i j) i := by
    intro i j hij ω_i
    rw [pmbf_jointReportPayoff_peerScore _ bonus hij,
      pmbf_jointReportPayoff_peerScore _ bonus hij,
      pmbf_corrSignalDist_pairProb p_agree p_disagree hdis0 hlt hsum hij,
      pmbf_corrSignalDist_pairProb p_agree p_disagree hdis0 hlt hsum hij]
    have hne : ω_i ≠ !ω_i := by cases ω_i <;> decide
    rw [if_neg hne, if_pos rfl]
    exact mul_lt_mul_of_pos_left (by linarith) hbonus
  have hByzTally : ∀ (C : Finset (Fin n)), C.card ≤ c → ∀ (b : Bool) (m : Fin n → Bool),
      (∀ j, j ∉ C → m j = b) → pmbfBulletinTally t m = b :=
    fun C hC b m hH => pmbf_bulletinTally_byzantine_sound P.hCap P.hLive C hC b m hH
  have hCoop : crcgCoopVec P_comm ∈
      ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_comm) ⟨c, P.hcPos⟩ :=
    crcg_coop_in_coalition_selfGenSet P_comm hth
  have hPPE := (ConstructiveSynthesis.APS.mem_selfGenSet_iff_coalition_ppe
    (crcgGame P_comm) ⟨c, P.hcPos⟩ (crcgCoopVec P_comm)).mp hCoop
  exact ⟨hBounds, hPeerIC, hByzTally, ⟨hCoop, hPPE⟩⟩

/-- **Flagship Theorem 2 (`pmbf_comm_window_correlation_dichotomy`):**
    Sharp dichotomy for cheap-talk public communication windows under private monitoring
    (`stageReturn` strictly independent of public reports):
    1. **Independent-Signal Failure Branch:** under conditionally independent full-support
       private signals `pmbfPiDist μ`, every cheap-talk reporting-IC continuation schedule
       flattens continuation values across reports (zero information gain) and strict
       reporting IC is impossible;
    2. **Correlated-Signal + Byzantine Recovery Branch:** under `3 * c < n` and positively
       correlated private signals (`p_agree > p_disagree`), peer-consistency scoring achieves
       strict reporting IC, the `t`-threshold bulletin board resists `≤ c` liars, and
       embedding into `ConstructiveSynthesis.APS.PublicGame` with degraded miss rate
       `γ_comm := γ + (1 - γ) * p_disagree ∈ [0, 1)` recovers a `c`-coalition-strong
       `APS` PPE above `crcgDeltaCrit P.bribe γ_comm P.skinStake`. -/
theorem pmbf_comm_window_correlation_dichotomy {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (μ : Fin n → ObservationalFidelity.FinDist Bool) (i₀ : Fin n)
    (hPosT : 0 < (μ i₀).w true) (hPosF : 0 < (μ i₀).w false)
    (p_agree p_disagree bonus : ℝ)
    (hdis0 : 0 ≤ p_disagree) (hlt : p_disagree < p_agree) (hsum : p_agree + p_disagree = 1)
    (hbonus : 0 < bonus)
    (hth : crcgDeltaCrit P.bribe (pmbfCommMissRate P.γ p_disagree) P.skinStake ≤ P.δ) :
    (∀ W : (Fin n → Bool) → ℝ,
      (PmbfReportingIC (pmbfPiDist μ) W i₀ →
        pmbfCheapTalkContVal μ W i₀ true = pmbfCheapTalkContVal μ W i₀ false) ∧
      ¬ PmbfStrictReportingIC (pmbfPiDist μ) W i₀) ∧
    (let P_comm := pmbfCommCrcgSpec P p_agree p_disagree hdis0 hlt hsum
     (∀ i j : Fin n, i ≠ j →
       PmbfStrictReportingIC (pmbfCorrSignalDist n p_agree p_disagree hdis0 hlt hsum)
         (pmbfPeerScore bonus i j) i) ∧
     crcgCoopVec P_comm ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_comm) ⟨c, P.hcPos⟩ ∧
     ∃ (σ : ConstructiveSynthesis.APS.PublicStrategy (crcgGame P_comm))
       (V_val : List Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P_comm).bound),
       V_val [] = crcgCoopVec P_comm ∧
       ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE (crcgGame P_comm)
         ⟨c, P.hcPos⟩ σ V_val) := by
  have hRec := pmbf_correlated_peer_check_recovers_aps P p_agree p_disagree bonus
    hdis0 hlt hsum hbonus hth
  refine ⟨?_, ?_⟩
  · intro W
    have hKill := pmbf_indep_signals_kill_cheap_talk μ i₀ hPosT hPosF W
    exact ⟨fun hIC => (hKill.1 hIC).1, hKill.2⟩
  · exact ⟨hRec.2.1, hRec.2.2.2.1, hRec.2.2.2.2⟩

/-- Concrete inhabited `(n = 4, t = 3, c = 1)` recovery witness at `γ = 1/4`, `p_agree = 4/5`,
    `p_disagree = 1/5` (`γ_comm = 2/5`, `crcgDeltaCrit (1/2) (2/5) 1 = 5/11 ≤ 1/2 = δ`). -/
theorem pmbf_comm_recovery_witness :
    let P := crcgConcreteCoGovSpec (1 / 2) (by norm_num) (by norm_num)
    let P_comm := pmbfCommCrcgSpec P (4 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    pmbfCommMissRate P.γ (1 / 5) = 2 / 5 ∧
    crcgDeltaCrit P.bribe (pmbfCommMissRate P.γ (1 / 5)) P.skinStake = 5 / 11 ∧
    (∀ i j : Fin 4, i ≠ j →
      PmbfStrictReportingIC
        (pmbfCorrSignalDist 4 (4 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num))
        (pmbfPeerScore 1 i j) i) ∧
    crcgCoopVec P_comm ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_comm) 1 := by
  intro P P_comm
  have hγ : pmbfCommMissRate P.γ (1 / 5) = 2 / 5 := by
    dsimp only [P, crcgConcreteCoGovSpec, pmbfCommMissRate]; norm_num
  have hCrit : crcgDeltaCrit P.bribe (pmbfCommMissRate P.γ (1 / 5)) P.skinStake = 5 / 11 := by
    rw [hγ]
    dsimp only [P, crcgConcreteCoGovSpec, crcgDeltaCrit]; norm_num
  have hth : crcgDeltaCrit P.bribe (pmbfCommMissRate P.γ (1 / 5)) P.skinStake ≤ P.δ := by
    rw [hCrit]
    dsimp only [P, crcgConcreteCoGovSpec]; norm_num
  have hRec := pmbf_correlated_peer_check_recovers_aps P (4 / 5) (1 / 5) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hth
  exact ⟨hγ, hCrit, hRec.2.1, hRec.2.2.2.1⟩

/-! ## Section 5: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite-prefix extractor for private-monitoring equilibrium logs `tr : ℕ → α`. -/
def pmbfPrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => pmbfPrefix tr n ++ [tr (n + 1)]

theorem pmbf_prefix_agree_of_le {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    pmbfPrefix tr₁ T = pmbfPrefix tr₂ T := by
  induction T with
  | zero =>
      simp [pmbfPrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [pmbfPrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `pmbf_finite_prefix_never_certifies_private_eq`):**
    Via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
    `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: for ANY finite monitoring
    horizon `T : ℕ`, an eternally compliant private-monitoring trace and a delayed-deviation
    trace agreeing through `T` and deviating at `T + 1` share the exact prefix
    `pmbfPrefix T`. Thus every sound finite-prefix Boolean monitor passes the delayed-deviation
    trace (`= false`), and no prefix-`Closed` certificate is both complete and sound for
    eternal private-monitoring equilibrium compliance. -/
theorem pmbf_finite_prefix_never_certifies_private_eq (T : ℕ)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr : ℕ → Bool, (∀ t, tr t = true) → refutes (pmbfPrefix tr T) = false) :
    let tDev : ℕ → Bool := fun t => decide (t ≤ T)
    refutes (pmbfPrefix tDev T) = false ∧
    ¬ (∀ t, tDev t = true) ∧
    ∀ cert : (ℕ → Bool) → Prop,
      Closed (fun a b => pmbfPrefix a T = pmbfPrefix b T) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) := by
  intro tDev
  let tEq : ℕ → Bool := fun _ => true
  have hAgree : ∀ t, t ≤ T → tEq t = tDev t := by
    intro t ht
    simp [tEq, tDev, ht]
  have hPre : pmbfPrefix tEq T = pmbfPrefix tDev T :=
    pmbf_prefix_agree_of_le T hAgree
  have hYes : ∀ t, tEq t = true := fun _ => rfl
  have hNo : ¬ (∀ t, tDev t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [tDev, decide_eq_true_eq] at hAt
    omega
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → Bool) => pmbfPrefix tr n)
    T hPre hYes refutes hSound
  refine ⟨hRef, hNo, ?_⟩
  intro cert hClosed
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => pmbfPrefix a T = pmbfPrefix b T)
    (TailProp := fun tr => ∀ t, tr t = true)
    hPre hYes hNo cert hClosed).2.2

/-- Parameter-independent private-monitoring belief-free equilibrium law
    (`s > 0`, `b > 0`, `b ≤ l`, `0 < ε < s / (2 * s + b + l)`, `0 < δ < 1`,
    `pmbfDeltaCritBF s b l ε ≤ δ`). -/
def PmbfPrivateEqLaw (s b l ε δ : ℝ) (_ : Bool) : Prop :=
  0 < s ∧ 0 < b ∧ b ≤ l ∧ 0 < ε ∧ ε < 1 / 2 ∧
  ε < s / (2 * s + b + l) ∧ 0 < δ ∧ δ < 1 ∧ pmbfDeltaCritBF s b l ε ≤ δ

/-- **Is–Ought Boundary (`独 ⊭`, `pmbf_private_eq_law_not_entails_unrestricted`):**
    Private-monitoring belief-free equilibrium and correlation-recovery laws
    (`ParamIndep`, `Becoming.EvaluativeIndependence.Independent`) never entail selecting an
    external normative commitment (`v = true`) nor `Becoming.Unrestricted sig`
    (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
    `OperationalSpace.metaethical_firewall_universal`). -/
theorem pmbf_private_eq_law_not_entails_unrestricted :
    let law : (ℝ × ℝ × ℝ × ℝ × ℝ) → Bool → Prop :=
      fun d v => PmbfPrivateEqLaw d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 v
    ParamIndep law ∧
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ d v, law d v → v = true) ∧
    ¬ (∀ (d : ℝ × ℝ × ℝ × ℝ × ℝ) (sig : Unit → ℕ → Unit → Prop),
      law d true → Becoming.Unrestricted sig) := by
  intro law
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent law := hInd
  have hCrit : pmbfDeltaCritBF (2 : ℝ) 1 1 (1 / 10) = 5 / 12 := by
    unfold pmbfDeltaCritBF; norm_num
  have hHolds : law (2, 1, 1, 1 / 10, 1 / 2) false := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hCrit]; norm_num
  have hNotTrue : ¬ (∀ d v, law d v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let witness : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    { Law := fun d => law d true
      d := (2, 1, 1, 1 / 10, 1 / 2)
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hUniv := (OperationalSpace.metaethical_firewall_universal witness).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hUniv fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.PrivateMonitoringBeliefFree
