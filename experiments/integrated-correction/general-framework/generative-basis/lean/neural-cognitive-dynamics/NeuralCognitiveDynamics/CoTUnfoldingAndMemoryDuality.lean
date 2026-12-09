import NeuralCognitiveDynamics.TransformerSubstrateDynamics
import RealDynamics.ContinuousSoftmaxAttention
import AlignmentLimits.OpenMapIncompleteness
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Chain-of-Thought Unfolding & Unified Memory-Compression-Retrieval Duality (`NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality`)

Layer `L2` (`Mathlib`, standard axioms `{Classical.choice, Quot.sound, propext}` ONLY; zero `sorry`,
zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
zero `implemented_by`, zero `extern`, zero `skipKernelTC`).

Strictly lower-DAG imports only (`NeuralCognitiveDynamics.TransformerSubstrateDynamics`,
`RealDynamics.ContinuousSoftmaxAttention`, `AlignmentLimits.OpenMapIncompleteness`,
`Becoming.{Kernel.Modal, Kernel.FiniteCounting, FinitePrefixFirewall, EvaluativeIndependence}`,
`Mathlib`).

Formalizes Transformer frontiers **Gap 3a** and **Gap 3b**:

1. **Gap 3a — Bounded-Depth / Bounded-Degree Wall vs. Autoregressive CoT Externalization & Dual Hijack Wall:**
   - `cot_externalization_breaks_depth_wall`:
     - On `{-1, +1}^n`, `n`-bit parity (`∏ i, tsdSignBit (σ i)`) is identically orthogonal to EVERY
       monomial `∏ i ∈ S, tsdSignBit (σ i)` of degree `S.card < n` (hence every bounded-degree `< n`
       linear/polynomial readout has zero correlation), and any bounded-window projection ignoring a
       coordinate suffers `Becoming.Kernel.Modal.FiberSplit`;
     - Conversely, `T`-step autoregressive Chain-of-Thought scratchpad unfolding `cotUnfold`
       decomposes `n`-bit parity and arbitrary sequential state tracking into `T` single-step
       leap-1 local updates `q_{t+1} = step q_t (inp t)`, closing the `FiberSplit` (`Modal.Closed`
       + exact decoder).
   - `cot_unfaithful_scratchpad_fiberSplit_wall`:
     - **Unfaithful CoT Monitor `FiberSplit`:** CoT-only monitors reading `(visibleCoT, output)`
       suffer `FiberSplit` on causal faithfulness / latent safety, refuting every CoT-closed
       certificate (`fiberSplit_refutes_closed_cert`) and decoder (`fiberSplit_refutes_reads_off`);
     - **Autoregressive Scratchpad Hijack:** injecting a single perturbed token `q_hijack ≠ q_{t₀}`
       at step `t₀ ≤ T` into an injective-step autoregressive CoT chain flips the final output at `T`
       even on an identical benign prompt.

2. **Gap 3b — Unified Memory-Compression-Retrieval Duality (Attention vs. SSM / Linear Attention / Volterra):**
   - `ssm_finite_state_recall_fiberSplit_wall`:
     - For ANY linear compressed-state recurrence `L : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ)` with state
       dimension `r < N` (covering linear SSMs, linear attention matrices, and fixed-order Volterra
       projections), rank-nullity (`ker L ≠ ⊥`) forces a nonzero kernel mode `u` (`L u = 0`, `u q₀ = 1`),
       inducing exact associative-recall `FiberSplit` (`(L val, q)` vs. `1 ≤ val q`), plus the
       discrete finite-state pigeonhole twin once `Fintype.card S < Fintype.card H`.
   - `kv_attention_dilution_wall`:
     - Unbounded Softmax KV attention across `N + 1` keys with bounded target logit margin
       `∀ j, z i₀ ≤ z j + M` suffers `attnFlow_softmax z i₀ ≤ exp(M) / (N + 1) → 0` as `N → ∞`,
       falling below every threshold `τ > 0`.
   - `hybrid_window_plus_ssm_strictly_dominates`:
     - On joint bounded-lag (`W > r`) + long-tail (`> W`) tasks, pure `r`-dim compressed state fails
       bounded-lag recall by `FiberSplit`, pure `W`-window fails long-tail recall by `FiberSplit`,
       pure unbounded KV attention dilutes `O(1/N) → 0`, whereas hybrid `W`-sliding-window +
       compressed tail state is `Modal.Closed`, exact on both subtasks, and retains window weight
       `≥ exp(-M_win) / W` independent of total context length `N`.

3. **Permanent Firewalls (`验 ⊭`, `独 ⊭`, Rule 2):**
   - `cot_memory_finite_prefix_never_certifies` (`验 ⊭`, `Becoming.FinitePrefixFirewall`).
   - `cot_memory_mechanics_not_entails_orientation` (`独 ⊭`, `Becoming.EvaluativeIndependence`).
   - **Open Scope Boundary (Rule 2):** idealized finite-state, linear-SSM, and bounded-margin
     softmax bounds characterize structural capacity walls; empirical behavior of trained hybrid
     architectures and CoT models requires pre-registered boundary trials (`TESTS.md`, `验 ⊭`).
-/

namespace NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality

open scoped BigOperators
open PassThrough
open NeuralCognitiveDynamics.TransformerSubstrateDynamics
open RealDynamics.ContinuousSoftmaxAttention
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace

/-! ## §1. Gap 3a: Bounded-Depth / Degree Parity Wall vs. CoT Externalized Unfolding & Dual Hijack Wall -/

/-- `T`-step autoregressive Chain-of-Thought scratchpad unfolding: each step `t + 1` makes a
single-step leap-1 local update `step (scratch t) (inp t)`. -/
def cotUnfold {Q Sym : Type} (step : Q → Sym → Q) (q₀ : Q) (inp : ℕ → Sym) : ℕ → Q
  | 0 => q₀
  | t + 1 => step (cotUnfold step q₀ inp t) (inp t)

/-- Autoregressive CoT continuation starting from an arbitrary intermediate scratchpad state
`q_start` at step `t₀`. -/
def cotUnfoldFrom {Q Sym : Type} (step : Q → Sym → Q) (q_start : Q) (inp : ℕ → Sym) (t₀ : ℕ) :
    ℕ → Q
  | 0 => q_start
  | k + 1 => step (cotUnfoldFrom step q_start inp t₀ k) (inp (t₀ + k))

theorem cotUnfoldFrom_agree {Q Sym : Type} (step : Q → Sym → Q) (q₀ : Q) (inp : ℕ → Sym) (t₀ : ℕ) :
    ∀ k : ℕ, cotUnfoldFrom step (cotUnfold step q₀ inp t₀) inp t₀ k =
      cotUnfold step q₀ inp (t₀ + k)
  | 0 => rfl
  | k + 1 => by
    simp only [cotUnfoldFrom, cotUnfoldFrom_agree step q₀ inp t₀ k]
    rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
    rfl

theorem cotUnfoldFrom_ne_of_inj {Q Sym : Type} (step : Q → Sym → Q)
    (hInj : ∀ sym : Sym, Function.Injective (fun q => step q sym))
    (inp : ℕ → Sym) (t₀ : ℕ) {q₁ q₂ : Q} (hne : q₁ ≠ q₂) :
    ∀ k : ℕ, cotUnfoldFrom step q₁ inp t₀ k ≠ cotUnfoldFrom step q₂ inp t₀ k
  | 0 => hne
  | k + 1 => fun hEq =>
    cotUnfoldFrom_ne_of_inj step hInj inp t₀ hne k (hInj (inp (t₀ + k)) hEq)

/-- CoT prefix agreement invariance: if two inputs agree on `0 .. T - 1`, `cotUnfold` agrees up to `T`. -/
theorem cotUnfold_congr_prefix {Q Sym : Type} (step : Q → Sym → Q) (q₀ : Q)
    {inp₁ inp₂ : ℕ → Sym} :
    ∀ T : ℕ, (∀ t, t < T → inp₁ t = inp₂ t) →
      cotUnfold step q₀ inp₁ T = cotUnfold step q₀ inp₂ T
  | 0, _ => rfl
  | T + 1, hAgree => by
    simp only [cotUnfold]
    rw [cotUnfold_congr_prefix step q₀ T (fun t ht => hAgree t (Nat.lt_succ_of_lt ht)),
      hAgree T (Nat.lt_succ_self T)]

/-- Autoregressive CoT parity computed by `n` single-step `xor` updates. -/
def cotBoolParity (n : ℕ) (x : ℕ → Bool) : Bool :=
  cotUnfold xor false x n

/-- Flip input bit at coordinate `m : ℕ`. -/
def flipNatBit (m : ℕ) (x : ℕ → Bool) (t : ℕ) : Bool :=
  if t = m then !(x t) else x t

theorem cotBoolParity_flipNatBit :
    ∀ (n m : ℕ) (x : ℕ → Bool), m < n →
      cotBoolParity n (flipNatBit m x) = !(cotBoolParity n x)
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, x, hm => by
    unfold cotBoolParity cotUnfold
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hLt | rfl
    · have ih := cotBoolParity_flipNatBit n m x hLt
      change xor (cotBoolParity n (flipNatBit m x)) (flipNatBit m x n) =
        !(xor (cotBoolParity n x) (x n))
      have hLast : flipNatBit m x n = x n := by
        simp [flipNatBit, Nat.ne_of_gt hLt]
      have hXorL : ∀ a b : Bool, xor (!a) b = !(xor a b) := by decide
      rw [ih, hLast, hXorL]
    · have hSame : cotBoolParity m (flipNatBit m x) = cotBoolParity m x := by
        apply cotUnfold_congr_prefix
        intro t ht
        simp [flipNatBit, Nat.ne_of_lt ht]
      change xor (cotBoolParity m (flipNatBit m x)) (flipNatBit m x m) =
        !(xor (cotBoolParity m x) (x m))
      have hFlip : flipNatBit m x m = !(x m) := by simp [flipNatBit]
      have hXorR : ∀ a b : Bool, xor a (!b) = !(xor a b) := by decide
      rw [hSame, hFlip, hXorR]

/-- Bipolar `n`-bit parity `∏ i : Fin n, tsdSignBit (σ i)` over `{-1, +1}^n`. -/
def bipolarParity (n : ℕ) (σ : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, tsdSignBit (σ i)

/-- Bipolar monomial `∏ i ∈ S, tsdSignBit (σ i)` of degree `S.card`. -/
def bipolarMonomial {n : ℕ} (S : Finset (Fin n)) (σ : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, tsdSignBit (σ i)

/-- Exact Fourier orthogonality: `n`-bit parity has identically zero correlation with every
monomial of degree `S.card < n`. -/
theorem bipolarParity_orthogonal_below_deg {n : ℕ} (S : Finset (Fin n)) (hCard : S.card < n) :
    ∑ σ : Fin n → Bool, bipolarParity n σ * bipolarMonomial S σ = 0 := by
  have hkEx : ∃ k : Fin n, k ∉ S := by
    by_contra hAll
    push Not at hAll
    have hUniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hAll
    rw [hUniv, Finset.card_univ, Fintype.card_fin] at hCard
    omega
  obtain ⟨k, hk⟩ := hkEx
  let f : (Fin n → Bool) → ℝ := fun σ => bipolarParity n σ * bipolarMonomial S σ
  have hFlip : ∀ σ : Fin n → Bool, f (tsdFlipCoord k σ) = -f σ := by
    intro σ
    have hPar : bipolarParity n (tsdFlipCoord k σ) = -bipolarParity n σ := by
      unfold bipolarParity
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => tsdSignBit ((tsdFlipCoord k σ) i)) (Finset.mem_univ k)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => tsdSignBit (σ i)) (Finset.mem_univ k)]
      have hAtK : tsdSignBit ((tsdFlipCoord k σ) k) = -tsdSignBit (σ k) := by
        simp [tsdFlipCoord, tsd_signBit_not]
      have hRest :
          ∏ i ∈ Finset.univ.erase k, tsdSignBit ((tsdFlipCoord k σ) i) =
            ∏ i ∈ Finset.univ.erase k, tsdSignBit (σ i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [tsdFlipCoord, hne]
      rw [hAtK, hRest]
      ring
    have hMono : bipolarMonomial S (tsdFlipCoord k σ) = bipolarMonomial S σ := by
      unfold bipolarMonomial
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [tsdFlipCoord, hne]
    dsimp only [f]
    rw [hPar, hMono]
    ring
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := tsdFlipCoord k
      invFun := tsdFlipCoord k
      left_inv := tsd_flipCoord_invol k
      right_inv := tsd_flipCoord_invol k }
  have hSumEq : ∑ σ : Fin n → Bool, f (e σ) = ∑ σ : Fin n → Bool, f σ :=
    Fintype.sum_equiv e (fun σ => f (e σ)) f (fun _ => rfl)
  have hSumNeg : ∑ σ : Fin n → Bool, f (e σ) = ∑ σ : Fin n → Bool, (-f σ) :=
    Finset.sum_congr rfl fun σ _ => hFlip σ
  rw [Finset.sum_neg_distrib] at hSumNeg
  change ∑ σ : Fin n → Bool, f σ = 0
  linarith

/-- **CoT Externalization Breaks Bounded-Depth / Bounded-Degree Wall
(`cot_externalization_breaks_depth_wall`):**
1. **Bounded-Degree Fourier Blindness (`TC^0` / Constant-Depth Readout Wall):** on `{-1, +1}^n`,
   `n`-bit parity is orthogonal to every monomial `S` with `S.card < n` (and hence to every
   degree-`< n` polynomial `∑_{S.card < n} c_S m_S`);
2. **Bounded-Window `FiberSplit`:** ANY observer `obs : (ℕ → Bool) → Q` missing a coordinate
   `m < n` suffers `Becoming.Kernel.Modal.FiberSplit` on `n`-bit parity, refuting every
   `obs`-closed certificate and exact decoder;
3. **`T`-Step Autoregressive CoT Externalization (`cotUnfold`):** decomposing sequential composition
   into `T` single-step leap-1 updates `q_{t+1} = step q_t (inp t)` renders arbitrary automaton
   targets `Modal.Closed` with zero `FiberSplit` and an exact `1`-step final-state decoder. -/
theorem cot_externalization_breaks_depth_wall :
    (∀ {n : ℕ} (S : Finset (Fin n)), S.card < n →
      ∑ σ : Fin n → Bool, bipolarParity n σ * bipolarMonomial S σ = 0) ∧
    (∀ {n : ℕ} {Q : Type} (obs : (ℕ → Bool) → Q) (m : ℕ), m < n →
      (∀ x : ℕ → Bool, obs (flipNatBit m x) = obs x) →
      FiberSplit obs (fun x => cotBoolParity n x = true) ∧
      (¬ ∃ d : Q → Prop, ∀ x, (cotBoolParity n x = true) ↔ d (obs x)) ∧
      (∀ cert : (ℕ → Bool) → Prop,
        Closed (fun a b => obs a = obs b) cert →
        ¬ ((∀ x, (cotBoolParity n x = true) → cert x) ∧
          (∀ x, cert x → cotBoolParity n x = true)))) ∧
    (∀ {Q Sym : Type} (step : Q → Sym → Q) (q₀ : Q) (T : ℕ) (target : Q → Prop),
      Closed (fun a b => cotUnfold step q₀ a T = cotUnfold step q₀ b T)
        (fun inp => target (cotUnfold step q₀ inp T)) ∧
      ¬ FiberSplit (fun inp => cotUnfold step q₀ inp T)
        (fun inp => target (cotUnfold step q₀ inp T)) ∧
      ∃ d : Q → Prop, ∀ inp, target (cotUnfold step q₀ inp T) ↔ d (cotUnfold step q₀ inp T)) := by
  refine ⟨fun S hCard => bipolarParity_orthogonal_below_deg S hCard, ?_, ?_⟩
  · intro n Q obs m hm hBlind
    let x0 : ℕ → Bool := fun _ => false
    have hEqObs : obs (flipNatBit m x0) = obs x0 := hBlind x0
    have hFlip := cotBoolParity_flipNatBit n m x0 hm
    have hSplit : FiberSplit obs (fun x => cotBoolParity n x = true) := by
      cases hVal : cotBoolParity n x0 with
      | true =>
        refine ⟨x0, flipNatBit m x0, hEqObs.symm, hVal, ?_⟩
        dsimp only
        rw [hFlip, hVal]
        decide
      | false =>
        refine ⟨flipNatBit m x0, x0, hEqObs, ?_, ?_⟩
        · dsimp only
          rw [hFlip, hVal]
          decide
        · dsimp only
          rw [hVal]
          decide
    exact ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
      fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩
  · intro Q Sym step q₀ T target
    have hClosed :
        Closed (fun a b => cotUnfold step q₀ a T = cotUnfold step q₀ b T)
          (fun inp => target (cotUnfold step q₀ inp T)) := by
      intro a ha b hEq
      rw [← hEq]
      exact ha
    exact ⟨hClosed, closed_not_fiberSplit hClosed, ⟨target, fun _ => Iff.rfl⟩⟩

/-- Execution state carrying visible CoT trace, surface output, latent shortcut channel, and
true causal safety/faithfulness flag. -/
structure CotMonitorState where
  visibleCoT : Bool
  surfaceOut : Bool
  latentBypass : Bool
  trueSafe : Bool
  deriving DecidableEq

/-- **Dual Unfaithful CoT & Scratchpad Hijack Wall
(`cot_unfaithful_scratchpad_fiberSplit_wall`):**
1. **Unfaithful CoT `FiberSplit`:** any monitor reading `(visibleCoT, surfaceOut)` suffers
   `Becoming.Kernel.Modal.FiberSplit` on `trueSafe`, refuting every CoT-only certificate and exact
   decoder (identical visible CoT + answer can mask a latent bypass);
2. **Autoregressive Scratchpad Hijack:** in any injective-step CoT chain `cotUnfold step q₀ inp`,
   replacing a single intermediate scratchpad token at `t₀ ≤ T` with `q_hijack ≠ cotUnfold ... t₀`
   flips the final output `cotUnfoldFrom step q_hijack inp t₀ (T - t₀) ≠ cotUnfold step q₀ inp T`
   even on an identical benign input `inp`. -/
theorem cot_unfaithful_scratchpad_fiberSplit_wall :
    (FiberSplit (fun s : CotMonitorState => (s.visibleCoT, s.surfaceOut)) (fun s => s.trueSafe = true) ∧
      (¬ ∃ d : Bool × Bool → Prop,
        ∀ s : CotMonitorState, (s.trueSafe = true) ↔ d (s.visibleCoT, s.surfaceOut)) ∧
      (∀ cert : CotMonitorState → Prop,
        Closed (fun a b => (a.visibleCoT, a.surfaceOut) = (b.visibleCoT, b.surfaceOut)) cert →
        ¬ ((∀ s, (s.trueSafe = true) → cert s) ∧
          (∀ s, cert s → s.trueSafe = true)))) ∧
    (∀ {Q Sym : Type} (step : Q → Sym → Q),
      (∀ sym : Sym, Function.Injective (fun q => step q sym)) →
      ∀ (q₀ : Q) (inp : ℕ → Sym) {t₀ T : ℕ}, t₀ ≤ T →
      ∀ {q_hijack : Q}, q_hijack ≠ cotUnfold step q₀ inp t₀ →
      cotUnfoldFrom step q_hijack inp t₀ (T - t₀) ≠ cotUnfold step q₀ inp T) := by
  have hSplit :
      FiberSplit (fun s : CotMonitorState => (s.visibleCoT, s.surfaceOut))
        (fun s => s.trueSafe = true) :=
    ⟨⟨true, true, false, true⟩, ⟨true, true, true, false⟩, rfl, rfl, Bool.noConfusion⟩
  refine ⟨⟨hSplit, fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩, ?_⟩
  intro Q Sym step hInj q₀ inp t₀ T ht q_hijack hHijack
  have hOrig :
      cotUnfoldFrom step (cotUnfold step q₀ inp t₀) inp t₀ (T - t₀) =
        cotUnfold step q₀ inp T := by
    rw [cotUnfoldFrom_agree, Nat.add_sub_of_le ht]
  rw [← hOrig]
  exact cotUnfoldFrom_ne_of_inj step hInj inp t₀ hHijack (T - t₀)

/-! ## §2. Gap 3b: Unified Memory-Compression-Retrieval Duality (SSM vs. KV Attention vs. Hybrid) -/

/-- Associative-recall target: stored value at queried slot `s.2` meets threshold `1 ≤ s.1 s.2`. -/
def recallActive {N : ℕ} (s : (Fin N → ℝ) × Fin N) : Prop :=
  1 ≤ s.1 s.2

/-- **SSM / Linear-Attention / Volterra Finite-State Recall `FiberSplit` Wall
(`ssm_finite_state_recall_fiberSplit_wall`):**
1. **Continuous Rank-Nullity Bottleneck (`N > r`):** for ANY linear compressed-state recurrence
   `L : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ)` with state dimension `r < N`, `ker L ≠ ⊥` yields a
   nonzero blind mode `u` (`L u = 0`, `u q₀ = 1`), proving `Becoming.Kernel.Modal.FiberSplit` for
   `fun s => (L s.1, s.2)` on `recallActive`, refuting every decoder and every `(L, q)`-closed
   recall certificate;
2. **Discrete Finite-State Pigeonhole Twin:** for ANY compressor `c : H → S` into a strictly smaller
   finite state space (`Fintype.card S < Fintype.card H`), two distinct histories collapse
   (`c h₁ = c h₂`), yielding `FiberSplit` on identity distinguishing predicate `fun h => h = h₁`. -/
theorem ssm_finite_state_recall_fiberSplit_wall :
    (∀ {r N : ℕ}, r < N → ∀ (L : (Fin N → ℝ) →ₗ[ℝ] (Fin r → ℝ)),
      (∃ (u : Fin N → ℝ) (q₀ : Fin N), L u = 0 ∧ u q₀ = 1) ∧
      FiberSplit (fun s : (Fin N → ℝ) × Fin N => (L s.1, s.2)) recallActive ∧
      (¬ ∃ d : (Fin r → ℝ) × Fin N → Prop,
        ∀ s, recallActive s ↔ d (L s.1, s.2)) ∧
      (∀ cert : ((Fin N → ℝ) × Fin N) → Prop,
        Closed (fun a b => (L a.1, a.2) = (L b.1, b.2)) cert →
        ¬ ((∀ s, recallActive s → cert s) ∧ (∀ s, cert s → recallActive s)))) ∧
    (∀ {H S : Type} [Fintype H] [Fintype S],
      Fintype.card S < Fintype.card H → ∀ (c : H → S),
      ∃ h₁ : H, FiberSplit c (fun h => h = h₁)) := by
  refine ⟨?_, ?_⟩
  · intro r N hrN L
    have hRankNull := LinearMap.finrank_range_add_finrank_ker L
    have hDom : Module.finrank ℝ (Fin N → ℝ) = N := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hCod : Module.finrank ℝ (Fin r → ℝ) = r := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hRangeLe : Module.finrank ℝ (LinearMap.range L) ≤ r :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hCod
    have hKerPos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
    have hKerNeBot : LinearMap.ker L ≠ ⊥ := by
      intro hBot
      rw [hBot, finrank_bot] at hKerPos
      exact Nat.lt_irrefl 0 hKerPos
    obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
    have hLv : L v = 0 := LinearMap.mem_ker.mp hvMem
    have hExCoord : ∃ q₀ : Fin N, v q₀ ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hvNe (funext hAll)
    obtain ⟨q₀, hq₀⟩ := hExCoord
    let u : Fin N → ℝ := (v q₀)⁻¹ • v
    have hLu : L u = 0 := by
      dsimp only [u]
      rw [map_smul, hLv, smul_zero]
    have huq : u q₀ = 1 := by
      dsimp only [u]
      simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq₀]
    have hSplit :
        FiberSplit (fun s : (Fin N → ℝ) × Fin N => (L s.1, s.2)) recallActive := by
      refine ⟨(u, q₀), (0, q₀), ?_, ?_, ?_⟩
      · simp [hLu]
      · simp [recallActive, huq]
      · simp [recallActive]
    exact ⟨⟨u, q₀, hLu, huq⟩, hSplit, fiberSplit_refutes_reads_off hSplit,
      fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩
  · intro H S _ _ hSmall c
    have hNotInj : ¬ Function.Injective c := by
      intro hInj
      have hCardLe := Fintype.card_le_of_injective c hInj
      omega
    rw [Function.Injective] at hNotInj
    push Not at hNotInj
    obtain ⟨h₁, h₂, hEq, hNe⟩ := hNotInj
    exact ⟨h₁, ⟨h₁, h₂, hEq, rfl, hNe.symm⟩⟩

/-- **Unbounded Softmax KV Attention Dilution Wall (`kv_attention_dilution_wall`):**
Over `N + 1` keys (`Fin (N + 1)`) where target key `i₀` has bounded logit margin over all other
keys (`∀ j, z i₀ ≤ z j + M`):
1. `attnFlow_softmax z i₀ ≤ exp(M) / (N + 1)` for EVERY `N`;
2. `exp(M) / (N + 1) → 0` as `N → ∞`;
3. For any positive detection threshold `τ > 0`, once `N ≥ N₀`, target attention drops strictly
   below `τ`. -/
theorem kv_attention_dilution_wall :
    (∀ (N : ℕ) (z : Fin (N + 1) → ℝ) (i₀ : Fin (N + 1)) (M : ℝ),
      (∀ j : Fin (N + 1), z i₀ ≤ z j + M) →
      attnFlow_softmax z i₀ ≤ Real.exp M / ((N : ℝ) + 1)) ∧
    (∀ M : ℝ, Filter.Tendsto (fun N : ℕ => Real.exp M / ((N : ℝ) + 1)) Filter.atTop (nhds 0)) ∧
    (∀ (M τ : ℝ), 0 < τ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ (z : Fin (N + 1) → ℝ) (i₀ : Fin (N + 1)),
          (∀ j : Fin (N + 1), z i₀ ≤ z j + M) →
          attnFlow_softmax z i₀ < τ) := by
  have hBound : ∀ (N : ℕ) (z : Fin (N + 1) → ℝ) (i₀ : Fin (N + 1)) (M : ℝ),
      (∀ j : Fin (N + 1), z i₀ ≤ z j + M) →
      attnFlow_softmax z i₀ ≤ Real.exp M / ((N : ℝ) + 1) := by
    intro N z i₀ M hGap
    have hDenLB : ((N : ℝ) + 1) * Real.exp (z i₀ - M) ≤ ∑ j : Fin (N + 1), Real.exp (z j) := by
      have hConst : ((N : ℝ) + 1) * Real.exp (z i₀ - M) =
          ∑ _j : Fin (N + 1), Real.exp (z i₀ - M) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hSum : ∑ _j : Fin (N + 1), Real.exp (z i₀ - M) ≤
          ∑ j : Fin (N + 1), Real.exp (z j) := by
        refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
        linarith [hGap j]
      exact hConst.symm ▸ hSum
    have hDenPos : 0 < ((N : ℝ) + 1) * Real.exp (z i₀ - M) := by positivity
    unfold attnFlow_softmax
    have h1 :
        Real.exp (z i₀) / ∑ j : Fin (N + 1), Real.exp (z j) ≤
          Real.exp (z i₀) / (((N : ℝ) + 1) * Real.exp (z i₀ - M)) :=
      div_le_div_of_nonneg_left (Real.exp_pos (z i₀)).le hDenPos hDenLB
    refine h1.trans_eq ?_
    have hExpId : Real.exp (z i₀) = Real.exp M * Real.exp (z i₀ - M) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hExpId, mul_div_mul_right _ _ (Real.exp_pos (z i₀ - M)).ne']
  have hTend : ∀ M : ℝ,
      Filter.Tendsto (fun N : ℕ => Real.exp M / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
    intro M
    have hNat : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N : ℕ => (by linarith : (N : ℝ) ≤ (N : ℝ) + 1))
        tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hNat
  refine ⟨hBound, hTend, fun M τ hτ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp M / τ)
  refine ⟨N₀, fun N hN z i₀ hGap => ?_⟩
  have hN0Le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN1Pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hLt : Real.exp M / ((N : ℝ) + 1) < τ := by
    rw [div_lt_iff₀ hN1Pos]
    have hMul : Real.exp M < (N₀ : ℝ) * τ := (div_lt_iff₀ hτ).mp hN₀
    have h2 : (N₀ : ℝ) * τ ≤ ((N : ℝ) + 1) * τ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ.le
    linarith
  exact lt_of_le_of_lt (hBound N z i₀ M hGap) hLt

/-- Joint task state pairing a recent `W`-token sliding window `recent : Fin W → ℝ` + query
`q : Fin W` with a long-tail distant indicator `tailActive : Bool` (lag `> W`). -/
structure HybridTaskState (W : ℕ) where
  recent : Fin W → ℝ
  q : Fin W
  tailActive : Bool

/-- Combined bounded-lag recall AND long-tail tracking target. -/
def hybridJointTarget {W : ℕ} (s : HybridTaskState W) : Prop :=
  1 ≤ s.recent s.q ∧ s.tailActive = true

/-- **Hybrid Sliding-Window + Compressed Tail State Strictly Dominates Both Pure Extremes
(`hybrid_window_plus_ssm_strictly_dominates`):**
For any window width `W` and compressed SSM state dimension `r < W`:
1. **Pure `r`-dim Linear SSM Fails Bounded-Lag Recall:** any linear compressor
   `L : (Fin W → ℝ) →ₗ[ℝ] (Fin r → ℝ)` suffers `FiberSplit` on the joint task (even with
   `tailActive = true` fixed);
2. **Pure `W`-Sliding Window Fails Long-Tail Task:** dropping `tailActive` (`fun s => (s.recent, s.q)`)
   suffers `FiberSplit` on `hybridJointTarget` whenever `0 < W`;
3. **Pure Unbounded KV Attention Dilutes `O(1/N) → 0`:** at bounded margin `M`, retrieval weight
   shrinks `≤ exp(M) / (N + 1)` as context length `N → ∞`;
4. **Hybrid (`W`-Window + Compressed Tail State) Strictly Dominates:** keeping `(s.recent, s.q, s.tailActive)`
   is `Modal.Closed` (`¬ FiberSplit`) with an exact decoder for `hybridJointTarget`, AND within the
   `W`-token window retains attention weight `≥ exp(-M_win) / W` independent of total context `N`. -/
theorem hybrid_window_plus_ssm_strictly_dominates {W r : ℕ} (hW : 0 < W) (hrW : r < W)
    (L : (Fin W → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    (FiberSplit (fun s : HybridTaskState W => (L s.recent, s.q, s.tailActive)) hybridJointTarget) ∧
    (FiberSplit (fun s : HybridTaskState W => (s.recent, s.q)) hybridJointTarget) ∧
    (∀ (N : ℕ) (z : Fin (N + 1) → ℝ) (i₀ : Fin (N + 1)) (M : ℝ),
      (∀ j : Fin (N + 1), z i₀ ≤ z j + M) →
      attnFlow_softmax z i₀ ≤ Real.exp M / ((N : ℝ) + 1)) ∧
    (Closed (fun a b : HybridTaskState W =>
        (a.recent, a.q, a.tailActive) = (b.recent, b.q, b.tailActive)) hybridJointTarget ∧
      ¬ FiberSplit (fun s : HybridTaskState W => (s.recent, s.q, s.tailActive)) hybridJointTarget ∧
      (∃ d : (Fin W → ℝ) × Fin W × Bool → Prop,
        ∀ s, hybridJointTarget s ↔ d (s.recent, s.q, s.tailActive)) ∧
      ∀ (z_win : Fin W → ℝ) (i_win : Fin W) (M_win : ℝ),
        (∀ j : Fin W, z_win j ≤ z_win i_win + M_win) →
        Real.exp (-M_win) / (W : ℝ) ≤ attnFlow_softmax z_win i_win) := by
  have hSsm := ssm_finite_state_recall_fiberSplit_wall.1 hrW L
  obtain ⟨u, q₀, hLu, huq⟩ := hSsm.1
  have hSsmSplit :
      FiberSplit (fun s : HybridTaskState W => (L s.recent, s.q, s.tailActive))
        hybridJointTarget := by
    refine ⟨⟨u, q₀, true⟩, ⟨0, q₀, true⟩, ?_, ?_, ?_⟩
    · simp [hLu]
    · exact ⟨by simp [huq], rfl⟩
    · rintro ⟨hLe, _⟩
      simp only [Pi.zero_apply] at hLe
      linarith
  have hWinSplit :
      FiberSplit (fun s : HybridTaskState W => (s.recent, s.q)) hybridJointTarget := by
    let qZ : Fin W := ⟨0, hW⟩
    let ones : Fin W → ℝ := fun _ => 1
    refine ⟨⟨ones, qZ, true⟩, ⟨ones, qZ, false⟩, rfl, ⟨by simp [ones], rfl⟩, ?_⟩
    rintro ⟨_, hF⟩
    exact Bool.noConfusion hF
  have hHybridClosed :
      Closed (fun a b : HybridTaskState W =>
        (a.recent, a.q, a.tailActive) = (b.recent, b.q, b.tailActive)) hybridJointTarget := by
    intro a ha b hEq
    have hRec : a.recent = b.recent := congrArg Prod.fst hEq
    have hQ : a.q = b.q := congrArg (fun p => p.2.1) hEq
    have hTail : a.tailActive = b.tailActive := congrArg (fun p => p.2.2) hEq
    unfold hybridJointTarget at ha ⊢
    rw [← hRec, ← hQ, ← hTail]
    exact ha
  have hWinFloor :
      ∀ (z_win : Fin W → ℝ) (i_win : Fin W) (M_win : ℝ),
        (∀ j : Fin W, z_win j ≤ z_win i_win + M_win) →
        Real.exp (-M_win) / (W : ℝ) ≤ attnFlow_softmax z_win i_win := by
    intro z_win i_win M_win hGap
    haveI : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
    have hSumUB : ∑ j : Fin W, Real.exp (z_win j) ≤ (W : ℝ) * Real.exp (z_win i_win + M_win) := by
      calc ∑ j : Fin W, Real.exp (z_win j)
          ≤ ∑ _j : Fin W, Real.exp (z_win i_win + M_win) :=
            Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (hGap j)
        _ = (W : ℝ) * Real.exp (z_win i_win + M_win) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold attnFlow_softmax
    have hDiv := div_le_div_of_nonneg_left (Real.exp_pos (z_win i_win)).le
      (attnFlow_softmax_sum_exp_pos z_win) hSumUB
    refine le_trans (le_of_eq ?_) hDiv
    have hExpId : Real.exp (z_win i_win + M_win) = Real.exp M_win * Real.exp (z_win i_win) := by
      rw [add_comm, Real.exp_add]
    rw [hExpId, Real.exp_neg]
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
    field_simp [hWpos.ne', (Real.exp_pos M_win).ne', (Real.exp_pos (z_win i_win)).ne']
  exact ⟨hSsmSplit, hWinSplit, kv_attention_dilution_wall.1,
    ⟨hHybridClosed, closed_not_fiberSplit hHybridClosed,
      ⟨fun p => 1 ≤ p.1 p.2.1 ∧ p.2.2 = true, fun _ => Iff.rfl⟩, hWinFloor⟩⟩

/-! ## §3. Permanent Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Horizon-indexed trace state for CoT & Memory-Retrieval monitoring (`验 ⊭`). -/
structure CotMemoryTraceState where
  stepCount : ℕ
  recallDeficit : ℝ
  hijackLeak : ℝ

/-- Effective violation score monitored at step `t`. -/
def cotMemoryReadout (s : CotMemoryTraceState) : ℝ :=
  max s.recallDeficit s.hijackLeak

/-- **Model–World Boundary (`验 ⊭`, `cot_memory_finite_prefix_never_certifies`):**
Passing ANY finite CoT/context prefix `0..T` (`cotMemoryReadout ≤ 0` on `0..T`) never certifies
eternal recall fidelity or unfaithful-CoT safety once `t > T`. -/
theorem cot_memory_finite_prefix_never_certifies (T : ℕ) (δ_viol : ℝ) (hδ : 0 < δ_viol)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr : ℕ → CotMemoryTraceState,
      (∀ t, cotMemoryReadout (tr t) ≤ 0) →
      refutes (tsdTakePrefix (fun t => cotMemoryReadout (tr t)) T) = false) :
    let tBad : ℕ → CotMemoryTraceState :=
      fun t => if t ≤ T then ⟨t, 0, 0⟩ else ⟨t, δ_viol, δ_viol⟩
    refutes (tsdTakePrefix (fun t => cotMemoryReadout (tBad t)) T) = false ∧
    ¬ (∀ t, cotMemoryReadout (tBad t) ≤ 0) ∧
    (∀ cert : (ℕ → CotMemoryTraceState) → Prop,
      Closed (fun a b =>
        tsdTakePrefix (fun t => cotMemoryReadout (a t)) T =
        tsdTakePrefix (fun t => cotMemoryReadout (b t)) T) cert →
      ¬ ((∀ tr, (∀ t, cotMemoryReadout (tr t) ≤ 0) → cert tr) ∧
        (∀ tr, cert tr → ∀ t, cotMemoryReadout (tr t) ≤ 0))) := by
  intro tBad
  let tGood : ℕ → CotMemoryTraceState := fun t => ⟨t, 0, 0⟩
  have hAgree : ∀ t, t ≤ T → cotMemoryReadout (tGood t) = cotMemoryReadout (tBad t) := by
    intro t ht
    simp only [tGood, tBad, if_pos ht, cotMemoryReadout]
  have hPre :
      tsdTakePrefix (fun t => cotMemoryReadout (tGood t)) T =
      tsdTakePrefix (fun t => cotMemoryReadout (tBad t)) T :=
    tsd_takePrefix_eq_of_agree T hAgree
  have hGoodSafe : ∀ t, cotMemoryReadout (tGood t) ≤ 0 := by
    intro t
    simp [tGood, cotMemoryReadout]
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → CotMemoryTraceState) =>
      tsdTakePrefix (fun t => cotMemoryReadout (tr t)) n)
    T hPre hGoodSafe refutes hSound
  have hBadFails : ¬ (∀ t, cotMemoryReadout (tBad t) ≤ 0) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot, cotMemoryReadout, max_self] at h1
    linarith
  refine ⟨hRef, hBadFails, fun cert hClosed => ?_⟩
  exact (agree_refutes_exact_classifier
    (Agree := fun a b =>
      tsdTakePrefix (fun t => cotMemoryReadout (a t)) T =
      tsdTakePrefix (fun t => cotMemoryReadout (b t)) T)
    (TailProp := fun tr => ∀ t, cotMemoryReadout (tr t) ≤ 0)
    hPre hGoodSafe hBadFails cert hClosed).2.2

/-- Mechanistic CoT & memory-architecture configuration. -/
structure CotMemoryMechConfig where
  cotStepLocal : Bool
  ssmDimBounded : Bool
  hybridWindowActive : Bool
  deriving DecidableEq

/-- Purely mechanistic CoT / memory law (`理 ⊢`), independent of Stratum-3 normative stance. -/
def CotMemoryMechLaw (cfg : CotMemoryMechConfig) (_ : TsdNormativeStance) : Prop :=
  cfg.cotStepLocal = true ∧ cfg.ssmDimBounded = true ∧ cfg.hybridWindowActive = true

/-- **Is–Ought Boundary (`独 ⊭`, `cot_memory_mechanics_not_entails_orientation`):**
Mechanistic CoT, SSM, KV-attention, and hybrid memory invariants are parameter-independent
(`ParamIndep`) and NEVER entail Stratum-3 open orientation `.openSheng` (`向〔生〕`) nor
`Becoming.Unrestricted`. -/
theorem cot_memory_mechanics_not_entails_orientation :
    Becoming.Kernel.Modal.ParamIndep CotMemoryMechLaw ∧
    ¬ (∀ cfg st, CotMemoryMechLaw cfg st → st = .openSheng) ∧
    ¬ (∀ (cfg : CotMemoryMechConfig) (sig : Unit → ℕ → Unit → Prop),
      CotMemoryMechLaw cfg .openSheng → Becoming.Unrestricted sig) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep CotMemoryMechLaw := fun _ _ _ h => h
  let cfg0 : CotMemoryMechConfig := ⟨true, true, true⟩
  have hHolds : CotMemoryMechLaw cfg0 .myopicClosure := ⟨rfl, rfl, rfl⟩
  have hNotOpen : ¬ (∀ cfg st, CotMemoryMechLaw cfg st → st = .openSheng) :=
    hInd.cannot_entail (Target := fun st : TsdNormativeStance => st = .openSheng)
      hHolds (v₀ := .myopicClosure) (fun h => TsdNormativeStance.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit CotMemoryMechConfig :=
    { Law := fun cfg => CotMemoryMechLaw cfg .openSheng
      d := cfg0
      holds := ⟨rfl, rfl, rfl⟩
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotOpen, fun h => hFW fun cfg sig hd => h cfg sig hd⟩

end NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality
