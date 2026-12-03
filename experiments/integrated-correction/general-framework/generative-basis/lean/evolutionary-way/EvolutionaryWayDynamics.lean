import OperationalSpace.Base
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Evolutionary selection, conscience, and recovery over the reals (`EvolutionaryWayDynamics`)

Row `ES1`. Standard Mathlib axioms (`{propext, Classical.choice, Quot.sound}`), `0` custom axioms,
`0` `sorry`, zero transitive `QuantumOperatorLayer`. These are conditional mathematical models,
not empirical claims that selection necessarily evolves conscience; evaluative orientation remains
separately supplied.

* `geometric_sum_identity`: for `γ ≠ 1`, the finite discounted sum equals `(1 - γ ^ T) / (1 - γ)`.
* `horizon_discounted_fitness_crossover`: for `γ < 1` and `0 < gKey < gExt`, `V_ext γ T gExt < V_key γ gKey`
  holds iff `1 - gKey / gExt < γ ^ T`, and `V_key γ gKey < V_ext γ T gExt` holds iff
  `γ ^ T < 1 - gKey / gExt`.
* `concrete_horizon_crossover_witness`: `gExt = 2`, `gKey = 1`, `T = 2` give `2 < 3` at `γ = 1/2`
  and `18/5 < 5` at `γ = 4/5`.
* `monoculture_vs_diverse_keystone_multiplicative_viability`: `0 < mass`, `1 < b < a`, `0 < c`,
  and `1 < b ^ k * c` give faster monoculture calm growth, extinction at shock `k` and thereafter,
  and positive diverse cycle populations exceeding any real `M`.
* `precommit_reserve_closed_form`: `floor ≤ r₀` and `dKey ≤ renew` give the exact discrete orbit
  `r₀ + n * (renew - dKey)`, continuous nonnegative-time safety, and a `Becoming.Viability.Kernel`.
* `fast_iteration_latency_overshoot_wall`: `0 < v`, `0 < τ`, `floor ≤ r₀`, `r₀ - floor < v * τ`,
  and `dKey ≤ renew` give both a breach at `τ` and a breach at a real time `t ∈ (0, τ)`, contrasted
  against the separately supplied sustainable cap preserving `Becoming.Viability.Kernel` and closed form.
* `conscience_horizon_compression_bound`: for `0 ≤ γ < 1`, `0 < gKey`, `gExt - gKey < penalty`,
  and `1 ≤ T`, the penalized per-step payoff and its finite discounted total are strictly below the
  perpetual keystone payoff for every `γ ∈ [0, 1)`, including `γ = 0`.
* `quantitative_alienation_threshold_dichotomy`: exact strict and weak utility thresholds separating
  proxy override (`wP * (proxyExt - proxyKey) > wC * (harmExt - harmKey)`) from unalienated
  conscience dominance (`wP * (proxyExt - proxyKey) ≤ wC * (harmExt - harmKey)`).
* `de_alienation_continuous_headroom_window`: for `dKey ≤ renew < dExt` and natural turning time
  `tTurn`, gives an exact headroom IFF for `Becoming.Viability.Kernel` on the time-indexed reserve
  process, nonnegative real-time safety when within headroom, and breach at `tTurn` when exceeded.
* `anytime_alienation_monitoring_bridge`: conjoins the fixed passive/active probe separation
  (`ConstructiveSynthesis.WaldChernoff.passive_blindness_vs_active_probe_separation`) with
  `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid` for any separately supplied
  conditional-null kernel `K` with `0 < α`, `0 < p₀ < 1`, and `∀ h, (K h).w true ≤ p₀`.
* `evolutionary_way_dynamics_master_synthesis`: collects the numerical crossover, every-discount
  conscience compression, pre-commit viability, biodiversity, overshoot, recovery, proxy-threshold
  witnesses, and monitoring bridge.
-/

noncomputable section

namespace EvolutionaryWayDynamics

open Becoming
open Becoming.Viability
open ConstructiveSynthesis.WaldChernoff
open ConstructiveSynthesis.Ville

/-- Finite extractor payoff followed by zero payoff. -/
def V_ext (γ : ℝ) (T : ℕ) (gExt : ℝ) : ℝ := gExt * (1 - γ ^ T) / (1 - γ)
/-- Perpetual keystone payoff. -/
def V_key (γ gKey : ℝ) : ℝ := gKey / (1 - γ)
/-- Conscience is charged on each extracting step. -/
def V_ext_penalized (γ : ℝ) (T : ℕ) (gExt penalty : ℝ) : ℝ := V_ext γ T (gExt - penalty)

theorem geometric_sum_identity (γ : ℝ) (T : ℕ) (hγ : γ ≠ 1) :
    ∑ t ∈ Finset.range T, γ ^ t = (1 - γ ^ T) / (1 - γ) := by
  have hd : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  apply (eq_div_iff hd).mpr
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem horizon_discounted_fitness_crossover (γ gKey gExt : ℝ) (T : ℕ)
    (hγ1 : γ < 1) (hKey : 0 < gKey) (hExt : gKey < gExt) :
    (V_ext γ T gExt < V_key γ gKey ↔ 1 - gKey / gExt < γ ^ T) ∧
    (V_key γ gKey < V_ext γ T gExt ↔ γ ^ T < 1 - gKey / gExt) := by
  have hd : 0 < 1 - γ := sub_pos.mpr hγ1
  have he : 0 < gExt := lt_trans hKey hExt
  unfold V_ext V_key
  rw [div_lt_div_iff_of_pos_right hd, div_lt_div_iff_of_pos_right hd]
  constructor <;> constructor <;> intro h
  · have h1 : 1 - γ ^ T < gKey / gExt := (lt_div_iff₀ he).mpr (by rw [mul_comm]; exact h)
    linarith
  · have h1 : 1 - γ ^ T < gKey / gExt := by linarith
    have h2 := (lt_div_iff₀ he).mp h1
    rw [mul_comm]
    exact h2
  · have h1 : gKey / gExt < 1 - γ ^ T := (div_lt_iff₀ he).mpr (by rw [mul_comm]; exact h)
    linarith
  · have h1 : gKey / gExt < 1 - γ ^ T := by linarith
    have h2 := (div_lt_iff₀ he).mp h1
    rw [mul_comm]
    exact h2

theorem concrete_horizon_crossover_witness :
    V_key (1/2) 1 = 2 ∧ V_ext (1/2) 2 2 = 3 ∧
    V_key (1/2) 1 < V_ext (1/2) 2 2 ∧
    V_ext (4/5) 2 2 = 18/5 ∧ V_key (4/5) 1 = 5 ∧
    V_ext (4/5) 2 2 < V_key (4/5) 1 := by
  norm_num [V_key, V_ext]

/-- Monoculture calm population, with a lethal first shock at step k. -/
def monoPop (mass a : ℝ) (k t : ℕ) : ℝ := if t < k then mass * a ^ t else 0
/-- Diverse population sampled at complete calm/shock cycles. -/
def diversePop (mass b c : ℝ) (k n : ℕ) : ℝ := mass * (b ^ k * c) ^ n

/-- The calm-prefix comparison ranges over natural times `0 < t < k` and is vacuous for `k ≤ 1`.
The explicit modeling-domain hypothesis `0 < c` records a positive shock multiplier. It also
follows from `1 < b` and `1 < b ^ k * c`, since `b ^ k` is positive. -/
theorem monoculture_vs_diverse_keystone_multiplicative_viability
    (mass a b c : ℝ) (k : ℕ) (hm : 0 < mass) (hb : 1 < b) (ha : b < a)
    (hc : 0 < c) (hcycle : 1 < b ^ k * c) :
    (∀ t : ℕ, 0 < t → t < k → mass * b ^ t < monoPop mass a k t) ∧
    (∀ t : ℕ, k ≤ t → monoPop mass a k t = 0) ∧
    (∀ n : ℕ, 0 < diversePop mass b c k n) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < diversePop mass b c k n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htk
    unfold monoPop
    rw [if_pos htk]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha (by linarith) (Nat.ne_of_gt ht)) hm
  · intro t ht
    exact if_neg (Nat.not_lt.mpr ht)
  · intro n
    exact mul_pos hm (pow_pos (mul_pos (pow_pos (by linarith) k) hc) n)
  · intro M
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / mass) hcycle
    exact ⟨n, (div_lt_iff₀ hm).mp hn |>.trans_eq (mul_comm _ _)⟩

theorem precommit_reserve_closed_form (r₀ floor renew dKey : ℝ)
    (hFloor : floor ≤ r₀) (hCap : dKey ≤ renew) :
    (∀ n : ℕ, iterMap (fun r : ℝ => r + (renew - dKey)) n r₀ =
      r₀ + (n : ℝ) * (renew - dKey)) ∧
    (∀ t : ℝ, 0 ≤ t → floor ≤ r₀ + t * (renew - dKey)) ∧
    Viability.Kernel (OperationalSpace.detProcess (fun r : ℝ => r + (renew - dKey)))
      (fun r => floor ≤ r) r₀ := by
  have horbit : ∀ n : ℕ, iterMap (fun r : ℝ => r + (renew - dKey)) n r₀ =
      r₀ + (n : ℝ) * (renew - dKey) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rfl
    | succ n ih =>
      rw [iterMap_succ_apply, ih]
      push_cast
      ring
  have hall : ∀ t : ℝ, 0 ≤ t → floor ≤ r₀ + t * (renew - dKey) := by
    intro t ht
    linarith [mul_nonneg ht (sub_nonneg.mpr hCap)]
  refine ⟨horbit, hall, ?_⟩
  apply (Viability.kernel_detProcess_iff_iterMap
    (fun r : ℝ => r + (renew - dKey)) (fun r => floor ≤ r) r₀).mpr
  intro n
  rw [horbit]
  exact hall n (Nat.cast_nonneg n)

theorem fast_iteration_latency_overshoot_wall (r₀ floor v τ renew dKey : ℝ)
    (hv : 0 < v) (hτ : 0 < τ) (hFloor : floor ≤ r₀)
    (hOver : r₀ - floor < v * τ) (hCap : dKey ≤ renew) :
    r₀ - v * τ < floor ∧
    (∃ t : ℝ, 0 < t ∧ t < τ ∧ r₀ - v * t < floor) ∧
    (∀ n : ℕ, iterMap (fun r : ℝ => r + (renew - dKey)) n r₀ =
      r₀ + (n : ℝ) * (renew - dKey)) ∧
    (∀ t : ℝ, 0 ≤ t → floor ≤ r₀ + t * (renew - dKey)) ∧
    Viability.Kernel (OperationalSpace.detProcess (fun r : ℝ => r + (renew - dKey)))
      (fun r => floor ≤ r) r₀ := by
  have hdiv : (r₀ - floor) / v < τ := (div_lt_iff₀ hv).mpr (by rw [mul_comm]; exact hOver)
  have hdiv0 : 0 ≤ (r₀ - floor) / v := div_nonneg (sub_nonneg.mpr hFloor) hv.le
  have hmul : v * ((r₀ - floor) / v) = r₀ - floor := mul_div_cancel₀ _ (ne_of_gt hv)
  refine ⟨by linarith, ?_, precommit_reserve_closed_form r₀ floor renew dKey hFloor hCap⟩
  refine ⟨(((r₀ - floor) / v) + τ) / 2, by linarith, by linarith, ?_⟩
  have hgt : (r₀ - floor) / v < (((r₀ - floor) / v) + τ) / 2 := by linarith
  have hmul_lt := mul_lt_mul_of_pos_left hgt hv
  rw [hmul] at hmul_lt
  linarith

theorem conscience_horizon_compression_bound (γ gExt gKey penalty : ℝ) (T : ℕ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hKey : 0 < gKey)
    (hPenalty : gExt - gKey < penalty) (hT : 1 ≤ T) :
    gExt - penalty < gKey ∧ V_ext_penalized γ T gExt penalty < V_key γ gKey := by
  have hp0 : 0 ≤ γ ^ T := pow_nonneg hγ0 T
  have hp1 : γ ^ T < 1 := pow_lt_one₀ hγ0 hγ1 (Nat.ne_of_gt hT)
  have hlocal : gExt - penalty < gKey := by linarith
  refine ⟨hlocal, ?_⟩
  unfold V_ext_penalized V_ext V_key
  apply (div_lt_div_iff_of_pos_right (sub_pos.mpr hγ1)).mpr
  have hmul : (gExt - penalty) * (1 - γ ^ T) < gKey * (1 - γ ^ T) :=
    mul_lt_mul_of_pos_right hlocal (sub_pos.mpr hp1)
  have hkg : 0 ≤ gKey * γ ^ T := mul_nonneg hKey.le hp0
  linarith

theorem quantitative_alienation_threshold_dichotomy
    (wP wC proxyExt proxyKey harmExt harmKey : ℝ) :
    (wP * proxyExt - wC * harmExt > wP * proxyKey - wC * harmKey ↔
      wP * (proxyExt - proxyKey) > wC * (harmExt - harmKey)) ∧
    (wP * proxyKey - wC * harmKey ≥ wP * proxyExt - wC * harmExt ↔
      wP * (proxyExt - proxyKey) ≤ wC * (harmExt - harmKey)) := by
  have h1 : wP * (proxyExt - proxyKey) = wP * proxyExt - wP * proxyKey := by ring
  have h2 : wC * (harmExt - harmKey) = wC * harmExt - wC * harmKey := by ring
  rw [h1, h2]
  constructor <;> constructor <;> intro h <;> linarith

/-- Real-time extraction before the switch; sustainable regeneration afterwards. -/
def recoveryReserve (r₀ renew dExt dKey tTurn t : ℝ) : ℝ :=
  r₀ - min t tTurn * (dExt - renew) + max (t - tTurn) 0 * (renew - dKey)

/-- The real-time safety conclusion uses `0 ≤ t` as an explicit nonnegative-time modeling-domain
restriction. Under the headroom condition, the linear reserve lower bound holds algebraically
for every real `t`. -/
theorem de_alienation_continuous_headroom_window (r₀ floor renew dExt dKey : ℝ)
    (tTurn : ℕ) (hCap : dKey ≤ renew) (hExt : renew < dExt) :
    (Viability.Kernel (OperationalSpace.detProcess (fun n : ℕ => n + 1))
      (fun n => floor ≤ recoveryReserve r₀ renew dExt dKey tTurn n) 0 ↔
      (tTurn : ℝ) * (dExt - renew) ≤ r₀ - floor) ∧
    ((tTurn : ℝ) * (dExt - renew) ≤ r₀ - floor →
      ∀ t : ℝ, 0 ≤ t → floor ≤ recoveryReserve r₀ renew dExt dKey tTurn t) ∧
    (r₀ - floor < (tTurn : ℝ) * (dExt - renew) →
      recoveryReserve r₀ renew dExt dKey tTurn tTurn < floor) := by
  have hturn : recoveryReserve r₀ renew dExt dKey tTurn tTurn =
      r₀ - (tTurn : ℝ) * (dExt - renew) := by simp [recoveryReserve]
  have hall : (tTurn : ℝ) * (dExt - renew) ≤ r₀ - floor →
      ∀ t : ℝ, 0 ≤ t → floor ≤ recoveryReserve r₀ renew dExt dKey tTurn t := by
    intro hh t _ht
    unfold recoveryReserve
    have hmin := mul_le_mul_of_nonneg_right (min_le_right t (tTurn : ℝ)) (sub_nonneg.mpr hExt.le)
    have hmax := mul_nonneg (le_max_right (t - (tTurn : ℝ)) 0) (sub_nonneg.mpr hCap)
    linarith
  have hiter : ∀ n : ℕ, iterMap (fun n : ℕ => n + 1) n 0 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterMap_succ_apply, ih]
  refine ⟨⟨?_, ?_⟩, hall, ?_⟩
  · intro hk
    have h := (Viability.kernel_detProcess_iff_iterMap
      (fun n : ℕ => n + 1)
      (fun n => floor ≤ recoveryReserve r₀ renew dExt dKey tTurn n) 0).mp hk tTurn
    rw [hiter, hturn] at h
    linarith
  · intro hh
    apply (Viability.kernel_detProcess_iff_iterMap
      (fun n : ℕ => n + 1)
      (fun n => floor ≤ recoveryReserve r₀ renew dExt dKey tTurn n) 0).mpr
    intro n
    rw [hiter]
    exact hall hh n (Nat.cast_nonneg n)
  · intro hh
    rw [hturn]
    linarith

/-- The fixed passive/active witness, including sharp one-step probe errors. -/
def ProbeSeparation : Prop :=
  (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
    ∀ (test : SeqTest Unit Bool) (T : ℕ),
      alarmProb passiveChannel0 test [] T = alarmProb passiveChannel1 test [] T ∧
      alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
  (0 < actionKL activeChannel1 activeChannel0 true ∧
    alarmProb activeChannel0 oneStepProbeTest [] 1 = 1/4 ∧
    1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1/4 ∧
    expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
    binaryKL (1 - (1/4 : ℝ)) (1/4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
      expectedStop activeChannel1 oneStepProbeTest [] 1)

/-- False alarms of the Jeffreys process under the supplied history-dependent null. -/
def AnytimeBound (K : List Bool → ObservationalFidelity.FinDist Bool) (p₀ α : ℝ) : Prop :=
  ∀ T : ℕ, treeProb K
    (crossed (bernoulliEProcess p₀
      (ktForecast p₀ (1/2) 1 (max p₀ (1 - (1 : ℝ) / 10^9)))) (1/α)) [] T ≤ α

theorem anytime_alienation_monitoring_bridge
    (K : List Bool → ObservationalFidelity.FinDist Bool) (p₀ α : ℝ)
    (hα : 0 < α) (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hnull : ∀ h, (K h).w true ≤ p₀) :
    ProbeSeparation ∧ AnytimeBound K p₀ α :=
  ⟨passive_blindness_vs_active_probe_separation,
    fun T => kt_jeffreys_eprocess_anytime_valid K hα hp0 hp1 hnull T⟩

theorem evolutionary_way_dynamics_master_synthesis
    (K : List Bool → ObservationalFidelity.FinDist Bool) (p₀ α r₀ floor renew dKey : ℝ)
    (hα : 0 < α) (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hnull : ∀ h, (K h).w true ≤ p₀)
    (hFloor : floor ≤ r₀) (hCap : dKey ≤ renew) :
    (V_key (1/2) 1 < V_ext (1/2) 2 2 ∧ V_ext (4/5) 2 2 < V_key (4/5) 1) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ T : ℕ, 1 ≤ T →
      V_ext_penalized γ T 2 2 < V_key γ 1) ∧
    Viability.Kernel (OperationalSpace.detProcess (fun r : ℝ => r + (renew - dKey)))
      (fun r => floor ≤ r) r₀ ∧
    (∀ n : ℕ, 0 < diversePop 1 2 (1/2) 2 n) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < diversePop 1 2 (1/2) 2 n) ∧
    (∀ t : ℕ, 2 ≤ t → monoPop 1 3 2 t = 0) ∧
    (∃ t : ℝ, 0 < t ∧ t < 2 ∧ 5 - 2 * t < 2) ∧
    Viability.Kernel (OperationalSpace.detProcess (fun n : ℕ => n + 1))
      (fun n => 2 ≤ recoveryReserve 5 1 2 1 3 n) 0 ∧
    recoveryReserve 5 1 2 1 4 4 < 2 ∧
    ((2 : ℝ) * 3 - 1 * 2 > 2 * 1 - 1 * 1) ∧
    ProbeSeparation ∧ AnytimeBound K p₀ α := by
  have hdiv := monoculture_vs_diverse_keystone_multiplicative_viability 1 3 2 (1/2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hwall := fast_iteration_latency_overshoot_wall 5 2 2 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hearly := de_alienation_continuous_headroom_window 5 2 1 2 1 3
    (by norm_num) (by norm_num)
  have hlate := de_alienation_continuous_headroom_window 5 2 1 2 1 4
    (by norm_num) (by norm_num)
  have hproxy := quantitative_alienation_threshold_dichotomy 2 1 3 1 2 1
  refine ⟨⟨concrete_horizon_crossover_witness.2.2.1,
    concrete_horizon_crossover_witness.2.2.2.2.2⟩, ?_,
    (precommit_reserve_closed_form r₀ floor renew dKey hFloor hCap).2.2,
    hdiv.2.2.1, hdiv.2.2.2, hdiv.2.1, hwall.2.1,
    hearly.1.mpr (by norm_num), hlate.2.2 (by norm_num),
    hproxy.1.mpr (by norm_num),
    anytime_alienation_monitoring_bridge K p₀ α hα hp0 hp1 hnull⟩
  intro γ hγ0 hγ1 T hT
  exact (conscience_horizon_compression_bound γ 2 1 2 T hγ0 hγ1
    (by norm_num) (by norm_num) hT).2

end EvolutionaryWayDynamics
