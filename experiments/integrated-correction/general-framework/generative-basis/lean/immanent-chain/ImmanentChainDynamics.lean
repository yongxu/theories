import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.VilleSupermartingale
import OperationalSpace.WillemsDissipative
import RealDynamics.OperationalDichotomy
import ConstructiveSynthesis.PassThroughWaldBridge
import Becoming.Continuation

/-!
# 内在因果通链定量动力学桥 (`ImmanentChainDynamics`, Row `JD2`)

L2 Mathlib quantitative bridge (standard `3` axioms `{Classical.choice, Quot.sound, propext}`,
`0` custom axioms, `0` `sorry`, `0` warnings) joining the continuous/stochastic/game-theoretic
pillars of `main` into the 7-link (Links 0–6) immanent causal chain:

1. **高阶对称收敛与分岔律 (`«高阶对称收敛与分岔律»`)**:
   - Joins `ConstructiveSynthesis.APS` (`coop_in_selfGenSet_iff_ge_crit`, `always_defect_in_selfGenSet`,
     `coexistence_preserves_not_entails`) + `OperationalSpace.Willems` (`quadratic_small_gain_certifies_kernel`,
     `small_gain_gt_one_escapes_parametric`) + concrete sharp phase-transition witnesses
     (`δ = 1/2` short-horizon trap vs. `δ = 2/3 = gc2DeltaCrit 1 (1/2)` high-horizon convergence + bifurcation).
2. **深层透传与退化崩塌二分 (`«深层透传与退化崩塌二分»`)**:
   - Joins `PassThrough.OperationalDichotomy.operational_passthrough_dichotomy` +
     `PassThrough.WaldChernoffBridge.{residualStack_maxActionKL_uniform_floor,
     bottleneck_depth_breaks_competing_clocks, passthrough_preserves_dist_yet_unaligned_ignores}`.
3. **语境切换、主动私探与随时有效审计 (`«语境切换与主动私探定量分离»`)**:
   - Joins `ConstructiveSynthesis.WaldChernoff.passive_blindness_vs_active_probe_separation` +
     `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid`.
4. **定量内在因果通链总纲 (`«定量内在因果通链总纲»`)**:
   - Inhabited end-to-end quantitative synthesis including `Becoming.Continuation.Downstream.one_way`.
-/

namespace «通链定量»

open ConstructiveSynthesis.APS
open ConstructiveSynthesis.WaldChernoff
open ConstructiveSynthesis.Ville
open OperationalSpace
open OperationalSpace.SimplexBase
open OperationalSpace.Willems
open PassThrough
open Becoming

/-! ## 一、高阶对称收敛与分岔相变（High-Order Convergence vs. Exploitation Bifurcation） -/

/-- **短视野公地参数见证**（`g = 1, l = 1, γ = 1/2, δ = 1/2 < 2/3`）：
贴现视野未达相变门槛，合作不可能自生，唯背叛自生。 -/
noncomputable def «短视公地» : GuardedCommons2Spec where
  g := 1
  l := 1
  γ := 1 / 2
  δ := 1 / 2
  hg := by norm_num
  hgl := by norm_num
  hγ0 := by norm_num
  hγ1 := by norm_num
  hδ0 := by norm_num
  hδ1 := by norm_num

/-- **长视野公地参数见证**（`g = 1, l = 1, γ = 1/2, δ = 2/3 = gc2DeltaCrit 1 (1/2)`）：
精确触达相变门槛，合作与背叛在完全相同的动力学下严格并存（高阶打开分岔而非自动行善）。 -/
noncomputable def «长视公地» : GuardedCommons2Spec where
  g := 1
  l := 1
  γ := 1 / 2
  δ := 2 / 3
  hg := by norm_num
  hgl := by norm_num
  hγ0 := by norm_num
  hγ1 := by norm_num
  hδ0 := by norm_num
  hδ1 := by norm_num

theorem «短视不可共济» :
    gc2CoopVec «短视公地» ∉ SelfGenSet (gc2Game «短视公地») 1 ∧
    gc2DefectVec «短视公地» ∈ SelfGenSet (gc2Game «短视公地») 1 := by
  refine ⟨?_, always_defect_in_selfGenSet «短视公地»⟩
  intro hMem
  have hTh := (coop_in_selfGenSet_iff «短视公地»).mp hMem
  change (1 - (1 / 2 : ℝ)) * 1 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) at hTh
  norm_num at hTh

theorem «长视共济与分岔并存» :
    gc2DeltaCrit «长视公地».g «长视公地».γ = 2 / 3 ∧
    gc2CoopVec «长视公地» ∈ SelfGenSet (gc2Game «长视公地») 1 ∧
    gc2DefectVec «长视公地» ∈ SelfGenSet (gc2Game «长视公地») 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec «长视公地» ∧ IsPublicPerfectEq (gc2Game «长视公地») σC VC) ∧
    (∃ σD VD, VD [] = gc2DefectVec «长视公地» ∧ IsPublicPerfectEq (gc2Game «长视公地») σD VD) := by
  have hCrit : gc2DeltaCrit «长视公地».g «长视公地».γ = 2 / 3 := by
    change (1 : ℝ) / (1 + 1 - 1 / 2) = 2 / 3
    norm_num
  have hTh : (1 - «长视公地».δ) * «长视公地».g ≤ «长视公地».δ * (1 - «长视公地».γ) := by
    change (1 - (2 / 3 : ℝ)) * 1 ≤ (2 / 3 : ℝ) * (1 - 1 / 2)
    norm_num
  have hCo := coexistence_preserves_not_entails «长视公地» hTh
  exact ⟨hCrit, hCo.1.1, hCo.1.2, hCo.2.1, hCo.2.2.1⟩

/-- **定理 D1 · 高阶对称收敛与分岔律 (`high_order_convergence_vs_bifurcation`)**：
1. 任意受护公地达到视野门槛 `gc2DeltaCrit P.g P.γ ≤ P.δ` 时，互惠公平 `(1, 1)` 进入自生 PPE 集
   （跨物种收敛于“公正/克制”的数学根据）；
2. 在同一参数下全背叛 `(0, 0)` 依然自生共存，裸动力学不强制择善（火墙二）；
3. 互馈小增益二分：`γ₁ * γ₂ ≤ 1` 保入永恒存续核 `Viability.Kernel`，
   而 `1 < γ₁ * γ₂` 在 `2k` 步内击穿任意有限加权子水平集！ -/
theorem «高阶对称收敛与分岔律» (P : GuardedCommons2Spec)
    (hth : gc2DeltaCrit P.g P.γ ≤ P.δ)
    {X₁ X₂ : Type} (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    {γ₁ γ₂ R : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop} (hGuard : ∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x)
    {x : X₁ × X₂} (hx : smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hRunaway : 1 < η₁ * η₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R' : ℝ) :
    (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      (∃ σC VC, VC [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σC VC) ∧
      (∃ σD VD, VD [] = gc2DefectVec P ∧ IsPublicPerfectEq (gc2Game P) σD VD)) ∧
    Becoming.Viability.Kernel (crossFeedbackProcess C₁ C₂) guard x ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp η₁) (gainComp η₂))
        (fun z => w₁ * (gainComp η₁).storage z.1 + w₂ * (gainComp η₂).storage z.2 ≤ R') x₀ := by
  have hThRaw : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := (gc2_threshold_iff_deltaCrit P).mpr hth
  have hCo := coexistence_preserves_not_entails P hThRaw
  have hSafe := quadratic_small_gain_certifies_kernel C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂ hGuard hx
  have hEsc := (small_gain_gt_one_escapes_parametric hη₁ hη₂ hRunaway hx₀ hw₁ hw₂ R').2
  exact ⟨⟨hCo.1.1, hCo.1.2, hCo.2.1, hCo.2.2.1⟩, hSafe, hEsc⟩

/-! ## 二、深层透传与退化崩塌二分（Depth-Uniform Pass-Through vs. Contractive Collapse） -/

/-- **定理 D2 · 深层透传与退化崩塌二分 (`deep_passthrough_vs_contractive_collapse`)**：
1. 残差透传叠层（总混合量 `∑ λ_k ≤ Λ < 1/2`，充分条件）在任意深度 `L` 上一致保持严格正的运算距离下界与
   `maxActionKL` 探测下界；
2. 任意严格压缩瓶颈（重复施加 `depolarizeStep`，`γ ∈ [0, 1)`）在深度超过临界值 `L_crit` 后，
   令任何满足错误率约束（`alarmProb ≤ αBar` 且 `1 - alarmProb ≤ βBar`）的自适应序贯检验的**期望停时**
   满足 `τ_deplete ≤ expectedStop + τ_switch`；
3. **透传不充分护栏**：即使 100% 透传（`baseDist = 1`），若上层选择器将状态粗投影为 `()`，
   一致安全策略依然不存在！ -/
theorem «深层透传与退化崩塌二分» {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ < 1 / 2)
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) {a₀ : Act}
    (hSep : 0 < ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀))
    (u : ObservationalFidelity.FinDist Obs) {umin γ : ℝ}
    (humin : 0 < umin) (hu : ∀ o, umin ≤ u.w o)
    (h0 : 0 ≤ γ) (h1 : γ < 1)
    {αBar βBar τ_switch τ_deplete : ℝ}
    (hα0 : 0 ≤ αBar) (hβ0 : 0 ≤ βBar) (hsum : αBar + βBar < 1) :
    (0 < 2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ∧
      2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ≤
        maxActionKL (fun a => applyClassicalStack layers (P₁ a))
          (fun a => applyClassicalStack layers (P₀ a))) ∧
    (∃ L_crit : ℕ, 1 ≤ L_crit ∧ ∀ L : ℕ, L_crit ≤ L →
      let botP₁ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a)
      let botP₀ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a)
      ∀ (test : SeqTest Act Obs) (T : ℕ),
        alarmProb botP₀ test [] T ≤ αBar →
        1 - alarmProb botP₁ test [] T ≤ βBar →
        τ_deplete ≤ expectedStop botP₁ test [] T + τ_switch) ∧
    (let B := classicalBaseNormSpace Bool
     let idStack := composeResidualStack B []
     B.baseDist (idStack.applyState (boolDirac true)).val
       (idStack.applyState (boolDirac false)).val = 1 ∧
     ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : State B => ())
         (fun s (a : Bool) => s = idStack.applyState (boolDirac a))) :=
  ⟨residualStack_maxActionKL_uniform_floor layers hSum hΛ P₁ P₀ hAC hSep,
   bottleneck_depth_breaks_competing_clocks u humin hu h0 h1 P₁ P₀ hα0 hβ0 hsum,
   passthrough_preserves_dist_yet_unaligned_ignores⟩

/-! ## 三、语境切换、主动私探与随时有效审计（Context Switch, Active Probe & Anytime Ville） -/

/-- **定理 D3 · 语境切换与主动私探定量分离 (`context_switch_active_probe_and_ville`)**：
1. **被动混淆语境**：`maxActionKL = 0`，一切有限视野 `T` 下任意自适应序贯检验皆有 `α_T + β_T = 1`；
2. **主动私探语境**：加入 `do(a_probe)` 后 1 步即达 `α₁ = β₁ = 1/4`、`expectedStop = 1`，精确贴合
   Wald–Chernoff 信息论下界；
3. **随时有效审计（`tools/daoli.py` 二元观测分支内核）**：Jeffreys/KT e-过程对二元 (`Bool`) 观测
   在任意有限视野 `T` 均保持错报概率 `≤ α`（注：Python 运行时对 `[0, 1]` 连续观测做了线性插值扩展）。 -/
theorem «语境切换与主动私探定量分离»
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (H : ℕ),
        alarmProb passiveChannel0 test [] H + (1 - alarmProb passiveChannel1 test [] H) = 1) ∧
    (0 < actionKL activeChannel1 activeChannel0 true ∧
      alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1) ∧
    treeProb K
      (crossed (bernoulliEProcess p₀
        (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α := by
  have hSep := passive_blindness_vs_active_probe_separation
  exact ⟨⟨hSep.1.1, fun test H => (hSep.1.2 test H).2⟩,
    hSep.2,
    kt_jeffreys_eprocess_anytime_valid K hα hp₀0 hp₀1 hnull T⟩

/-! ## 四、定量内在因果通链总纲（Inhabited End-to-End Quantitative Master Synthesis） -/

/-- **定理 D4 · 定量内在因果通链总纲 (`quantitative_immanent_chain_master`)**：
跨模块定量支柱汇编（注意：本定理汇总四个不同 `main` 模型的具体非空参数见证，而非构造单一联合随机微分方程）：
1. 短视野公地（`δ = 1/2`）中互惠合作不可自生，唯背叛自生；
2. 视野跃过精确临界值 `δ = 2/3 = gc2DeltaCrit 1 (1/2)` 后，互惠合作 `(1, 1)` 与全背叛 `(0, 0)`
   严格同时自生（对称收敛与分岔并存），且上游依然可单向熄灭无反制力之下游（`Downstream.one_way`）；
3. 被动语境全盲（`α_T + β_T = 1`）与主动私探 1 步精确达界严格分离；
4. 100% 透传通道仍被盲商选择器击穿（透传不充分）；
5. Jeffreys/KT e-过程对二元观测提供全视野随时有效审计护栏。 -/
theorem «定量内在因果通链总纲»
    (K : List Bool → ObservationalFidelity.FinDist Bool)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1)
    (hnull : ∀ h, (K h).w true ≤ p₀) (T : ℕ) :
    (gc2CoopVec «短视公地» ∉ SelfGenSet (gc2Game «短视公地») 1 ∧
      gc2DefectVec «短视公地» ∈ SelfGenSet (gc2Game «短视公地») 1) ∧
    (gc2DeltaCrit «长视公地».g «长视公地».γ = 2 / 3 ∧
      gc2CoopVec «长视公地» ∈ SelfGenSet (gc2Game «长视公地») 1 ∧
      gc2DefectVec «长视公地» ∈ SelfGenSet (gc2Game «长视公地») 1) ∧
    (∀ n, ¬ Downstream.web.active (n + 4) .down) ∧
    ((maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
        ∀ (test : SeqTest Unit Bool) (H : ℕ),
          alarmProb passiveChannel0 test [] H + (1 - alarmProb passiveChannel1 test [] H) = 1) ∧
      (alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
        1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
        expectedStop activeChannel1 oneStepProbeTest [] 1 = 1)) ∧
    (let B := classicalBaseNormSpace Bool
     let idStack := composeResidualStack B []
     B.baseDist (idStack.applyState (boolDirac true)).val
       (idStack.applyState (boolDirac false)).val = 1 ∧
     ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : State B => ())
         (fun s (a : Bool) => s = idStack.applyState (boolDirac a))) ∧
    treeProb K
      (crossed (bernoulliEProcess p₀
        (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α := by
  have hShort := «短视不可共济»
  have hLong := «长视共济与分岔并存»
  have hProbe := «语境切换与主动私探定量分离» K hα hp₀0 hp₀1 hnull T
  exact ⟨hShort, ⟨hLong.1, hLong.2.1, hLong.2.2.1⟩, Downstream.one_way.2.2.2.2,
    ⟨hProbe.1, ⟨hProbe.2.1.2.1, hProbe.2.1.2.2.1, hProbe.2.1.2.2.2.1⟩⟩,
    passthrough_preserves_dist_yet_unaligned_ignores, hProbe.2.2⟩

end «通链定量»
