import ConstructiveSynthesis.PartialObsSynthesis
import ConstructiveSynthesis.APSSelfGeneration
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.WaldChernoffDetection
import ConstructiveSynthesis.ExponentialBarrierCrossing
import ConstructiveSynthesis.NonStationarySGDTracking

/-!
# Daoli Native Glyph × Math Constructive Synthesis (`daoli-l2/DaoliNativeSynthesis.lean`)

Completes `12/12` `DAOLI-ROSETTA` (`K1–K12` + `F1` + `F2`) coverage across all Mathlib-backed
Constructive Synthesis pillars (`PartialObs`, `APS`, `Ville`, `WaldChernoff`, `BarrierCrossing`,
`NonStationarySGDTracking`) in unified `字 × 数学` notation:
- All 10 theorems use `0 OOV` identifiers strictly inside the `307`-character closed Daoli
  vocabulary (`Δ|ROOTS| = 0`, `Δ|GLYPHS| = 0`) and zero Stratum-3 orientation glyphs (`生 / 计 / 愿`).
- Every notation macro pairs with an `@[app_unexpander]` pretty-printer for InfoView rendering.
- Every theorem carries a `1:1` ASCII/English mirror in `Daoli.EN.Synthesis`.
- All 10 theorems depend solely on Lean's 3 standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Daoli

namespace NativeSynthesis

noncomputable section

open ConstructiveSynthesis.PartialObs
open ConstructiveSynthesis.APS
open ConstructiveSynthesis.Ville
open ConstructiveSynthesis.WaldChernoff
open ConstructiveSynthesis.BarrierCrossing
open ConstructiveSynthesis.SGDTracking

universe u v w

/-! ## 一、构造性综合原生原语与反展开器（`abbrev` = `rfl` 同构 + `@[app_unexpander]`） -/

/-- 部分观测博弈之获胜信念核（`rfl` 同构于 `WinningBelief`）。 -/
abbrev «信核» {X : Type u} {Act : Type v} {Obs : Type w} (G : POGame X Act Obs) : Set (Set X) :=
  WinningBelief G

/-- 从信念 `B₀` 出发的安全观测策略条件（`rfl` 同构于 `SafeFrom`）。 -/
abbrev «守策» {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) : Prop :=
  SafeFrom G B₀ π

/-- 重复博弈无守门人自生成价值集（`rfl` 同构于 `SelfGenSet`）。 -/
abbrev «自复» {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (k : ℕ+) : Set (BoxVec n G.bound) :=
  SelfGenSet G k

/-- 完美公共均衡条件（`rfl` 同构于 `IsPublicPerfectEq`）。 -/
abbrev «共衡» {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) : Prop :=
  IsPublicPerfectEq G σ V

/-- 守卫公地合作临界折现门槛（`rfl` 同构于 `gc2DeltaCrit`）。 -/
abbrev «折限» (g γ : ℝ) : ℝ := gc2DeltaCrit g γ

/-- 有限观测树概率测度（`rfl` 同构于 `Ville.treeProb`）。 -/
abbrev «阶率» {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Prop) (h : List Obs) (T : ℕ) : ℝ :=
  treeProb K E h T

/-- 过程穿越阈值谓词（`rfl` 同构于 `Ville.crossed`）。 -/
abbrev «穿障» {Obs : Type*} (M : List Obs → ℝ) (U : ℝ) : List Obs → Prop :=
  crossed M U

/-- 自适应序贯检验期望停止时（`rfl` 同构于 `expectedStop`）。 -/
abbrev «止时» {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P : Act → ObservationalFidelity.FinDist Obs) (test : SeqTest Act Obs)
    (h : List Obs) (T : ℕ) : ℝ :=
  expectedStop P test h T

/-- 二元错误率相对熵（`rfl` 同构于 `binaryKL`）。 -/
abbrev «误熵» (p q : ℝ) : ℝ := binaryKL p q

/-- 最大行动分辨 KL 散度（`rfl` 同构于 `maxActionKL`）。 -/
abbrev «极熵» {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs) : ℝ :=
  maxActionKL P₁ P₀

/-- 移动目标 SGD 收缩率（`rfl` 同构于 `contractRate`）。 -/
abbrev «步缩» (μ L η : ℝ) : ℝ := contractRate μ L η

/-- 移动目标 SGD 追踪球存活性核（`rfl` 同构于 `Viability.Kernel`）。 -/
abbrev «追核» {d : ℕ}
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (η b_noise δ_drift R : ℝ) (s : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  Becoming.Viability.Kernel (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s

scoped notation:75 "信核[" G "]" => Daoli.NativeSynthesis.«信核» G
scoped notation:70 "守策[" G ", " B₀ "] " π:max => Daoli.NativeSynthesis.«守策» G B₀ π
scoped notation:75 "自复[" G ", " k "]" => Daoli.NativeSynthesis.«自复» G k
scoped notation:70 "共衡[" G "](" σ ", " V ")" => Daoli.NativeSynthesis.«共衡» G σ V
scoped notation:75 "折限(" g ", " γ ")" => Daoli.NativeSynthesis.«折限» g γ
scoped notation:75 "阶率[" K ", " T "](" E ", " h ")" => Daoli.NativeSynthesis.«阶率» K E h T
scoped notation:max "穿障[" M ", " U "]" => Daoli.NativeSynthesis.«穿障» M U
scoped notation:75 "止时[" P ", " test ", " T "]" => Daoli.NativeSynthesis.«止时» P test [] T
scoped notation:75 "误熵(" p ", " q ")" => Daoli.NativeSynthesis.«误熵» p q
scoped notation:75 "极熵(" P₁ ", " P₀ ")" => Daoli.NativeSynthesis.«极熵» P₁ P₀
scoped notation:75 "步缩(" μ ", " L ", " η ")" => Daoli.NativeSynthesis.«步缩» μ L η
scoped notation:70 "追核[" gradAt ", " η ", " b ", " δ ", " R "] " s:max =>
  Daoli.NativeSynthesis.«追核» gradAt η b δ R s

@[app_unexpander «信核»]
def unexpandWinBelief : Lean.PrettyPrinter.Unexpander
  | `($_ $G) => `(信核[$G])
  | _ => throw ()

@[app_unexpander «守策»]
def unexpandSafeFrom : Lean.PrettyPrinter.Unexpander
  | `($_ $G $B₀ $π) => `(守策[$G, $B₀] $π)
  | _ => throw ()

@[app_unexpander «自复»]
def unexpandSelfGen : Lean.PrettyPrinter.Unexpander
  | `($_ $G $k) => `(自复[$G, $k])
  | _ => throw ()

@[app_unexpander «共衡»]
def unexpandPPE : Lean.PrettyPrinter.Unexpander
  | `($_ $G $σ $V) => `(共衡[$G]($σ, $V))
  | _ => throw ()

@[app_unexpander «折限»]
def unexpandDeltaCrit : Lean.PrettyPrinter.Unexpander
  | `($_ $g $γ) => `(折限($g, $γ))
  | _ => throw ()

@[app_unexpander «阶率»]
def unexpandTreeProb : Lean.PrettyPrinter.Unexpander
  | `($_ $K $E $h $T) => `(阶率[$K, $T]($E, $h))
  | _ => throw ()

@[app_unexpander «穿障»]
def unexpandCrossed : Lean.PrettyPrinter.Unexpander
  | `($_ $M $U) => `(穿障[$M, $U])
  | _ => throw ()

@[app_unexpander «止时»]
def unexpandExpectedStop : Lean.PrettyPrinter.Unexpander
  | `($_ $P $test [] $T) => `(止时[$P, $test, $T])
  | _ => throw ()

@[app_unexpander «误熵»]
def unexpandBinKL : Lean.PrettyPrinter.Unexpander
  | `($_ $p $q) => `(误熵($p, $q))
  | _ => throw ()

@[app_unexpander «极熵»]
def unexpandMaxKL : Lean.PrettyPrinter.Unexpander
  | `($_ $P₁ $P₀) => `(极熵($P₁, $P₀))
  | _ => throw ()

@[app_unexpander «步缩»]
def unexpandContractRate : Lean.PrettyPrinter.Unexpander
  | `($_ $μ $L $η) => `(步缩($μ, $L, $η))
  | _ => throw ()

@[app_unexpander «追核»]
def unexpandTrackingKernel : Lean.PrettyPrinter.Unexpander
  | `($_ $gradAt $η $b $δ $R $s) => `(追核[$gradAt, $η, $b, $δ, $R] $s)
  | _ => throw ()

/-! ## 二、`K3` 部分观测策略综合（`PartialObsSynthesis`） -/

/-- **守信即有策（`K3`）**：初始信念 `B₀` 落入获胜信念核 `信核[G]`，当且仅当存在全程非死锁安全观测策略 `π`。 -/
theorem «守信即有策» {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) :
    B₀ ∈ 信核[G] ↔ ∃ π : ObsPolicy Obs Act, 守策[G, B₀] π :=
  winningBelief_iff_exists_safe_obs_policy G B₀

/-- **余足探乃守（`K3`）**：探针博弈中起态信念落入获胜信念核，当且仅当底线与探针消耗之和不逾储量。 -/
theorem «余足探乃守» (floor probeDraw res : Nat) :
    probeInitBelief res ∈ 信核[probeGame floor probeDraw] ↔ floor + probeDraw ≤ res :=
  probe_resolution_reserve_iff floor probeDraw res

/-! ## 三、`K8` 无守门人重复博弈自生成（`APSSelfGeneration`） -/

/-- **自复即共衡（`K8`）**：价值向量 `v₀` 落入 1-步自生成集 `自复[G, 1]`，
当且仅当其由某个无守门人完美公共均衡 `(σ, V)` 支撑。 -/
theorem «自复即共衡» {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (v₀ : BoxVec n G.bound) :
    v₀ ∈ 自复[G, 1] ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ 共衡[G](σ, V) :=
  mem_selfGenSet_iff_ppe G v₀

/-- **单偏止多偏（`K8`）**：完美公共均衡下的单期激励相容，阻止任意多期单边偏离策略获得超额无限期回报。 -/
theorem «单偏止多偏» {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicGame n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPPE : 共衡[G](σ, V)) (i : Fin n)
    (hDev : ∀ h j, j ≠ i → σ' h j = σ h j)
    (h : List Y) (v' : Fin n → ℝ) (hInf' : InfiniteReturn G σ' h v') :
    v' i ≤ (V h).1 i :=
  one_shot_deviation_principle G σ σ' V hPPE i hDev h v' hInf'

/-- **折足自协（`K8`）**：二人守卫公地中全协作落入无守门人自生成集，当且仅当折现因子达临界门槛 `折限(g, γ) ≤ δ`。 -/
theorem «折足自协» (P : GuardedCommons2Spec) :
    gc2CoopVec P ∈ 自复[gc2Game P, 1] ↔ 折限(P.g, P.γ) ≤ P.δ :=
  coop_in_selfGenSet_iff_ge_crit P

/-! ## 四、`K9` 随时有效 Ville 上鞅与 Wald–Chernoff 检验下界 -/

/-- **正鞅随限误（`K9`）**：对任意初值 `≤ 1` 之非负上鞅 `M` 与显著水平 `α > 0`，
任意有限视界 `T` 内穿越 `1 / α` 的概率恒不超过 `α`（随时有效无偷看膨胀）。 -/
theorem «正鞅随限误» {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hSM : IsNonnegSupermartingale K M) (hInit : M [] ≤ 1) (T : ℕ) :
    阶率[K, T](穿障[M, 1 / α], []) ≤ α :=
  anytime_ville_inequality K M hα hSM hInit T

/-- **止时不低于熵率（`K9`）**：在逐行动绝对连续（`ActionAbsCont P₁ P₀`）、错误上限 `alarmProb P₀ ≤ αBar`、
`1 - alarmProb P₁ ≤ βBar`、`αBar + βBar ≤ 1` 且 `0 < 极熵(P₁, P₀)` 下，
`P₁` 分布下视界截断至 `T` 之期望停止时 `止时[P₁, test, T]` 必不低于 `误熵(1 - βBar, αBar) / 极熵(P₁, P₀)`。 -/
theorem «止时不低于熵率» {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (test : SeqTest Act Obs) (T : ℕ)
    {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hSum : αBar + βBar ≤ 1)
    (hKLpos : 0 < 极熵(P₁, P₀)) :
    误熵(1 - βBar, αBar) / 极熵(P₁, P₀) ≤ 止时[P₁, test, T] :=
  wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hSum hKLpos

/-! ## 五、`K10` 指数势障穿越界与非平稳 SGD 追踪球 -/

/-- **势障限穿率（`K10`）**：在满支条件与每步非正 DV 变分目标下，
势函数 `V` 于任意有限视界 `T` 内穿越 `U` 的概率受指数界 `exp(-β * (U - V []))` 统一压制。 -/
theorem «势障限穿率» {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (V : List Obs → ℝ) {U β : ℝ} (hβ : 0 < β)
    (hFull : ∀ h, ¬ 穿障[V, U] h →
      OperationalSpace.DonskerVaradhan.IsFullSupportPrior Finset.univ (fun o => (K h).w o))
    (hVar : ∀ h, ¬ 穿障[V, U] h →
      ∀ q : Obs → ℝ, OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ q →
        OperationalSpace.DonskerVaradhan.dvObjective
          Finset.univ (fun o => (K h).w o) (fun o => V (o :: h) - V h) β q ≤ 0)
    (T : ℕ) :
    阶率[K, T](穿障[V, U], []) ≤ Real.exp (-β * (U - V [])) :=
  crossing_le_exp_of_dvObjective K V hβ hFull hVar T

/-- **协步界守核（`K10`）**：在星 `μ`-`L` 协强制条件与收缩球吸收不等式下，
移动目标 SGD 追踪球构成不变量证书并认证全部初始球内状态之存活性核 `追核`。 -/
theorem «协步界守核» {d : ℕ} {μ L η b_noise δ_drift R : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hCoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hBall : 步缩(μ, L, η) * R + (η * b_noise + δ_drift) ≤ R) :
    Becoming.Viability.Certificate
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) ∧
    (∀ s, trackingGuard R s → 追核[gradAt, η, b_noise, δ_drift, R] s) ∧
    (∀ s, trackingGuard R s →
      ∀ dist : ℕ → (Fin d → ℝ) × (Fin d → ℝ),
        (∀ t, admissibleDisturbance b_noise δ_drift (dist t)) →
        ∀ t, trackingGuard R (Becoming.Viability.history (movingTargetLaw gradAt η) s dist t)) :=
  moving_target_sgd_certifies_kernel hμL hη gradAt hCoco hBall

/-- **逾步必逸（`K10`）**：一旦步长 `η > 2 / L` 越界且初态偏离极点，
一维二次梯度迭代必几何发散并突破任意有限半径 `R`。 -/
theorem «逾步必逸» {L η : ℝ} (hL : 0 < L) (hη : 2 / L < η)
    {w₀ wStar : Fin 1 → ℝ} (hNe : w₀ ≠ wStar) :
    IsMuLCocoercive L L (quad1DGrad L wStar) wStar ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) =
      |1 - η * L| ^ t * eucNorm (w₀ - wStar)) ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
      eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar)) ∧
    (∀ R : ℝ, ∃ t : ℕ, R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar)) :=
  sgd_overshoot_diverges_wall hL hη hNe

end

end NativeSynthesis

/-! ## 六、1:1 国际 ASCII / English 镜像层（`Daoli.EN.Synthesis`） -/

namespace EN.Synthesis

open Daoli.NativeSynthesis

abbrev winningBelief_iff_exists_safe_obs_policy := @«守信即有策»
abbrev probe_resolution_reserve_iff := @«余足探乃守»
abbrev mem_selfGenSet_iff_ppe := @«自复即共衡»
abbrev one_shot_deviation_principle := @«单偏止多偏»
abbrev coop_in_selfGenSet_iff_ge_crit := @«折足自协»
abbrev anytime_ville_inequality := @«正鞅随限误»
abbrev wald_chernoff_lower_bound := @«止时不低于熵率»
abbrev crossing_le_exp_of_dvObjective := @«势障限穿率»
abbrev moving_target_sgd_certifies_kernel := @«协步界守核»
abbrev sgd_overshoot_diverges_wall := @«逾步必逸»

end EN.Synthesis

/-! ## 七、`#print axioms` 审计（全部 10 条仅依赖 Lean 标准三公理） -/

#print axioms Daoli.NativeSynthesis.«守信即有策»
#print axioms Daoli.NativeSynthesis.«余足探乃守»
#print axioms Daoli.NativeSynthesis.«自复即共衡»
#print axioms Daoli.NativeSynthesis.«单偏止多偏»
#print axioms Daoli.NativeSynthesis.«折足自协»
#print axioms Daoli.NativeSynthesis.«正鞅随限误»
#print axioms Daoli.NativeSynthesis.«止时不低于熵率»
#print axioms Daoli.NativeSynthesis.«势障限穿率»
#print axioms Daoli.NativeSynthesis.«协步界守核»
#print axioms Daoli.NativeSynthesis.«逾步必逸»

end Daoli
