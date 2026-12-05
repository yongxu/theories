import OperationalSpace.Base
import QuantumOperatorLayer.PureMarginalFactorization
import ProbabilityCore.DonskerVaradhan
import OperationalSpace.WillemsDissipative
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.PetzRecovery
import FreeEnergyReals
import SlowingDown

/-!
# Daoli Native Glyph × Math Periphery (`daoli-l2/DaoliNativePeriphery.lean`)

Mathlib-backed Core Kernel II (`OperationalSpace`, `DonskerVaradhan`, `WillemsDissipative`,
`QuantumOperatorLayer`, `FreeEnergyReals`, `SlowingDown`) in native `字 × 数学` form:
- All 10 theorems use `0 OOV` identifiers inside the `307`-character closed Daoli vocabulary
  (`Δ|ROOTS| = 0`, `Δ|GLYPHS| = 0`) and zero Stratum-3 orientation glyphs (`生 / 计 / 愿`).
- Every notation macro pairs with an `@[app_unexpander]` pretty-printer for InfoView rendering.
- Every theorem carries a 1:1 ASCII/English mirror in `Daoli.EN.Periphery`.
- All 10 theorems depend solely on Lean's 3 standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Daoli

namespace NativePeriphery

noncomputable section

open OperationalSpace
open ProbabilityCore.DonskerVaradhan
open OperationalSpace.Willems
open QuantumOperatorLayer

universe u v

/-! ## 一、核心操作空间与连续动力学原语（`abbrev` = `rfl` 同构 + `@[app_unexpander]`） -/

/-- 基底分辨距（`rfl` 同构于 `OperationalSpace.BaseNormSpace.baseDist`）。 -/
abbrev «距» {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (x y : V) : ℝ :=
  BaseNormSpace.baseDist B x y

/-- 正保单位通道作用（`rfl` 同构于 `Φ.applyState` 之基底值）。 -/
abbrev «渠» {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (ρ : State B₁) : V₂ :=
  (Φ.applyState ρ).val

/-- 算子对易关系：`comm A B = 0`（使用二字专名 `对易` 避免单字 `易` 之域劫持）。 -/
abbrev «对易» {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : Prop :=
  QuantumOperatorLayer.comm A B = 0

/-- 贝叶斯 / Petz 挽回通道（`rfl` 同构于 `QuantumOperatorLayer.bayesRecover`）。 -/
abbrev «挽» {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (p : ObservationalFidelity.FinDist Y) : ObservationalFidelity.FinDist X :=
  QuantumOperatorLayer.bayesRecover q K p

/-- 相对熵 / KL 散度（`rfl` 同构于 `Becoming.FreeEnergy.divergence`）。 -/
abbrev «熵» {ι : Type*} (S : Finset ι) (q p : ι → ℝ) : ℝ :=
  Becoming.FreeEnergy.divergence S q p

/-- 自由能势（`rfl` 同构于 `Becoming.FreeEnergy.freeEnergy`）。 -/
abbrev «潜» {ι : Type*} (S : Finset ι) (q p : ι → ℝ) : ℝ :=
  Becoming.FreeEnergy.freeEnergy S q p

/-- 风险敏感确定等价 `Λ_θ(ℓ)`（`rfl` 同构于 `riskSensitiveValue`）。 -/
abbrev «险» {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) : ℝ :=
  riskSensitiveValue S π ℓ θ

/-- Donsker–Varadhan 变分目标 `DV_θ(q)`（`rfl` 同构于 `dvObjective`）。 -/
abbrev «势» {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) (q : U → ℝ) : ℝ :=
  dvObjective S π ℓ θ q

/-- 指数倾斜先验律 `π_θ`（`rfl` 同构于 `tiltedLaw`）。 -/
abbrev «倾» {U : Type*} (S : Finset U) (π ℓ : U → ℝ) (θ : ℝ) : U → ℝ :=
  tiltedLaw S π ℓ θ

/-- 平稳方差临界减速量（`rfl` 同构于 `Becoming.SlowingDown.stationaryVariance`）。 -/
abbrev «缓» (a s : ℝ) : ℝ :=
  Becoming.SlowingDown.stationaryVariance a s

/-- 过程存活性核（`rfl` 同构于 `Becoming.Viability.Kernel`）。 -/
abbrev «维» {S : Type u} {A : Type v} (P : Generative.Process S A) (G : S → Prop) (s : S) : Prop :=
  Becoming.Viability.Kernel P G s

/-- 两组件实值交耦反馈过程（`rfl` 同构于 `crossFeedbackProcess`）。 -/
abbrev «交耦» {X₁ X₂ : Type u} (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ) :=
  crossFeedbackProcess C₁ C₂

/-- 小增益加权总储量（`rfl` 同构于 `smallGainStorage`）。 -/
abbrev «耦储» {X₁ X₂ : Type u} (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ) (x : X₁ × X₂) : ℝ :=
  smallGainStorage C₁ C₂ γ₁ γ₂ x

scoped notation:75 "距[" B "](" ρ ", " σ ")" => Daoli.NativePeriphery.«距» B ρ σ
scoped notation:75 "渠[" Φ "](" ρ ")" => Daoli.NativePeriphery.«渠» Φ ρ
scoped notation:70 "对易[" A ", " B "]" => Daoli.NativePeriphery.«对易» A B
scoped notation:75 "挽[" q ", " K "](" p ")" => Daoli.NativePeriphery.«挽» q K p
scoped notation:75 "熵[" S "](" q ", " p ")" => Daoli.NativePeriphery.«熵» S q p
scoped notation:75 "潜[" S "](" q ", " p ")" => Daoli.NativePeriphery.«潜» S q p
scoped notation:75 "险[" S ", " π ", " ℓ "](" θ ")" => Daoli.NativePeriphery.«险» S π ℓ θ
scoped notation:75 "势[" S ", " π ", " ℓ "](" θ ", " q ")" => Daoli.NativePeriphery.«势» S π ℓ θ q
scoped notation:75 "倾[" S ", " π ", " ℓ ", " θ "]" => Daoli.NativePeriphery.«倾» S π ℓ θ
scoped notation:75 "缓[" a ", " s "]" => Daoli.NativePeriphery.«缓» a s
scoped notation:70 "维[" P ", " G "] " s:max => Daoli.NativePeriphery.«维» P G s
scoped notation:75 "交耦[" C₁ ", " C₂ "]" => Daoli.NativePeriphery.«交耦» C₁ C₂
scoped notation:75 "耦储[" C₁ ", " C₂ ", " γ₁ ", " γ₂ "](" x ")" =>
  Daoli.NativePeriphery.«耦储» C₁ C₂ γ₁ γ₂ x

@[app_unexpander «距»]
def unexpandDist : Lean.PrettyPrinter.Unexpander
  | `($_ $B $ρ $σ) => `(距[$B]($ρ, $σ))
  | _ => throw ()

@[app_unexpander «渠»]
def unexpandChannel : Lean.PrettyPrinter.Unexpander
  | `($_ $Φ $ρ) => `(渠[$Φ]($ρ))
  | _ => throw ()

@[app_unexpander «对易»]
def unexpandComm : Lean.PrettyPrinter.Unexpander
  | `($_ $A $B) => `(对易[$A, $B])
  | _ => throw ()

@[app_unexpander «挽»]
def unexpandRecover : Lean.PrettyPrinter.Unexpander
  | `($_ $q $K $p) => `(挽[$q, $K]($p))
  | _ => throw ()

@[app_unexpander «熵»]
def unexpandEntropy : Lean.PrettyPrinter.Unexpander
  | `($_ $S $q $p) => `(熵[$S]($q, $p))
  | _ => throw ()

@[app_unexpander «潜»]
def unexpandFreeEnergy : Lean.PrettyPrinter.Unexpander
  | `($_ $S $q $p) => `(潜[$S]($q, $p))
  | _ => throw ()

@[app_unexpander «险»]
def unexpandRiskSensitive : Lean.PrettyPrinter.Unexpander
  | `($_ $S $π $ℓ $θ) => `(险[$S, $π, $ℓ]($θ))
  | _ => throw ()

@[app_unexpander «势»]
def unexpandDvObj : Lean.PrettyPrinter.Unexpander
  | `($_ $S $π $ℓ $θ $q) => `(势[$S, $π, $ℓ]($θ, $q))
  | _ => throw ()

@[app_unexpander «倾»]
def unexpandTilted : Lean.PrettyPrinter.Unexpander
  | `($_ $S $π $ℓ $θ) => `(倾[$S, $π, $ℓ, $θ])
  | _ => throw ()

@[app_unexpander «缓»]
def unexpandSlowVar : Lean.PrettyPrinter.Unexpander
  | `($_ $a $s) => `(缓[$a, $s])
  | _ => throw ()

@[app_unexpander «维»]
def unexpandViabKernel : Lean.PrettyPrinter.Unexpander
  | `($_ $P $G $s) => `(维[$P, $G] $s)
  | _ => throw ()

@[app_unexpander «交耦»]
def unexpandCrossFeedback : Lean.PrettyPrinter.Unexpander
  | `($_ $C₁ $C₂) => `(交耦[$C₁, $C₂])
  | _ => throw ()

@[app_unexpander «耦储»]
def unexpandSmallGainStorage : Lean.PrettyPrinter.Unexpander
  | `($_ $C₁ $C₂ $γ₁ $γ₂ $x) => `(耦储[$C₁, $C₂, $γ₁, $γ₂]($x))
  | _ => throw ()

/-! ## 二、Core Kernel II 操作空间与连续动力学十大母定理 -/

/-- **正渠不增距**：任意保正保单位线性通道 `Φ` 绝不增大规范化态间之基底分辨距（通用 DPI）。 -/
theorem «正渠不增距» {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (ρ σ : State B₁) :
    距[B₂](渠[Φ](ρ), 渠[Φ](σ)) ≤ 距[B₁](ρ.val, σ.val) :=
  Φ.baseDist_dpi ρ σ

/-- **不对易混态不可传**：任何有限 Kraus 量子通道均不能同时忠实广播由 `|0⟩` 与 `|+⟩` 按相反 `1/3` 与 `2/3` 权重混合构造的一对混合态（`thirdMixture zeroQubit plusState` 与 `thirdMixture plusState zeroQubit`）。 -/
theorem «不对易混态不可传» {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    let ρ := OperationalSpace.Quantum.thirdMixture
      OperationalSpace.Quantum.zeroQubit plusState
    let σ := OperationalSpace.Quantum.thirdMixture
      plusState OperationalSpace.Quantum.zeroQubit
    ¬ (OperationalSpace.Quantum.partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       OperationalSpace.Quantum.partialTraceLeftDensity (Φ.applyDensity ρ) = ρ ∧
       OperationalSpace.Quantum.partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       OperationalSpace.Quantum.partialTraceLeftDensity (Φ.applyDensity σ) = σ) :=
  OperationalSpace.Quantum.l3_no_faithful_qubit_pair_broadcasting Φ

/-- **对易即相通**：两矩阵对易子为零当且仅当矩阵乘法满足交换律 `A * B = B * A`。 -/
theorem «对易即相通» {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    对易[A, B] ↔ A * B = B * A :=
  comm_eq_zero_iff A B

/-- **非对易实证**：Pauli 算子 `σ_X` 与 `σ_Z` 严格不对易。 -/
theorem «非对易实证» : ¬ 对易[pauliX, pauliZ] :=
  pauli_xz_noncommuting

/-- **无差确可挽**：当通道 `K` 下相对熵跌落为零（`ΔKL = 0`）时，贝叶斯/Petz 挽回精确还原原分布 `p`。 -/
theorem «无差确可挽» {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (hq : ∀ x, 0 < q.w x) (hKq : ∀ y, 0 < (ObservationalFidelity.pushKernel K q).w y)
    (hzero : klDiv p q -
      klDiv (ObservationalFidelity.pushKernel K p)
        (ObservationalFidelity.pushKernel K q) = 0) :
    p = 挽[q, K](ObservationalFidelity.pushKernel K p) :=
  kl_zero_exact_reversibility p q K hq hKq hzero

/-- **险差即熵**：对有限满支先验 `π`、单纯形 `q` 及 `θ > 0`，
风险敏感值与 DV 变分目标之差精确等于 `(1 / θ)` 倍相对熵 `D_KL(q ‖ π_θ)`。 -/
theorem «险差即熵» {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    险[S, π, ℓ](θ) - 势[S, π, ℓ](θ, q) = (1 / θ) * 熵[S](q, 倾[S, π, ℓ, θ]) :=
  dv_gap_eq_kl S π ℓ q hπ hq hθ

/-- **自由能即相对熵**：离散有限支集上的自由能势恒等于相对熵散度。 -/
theorem «自由能即相对熵» {ι : Type*} (s : Finset ι) (q p : ι → ℝ) :
    潜[s](q, p) = 熵[s](q, p) :=
  Becoming.FreeEnergy.freeEnergy_eq_divergence s q p

/-- **趋拐缓升**：噪声方差 `s > 0` 时，自回归系数 `a → 1⁻` 迫使平稳方差发散至无穷（临界减速预警）。 -/
theorem «趋拐缓升» (s : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun a => 缓[a, s]) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
  Becoming.SlowingDown.stationaryVariance_tendsto hs

/-- **小耦环守核**：两二次耗散组件交耦且环增益 `γ₁ * γ₂ ≤ 1` 时，
任意落入守卫内之加权储量子水平直接认证全程存活性核 `维[交耦[C₁, C₂], guard]`。 -/
theorem «小耦环守核» {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, 耦储[C₁, C₂, γ₁, γ₂](x) ≤ R → guard x)
    {x : X₁ × X₂} (hx : 耦储[C₁, C₂, γ₁, γ₂](x) ≤ R) :
    维[交耦[C₁, C₂], guard] x :=
  quadratic_small_gain_certifies_kernel C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂ hGuard hx

/-- **逾耦环必逸**：当正环增益 `γ₁ * γ₂ > 1` 且初态非零时，
显式反馈环对任意有限正权储量界 `R` 皆在有限步内逃逸并击破存活性核。 -/
theorem «逾耦环必逸» {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hProd : 1 < γ₁ * γ₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ k : Nat,
      Becoming.Reach (交耦[gainComp γ₁, gainComp γ₂]) x₀
        ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) ∧
      R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
          w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2) ∧
    ¬ 维[交耦[gainComp γ₁, gainComp γ₂],
        fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R] x₀ :=
  small_gain_gt_one_escapes_parametric hγ₁ hγ₂ hProd hx₀ hw₁ hw₂ R

end

end NativePeriphery

/-! ## 三、1:1 国际 ASCII / English 镜像层（`Daoli.EN.Periphery`） -/

namespace EN.Periphery

open Daoli.NativePeriphery

abbrev baseDist_dpi := @«正渠不增距»
abbrev no_faithful_qubit_pair_broadcasting := @«不对易混态不可传»
abbrev comm_eq_zero_iff := @«对易即相通»
abbrev pauli_xz_noncommuting := @«非对易实证»
abbrev kl_zero_exact_reversibility := @«无差确可挽»
abbrev dv_gap_eq_kl := @«险差即熵»
abbrev free_energy_eq_divergence := @«自由能即相对熵»
abbrev stationary_variance_tendsto := @«趋拐缓升»
abbrev quadratic_small_gain_certifies_kernel := @«小耦环守核»
abbrev small_gain_gt_one_escapes := @«逾耦环必逸»

end EN.Periphery

/-! ## 四、`#print axioms` 审计（全部 10 条仅依赖 Lean 标准三公理） -/

#print axioms Daoli.NativePeriphery.«正渠不增距»
#print axioms Daoli.NativePeriphery.«不对易混态不可传»
#print axioms Daoli.NativePeriphery.«对易即相通»
#print axioms Daoli.NativePeriphery.«非对易实证»
#print axioms Daoli.NativePeriphery.«无差确可挽»
#print axioms Daoli.NativePeriphery.«险差即熵»
#print axioms Daoli.NativePeriphery.«自由能即相对熵»
#print axioms Daoli.NativePeriphery.«趋拐缓升»
#print axioms Daoli.NativePeriphery.«小耦环守核»
#print axioms Daoli.NativePeriphery.«逾耦环必逸»

end Daoli
