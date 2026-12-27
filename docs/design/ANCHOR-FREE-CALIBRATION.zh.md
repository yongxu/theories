# 无锚跨通道校准的起源与共移边界

> **对应形式化模块：** [AnchorFreeCalibration.lean](../../formal/Dao/Alignment/Theory/AnchorFreeCalibration.lean)（`Dao.Alignment.Theory.AnchorFreeCalibration`，纯 `Init` 构造性证明，无 `funext`、无 `Classical`、无 `sorry`/`admit`/`native_decide`/`by decide`；逐条 `#print axioms` 已确认 22 项公开定理全部无公理依赖）。

---

## 1. 原问

如果**没有任何被预设为可信的第三参考标准（锚点通道）**，多个各自都会漂移、都会出错的通道，什么时候能仅靠彼此交叉核对就恢复目标谓词 `P`？什么时候无论怎么反复测量、自适应追问或多代理投票都根本分不开？

更进一步：发现通道之间互相矛盾时，这种事实本身能不能推出「该信哪一条通道、该保哪一方的不变量」？

---

## 2. 最小定理与两面反例

### 第一部分：共移规范盲区墙（`验 ⊭`）

设状态空间为 `X`，通道族 `read : (i : I) → X → O i`，联合变换（共移/规范变换）`act : G → X → X`。`SameJointObs read x y` 表示所有通道读数逐点相同（`∀ i, read i x = read i y`，避免使用 `funext`）。

- **`coShiftGaugeBlindness`**：若 `∀ i, read i (act g x) = read i x` 而 `P x` 且 `¬ P (act g x)`，则 `SameJointObs read x (act g x)`，且任何在 `SameJointObs read` 下封闭的证书 `cert` 都不能对 `P` 同时完备且可靠（直接归约自 [Observation.lean](../../formal/Dao/Core/Kernel/Observation.lean) 的 `agreeRefutesClosedCert`）。
- **`coShiftFiniteLogBlind`**：在轨迹 `Nat → X` 上，若时域 `T` 的前缀摘要 `prefixOf T` 只依赖 `0..T` 上各通道逐点读数一致，则发生共移分裂的两个容许轨迹 `(u, v)` 构成 `PrefixSplit`；一切对 `prefixOf T` 可靠的布尔警报都会在 `v` 上保持静默，且不存在精确前缀解码器（直接归约自 [FiniteLog.lean](../../formal/Dao/Core/Kernel/FiniteLog.lean) 的 `soundAlarmPassesMate`、`splitPassesBad` 与 `splitRefutesExactCert`）。
- **`coShiftAdaptiveProtocolBlind`**：用归纳树 `Protocol I O R` 表达一切有限历史自适应协议（可依据全部过往答复动态选通道、重复测同一通道、或对原始读数做任意多代理投票/聚合）。只要 `act g` 在 `x` 上保持全部通道读数同时翻转 `P`，任何 `p : Protocol I O Bool` 都有 `p.run read x = p.run read (act g x)`，既不能精确判定 `P`，也不能避免漏报。
- **代数见证 `coShiftTranslationWitness`**：两个差分通道 `(a - b)` 与 `(b - a)` 在联合平移 `(a, b) ↦ (a + 1, b + 1)` 下读数完全不变，而 `P (a, b) := (a = 0)` 从真翻为假。

### 第二部分：无锚跨通道校准的充要条件

设多通道漂移系统 `DriftChannelSystem X I O D`，每个通道 `i : I` 有自己的容许漂移集合 `admissible i : D i → Prop` 及漂移作用 `applyDrift i : D i → O i → O i`，**不指定任何可信锚点通道**。观测配置 `cfg : DriftObs X I D`（即 `(x, d)`，状态配未知各通道漂移实现）容许，当且仅当领域不变量 `Inv cfg.1` 成立且 `∀ i, sys.admissible i (cfg.2 i)`（`AdmittedCfg`）。

- **`DriftSplit sys Inv P`**：存在两个容许配置 `c₁, c₂`，满足 `CfgAgree sys c₁ c₂`（所有通道漂移后读数相同）且 `P c₁.1 ∧ ¬ P c₂.1`。
- **`anchorFreeFiberIff`（无稳定性前提）**：存在 `CfgAgree sys`-封闭的精确无锚证书 `ExactAnchorFreeCert sys Inv P`，当且仅当每对读数一致的容许配置在 `P` 上同真假。
- **`anchorFreeCalibrationIff`（双向充要）**：当 `P` 在 `Inv` 上双重否定稳定（`∀ x, Inv x → ¬ ¬ P x → P x`）时：
  ```text
  ExactAnchorFreeCert sys Inv P ↔ ¬ DriftSplit sys Inv P
  ```
- **`anchorFreeCalibrationViaObsIff`**：当有限/元组观测 `obs : DriftObs X I D → Q` 精确刻画 `CfgAgree sys`（`obs c₁ = obs c₂ ↔ CfgAgree sys c₁ c₂`）时，精确解码器 `dec : Q → Prop` 的存在性直接归约到 `FiniteLog.exactRange`（`T := 0`）。

#### 锋利双面非空代数见证（无 `by decide`）

在 `Int × Int` 上取非退化守恒不变量 `NonDegenerate (v₀, v₁) := v₀ ≠ v₁`，目标 `FirstPositive (v₀, v₁) := 0 < v₀`：

- **正向见证 `asymmetricDriftRecoversWitness`（`asymmetricSys`）**：
  - 通道 A（`false`）允许任意加性平移漂移 `c ∈ Int`（零点完全失明）。单独使用时 `(1, 2) + 0 = (-1, 0) + 2 = (1, 2)`，构成 `DriftSplit (singleChannelSys false) NonDegenerate FirstPositive`。
  - 通道 B（`true`）允许任意非零乘性缩放/符号漂移 `k ∈ Int, k ≠ 0`（尺度与正负极性完全失明）。单独使用时 `1 * (1, 2) = (-1) * (-1, -2) = (1, 2)`，构成 `DriftSplit (singleChannelSys true) NonDegenerate FirstPositive`。
  - **两通道联立且无第三方锚点时**：不仅 `¬ DriftSplit` 与 `ExactAnchorFreeCert` 成立，还给出**无除法显式解码器** `decExplicit (a, b) := 0 < (a.2 - a.1) * (b.2 - b.1) * b.1`——利用 `(a₁ - a₀)(b₁ - b₀)b₀ = (k(v₁ - v₀))² · v₀`，在 `k ≠ 0` 与 `v₁ ≠ v₀` 下两个未知漂移参数自动相消，精确恢复 `0 < v₀`。
  - **不变量 `NonDegenerate` 确实承重**：若放宽为 `True`，`(1, 1)` 与 `(-1, -1)` 同时被 A（`c = 0` vs `2`）与 B（`k = 1` vs `-1`）对齐，联立也失效（`DriftSplit asymmetricSys (fun _ => True) FirstPositive`）。
- **负向见证 `sharedDriftDefeatsCrossCheckWitness`（`sharedSignDriftSys`）**：
  - 一旦两条通道共享**哪怕一个**会翻转 `P` 的漂移对称性（如共同符号翻转 `d = 1 ∨ d = -1`），即使保留 `NonDegenerate`，`(1, 2)` 与 `(-1, -2)` 仍构成 `DriftSplit`；任何可靠跨通道警报必在容许失效配置上静默（`FiniteLog.splitPassesBad`），且 `¬ ExactAnchorFreeCert`。

### 第三部分：笨基线对偶检查与规范边界（`独 ⊭`）

- **`staticJointFilterMatchesAdaptive` & `batchReadMatchesCfgAgree`**：在静态非反应漂移观测下，任何满足 `CfgAgree` 的配置对对一切自适应协议 `p : Protocol I O R` 都输出相同结果；若有限列表 `channels` 覆盖全部通道，最笨的一次性批量读出 `batchRead channels` 与全部自适应协议分离完全相同的配置对。当 `P` 在容许纤维上一致时，最笨的同时一致性闭包 `staticJointFilter` 已精确还原 `P`，**不给多余的「认知能动性」归因**。
- **`calibrationPriorityNotEntailed` & `disagreementDoesNotEntailPriority`（`独 ⊭`）**：调用 [Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean) 的 `ParamIndep.cannotEntail`、`cannotEntailDep` 与 `admitsRival`。只描述通道分歧 `rA ≠ rB` 的规律与「优先信通道 A 还是 B」的评价参数无关，因此不能逻辑推出通道或利益相关方的优先级。

---

## 3. 来源 → 转化 → 代价账本（`AGENTS.md` `#generation`）

| 账目 | 内容 |
|---|---|
| **来源（外部输入）** | 通道族 `read` 及各通道容许漂移集 `admissible`；守恒不变量 `Inv`（见证中为 `v₀ ≠ v₁`）；**漂移不对称性**（A 对零点失明但保差分，B 对尺度与正负极性失明但保零点与比值）。 |
| **转化（内部关系机制）** | 仅对漂移后联合读数做一致性求交（`CfgAgree` / `staticJointFilter`），不引入任何隐藏锚点或自适应特权。 |
| **代价与明确不声称（Does not show.）** | 不声称凭空生出校准（本质是**不对称漂移交集**）；不证明现实中各通道漂移独立（共因漂移立即打破恢复）；不替现实证明 `Inv` 如何获得经验辩护；不从分歧推出规范优先级。 |

---

## 4. 与既有工作及归档的关系

| 模块 | 模型与前提 | 与本文的区别 |
|---|---|---|
| 归档 `CalibrationRenewal`（`archive/v1-final:...CalibrationRenewal.lean`） | Mathlib `ℝ` 仿射通道，依赖标准 3 公理，使用已知参考标准 `0` 和 `1` 完成校准 | 假设**可信外部参考标准**；本文完全去掉锚点通道 |
| 现役 [DialogueAndAttention.lean](../../formal/Dao/Alignment/Theory/DialogueAndAttention.lean)（`JointInquiry`） | 离散 `Bool` / XOR 比较与故障掩码 `bad`（可信通道无漂移报真值，坏通道可任意错） | 针对**离散掩码容错**；本文处理任意代数/关系型各通道漂移（平移、缩放、共移） |
| 现役 [FalsifiabilityBoundary.lean](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean)（`coShiftCalibrationBlindness`） | 单一内部残差传感器在时间轨迹上的共移盲区，由外部可信 `ref` 打破 | 依赖**外部可信 `ref`**；本文刻画无外部锚点时的多通道充要条件 |

---

## 5. 仍未解决的缺口

1. **共因漂移（correlated drift）**：真实系统里两条通道可能同源受扰（共同温漂、共享上游特征、同批训练偏置），使独立漂移前提失效，直接落回 `sharedDriftDefeatsCrossCheckWitness`。
2. **不变量 `Inv` 的经验辩护**：形式定理只说「若 `Inv` 成立且无共移分裂，则可无锚校准」；具体物理/制度场域中凭什么确信 `Inv` 未被同步破坏，仍需独立检验与可回滚记录。
3. **反应式/动力学交互**：本文笨基线对偶检查限于静态非反应观测；若探测动作本身会改变漂移或暴露新的守恒关系，自适应协议才可能超过静态 `batchRead`。
