# 对抗性审计总报告：`01`–`03` 全量机检核验、数学防漏与正典合规裁定

> **审计对象：** Deep Comb Probe 三份专题研究稿：
> - [`01-causal-comb-and-optics-collapse.md`](./01-causal-comb-and-optics-collapse.md)（因果操作对称幺半范畴、$\mathbf{CoComb}_{\nu/\mu}$ 与折叠崩溃边界）
> - [`02-classical-limit-and-heng-duality.md`](./02-classical-limit-and-heng-duality.md)（经典投影链、薛定谔–海森堡对偶与无 $\Delta$ 下的 `蕴 / 同`）
> - [`03-ge-irreducibility-and-open-frontiers.md`](./03-ge-irreducibility-and-open-frontiers.md)（`格` 之不可约性、母结构精确计数与外部 `[open]` 前沿）
>
> **总审计裁定：** **`PASS`（零阻塞缺陷）**。首轮审计检出 [`02`](./02-classical-limit-and-heng-duality.md) 两处具体缺陷（L68 `discreteDist` 公理标签误述、L70 混入韩文字符 `여유`），已由作者即时修补并通过复验；最终版 `01`–`03` 全部链接、Lean 声明、行号、公理等级、数学推导与零包袱正典均严格过关。

---

## §1. 全量机检核验摘要（100% 链接 · 声明 · 行号 · 公理等级）

| 审计维度 | 覆盖范围 | 首轮结果 | 复验结果 | 核验方法与基准 |
| :--- | :--- | :---: | :---: | :--- |
| **本地 Markdown 路径与行锚点** | `01`–`03` 全量相对路径与 `file://` 路径（共 `245` 条） | `245/245` 有效（`0` 死链、`0` 越界行号） | `245/245` 有效 | Python 路径解析 + 目标文件总行数实测 |
| **Lean 声明名 + 行号锚定** | `01`–`03` 全部带行锚点的声明链接及同行 `L...` 声明引用（共 `366` 项） | `366/366` 匹配（`0` 错行、`0` 虚构） | `366/366` 匹配 | 跨 `generative-basis/lean` 与 `/Users/ren/theories/formal` 共 `2,796` 个 `.lean` 文件逐行索引 |
| **全文反引号 Lean 标识符查重** | `01`–`03` 全部带下划线或驼峰反引号标识符 | 仅概念名 `` `CoComb` `` 非 Lean 声明；其余 `0` 幻觉 | `0` 幻觉 | 与 Lean 源码 `137,460` 词元表比对 |
| **公理等级标签（`0`-ax vs `3`-ax）** | `WenLi/*`、`Dao.Core.*`、`ScaleUnit`、`SurgicalIntervention`、`Becoming/Dephasing`、`CausalOrderAndProperTime`、`QuantitativeLift`、`QuantumOperatorLayer/*` | **1 处失准**（`02` L68 误称 `discreteDist` 带入 3 公理） | **`0` 处失准**（已依据 `cross-scale-unification-verification.json` 修正） | 对照 `wen-li-verification.json`、`cross-scale-unification-verification.json` 与源码头导入实核 |
| **正典用字与排版卫生** | `ONTOLOGY-100.zh.md` 零包袱正典；禁绝退场字词与错别字 | **1 处错字**（`02` L70 韩文 `여유`） | **`0` 处错字、零退场字词复燃** | 全文扫描 `缕 / 群 / 读 / 不越 / 投 / 者 / 谓` 及非中文误植 |

> **公理标签关键核实记录：**
> - `CausalOrderAndProperTime.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean`)（`03` L110, L183 标 `0`-ax `Init`）：直读源码 L1–L60 确认仅导入 `Becoming.Kernel.*`、`Becoming.FinitePrefixFirewall`、`Becoming.Viability` 与 `CFP9DiscreteGaugeGravity.DynamicCausalSets`，不含 `Mathlib` 或 `Classical`（源码注释 L12–L13 明确声明 `without Mathlib, Std, Lean, propext, Classical.choice, Quot.sound`）。
> - `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean`)：依据 `cross-scale-unification-verification.json` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json`)，`boolScale`、`discreteDist`、`pullDist`、`lift1_conservative_embedding`、`lift1_pullback_natural` 五项均记录为 `axioms: []`（`0`-ax `Init`）；Mathlib `3`-ax（`Classical.choice`, `Quot.sound`, `propext`）从 `realScale`、`tvQuasiDist`、`copyKernel` 及 `lift2_*` 定理进入。
> - `WenLi` 全包 12 模块在 `wen-li-verification.json` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/wen-li-verification.json`) 中全部为 `union_axioms: []`。

---

## §2. 对抗性数学与认识论审查清单

以下逐项核查任务书明令追捕的六类隐蔽陷阱，结论全部锚定源码与数学推理：

### 2.1 是否偷渡对角复制 $\Delta$？ — **未犯（`0` 违规）**
- [`01`](./01-causal-comb-and-optics-collapse.md) §1.1 & §1.3 明确否定一般 $\mathcal{C}_{\text{causal}}$ 上自然 $\Delta$ 的存在性，并以 `stoch_copy_not_natural_witness` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L182-L203`) 与 `quantum_broadcastable_iff_commute` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean#L2821`) 证实余端 $\int^M$ 不可消去、朴素透镜失效。
- [`02`](./02-classical-limit-and-heng-duality.md) §1.1 & §3 严格区分元层操作同一零点（`baseDist = 0 ↔ =`，`quantum_isSeparated` / `classical_isSeparated`）与依赖复制对角 $\Delta$ 的对象级 Lawvere 等同 `同_obj = Σ_Δ(⊤)`，证明后者在 `CPTP` 不存在、在 `Stoch` 不自然（`det_copy_natural` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean#L208-L223`) 仅在 Dirac 像恢复），属经典涌现结构。

### 2.2 是否在 `CPTP` / `BaseNormSpace` 上偷用布尔幂集 $\mathcal{P}(S)$？ — **未犯（`0` 违规）**
- [`01`](./01-causal-comb-and-optics-collapse.md) §3.1 显式指明 `Dao.Core.Persistence.Gfp` 依托 `S → Prop` 完备布尔格与逐点合取（即隐含 $\Delta$），并指出 Kadison 反格定理阻止在 Löwner 效果区间 $[0, I]$ 上直接作 `∃ K` 任意并。
- [`01`](./01-causal-comb-and-optics-collapse.md) §3.2 提出的替代构造经逐行验算无误：
  - 顺序积算子 $\Psi_G(E) := \sqrt{G}\,\Phi^*(E)\,\sqrt{G}$ 保持正性与 Löwner 序；由 $\Phi^*(G) \le \Phi^*(I) = I$ 得 $E_1 \le E_0 = G$，归纳形成递降链 $I \ge G = E_0 \ge E_1 \ge \dots \ge 0$；
  - 有限维 $\mathrm{Herm}(\mathcal{H})$ 下 $\Psi_G$ 连续且有界单调降链收敛至 $E_\infty = \nu\Psi_G$（无需完备格）；任意后不动点 $K \le \Psi_G(K)$ 满足 $K \le \sqrt{G}I\sqrt{G} = G = E_0$，故 $K \le E_\infty$；
  - 不变态面 $\mathcal{K}_{\text{守}}(\Phi, G) := \{\rho \mid \mathrm{Tr}(\rho E_\infty) = 1\}$ 验证严谨：$\mathrm{Tr}(\rho E_\infty) = 1$ 且 $E_\infty \le G \le I \implies \mathrm{Tr}(\rho(I-G)) = 0 \implies (I-G)\rho = 0 \implies (I-\sqrt{G})\rho = 0$（因 $I+\sqrt{G} \ge I$ 可逆），从而 $\sqrt{G}\rho\sqrt{G} = \rho$，进而 $\mathrm{Tr}(\Phi(\rho)E_\infty) = \mathrm{Tr}(\rho\Psi_G(E_\infty)) = 1$。
  - 一般 `BaseNormSpace` 上老实退守 Willems 子水平充分凸不变集（[`Operational.lean`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean)），开放梳则采用 $\mathrm{del}$-兼容射影极限 $\varprojlim_T \mathbf{Comb}_T$，并将无穷维连续谱与博弈双极不动点诚实标为 `[open]`。

### 2.3 是否在 `supply > 0` 时吹嘘 `P1 ≡ P2`？ — **未犯（`0` 违规）**
- [`01`](./01-causal-comb-and-optics-collapse.md) §2.1–2.2 将 [`pairDissipativeIffNonExpansive`](../../../formal/Dao/Analysis/Geometry/WillemsDissipative.lean) 与 [`dpiIsZeroSupplyDissipativity`](../../../formal/Dao/Analysis/Geometry/WillemsDissipative.lean) 严格锁死在**孤立态对距离 + `supplyRate = 0`** 窄带上；明确举证三条破裂带：① `supply > 0` 非平衡稳态维持（`ziRetentiveReplenishPreservesFloor`、`reserve_headroom_certifies_kernel`）与 $\gamma_1\gamma_2 > 1$ 逃逸（`smallGainGtOneEscapes`）；② 离散 `Nat` / Archimedean $\delta$ 有限步竭止 vs 二进 Zeno $2^{-(t+1)}$ 无穷轨迹反例（`zenoDyadicDrawInfiniteRunWitness`）；③ 多主体 `P2` 公共池耦合（`CyclicNetwork`、`nNodeSmallGainNetwork`、`pillarTwoDrainDefeatsMacroZi`）。

### 2.4 是否错写非交换 Petz–Pinsker 界或把 `施` 当作免费赠品？ — **未犯（`0` 违规）**
- [`02`](./02-classical-limit-and-heng-duality.md) §2.2 显式照抄并核对 `PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean#L36-L37`) 与 `PAPER-ATTACK.md` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md#L251-L260`) 的 §4.0a 证伪反例（$2\times 2$ $Z$-退相干上 $\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \approx 0.379793 > 0.357628 \approx \Delta D$，违例隙 $+0.022164$），不将其冒充定理，改用经机检的 `barnum_knill_petz_bound`、`traceNorm_sq_le_chi2` 与经典对角专用的 `classical_bayes_petz_recovery_bound`。
- [`01`](./01-causal-comb-and-optics-collapse.md) §1.3 断口 B 彻底击碎“$M \otimes -$ 免费赠送写隔离 `施`”的误区，同时举证环境旁道（`ambient_sidechannel_refutes_naive_shu_transfer` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L535`)）、兄弟走廊腐败（`global_action_not_entails_modular_isolation` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L392`)）与非张量 Type I 换位子边界（`SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean#L2345-L2442`)）。

### 2.5 是否违反 `验 ⊭` / `独 ⊭` 或宣称解决了退相干 / `(3+1)`D？ — **未犯（`0` 违规）**
- [`02`](./02-classical-limit-and-heng-duality.md) §4 将给定指针基的 `pinch` / `partialPinch`（`[proved]`）与系统–环境划分后之多观察者经典共识（`[conditional]`）严格区隔于**优选张量分解/指针基难题、`(3+1)`D 局域商与低熵初态起源、Type III 无穷维场论及活 `子` 起源（`[open]`）**。
- [`03`](./03-ge-irreducibility-and-open-frontiers.md) §1–§3 四路钢人反扑全数击穿 `格`（`称·验·愿·闻`）向 `CoComb` 的坍缩企图，将 `(3+1)`D 与真正创维的开放新颖性双双划入外部 `[open]` 前沿，并给出拒绝强凑 `1`、严定 **`3` 个不可约母结构属**（线性 `[0,1]` Effectus 切片下部分并缩为 `2+`）与**零平行塔、不给 `L0` 增肥**的规则 4 架构裁决。

### 2.6 是否复燃退场古字与旧范式污染？ — **未犯（`0` 违规）**
- 全三稿扫描 `缕 / 群 / 读 / 不越 / 投 / 者 / 谓`：仅在正典声明中提及 `缕`、`群`-作载体、`读`、`不越`、`投` 已退场，或在附录中按规范标注既有 Lean 标识符 `lu_*`、`.du` 为历史源码名；正文其余出现之 `读数/投影/投射/谓词/观察者` 皆为常规现代汉语合成词，无一处以退场字作本体范畴符号。

---

## §3. 修复追踪与结案记录

1. **Defect #1（已修复 · [`02`](./02-classical-limit-and-heng-duality.md#L68)）：** 原文误称 `QuantitativeLift.lean` 的 `discreteDist` 带入 3 公理。依据 `cross-scale-unification-verification.json` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json`) 实测记录，`@classical-projection` 已将其更正为 `boolScale`、`discreteDist`、`pullDist`、`lift1_conservative_embedding`、`lift1_pullback_natural` 均属 `axioms: []` 的 `0`-ax 声明，3 公理自 Lift 2 的 `realScale` / `tvQuasiDist` / `copyKernel` 及 `lift2_*` 定理正式进入。
2. **Defect #2（已修复 · [`02`](./02-classical-limit-and-heng-duality.md#L70)）：** 原文误植韩文字符 `여유`。`@classical-projection` 已替换为正体中文 `余裕`，复扫 Hangul 命中数为 `0`。
3. **最终签发：** `01`、`02`、`03` 均以 **`0` 阻塞缺陷** 通过对抗性审计，准予作为 [`DEEP-COMB-SYNTHESIS.zh.md`](./DEEP-COMB-SYNTHESIS.zh.md) 之底层凭证。
