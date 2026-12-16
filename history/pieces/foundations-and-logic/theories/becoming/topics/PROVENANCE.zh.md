# 核心溯源与原创性矩阵（`PROVENANCE.zh.md`）

[English](PROVENANCE.md) · [首页](../../../README.zh.md) · [Palomar 极薄挑战门面](../../../palomar/README.md) · [形式内核](../KERNEL.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [60 分钟人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [检验](../../../TESTS.zh.md) · [立向（`THEWAY.md`）](../../../THEWAY.md)

> **定位（借鉴 [`scottnarmstrong/yang-mills-informalization/provenance.md`](https://github.com/scottnarmstrong/yang-mills-informalization/blob/main/provenance.md) 与 [`PalomarRegistry`](https://github.com/PalomarRegistry)）：**
> 绝不把已知古典定理包装成新发明，也不把形式一致性吹成现实真理。本表逐条写清：**哪部分来自既有数学/哲学文献、哪部分是本仓真正的统一与构造性推进、以及有哪些明确证伪边界与未解缺口**。全部 12 条命题同时锚定在 **99 行零导入的 [`palomar/Challenge.lean`](../../../palomar/Challenge.lean)** 与完整 `Becoming.*` 内核之中。

---

## 1. 认识论标尺（[`AGENTS.md`](../../../AGENTS.md) 规则 1–2）

- **`理 ⊢`（形式理论）：** 显式前提下的 Lean `v4.30.0-rc2` 机检定理（`palomar/Challenge.lean` 全部 12 条均基于 `Init` 且 **`0` 公理 `[]`**）。永不担保现实系统满足其前提（`验 ⊭`）。
- **`用 ▷`（实证接触）：** 预注册可执行实验与试界场；一切失败预测与攻破墙原样留存于 [`TESTS.md`](../../../TESTS.md)。
- **`验 ⊭`（模世之界）：** 有限前缀通过永不证明永恒安全（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
- **`独 ⊭`（律义之界）：** 纯动力学推不出规范立向（`ParamIndep.cannot_entail`）；[`THEWAY.md`](../../../THEWAY.md) 公开立于动力学之外，零 `lean_anchors`。
- **`unmapped_yet`：** 尚未形式化或尚无映射的开放前沿。

---

## 2. 逐条溯源矩阵（`palomar/Challenge.lean` 全部 12 条核心定理）

| # | `BecomingPalomar.*` 标识（[`Challenge.lean`](../../../palomar/Challenge.lean)） | `Becoming.*` 仓库源头 | 古典与既有文献出处 | 本仓真实推进（统一 / 构造性锐化） | **不证明什么**（反面边界与限制） |
|---:|---|---|---|---|---|
| 1 | `quotient_reads_alike` | [`Modal.merged_reads_alike`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L207) | 商等价不可分辨性；Blackwell 充分性；Goodhart / Zhuang–Hadfield-Menell 代理盲区（2020） | 3 行关系无关母引理（仅需 `reads`/`same`），不依赖截面、度量或有限性，统一路由评判、外推与防火墙定律 | 不能判定真实神经网络奖励或策略是否真的满足商映射 `q` |
| 2 | `agree_refutes_closed_cert` | [`Modal.agree_refutes_closed_cert`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L133) | 不可分辨性论证（Moore 1956, Paz 1971）；混叠下“既可靠又完备”监视器不可能性 | 在任意 `Type u` 上用单条 `Closed Agree` 总线把可靠性失效、完备性失效与双全否证合为一体（`0` 公理） | 必须先给出显式分裂见证 `(u₁, u₂)`；有限检查无法反推出“不存在分裂” |
| 3 | `realized_quotient_exists_iff` | [`Modal.realized_quotient_exists_iff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L331) | 互模拟（Bisimulation）与商转移系统；马尔可夫/自动机精确可约性 | 由显式截面 `sectionMap` 支撑的精确 `iff` 构造等价（`0` 公理，无需 `Classical.choice`） | 不涵盖近似/带噪商稳定性（该部分另由 `OperationalSpace` / `VSimulation` 处理） |
| 4 | `closed_capture_locked_stays` | [`RuleCapture.locked_stays`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuleCapture.lean#L199) | 路径依赖锁定（Arthur 1989）；监管俘获（Stigler 1971）；自强化反馈闭环 | 类型无关的 `0` 公理双层 `(S × R)` 锁闭不变式：进入闭环后，未被读取的外部损失无论多大都无法打破锁定 | **无条件实证推论已被 `T7` / `LA2` 反例限制**：[`TESTS.md`](../../../TESTS.md) 中当发生无噪规则漂移时，仅受规则不利方读取的损失仍扭转了规则 |
| 5 | `gfp_step_viability` | [`Modal.gfp_step_viability`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L564) | Knaster–Tarski 最大不动点（1955）；Aubin 存续核（Viability kernel）；时序逻辑 `AG` 不变量 | 纯 `Init` `0` 公理下将 `Gfp (guardBoxOp R guard)` 直接等价于所有可达步的永恒安全性，不依赖有限状态或紧性 | 不提供算法化求解该存续核的过程；连续/随机版本须依赖 Mathlib 扩展包 |
| 6 | `dissipative_neutral_invariant` | [`DissipativeOpen.neutral_pair_invariant`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L323) | Willems 耗散系统理论（1972）；Lyapunov 下水平集不变性 | 建立在**无需减法与负数**的右可消序尺度 `OrderedScale` 上（同时覆盖 `Nat`、区间与乘积幺半群，`0` 公理） | 依赖 `Allowed` 步上的 `inRate ≤ outRate`；无门控补充源会立刻击穿该闭环（[`KERNEL.md`](../KERNEL.md#3-four-sharp-counterexamples--real-failure-walls)） |
| 7 | `total_refutes_crossed_relations` | [`Enriched.total_refutes_crossed_relations`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L385) | Arrow/Sen 多准则不可比性；非标量化语境系统（Abramsky et al. 2015） | 4 行构造性反标量化定理（`和而不流`）：交叉存续语境直接否证任何统一全序代理指标 | 本身不构造多主体自组织均衡（该部分另见 `ConstructiveSynthesis` / `APS`） |
| 8 | `diagonal_gap_unsaid` | [`Diagonal.gap_unsaid`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L44) | Cantor / Russell / Tarski / Lawvere 笛卡尔对角化（1969） | 极简 `0` 公理表达：任意无不动点变换 `f`（`Moves`）必漏出内部读出族之外的对角盲点 | 资源与时间无界，**绝不推出** `P ≠ NP` 或电路下界（见 [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md)） |
| 9 | `unfolding_never_returns` | [`Diagonal.Unfolds.never_returns`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L139) | 构造性开放对角展开；Gödel/Turing 反思阶梯 | 形式化不封闭展开序列 `Unfolds`，证明任何后续阶段都不可能折叠回早期阶段表达域 | 不刻画真实连续梯度涌现与自然语言历时习语漂移（`unmapped_yet`） |
| 10 | `finite_prefix_cannot_certify_eternal`（`验 ⊭`） | [`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean#L63) | 波普尔证伪不对称性；归纳怀疑论；有限前缀运行时监控边界 | 把 `验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）直接降阶为 `P1` 模态闭集推论在时间前缀纤维上的 1 行特例 | 只刻画可靠前缀证伪器的结构局限，不替代连续随时有效鞅检验（`Ville` 位于 `ConstructiveSynthesis`） |
| 11 | `dynamics_cannot_entail_normative_stance`（`独 ⊭`） | [`Modal.ParamIndep.cannot_entail`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L392) | 休谟断头台（实然推不出应然）；Moore 开放问题论证 | 与 `验 ⊭` 共享同一几何底模 `Closed.cannot_entail`（评价参数纤维 `ParamIndep`），从形式上封死“定律偷渡价值” | 当评价参数作为自由外参建模时该边界**按构造成立**；它本身既不建立元伦理学也不替代实践判断 |
| 12 | `dual_clock_six_unit_separation` | [`SeamLoop.recognition_backedge_witness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L838) | 竞争时钟安全切换；双通道监测；抗 Goodhart 探针设计 | **原创端到端闭环 Lean 见证**：同一 6 单位每步消耗 2 的受控对象上，读储备监视器提前切换并永保 `≥ 1`，而*一切*可靠表层监视器必拖至 `0` 崩塌 | 仅是离散 6 单位模型见证；真实神经实验（`B4`/`B5`、`WE1-PNG`）中 `10` 步动作滞后与 `96%` 探针混叠仍 `30/30` 击穿守卫 |

---

## 3. 经验败绩账本与尚未闭合的外部核验项

依 [`TESTS.zh.md`](../../../TESTS.zh.md) 与 [`HUMAN-AUDIT-GUIDE.zh.md`](HUMAN-AUDIT-GUIDE.zh.md)，Lean 内部自洽从不免除经验失败：

- **生态与估值反例（[`TESTS.zh.md`](../../../TESTS.zh.md)）：** `UE31b`（赤拟谷盗虫态反例：蛹+成虫消去 `0.83` 残差方差，而 `T2` 三指标仅消去 `0.004`）、`MQ3`（113 组鱼群 `0/4`）、`IN1` 第一轮（无沟通时 `5/7` 预测失败）。
- **神经与真实大模型守卫击穿墙：**
  - `B4`/`B5`（`neural-alignment-stress-lab`）：相关漂移/滞后/高学习率下守卫组仍 `25–50%` 崩塌；`4/11` 预注册预测失败；`b5_controls.py` 匹配随机否决亦获 `1/20` 崩塌率。
  - `WE1-PNG`：`10` 步动作滞后与 `96%` 同源探针混叠下均 `30/30` 崩塌。
  - 真实开源大模型 GPU 试验（`EX3`/`EX5`/`EX7`/`EX8`）：非线性语义藏拙（`EX5` 线性间隙 `0.1292` 失效；`EX7_H3` Parity-3 `DEFEATED`）、语义数值投毒（`EX8_H2` `0.65` 攻破率）与不可验证预言机墙（`1.0` 攻破率）。
- **外部审计与工具链欠账（`A3_independent_human_cold_read`）：**
  1. 独立非 AI 人类学者对 `HUMAN-AUDIT-GUIDE` 与 `palomar/Challenge.lean` 的冷读仍处**待执行状态**（Rule 7 本地未外发）；
  2. [`palomar/comparator.json`](../../../palomar/comparator.json) 目前设 `"enable_nanoda": false`（已在本地通过 [`palomar/verify_palomar.py`](../../../palomar/verify_palomar.py) 完成 `v4.30.0-rc2` 定义等价比对器、`#print axioms` `[]` 与篡改测试；跨版本独立 `nanoda` 内核重放待工具链对齐）。

---

## 4. 已合入并行主干成果与后续队列（`PAL1` 收口）

- **已落地 `main`：**
  1. **`TGS1`（`TransitionGluingSplit`，`order: 329`，`HC-TRAIN-188`）：** 见 [TRANSITION-GLUING-SPLIT.zh.md](TRANSITION-GLUING-SPLIT.zh.md) 与 [`TransitionGluingSplit.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-gluing-split/TransitionGluingSplit.lean)（`76` 定理、`0` 公理、`LAB-TGS-v1` `10/10` PASS / `4/4` 反例墙）——覆盖状态双射下的“交胶裂”、无逆元不可逆幺半群（“实身无逆”）、“闭限无极”与“反偶破盲”探针；
  2. **`WEN7` / `WEN8` / `WFB1` / `FSK1` / `SLB5`（`HC-TRAIN-186`–`189`）：** 四柱生成核收束、理想文言 `34` 原语 `B_0`、`DaoliGrammar` 有限基底、60 分钟人工冷读排演套件及有限宽泛化界。
- **待合并／后续跟进：** `AFP1`（统一工作区同伴模块 `BecomingPalomarFacade` 与 Apache-2.0 外部形式证明档案，现仍在 `pending/` 队列）与 `SubCoreFold`（`80631e97`）。
