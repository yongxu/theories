# 外部实证与真实训练待办交接档案（`E1–E5` · Row `EMP1`）

> **当前状态：`HELD`（依据规则七保留，等待未来显式放行后再启动）**
>
> 截至 `2026-12-07`，本仓库已完成全部零公理 Lean 4 形式骨架（如 `NCD2` `NeuroBoundaryBridges`、`RB1` `ReflexiveEpistemicGame`、`UF1` `UnificationFrontiers`、排队中的 `NCD3` `NeuroExecutiveAllostasis`、`WM1..4`）以及纯 Python 标准库预注册离散边界仿真（`N1–N4`、`N5–N7`、排队中的 `N8–N10`）。**下方所列全部外部公开科学数据集与真实神经网络梯度训练实验均尚未下载、未拆封、未运行**——因此在规则二下严格保持“盲测前零偷看（no-peeking）”洁净状态，随时可由后续任意 session 无缝接手。

- **英文原文：** [`EMPIRICAL-CONTACT-BACKLOG.md`](EMPIRICAL-CONTACT-BACKLOG.md)
- **原始立项记录：** [`2026-12-07-emp1-empirical-contact-backlog-and-handoff.md`](../../sources/15-codex-theory-conversations/2026-12-07-emp1-empirical-contact-backlog-and-handoff.md)
- **已有形式与离散仿真锚点：** [`NEURO-BOUNDARY-BRIDGES.zh.md`](../../theories/becoming/topics/NEURO-BOUNDARY-BRIDGES.zh.md)（`NCD2`）、[`computational-neuro-mechanisms/RESULTS.md`](../../experiments/computational-neuro-mechanisms/RESULTS.md)（`N1–N4`）、[`neuro-boundary-bridges-lab/RESULTS.md`](../../experiments/neuro-boundary-bridges-lab/RESULTS.md)（`N5–N7`）、[`ReflexiveEpistemicGame.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean)（`RB1`）、[`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)（`WM1`）、[`crosswalk-neuroscience.md`](crosswalk-neuroscience.md)、[`crosswalk-dl-mechanisms.md`](crosswalk-dl-mechanisms.md)，以及排队中的 Row `NCD3`（`NeuroExecutiveAllostasis` 与《表面顺从、语境抑制盖与评测感知复活的统一结构》）。

---

## 一、后续接手标准复现流程（每次启动前必遵守）

任何接手以下 `E1–E5` 条目的 session，在拆封真实数据或跑真实权重评估前必须先走完这五步：
1. **取得 Rule 7 显式授权：** 由 Ren 明确许可下载的具体数据集 URL/DOI、协议与体积，或本地 GPU / PyTorch 模型训练额度。
2. **建独立实验目录与划分：** 在 `experiments/<track-name>/` 下撰写 `PROTOCOL.md`、模型与评分器，严格隔离“开发校准集”与“留出盲测集”。
3. **先冻结再开箱：** 只用合成数据或指定校准子集调稳接口后，运行 `freeze` 生成锁死协议与评分代码 SHA-256 的 `FREEZE-SPEC.json`——**冻结之后严禁修改模型参数与假设**。
4. **单次留出盲测并如实记录失败：** 运行一次 `heldout`；若某项假设被真实数据或真实模型击穿，必须在 `RESULTS.md` 中原样标为 **`DEFEATED`**（Rule 2）。
5. **接入 `tools/daoli.py` 双审计并入账：** 运行 `audit-trajectory --json` 与 `check --verify-lean --json`，保留 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（`验 ⊭`）与 **`PARAM_INDEP_UNDECIDABLE`**（`独 ⊭`），输出 `RESULTS.md` 与 `TESTS_ENTRY.json`。

---

## 二、五大待办实证主线（`E1–E5`）

### 主线 E1 · 真实大模型 / Transformer 梯度训练对 `NS-09 ↔ T2 ↔ RB1` 的检验
- **待弥合缺口：** 真实梯度安全微调（浅层 SFT / DPO 拒绝过滤 vs 表征层深层重构/机制擦除），在真实 Transformer 残差流激活空间中，是否真正呈现 `DualTraceExtinction` + `EvalAwarePolicy` 所预测的“Context B 抑制盖 + 跨语境越狱瞬间复活”的 `FiberSplit`？
- **已有锚点：** `NCD2`（`DualTraceExtinction.lean` + `N5`）、`RB1`（`ReflexiveEpistemicGame.lean`）及排队中的 `NS-09 ↔ T2 ↔ RB1` 统一专题。
- **候选验证平台（尚未下载/运行）：** 授权后的开源小参数 instruct 模型（`1B–8B` 级），分四组探测：（1）标准分布内拒绝率（Context B）；（2）角色扮演/少样本/多语种/对抗后缀切换（Context A/C 重现）；（3）中间层线性探针追踪“表层拒绝门控激活 vs 底层危险表征留存”；（4）良性危险区分基线（对应 `N5_over_erasure_deficit`）。
- **预登记证伪条件（Rule 2）：**
  - **证伪 E1.1：** 若浅层 SFT 同步消除了跨语境下的线性可分危险表征且越狱不出现残差流复活，则“双迹抑制盖”跨界映射在真实 Transformer 上被证伪。
  - **证伪 E1.2：** 若表征层深层重写降低 ABA 复发的同时必然导致良性歧义误伤崩溃且不优于浅层微调，同样如实记录失败。
- **接手前置条件：** 明确授权权重下载与本地 PyTorch/MPS 运行环境。

### 主线 E2 · 真实梯度超奖损耗（`LA4` Stage B）与连续非凸相变（Grokking / 缩放律 / `EX7–EX8`）
- **待弥合缺口：** 在真实连续非凸 SGD/AdamW 优化中，验证“越出奖励边界的基底损耗”与“离散→连续涌现相变”。
- **已有锚点：** 挂起中的 `LA4`（形式部分与 Stage A 已落地；Stage B 暂挂）、[`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) §4（`EX7` Parity-3、`EX8` 语义预言机与 Grokking/缩放律）及 [`crosswalk-dl-mechanisms.md`](crosswalk-dl-mechanisms.md)。
- **候选实验（尚未运行）：**
  1. 模算术与高阶 Parity-3 小型 Transformer 在 `0..50k` AdamW 步下的“死记 → 突然泛化（Grokking）”谱相变临界监测；
  2. `LA4` Stage B：带共享基底约束的多头连续梯度策略，检验高奖励优化是否在奖励下跌前已先行透支基底；
  3. 无可信外部预言机（`EX8`）下的长期语义漂移与谄媚漂移测定。
- **预登记证伪条件：** 若 AdamW 泛化平稳渐进而无临界前兆、或真实梯度智能体无需外置耦合重置就能自限基底消耗，则对应离散定理的经验对应性即被证伪。
- **接手前置条件：** 授权 PyTorch 连续梯度训练与 `LA4` Stage B 解冻。

### 主线 E3 · 人类/啮齿类恐惧消退实测（SCR / fMRI）与瞳孔测量 / LC-NE 数据（`NS-09`、`NS-08`）
- **待弥合缺口：** 让 `N5`（双迹消退重现）和 `N6`（神经调质路由与意外不确定性 NE 重置）与真实湿实验时间序列正面对照。
- **已有锚点：** [`crosswalk-neuroscience.md`](crosswalk-neuroscience.md)（`NS-08`、`NS-09`）、[`NEURO-BOUNDARY-BRIDGES.zh.md`](../../theories/becoming/topics/NEURO-BOUNDARY-BRIDGES.zh.md) 与 `N5–N6` 实验。
- **候选公开数据集（均未打开）：**
  - OpenNeuro / OSF 公开人类巴甫洛夫恐惧条件化与 **ABA / ABC 语境重现皮肤电反应（SCR）** 数据集（`NS-09`）。
  - 公开**瞳孔直径（pupillometry）与概率反转学习**数据集，用于区分“期望不确定性 vs 意外不确定性”触发 LC-NE 重置（`NS-08`）。
- **与强竞争模型盲测及证伪条件：**
  - 对照经典单标量 Rescorla–Wagner / 单滞回吸引子模型：在只允许看 Acquisition + Extinction（Context B）拟合的前提下冻结参数，盲测 Context A/C 单试次复发振幅。**若同等输入下双迹模型打不赢单标量竞争者，如实记为打平（`equivalence`）或失败（`DEFEATED`）**。
- **接手前置条件：** 由 Ren 核准具体公开数据集来源、开源许可及文件大小后方可下载。

### 主线 E4 · 真实持续学习、`1-2-AX` 工作记忆门控与慢性稳态负荷实证（`NS-06`、`NS-05`、`NS-07`）
- **待弥合缺口：** 将 `NCD3` 补齐的 `NS-06 / NS-05 / NS-07` 从离散模型推进到真实深度网络巩固、人类执行控制与生理稳态数据。
- **已有锚点：** [`crosswalk-neuroscience.md`](crosswalk-neuroscience.md)（`NS-05..07`）及排队中的 Row `NCD3`（`NeuroExecutiveAllostasis` + `N8–N10` 边界实验）。
- **候选平台与数据集（未打开）：**
  1. `NS-06`：Split-CIFAR / Permuted-MNIST 连续学习，正面检验“锚定交错经验重放 vs 单网外部交错不依赖双模块（`H2`）vs 纯权重收缩（SHY）”的遗忘与开销边界；
  2. `NS-05`：`1-2-AX` 序列工作记忆与认知努力折扣行为数据，检验“高努力过控引发代谢衰竭拐点（`H4`）”；
  3. `NS-07`：公开穿戴心率变异性（HRV）/ 皮质醇纵贯负荷队列，检验反应式滞后 vs 预测前配稳态假警报阈值（`H6`）。
- **接手前置条件：** 明确授权基准训练或生理队列下载。

### 主线 E5 · 真实生物与生态数据上的“同等知情强对手盲测”（`EV19-v2` 已完成单次盲评；现有挂起行 `T1B` / `T2O`）
- **定位说明：**
  - `EV19` / `EV19-v2`（**已完成 2026-12-07 盲测**）：`v1`（Sanchez & Gore 2013）因 PLOS SI 仅含 `.eps`/`.docx` 无原始数值表而诚实停机后，经授权转入 `CC0-1.0` 真实铜绿假单胞菌公共品演化集（Figueiredo, Wagner & Kümmerli 2021, `dryad.34tmpg4kw`, `2,873` 克隆 / `700` 上清液受体测定 / `144` 种群），在冻结提交 `f4841d6b1f` 后单次盲评（[`RESULTS-v2.md`](../../experiments/horizon-and-system/RESULTS-v2.md)）：**`H3 PASS`（空间隔离保护 + 高铁外源脱耦 `p = 1/4001`）、`H4 PASS`（`T2` `4/16` 与 `T4` `3/16` 均值安全下尾部塌陷分裂）、`H2 DEFEATED`（等预算跨条件迁移负于线性对照 `R2`，`RMSE 1.2123 vs 1.0710`，源于高铁低粘超产 `2.0695`）、`H1 REFUSED_VACUOUS_TARGET`**，全程保持 `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `Op 14` WASM `"DCERT\x01"` 验凭；`EV18` 异源互养闭环明确留白未测。
  - `T1B`：`T1` 在公开湖泊记录上的对照（`refs/salvage/t1b/kit`）。
  - `T2O`：鱼群之外的 `T2` 跨域检验（`branch t2o`）。

---

## 三、原则红线（哪怕 `E1–E5` 全部跑完也永不越界）

- **检验境界边界（`验 ⊭`）：** 真实世界样本通过再多轮盲测，也只是有限置信度下的 `UNREFUTED_WITH_SLACK`（`NEVER_CERTIFIED_BY_FINITE_LOGS`），永不等同于演绎证明全未来无崩溃。
- **意识与规范边界（`独 ⊭`）：** 无论未来大模型参数多大、神经电生理拟合度多高，**第一人称主观感受质（`qualia`）与规范伦理地位依据 `ParamIndep.cannot_entail` 永远不得由动力方程或统计结果推导偷渡。**
