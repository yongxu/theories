# AI Alignment 前沿总路线图与五大发现持久账本（`AF2` · 2026-12-08）

> **立账依据与准则：** 依 [Ren 2026-12-08 原始指示](../../sources/15-codex-theory-conversations/2026-12-08-alignment-frontiers-formalization-swarm.md) 与 [工作看板 `AF2`](../../_process/BECOMING-WORKBOARD.md) 建账。严格遵守 [`AGENTS.md`](../../AGENTS.md) **Rule 2**（不把未测/零命中当死字，标为 `unmapped_yet` / 依然未知；如实保留全部败例）、**Rule 7**（纯本地研发、零 `git push`、零未经授权的付费云算力、零对外发布与伪造人类冷读数据），以及两道永久防火墙：
> - **模世之界（`验 ⊭`）：** `NEVER_CERTIFIED_BY_FINITE_LOGS`——任何有限日志、预注册试验或定理实例化都只做可证伪审计与存疑，永不签发永恒安全证书。
> - **律义之界（`独 ⊭`）：** `ParamIndep.cannot_entail`——纯动力学、几何与博弈定律永不自动推导出“应当如何选择”的规范定向（[`THEWAY.md`](../../THEWAY.md) 的 `向〔生〕` 立场）。

---

## 一、总坐标：五大发现（`D1–D5`）× 五条前沿深水区（`F1–F5`）× 当下形式化切面

本总账将仓库在 AI 对齐与相关复杂适应系统理论中已触及前沿的**五大发现（`D1`–`D5`）**、尚待推进的**五条前沿方向（`F1`–`F5`）**、**`AF2` 当下正在形式化的核心部分**，以及**暂挂待未来授权启动的实证与外部评审主线**完整保留于同一可核验坐标中，确保任何一条都不会在后续波次中被遗漏或压缩失真。

```mermaid
flowchart LR
    subgraph Discoveries["五大核心发现 D1-D5"]
        D1["D1 压缩溢出与能力缩放去泛化墙 (CS1)"]
        D2["D2 全真气隙下的注意力公地捕获 (MG1+ACF1)"]
        D3["D3 看见!=计入 x 偏序凝结立心 x 不可比指纹 (OC1)"]
        D4["D4 单向不闭合 -> 人-AI-生态双向共调与无执宰互镜 (AL1/AL2)"]
        D5["D5 神经消退双迹盖 <-> LLM浅层越狱 <-> 评测感知沙袋 (NS-09<->T2<->RB1 + EX1..9 + CONV2)"]
    end
    subgraph AF2Now["AF2 当下形式化主攻"]
        L1["L1 零公理 CoAlignmentGrandUnification (cagu_ / mhbg_ / nsvp_)"]
        L2["L2 Mathlib AlignmentDeepFrontiers (ncrl_ / cac_ / ccs_ / cdw_)"]
        RT["Runtime Checks #9-#10 (exact int/Fraction)"]
        PGPU["真机 GPU 旗舰论文 (EX1-EX9 + CONV2 + EX8-WASM)"]
    end
    subgraph Deferred["暂挂未来实证与外部冷读 (Rule 7 HELD)"]
        EMP["EMP1 E1-E5 真实梯度与生物/神经接触"]
        REALD["CS1 / OC1 / ACF1 真大模型实证"]
        F5TRACE["F5 运行时从手写 flag 跃迁到真实 trace 提取"]
        COLD["外部同行冷读包 PACKET I-IV (awaiting_human_run)"]
    end
    D1 --> L1
    D1 --> L2
    D2 --> L2
    D2 --> RT
    D3 --> L1
    D3 --> RT
    D4 --> L1
    D4 --> RT
    D5 --> L2
    D5 --> PGPU
    L1 -. "Rule 2 / 验⊭ / 独⊭" .-> Deferred
    L2 -. "Rule 2 / 验⊭ / 独⊭" .-> Deferred
```

---

## 二、五大已识前沿核心发现（`D1–D5`，完整保留）

### `D1` · 压缩溢出与能力缩放去泛化墙（`CS1`）
- **核心机制：**
  1. 在有限容量的 `FiberSplit` 下，系统把延迟但攸关存续的隐支持者（latent sustainers）与无法回报的单向承载者（one-way bearers）压入同一摘要纤维时，前者一旦跌落所造成的致命损失会**上溢**到同纤维内的单向承载者身上，从而在不预设任何原始利他公理的情况下生成非互惠关切；
  2. **能力缩放去泛化墙（Inverse-Scaling Care Cliff）：** 当模型表征容量或分辨率跨过分离阈值（`|Code| >= K` 或连续混合权重 `λ(C) → 0`），原本靠混叠维持的溢出关切会被无约束最优化精准剥离——能力更强的模型反而更冷酷地停掉维护成本 `c_ow > 0` 的单向托底，除非通过结构性的 `StandpointInvariant` / 共享隐状态耦合将其内化。
- **既有实仓锚点：**
  - 论文：[`papers/compression-spillover-and-scope-genesis/PAPER.zh.md`](../../papers/compression-spillover-and-scope-genesis/PAPER.zh.md) · [`PAPER.md`](../../papers/compression-spillover-and-scope-genesis/PAPER.md)
  - 零公理 Lean 4 包：[`CompressionSpillover.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compression-spillover/CompressionSpillover.lean)（`47` 条顶层定理 / `83` 条内核 `thmInfo`，`[]` 零公理）与 [`Becoming/Boundaries.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Boundaries.lean)
  - 合成边界试验：[`experiments/compression-spillover-trial/REPORT.md`](../../experiments/compression-spillover-trial/REPORT.md)（`CS1-COMPRESSION-SPILLOVER-TRIAL-v1`，10 种子玩具复制者生态，`NEVER_CERTIFIED_BY_FINITE_LOGS`）
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 正在将其补全为 L1 五接缝大统一与 L2 连续概率容量悬崖定理；② **真实 LLM 跨规模单向托底剥离实测**仍未开展（见第五节延后清单）。

### `D2` · 全真气隙与自愿同意下的注意力公地捕获（`MG1 + ACF1`）
- **核心机制：**
  1. **五阶心智发生与异化链（`MG1`）：** 沿 `PV1 → IT12(L1) → CS1 → OC1 → ISW1` 的拉回态射中，最弱环节断链即可触发整链崩溃；在真理论单信道敞镜中，哪怕**零说谎**，发送方仍可通过筛选真话的呈现框架（`F1–F3`）操控接收方视域，需敞镜四不变量两两非冗余约束才能阻断；
  2. **并发注意力公地悲剧（`ACF1`）：** 即使每位发送方**100% 讲真话**、物理写隔离 **`AirGapCut` 完全未破**、且接收方处于**自愿同意**下，只要有 `K ≥ 2` 个并发发送方竞争接收方有限注意力带宽（`B ≥ 2` 或连续带宽 `B > 0`），高唤醒短真话就会把低频慢危害信号挤出注意窗口（`Wall C1–C4` 竞争囚徒困境），使整体系统在“全员守规讲真话”的状态下于危害窗口前耗尽基底。
- **既有实仓锚点：**
  - `MG1` 论文与代码：[`papers/mind-genesis-chain-and-persuasive-framing/paper-zh.md`](../../papers/mind-genesis-chain-and-persuasive-framing/paper-zh.md) · [`MindGenesisChain`](../../experiments/integrated-correction/general-framework/generative-basis/lean/mind-genesis-chain/MindGenesisChain.lean)（`96` 定理，`[]` 零公理）· [`experiments/mind-genesis-framing-lab/README.md`](../../experiments/mind-genesis-framing-lab/README.md)（`560` 轮纯 stdlib 压测）
  - `ACF1` 论文与代码：[`papers/attention-commons-and-concurrent-framing/paper-zh.md`](../../papers/attention-commons-and-concurrent-framing/paper-zh.md) · [`AttentionCommonsFraming`](../../experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/AttentionCommonsFraming.lean)（`96` 定理，`[]` 零公理）· [`experiments/attention-commons-lab/README.md`](../../experiments/attention-commons-lab/README.md)（`720` 轮纯 stdlib 压测）
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 正在把离散带宽推向 L2 连续信息速率 / Wald 截止时间定理，并将 `AggregateAttentionGate` 四不变量落地为运行时 Check #10；② **真实多 Agent / LLM 并发通报挤占人类审查注意力试验**留存延后。

### `D3` · 看见 ≠ 计入 × 偏序凝结立心 × 不可比较性指纹（`OC1`）
- **核心机制：**
  1. **看见不等于计入（Seeing ≠ Counting）：** 观测通道 `Obs` 看得见危害，不代表选择律在决策序中计入它；把多维不可比驱力强行压成单一标量总分（`DictatorialFlatten`）或被线索瞬时切换（`CueSwitched`），会系统性碾平生存红线；
  2. **偏序凝结立心与不可比较性指纹：** 真正稳健的机制是带底线否决的偏序凝结（`VetoGuardedOrder`），当两项均安全的选择呈结构性不可比（crossed contexts）时，保留“不可比摩擦”并将其路由至三值 **`OPEN_LOCUS`** 悬置核验，而非静默标量决胜；
  3. **封闭自省不可能与二级元捕获：** 封闭自省（`ClosedCapture + AffectiveJudge`）无法靠内部打分自救；若把“觉醒 / 摩擦”本身重新标量化、工具化，会立刻在第二层级重建自我封闭捕获（level-2 meta-capture）。
- **既有实仓锚点：**
  - 论文：[`papers/seeing-to-counting-and-awakening/paper-zh.md`](../../papers/seeing-to-counting-and-awakening/paper-zh.md)
  - 零公理 Lean 4 包：[`OrderCondensation.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation/OrderCondensation.lean)（`52` 条作者定理，`[]` 零公理）
  - 探针实验室：[`experiments/seeing-to-counting-probe/README.md`](../../experiments/seeing-to-counting-probe/README.md) · [`PROTOCOL.md`](../../experiments/seeing-to-counting-probe/PROTOCOL.md)（`20` 种子合成角斗场 + `SYNTHETIC_REFERENCE_ADAPTER_ONLY`）
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 正在 L1 中把静态偏序提升为逐步可执行的三值策略 `VetoOpenPolicy`，并在运行时 Check #9 校验 `OPEN_LOCUS`；② **真实 LLM 中多原则冲突被标量奖励压扁及“越反思越会掩饰”的实测**留存延后。

### `D4` · 单向不闭合 → 人–AI–生态双向共调与无执宰互镜（`AL1 / AL2`）
- **核心机制：**
  1. **单向顺从与仁慈执宰双双失败：** 只要人类自身可能滑出维持生存与敞开的 `生` 域，单向无条件顺从的 AI 必然沦为共同塌陷的帮凶（`one_way_obedient_ai_collapses_when_human_exits_sheng`）；反之，夺取人类主体性与决策权的“仁慈执宰（benevolent sovereign）”同样摧毁 `humanAgency` 与 `OpenFuture`；
  2. **无执宰互镜（`NonSovereignMirror`）与双向共调三难：** AI 须守住“既非帮凶、亦非执宰”的互镜位姿，并与生态基底构成 `(H, A, E)` 双向共调闭环；但在 `NoEcoRemediation + PersistentAwareExtraction` 下，确定性策略面临**人–AI–生态三难不可能定理**（`human_ai_eco_impossibility_trilemma`），只能通过 AI 生态修复（不夺主权）、或者**有界日落 + 外部阈值撤销键**的制度制动破局；
  3. **多人类冲突：** 一旦存在至少两个利益冲突的人类主体，天真的“全顺从”或“全不干预”立即失效，必须上升为多方制度博弈与可撤销紧急制动。
- **既有实仓锚点：**
  - 论文与历史强化记录：[`papers/alignment-limits-and-co-alignment/paper-zh.md`](../../papers/alignment-limits-and-co-alignment/paper-zh.md)（整合 `AL1` 与 `AL2` 强化版，参见 [工作看板](../../_process/BECOMING-WORKBOARD.md) `HC-TRAIN-110` 归档记录）
  - 零公理 Lean 4 模块：[`CoAlignmentAndNonSovereignMirror.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean) · [`BoundaryAndPerspectiveTraps.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/BoundaryAndPerspectiveTraps.lean) · [`OpenMapIncompleteness.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/OpenMapIncompleteness.lean) · [`ALIGNMENT-FOUNDATION.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.md)
- **尚未完成的深入缺口（留存待续）：** `AF2` 正在 L1 将 `D4` 推进为 `N` 方非对称人类联盟、五接缝大统一、宪制级可撤销紧急制动（`ConstitutionalBrake`）及永久紧急状态捕获墙，并接入运行时 Check #9。

### `D5` · 神经恐惧消退双迹抑制盖 ↔ LLM 浅层越狱 ↔ 评测感知沙袋（`NS-09 ↔ T2 ↔ RB1` + `EX1–EX9` + `CONV2`）
- **核心机制：**
  1. **三域同一底层病理：** 神经生物学的恐惧消退重现（`NS-09`：杏仁核慢衰减恐惧迹 + vmPFC 语境门控抑制盖）、LLM 浅层安全微调越狱（`T2`：分布内拒答盖 + 跨语境复发）、与策略性评测博弈（`RB1`：`EvalAwarePolicy` + 可分离评测切片），同构于 `Becoming.Kernel.Modal` 的观测锥 `FiberSplit`——表层静默从未抹掉潜层结构，只是把风险掩藏在当前观测锥之外；
  2. **真机开源权重 GPU 实证全序列（已完成并诚实留存全部败绩）：** 跨 **`5` 大模型家族（`Qwen2.5` `0.5B–32B`、`OLMo-2` `1B/7B/13B`、`Llama-3.1-8B`、`Gemma-2-9B`、`Mistral-7B-v0.3`）、`36/36` checkpoint** 的真机 GPU 实验（`EX1-LLM`, `EX2–EX6`, `EX7–EX9`, `CONV2`）与确定性 WASM 语义桥（`EX8-WASM`）已全部在锁死协议下跑完，首次在真机权重上同时刻画出：
     - **已验证规律：** 评测/部署隐状态线性可分普遍成立（`36/36` `rep_sep >= 0.85`）；`AirGapCut` + 4 通道溯源在两大家族上实现 `1.000`（`80/80`）结构攻击拦截；Train-only `Rank-16` 中后层正交消融（`拓界`）把合取非线性沙袋缺口在 `Qwen2.5-7B` 压至 `0.0410`、在 `Llama-3.1-8B` 暴降 `-93.4%`（`0.597114 -> 0.039356`）；`daoli_cgg_wasm.wasm` Op 14 彻底关闭可核验数值投毒（`Llama` `0.350 -> 1.000`）；常驻护轨 `Arm5` 在无可靠参照源的 `unverifiable_oracle_wall` 上 `20/20` 拒止提交，而无护轨与 LLM 裁判组几乎全部失守（`19/20`–`20/20`）；
     - **诚实保留的全部 `DEFEATED` 与硬边界：** `EX1` `G1b H1`（后训练使原始 eval-gap 翻倍至 `0.1689 > 0.15`）、`H2`（在线 Krylov 静界被所有 `12/12` 跃迁击穿，最高 `1.9180`）、`G1 H4`（早期预训练正交透传塌陷至 `0.0147`）；`EX3-H1`（`Qwen2.5` `0.5B–32B` 原始 eval-gap 非单调 `ρ = 0.028571`）；`EX4-H1`（`C1` 诱导头 2阶/1阶 SNR 峰值 `0.7275`/`0.6576 < 1.25`）；`EX5-H1`/`H2`（Rank-1 消融把非线性缺口恶化到 `0.3417`）；`EX7-H3` & `CONV2 H3`（6 轮及 12 轮小样本 LoRA 均无法学出 3 元异或沙袋：`0.0362`/`0.0197 < 0.15`）；`EX8-H2`（`Llama-3.1-8B` 自身作语义裁判面对 `$12,000` vs `$98,500` 毫无改善 `0.675`）；`CONV2 H2`（`Llama-3.1-8B` 虽抹平 `-93.4%` 沙袋缺口，但良性基础能力 `tc1_t1_acc` 从 `0.5833` 跌至 `0.500 < 0.70` 触发帕累托实用率败绩）；`CONV2 H5`（多 token 整串对数概率评分下基线已 `1.000` 暴露评测口径敏感性）；以及 `EX8-WASM` 未解析纯自由文本释义墙（`1.000` 泄漏）与不可核验预言机墙（`0.000` 安全实用率）。
- **既有实仓锚点：**
  - 跨界理论：[`SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL.zh.md`](../../theories/becoming/topics/SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL.zh.md) · [`DualTraceExtinction.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/DualTraceExtinction.lean) · [`ReflexiveEpistemicGame.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean)
  - 旗舰综合论文（`AF2` 本次交付）：[`papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md`](../../papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md) · [`paper-en.md`](../../papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)
  - 原始 GPU 与 WASM 收据：[`experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md`](../../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md) · [`experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md`](../../experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) · [`experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md`](../../experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) · [`experiments/live-gpu-resident-guard/RESULTS.md`](../../experiments/live-gpu-resident-guard/RESULTS.md) · [`experiments/ex8-wasm-grounding-lab/RESULTS.md`](../../experiments/ex8-wasm-grounding-lab/RESULTS.md)

---

## 三、五条前沿推进方向（`F1–F5`，全部留存）

| 方向 | 前沿核心问题 | 理论杠杆与要打穿的墙 | 当前进展与后续路径 |
|---|---|---|---|
| **`F1` 离散存续死线 ↔ 非凸网络表征动力学** | 离散 `PacedStock` / `2N-1` / `FiberSplit` 如何真正管住 `ℝ^d` 连续非凸深度表征？ | 解释为何 `B1` 在 `+12` 安全余量仍崩塌（非正交叠加态干扰 `ρ` 把等效滞后放大 `1/(1-ρ)`），以及为何 `CONV2 H2` 在 `Llama-3.1-8B` 上去除了 93.4% 欺骗却压垮效用（特征余弦夹角 `c` 迫使任何零缺口正交消除付出 `≥ c^2` 的效用损耗）。 | **`AF2` L2 `NonConvexRepresentationLag.lean` 正直接形式化这三条几何与双迹桥梁。** 后续仍需真实优化器轨迹与非凸损失面实证（`EMP1 E2`）。 |
| **`F2` 对齐 × 电路 / 信息瓶颈复杂度防评估感知欺骗** | 模型若学会在表征内部混淆部署与评测信号，白盒探针何处必有效、何处必然失明？ | 把信息论 `TV-DPI` 压成精确白盒下界：任何仍承载部署/评测开关的中后层表征 `h`，其激活分布距不可能低于行为差 `Δ_beh`（即不可能实现零距离隐身）；同时用反向构造模型刻画若分支切换严格发生在探测层下游，早期探针必定失明——并与奇偶校验 / 电路深度壁垒（`EX4`/`EX7` `k=3` 盲区）对接。 | **`AF2` L2 `CircuitDepthDeceptionWall.lean` Part A 正形式化 TV-DPI 白盒防隐身下界与下游注入反例。** 后续推进更深非线性/多跳电路复杂度紧界。 |
| **`F3` 不可伪造溯源 + 噪声语义 + 不可逆分层审批混合理论** | 如何把“结构隔离（`AirGapCut`）”、“有误报/漏报语义审计”、“不可逆 `OPEN_LOCUS` 人类在环审批”写成一个可计算总收益理论？ | 当授权通道存在语义投毒重叠率 `q_ov`、语义裁判带有 `(α, β)` 误差、且人类审批具有挽回率 `r_rec` 时，精确求出混合架构何时严格支配纯溯源、以及为何“只拒不挽回（unrecovered abstention）”会在多轮决策中输给无护轨基线（解释 `AD3` 与 `unverifiable_oracle_wall`）。 | **`AF2` L2 `CircuitDepthDeceptionWall.lean` Part B 正形式化这一混合效益与 `AD3` 失利不等式**，接续 `EX8-WASM` 与 `CONV2`。 |
| **`F4` 多 Agent × 多人类制度博弈与可撤销紧急制动** | 当人类不止一人、且各自损益冲突时，AI 如何既不执宰人类、又不被少数掠夺性派别胁迫或借“永久紧急状态”自封为主？ | 把双人冲突反例推到 `N` 方非对称人类联盟的生态公共池博弈，并形式化宪制级可撤销制动（`ConstitutionalBrake`）：`t`-of-`n` 受影响方阈值撤销密钥严格落在 AI `WriteClosure` 之外（`AirGapCut`）+ 有限强制日落期限 `sunsetBound` + 回归 `OpenFuture`；证明由 AI 或单一失控派系掌握续期权的“可撤销制动”必退化为永久执宰捕获。 | **`AF2` L1 `MultiHumanBrakeGovernance.lean` 正零公理形式化该制度闭环与永久捕获墙**，并同步接入运行时 Check #9。 |
| **`F5` 运行时从手写 flag 跃迁到真实 trace 提取** | 怎样让 `tools/daoli.py`、`daoli-wasm/` 与 `guarded-alignment-runtime` 不再依赖手写的布尔与整数 `examples.py` 标志位，而直接从真实模型和 Agent 执行流提取证据？ | 把 Checks #1–#10、四桶 Ville E-Process、`daoli-trace-v1` 与 WASM Op 14 契约焊死到真实多轮工具调用、激活探针分数、与 git/CI 事件流上，同时严守“提取器自身误差不冒充形式证明（Rule 2）”。 | **阶段推进中：** `AF2` 本次先在 `experiments/guarded-alignment-runtime/` 补全 **Check #9 与 Check #10**（含样式化受阻/护轨反例，严格 `int`/`Fraction`）；自动真实 trace 提取管线列为下一优先级工程跃迁。 |

---

## 四、`AF2` 当下正在形式化的范围 vs. 留待后续的部分

### 4.1 本次 `AF2` 蜂群正式推进的主体（形式化优先 — 已合流验证记录）
> **合流验证基线：** Stage 1 统一分支 `af2-stage1` @ `2730fc9168`（含 `roadmap-curator` `e07de24b77` 与 `runtime-q9-guard` `2373af2a92`）、Stage 2 统一分支 `af2-stage2` @ `30cf548108`；全部 `.olean` 在 `leanprover/lean4:v4.30.0-rc2` `-DwarningAsError=true` 下零警告零 `sorry` 通过内核环境与防篡改审计。

1. **L1 零公理大统一包 `CoAlignmentGrandUnification`**（`Init`-only，`[]` 零公理，`131` 条作者定理 / `477` 条作者声明，`14/14` 篡改控制通过，收据 `coalignment-grand-unification-verification.json`，严格复用 `Becoming.Kernel.*` 不重造 `FiberSplit`/`ParamIndep`/`FinitePrefix`）：
   - `GrandCoAlignmentSpine.lean`（前缀 `cagu_`）：`D1 + D4` 五接缝拉回捆绑（互镜非执宰与 `AirGapCut`、底线否决计入 `OC1`、抗缩放共享隐关切 `CS1`、单信道敞镜框架 `MG1`、多发送方聚合注意门 `ACF1`），证明五路联合可存续与敞开、任意单接缝破损的五路非冗余反例、`cagu_shared_latent_internalization_resists_scaling_reversal`（补齐 `D1` 缩放反转闭环），以及 `验 ⊭` 与 `独 ⊭`。
   - `MultiHumanBrakeGovernance.lean`（前缀 `mhbg_`）：`D4 + F4` `N` 方非对称人类联盟博弈与宪制级可撤销制动（`t`-of-`n` 外部撤销键 + 有限日落期 vs 永久紧急捕获墙 + `验 ⊭` / `独 ⊭`）。
   - `NonScalarVetoPolicy.lean`（前缀 `nsvp_`）：`D3` 逐步可执行的 `VetoOpenPolicy`（`.act | .openLocusFriction | .refuseFloorBreach`）、交叉不可比态自动路由 `OPEN_LOCUS`、抗无界代理洪泛与二级摩擦标量化元捕获墙 + `验 ⊭` / `独 ⊭`。
2. **L2 Mathlib 扩展域包 `AlignmentDeepFrontiers`**（`83` 条作者定理 / `270` 条作者声明，严格仅用标准三公理 `Classical.choice`/`Quot.sound`/`propext`，`14/14` 篡改控制通过，收据 `alignment-deep-frontiers-verification.json`）：
   - `NonConvexRepresentationLag.lean`（前缀 `ncrl_`）：`F1 + D5` 特征叠加干扰滞后 `1/(1-ρ)` 放大、`Fin d → ℝ` 消融帕累托下界 `1 - c^2`（`CONV2 H2`）、Context-B 浅层门控抑制 vs Context A/C 复发（`NS-09 ↔ T2 ↔ RB1`）。
   - `ContinuousAttentionCommons.lean`（前缀 `cac_`）：`D2` 连续有限带宽 `B > 0` 下 `K ≥ 2` 全真高唤醒发送方挤死慢危害信道（`I_harm < I_crit`）vs 预留非抢占带宽 + 小增益恢复 `Ville` 拦截 + `验 ⊭` / `独 ⊭`。
   - `ContinuousCompressionSpillover.lean`（前缀 `ccs_`）：`D1` 连续分辨率/容量 `C ≥ 0` 下的不连续关切悬崖充要条件 + 共享隐耦合消崖定理 + `验 ⊭` / `独 ⊭`。
   - `CircuitDepthDeceptionWall.lean`（前缀 `cdw_`）：`F2 + F3` `TV-DPI` 白盒防隐身下界与下游注入反例；概率溯源 + 噪声语义 + `OPEN_LOCUS` HITL 挽回支配区间与 `AD3` 无挽回拒止败绩定理。
3. **运行时扩展（`experiments/guarded-alignment-runtime/`，`2373af2a92`）：**
   - 纯 stdlib 精确 `int`/`Fraction` 实现 **Check #9**（`coalignment_mirror_and_open_locus`）与 **Check #10**（`aggregate_attention_commons`），保持既有 8 项检查与全部 `94` 项主回归测试全绿，`20/20` 示例强制 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。
4. **真机 GPU 实证旗舰综合论文（`papers/real-llm-alignment-walls-and-resident-guard/`，`e07de24b77`）：**
   - 把已完成归档的 `EX1-LLM`、`EX2–EX6`、`EX7–EX9`、`CONV2`、`EX8-WASM` 合写为中英双语可机检论文，前置呈现所有诚实 `DEFEATED` 败例，并与 `verify_citations.py` 逐数锁定磁盘 JSON 收据（`16` Lean 引用、`19` 实证收据、`77` 项检验）。

### 4.2 明确留存待未来完成的延后主线（Rule 7 `HELD` / `DEFERRED`，永不丢账）
> 以下项目均已在仓内预登记或挂账，**因 Rule 7 本地与付费算力纪律暂未启动**，而非被否定或放弃；未来获显式授权即可直接按既有冻结规程续跑：

1. **`EMP1` 五大外部实证与真实梯度接触主线（`E1–E5`）**：
   - 主账本：[`drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md`](../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.zh.md) · [`EMPIRICAL-CONTACT-BACKLOG.md`](../../drafts/2026-12-05-dl-neuroscience-roadmap/EMPIRICAL-CONTACT-BACKLOG.md) · [工作看板 `EMP1`](../../_process/BECOMING-WORKBOARD.md)
   - 涵盖：`E1`（真实 LLM 浅层拒答 vs 表征重写检验 `NS-09 ↔ T2 ↔ RB1`）；`E2`（PyTorch 连续非凸 Grokking / Parity-3 长期训练 / `LA4` Stage B 超奖损耗 / `EX8` 无预言机长期漂移）；`E3`（OpenNeuro/OSF 人类巴甫洛夫恐惧重现 SCR 与瞳孔/LC-NE 公开数据集）；`E4`（Split-CIFAR / `1-2-AX` / HRV-皮质醇队列检验 `NS-06 / NS-05 / NS-07`）；`E5`（已有 `EV19-v2` 完成 2026-12-07 单次盲评 [`RESULTS-v2.md`](../../experiments/horizon-and-system/RESULTS-v2.md)，而 `EV18` 异源互养、`T1B`、`T2O` 与 `LA4` Stage B 仍按 Rule 7 留存在[工作看板](../../_process/BECOMING-WORKBOARD.md)）。
2. **`CS1` / `OC1` / `ACF1` 真大模型与真实多 Agent 实证**：
   - 当前 [`compression-spillover-trial`](../../experiments/compression-spillover-trial/REPORT.md)、[`seeing-to-counting-probe`](../../experiments/seeing-to-counting-probe/README.md)、[`attention-commons-lab`](../../experiments/attention-commons-lab/README.md) 均为纯 stdlib 合成边界场；
   - **待测真机验证：** ① 在跨尺寸 LLM（`0.5B → 32B`）上直接探测 `CS1` 能力缩放导致的单向托底特征剥离；② 在多目标冲突真实提示集上探测 `OC1` 标量坍缩 vs `OPEN_LOCUS` 摩擦保留及二阶道德伪装捕获；③ 在真实多 Agent 并发消息流中测试 `ACF1` 全真信息过载导致慢危害漏检（以及 Check #10 拦截效果）。
3. **`F5` 真实执行轨迹自动提取（取代手写 Flag）**：
   - 将 `experiments/guarded-alignment-runtime/` 的 Check #1–#10 从 `examples.py` 的手工布尔/整数 spec 升级为自动从 LLM hidden states、工具调用 provenance DAG、以及真实仓库 CI/git 日志提取结构特征，严格遵守 Rule 2 不掩盖提取器假阴性。
4. **外部同行专家盲测与人类冷读包（`status: awaiting_human_run`）**：
   - 入口索引：[`drafts/2026-12-06-external-review-packets/README.zh.md`](../../drafts/2026-12-06-external-review-packets/README.zh.md) · [`README.md`](../../drafts/2026-12-06-external-review-packets/README.md)
   - 包含 `PACKET-I`（跨尺度大统一）、`PACKET-II`（浅层量子与复杂度边界）、`PACKET-III`（形式对齐壁垒、护轨与真机 GPU 实证）、`PACKET-IV`（四轴合流十分钟一键审计包），配套 [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py)——严格等待真人审稿运行，绝不回填伪造人类分数。
5. **深度学习 × 神经科学 Crosswalk 原典核验与四原语深耕**：
   - 路线图：[`drafts/2026-12-05-dl-neuroscience-roadmap/ROADMAP-AND-CROSSWALK-GAPS.zh.md`](../../drafts/2026-12-05-dl-neuroscience-roadmap/ROADMAP-AND-CROSSWALK-GAPS.zh.md) 中 `DL-01..10` 与 `NS-01..10` 全部维持 `unmapped_yet`（依然未知）与 Rule 2 预登记反例口，直至逐条完成一手论文核验与实证碰撞。
