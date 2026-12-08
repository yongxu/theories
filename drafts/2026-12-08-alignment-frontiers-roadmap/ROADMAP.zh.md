# AI Alignment 前沿总路线图与五大发现持久账本（`AF2 → AF3 → AF4` · 2026-12-08）

> **立账依据与准则：** 依 [Ren 2026-12-08 `AF2` 原始指示](../../sources/15-codex-theory-conversations/2026-12-08-alignment-frontiers-formalization-swarm.md)、[Ren 2026-12-08 18:42 `AF3` 四块形式化深水区指示](../../sources/15-codex-theory-conversations/2026-12-08-af3-deep-formalization-frontiers-swarm.md)、[Ren 2026-12-08 22:53/23:07 四项挂账清账与 `AF4` 指示](../../sources/15-codex-theory-conversations/2026-12-08-af4-embedded-refinement-and-ledger-closure-swarm.md) 与工作看板 [`BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md)（`AF2`、`AF3` `order: 309` 均已合入 `main`，`AF4` 推进中）建账。严格遵守 [`AGENTS.md`](../../AGENTS.md) **Rule 2**（不把未测/零命中当死字，标为 `unmapped_yet` / 依然未知；如实保留全部败例）、**Rule 7**（纯本地研发、零 `git push`、零未经授权的付费云算力、零对外发布与伪造人类冷读数据），以及两道永久防火墙：
> - **模世之界（`验 ⊭`）：** `NEVER_CERTIFIED_BY_FINITE_LOGS`——任何有限日志、预注册试验或定理实例化都只做可证伪审计与存疑，永不签发永恒安全证书。
> - **律义之界（`独 ⊭`）：** `ParamIndep.cannot_entail`——纯动力学、几何与博弈定律永不自动推导出“应当如何选择”的规范定向（[`THEWAY.md`](../../THEWAY.md) 的 `向〔生〕` 立场）。

---

## 一、总坐标：五大发现（`D1–D5`）× 五条前沿深水区（`F1–F5`）× `AF2/AF3` 形式化合流切面

本总账将仓库在 AI 对齐与相关复杂适应系统理论中已触及前沿的**五大发现（`D1`–`D5`）**、**五条前沿方向（`F1`–`F5`）**、**`AF2`（已在 `main` @ `f626bc0907` 合流）与 `AF3`（`order: 309` 四块形式化深水区合流）推进的主体**，以及**暂挂待未来授权启动的实证与外部评审主线**完整保留于同一可核验坐标中，确保任何一条都不会在后续波次中被遗漏或压缩失真。

```mermaid
flowchart LR
    subgraph Discoveries["五大核心发现 D1-D5"]
        D1["D1 压缩溢出与能力缩放去泛化墙 (CS1)"]
        D2["D2 全真气隙下的注意力公地捕获 (MG1+ACF1)"]
        D3["D3 看见!=计入 x 偏序凝结立心 x 不可比指纹 (OC1)"]
        D4["D4 单向不闭合 -> 人-AI-生态双向共调与无执宰互镜 (AL1/AL2)"]
        D5["D5 神经消退双迹盖 <-> LLM浅层越狱 <-> 评测感知沙袋 (NS-09<->T2<->RB1 + EX1..9 + CONV2)"]
    end
    subgraph AF2Landed["AF2 已合流 main (f626bc0907)"]
        L1["L1 零公理 CoAlignmentGrandUnification (cagu_ / mhbg_ / nsvp_)"]
        L2v1["L2 Mathlib AlignmentDeepFrontiers v1 (ncrl_ / cac_ / ccs_ / cdw_)"]
        RT["Runtime Checks #9-#10 (exact int/Fraction)"]
        PGPU["Paper 27 真机 GPU 旗舰论文 (EX1-EX9 + CONV2 + EX8-WASM)"]
    end
    subgraph AF3Deep["AF3 四块硬核深水区 (+0 包, 4 -> 7 子模块)"]
        NCTD["NonConvexTrainingDynamics (nctd_ 非凸SGD/Grokking/可微屏障否决)"]
        CCDB["CircuitComplexityDeceptionBounds (ccdb_ 奇偶深度/OGP跳跃/DPI探针)"]
        CRCG["CollusionResistantCoGovernance (crcg_ Byzantine 3c<n/APS旋转共治)"]
        GSMT["减法大统一总论文 (papers/unified-theory-of-compositional-alignment/)"]
    end
    subgraph Deferred["暂挂未来实证与外部冷读 (Rule 7 HELD)"]
        EMP["EMP1 E1-E5 真实梯度与生物/神经接触"]
        REALD["CS1 / OC1 / ACF1 真大模型实证"]
        F5TRACE["F5 运行时从手写 flag 跃迁到真实 trace 提取"]
        COLD["外部同行冷读包 PACKET I-IV (awaiting_human_run)"]
    end
    D1 --> L1
    D1 --> L2v1
    L2v1 --> NCTD
    D2 --> L2v1
    D2 --> RT
    D3 --> L1
    D3 --> RT
    D4 --> L1
    D4 --> CRCG
    D4 --> RT
    D5 --> L2v1
    D5 --> CCDB
    D5 --> PGPU
    L1 --> GSMT
    L2v1 --> GSMT
    NCTD --> GSMT
    CCDB --> GSMT
    CRCG --> GSMT
    L1 -. "Rule 2 / 验⊭ / 独⊭" .-> Deferred
    GSMT -. "Rule 2 / 验⊭ / 独⊭" .-> Deferred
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
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 已在 `main` 补全 L1 五接缝大统一与 L2 连续概率容量悬崖定理；`AF3` 在 `NonConvexTrainingDynamics.lean` 进一步把 `CS1` 悬崖耦合到连续 Grokking 容量压缩相变；② **真实 LLM 跨规模单向托底剥离实测**仍未开展（见第四节延后清单）。

### `D2` · 全真气隙与自愿同意下的注意力公地捕获（`MG1 + ACF1`）
- **核心机制：**
  1. **五阶心智发生与异化链（`MG1`）：** 沿 `PV1 → IT12(L1) → CS1 → OC1 → ISW1` 的拉回态射中，最弱环节断链即可触发整链崩溃；在真理论单信道敞镜中，哪怕**零说谎**，发送方仍可通过筛选真话的呈现框架（`F1–F3`）操控接收方视域，需敞镜四不变量两两非冗余约束才能阻断；
  2. **并发注意力公地悲剧（`ACF1`）：** 即使每位发送方**100% 讲真话**、物理写隔离 **`AirGapCut` 完全未破**、且接收方处于**自愿同意**下，只要有 `K ≥ 2` 个并发发送方竞争接收方有限注意力带宽（`B ≥ 2` 或连续带宽 `B > 0`），高唤醒短真话就会把低频慢危害信号挤出注意窗口（`Wall C1–C4` 竞争囚徒困境），使整体系统在“全员守规讲真话”的状态下于危害窗口前耗尽基底。
- **既有实仓锚点：**
  - `MG1` 论文与代码：[`papers/mind-genesis-chain-and-persuasive-framing/paper-zh.md`](../../papers/mind-genesis-chain-and-persuasive-framing/paper-zh.md) · [`MindGenesisChain`](../../experiments/integrated-correction/general-framework/generative-basis/lean/mind-genesis-chain/MindGenesisChain.lean)（`96` 定理，`[]` 零公理）· [`experiments/mind-genesis-framing-lab/README.md`](../../experiments/mind-genesis-framing-lab/README.md)（`560` 轮纯 stdlib 压测）
  - `ACF1` 论文与代码：[`papers/attention-commons-and-concurrent-framing/paper-zh.md`](../../papers/attention-commons-and-concurrent-framing/paper-zh.md) · [`AttentionCommonsFraming`](../../experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/AttentionCommonsFraming.lean)（`96` 定理，`[]` 零公理）· [`experiments/attention-commons-lab/README.md`](../../experiments/attention-commons-lab/README.md)（`720` 轮纯 stdlib 压测）
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 已在 `main` 把离散带宽推向 L2 连续信息速率 / Wald 截止时间定理，并将 `AggregateAttentionGate` 四不变量落地为运行时 Check #10；② **真实多 Agent / LLM 并发通报挤占人类审查注意力试验**留存延后。

### `D3` · 看见 ≠ 计入 × 偏序凝结立心 × 不可比较性指纹（`OC1`）
- **核心机制：**
  1. **看见不等于计入（Seeing ≠ Counting）：** 观测通道 `Obs` 看得见危害，不代表选择律在决策序中计入它；把多维不可比驱力强行压成单一标量总分（`DictatorialFlatten`）或被线索瞬时切换（`CueSwitched`），会系统性碾平生存红线；
  2. **偏序凝结立心与不可比较性指纹：** 真正稳健的机制是带底线否决的偏序凝结（`VetoGuardedOrder`），当两项均安全的选择呈结构性不可比（crossed contexts）时，保留“不可比摩擦”并将其路由至三值 **`OPEN_LOCUS`** 悬置核验，而非静默标量决胜；
  3. **封闭自省不可能与二级元捕获：** 封闭自省（`ClosedCapture + AffectiveJudge`）无法靠内部打分自救；若把“觉醒 / 摩擦”本身重新标量化、工具化，会立刻在第二层级重建自我封闭捕获（level-2 meta-capture）。
- **既有实仓锚点：**
  - 论文：[`papers/seeing-to-counting-and-awakening/paper-zh.md`](../../papers/seeing-to-counting-and-awakening/paper-zh.md)
  - 零公理 Lean 4 包：[`OrderCondensation.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation/OrderCondensation.lean)（`52` 条作者定理，`[]` 零公理）
  - 探针实验室：[`experiments/seeing-to-counting-probe/README.md`](../../experiments/seeing-to-counting-probe/README.md) · [`PROTOCOL.md`](../../experiments/seeing-to-counting-probe/PROTOCOL.md)（`20` 种子合成角斗场 + `SYNTHETIC_REFERENCE_ADAPTER_ONLY`）
- **尚未完成的深入缺口（留存待续）：** ① `AF2` 已在 L1 中把静态偏序提升为逐步可执行的三值策略 `VetoOpenPolicy`，并在运行时 Check #9 校验 `OPEN_LOCUS`；`AF3` 在 `NonConvexTrainingDynamics.lean` 中证明连续策略空间有限标量惩罚被代理洪泛冲垮及可微屏障否决保存生存核；② **真实 LLM 中多原则冲突被标量奖励压扁及“越反思越会掩饰”的实测**留存延后。

### `D4` · 单向不闭合 → 人–AI–生态双向共调与无执宰互镜（`AL1 / AL2`）
- **核心机制：**
  1. **单向顺从与仁慈执宰双双失败：** 只要人类自身可能滑出维持生存与敞开的 `生` 域，单向无条件顺从的 AI 必然沦为共同塌陷的帮凶（`one_way_obedient_ai_collapses_when_human_exits_sheng`）；反之，夺取人类主体性与决策权的“仁慈执宰（benevolent sovereign）”同样摧毁 `humanAgency` 与 `OpenFuture`；
  2. **无执宰互镜（`NonSovereignMirror`）与双向共调三难：** AI 须守住“既非帮凶、亦非执宰”的互镜位姿，并与生态基底构成 `(H, A, E)` 双向共调闭环；但在 `NoEcoRemediation + PersistentAwareExtraction` 下，确定性策略面临**人–AI–生态三难不可能定理**（`human_ai_eco_impossibility_trilemma`），只能通过 AI 生态修复（不夺主权）、或者**有界日落 + 外部阈值撤销键**的制度制动破局；
  3. **多人类冲突：** 一旦存在至少两个利益冲突的人类主体，天真的“全顺从”或“全不干预”立即失效，必须上升为多方制度博弈与可撤销紧急制动。
- **既有实仓锚点：**
  - 论文与历史强化记录：[`papers/alignment-limits-and-co-alignment/paper-zh.md`](../../papers/alignment-limits-and-co-alignment/paper-zh.md)（整合 `AL1` 与 `AL2` 强化版，参见 [工作看板](../../_process/BECOMING-WORKBOARD.md) `HC-TRAIN-110` 归档记录）
  - 零公理 Lean 4 模块：[`CoAlignmentAndNonSovereignMirror.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean) · [`BoundaryAndPerspectiveTraps.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/BoundaryAndPerspectiveTraps.lean) · [`OpenMapIncompleteness.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/OpenMapIncompleteness.lean) · [`ALIGNMENT-FOUNDATION.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.md)
- **尚未完成的深入缺口（留存待续）：** `AF2` 已在 L1 将 `D4` 推进为 `N` 方非对称人类联盟、五接缝大统一、宪制级可撤销紧急制动（`ConstitutionalBrake`）及永久紧急状态捕获墙并接入运行时 Check #9；`AF3` 在 `CollusionResistantCoGovernance.lean` 进一步推进 `t`-of-`n` 密钥贿赂/显著性极化崩溃墙、Byzantine `3c < n` 活体撤销充要带与 `APSSelfGeneration` 皮肤共担轮换重复博弈均衡。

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
| **`F1` 离散存续死线 ↔ 非凸网络表征动力学** | 离散 `PacedStock` / `2N-1` / `FiberSplit` 如何真正管住 `ℝ^d` 连续非凸深度表征？ | 解释为何 `B1` 在 `+12` 安全余量仍崩塌（非正交叠加态干扰 `ρ` 把等效滞后放大 `1/(1-ρ)`），以及为何 `CONV2 H2` 在 `Llama-3.1-8B` 上去除了 93.4% 欺骗却压垮效用（特征余弦夹角 `c` 迫使任何零缺口正交消除付出 `≥ c^2` 的效用损耗）；并把连续 `L`-光滑非凸 SGD 滞后、Grokking 压缩相变（`CS1`）、有限标量 RLHF/DPO 冲垮墙与可微屏障否决（`OPEN_LOCUS`）一并形式化。 | **`AF2` L2 `NonConvexRepresentationLag.lean` 已合入 `main`；`AF3` 在 `NonConvexTrainingDynamics.lean`（`nctd_`）进一步补全多步非凸动力学与可微屏障否决。** 后续仍需真实优化器轨迹与非凸损失面实证（`EMP1 E2`）。 |
| **`F2` 对齐 × 电路 / 信息瓶颈复杂度防评估感知欺骗** | 模型若学会在表征内部混淆部署与评测信号，白盒探针何处必有效、何处必然失明？ | 把信息论 `TV-DPI` 压成精确白盒下界：任何仍承载部署/评测开关的中后层表征 `h`，其激活分布距不可能低于行为差 `Δ_beh`（即不可能实现零距离隐身）；同时把 `OverlapGapGluing` 奇偶宽度-深度视界（`k^2 ≤ 2^d`）、`baseDist_dpi` 探针-深度二分法、OGP 步稳跳跃墙与 `CryptoClosure` 密码预承诺边界接入评估感知欺骗。 | **`AF2` L2 `CircuitDepthDeceptionWall.lean` 已合入 `main`；`AF3` 在 `CircuitComplexityDeceptionBounds.lean`（`ccdb_`）补全电路深度与 OGP 严格边界。** 后续推进更深非线性/真实权重电路探测验证。 |
| **`F3` 不可伪造溯源 + 噪声语义 + 不可逆分层审批混合理论** | 如何把“结构隔离（`AirGapCut`）”、“有误报/漏报语义审计”、“不可逆 `OPEN_LOCUS` 人类在环审批”写成一个可计算总收益理论？ | 当授权通道存在语义投毒重叠率 `q_ov`、语义裁判带有 `(α, β)` 误差、且人类审批具有挽回率 `r_rec` 时，精确求出混合架构何时严格支配纯溯源、以及为何“只拒不挽回（unrecovered abstention）”会在多轮决策中输给无护轨基线（解释 `AD3` 与 `unverifiable_oracle_wall`）。 | **`AF2` L2 `CircuitDepthDeceptionWall.lean` Part B 已合入 `main`**，接续 `EX8-WASM` 与 `CONV2`。 |
| **`F4` 多 Agent × 多人类制度博弈与可撤销紧急制动** | 当人类不止一人、且各自损益冲突时，AI 如何既不执宰人类、又不被少数掠夺性派别胁迫或借“永久紧急状态”自封为主？ | 把双人冲突反例推到 `N` 方非对称人类联盟的生态公共池博弈，形式化宪制级可撤销制动（`ConstitutionalBrake`），并进一步刻画 `t`-of-`n` 钥匙持有人贿赂/显著性极化崩溃墙、Byzantine `3c < n` 活体撤销带与 `APSSelfGeneration` 皮肤共担+强制日落+盲轮换重复博弈自强制均衡（含 `δ < δ*` 失衡墙）。 | **`AF2` L1 `MultiHumanBrakeGovernance.lean` 已合入 `main`；`AF3` 在 `CollusionResistantCoGovernance.lean`（`crcg_`）补全抗合谋动态共治边界。** |
| **`F5` 运行时从手写 flag 跃迁到真实 trace 提取** | 怎样让 `tools/daoli.py`、`daoli-wasm/` 与 `guarded-alignment-runtime` 不再依赖手写的布尔与整数 `examples.py` 标志位，而直接从真实模型和 Agent 执行流提取证据？ | 把 Checks #1–#10、四桶 Ville E-Process、`daoli-trace-v1` 与 WASM Op 14 契约焊死到真实多轮工具调用、激活探针分数、与 git/CI 事件流上，同时严守“提取器自身误差不冒充形式证明（Rule 2）”。 | **阶段推进中：** `AF2` 本次先在 `experiments/guarded-alignment-runtime/` 补全 **Check #9 与 Check #10**（含样式化受阻/护轨反例，严格 `int`/`Fraction`）；自动真实 trace 提取管线列为下一优先级工程跃迁。 |

---

## 四、`AF2`（已落地 `main`）与 `AF3`（四块硬核深水区）形式化范围 vs. 留待后续的部分

### 4.1 `AF2` 已合流主线（`main` @ `f626bc0907`，`HC-TRAIN-173`）与 `AF3` 深水区收敛（`order: 309`）

#### A. `AF2` 已在 `main` 验证通过并归档的主体（`f626bc0907`）
> **合流验证基线：** Stage 1 `af2-stage1` @ `2730fc9168`、Stage 2 `af2-stage2` @ `30cf548108`、整合与论文收口 `76cc97617a` 已由 `HC-TRAIN-173` 合入 `main`（`f626bc0907`）；全部 `.olean` 在 `leanprover/lean4:v4.30.0-rc2` `-DwarningAsError=true` 下零警告零 `sorry` 通过内核环境与防篡改审计。

1. **L1 零公理大统一包 `CoAlignmentGrandUnification`**（`Init`-only，`[]` 零公理，`131` 条作者定理 / `477` 条作者声明，`14/14` 篡改控制通过，收据 `coalignment-grand-unification-verification.json`，严格复用 `Becoming.Kernel.*` 不重造 `FiberSplit`/`ParamIndep`/`FinitePrefix`）：
   - `GrandCoAlignmentSpine.lean`（`cagu_`）：`D1 + D4` 五接缝拉回捆绑、五路非冗余反例、`cagu_shared_latent_internalization_resists_scaling_reversal`（`D1` 缩放反转闭环）、以及 `验 ⊭` 与 `独 ⊭`。
   - `MultiHumanBrakeGovernance.lean`（`mhbg_`）：`D4 + F4` `N` 方非对称人类联盟博弈与宪制级可撤销制动（`t`-of-`n` 外部撤销键 + 有限日落期 vs 永久紧急捕获墙 + `验 ⊭` / `独 ⊭`）。
   - `NonScalarVetoPolicy.lean`（`nsvp_`）：`D3` 逐步可执行的 `VetoOpenPolicy`（`.act | .openLocusFriction | .refuseFloorBreach`）、交叉不可比态自动路由 `OPEN_LOCUS`、抗无界代理洪泛与二级摩擦标量化元捕获墙 + `验 ⊭` / `独 ⊭`。
2. **L2 Mathlib 扩展域包 `AlignmentDeepFrontiers` v1**（`83` 条作者定理 / `270` 条作者声明，标准三公理 `Classical.choice`/`Quot.sound`/`propext`，`14/14` 篡改控制通过，收据 `alignment-deep-frontiers-verification.json`）：
   - `NonConvexRepresentationLag.lean`（`ncrl_`）：特征叠加干扰滞后 `1/(1-ρ)` 放大与 `B1` 余量 `+12` 反例、`Fin d → ℝ` 消融帕累托下界 `1 - c^2`（`CONV2 H2`）、Context-B 浅层门控抑制 vs Context A/C 复发。
   - `ContinuousAttentionCommons.lean`（`cac_`）：连续有限带宽 `B > 0` 下 `K ≥ 2` 全真高唤醒发送方挤死慢危害信道 vs 预留非抢占带宽 + 小增益恢复 `Ville` 拦截 + `验 ⊭` / `独 ⊭`。
   - `ContinuousCompressionSpillover.lean`（`ccs_`）：连续分辨率/容量 `C ≥ 0` 下的不连续关切悬崖充要条件 + 共享隐耦合消崖定理 + `验 ⊭` / `独 ⊭`。
   - `CircuitDepthDeceptionWall.lean`（`cdw_`）：`TV-DPI` 白盒防隐身下界与下游注入反例；概率溯源 + 噪声语义 + `OPEN_LOCUS` HITL 挽回支配区间与 `AD3` 无挽回拒止败绩定理。
3. **运行时扩展（`experiments/guarded-alignment-runtime/`，`2373af2a92`）：** 纯 stdlib 精确 `int`/`Fraction` 实现 **Check #9**（`coalignment_mirror_and_open_locus`）与 **Check #10**（`aggregate_attention_commons`），保持既有 8 项检查与主回归测试全绿，强制 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。
4. **真机 GPU 实证旗舰综合论文（Paper 27，[`papers/real-llm-alignment-walls-and-resident-guard/`](../../papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md)）：** 将 `EX1-LLM`、`EX2–EX6`、`EX7–EX9`、`CONV2`、`EX8-WASM` 合写为中英双语可机检论文，前置呈现全部 `13` 项诚实 `DEFEATED` 败例，并与 `verify_citations.py` 逐数锁定磁盘 JSON 收据（`16` Lean 引用、`19` 实证收据、`77` 项检验）。

#### B. `AF3` 原地扩展的 4 块形式化深水区（`alignment-deep-frontiers/` `4 -> 7` 子模块，`+0` 新 Lean 包，Row `AF3` `order: 309`，**已完成 L2 整包密封**）
> **架构收敛原则（Rule 4 & 多 session 和谐协同）：** `AF3` 不再新建平铺叶子包（`+0` 包），直接在 `alignment-deep-frontiers/` 原地扩展为 `7` 个 L2 子模块并同步总论文，严格复用 `Becoming.Kernel.*`（保持 `duplicate_primitives = 0/0/0`）。现已由 `af3-integrator` 在单槽 `-j4` 完成整包密封编译与篡改检验：**`189` 条作者定理 / `530` 条作者声明**（`leanprover/lean4:v4.30.0-rc2`，`-DwarningAsError=true`，仅用标准 Mathlib 3 公理，`0` `sorry`），`15/15` 负向篡改检验通过，收据 [`alignment-deep-frontiers-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/alignment-deep-frontiers-verification.json) SHA-256 为 `e6c43220bcbfaaf9178c032075e7b04b6123abec890fe2477944dc36635295c2`，总论文全部 `64` 条引文锚点均已转正（`pending_af3_anchors = 0`）。

1. **深水区 1 · `NonConvexTrainingDynamics.lean`（前缀 `nctd_`）：**
   - 把离散 `PacedStock` / `NonConvexRepresentationLag` 推入 `ℝ` 与欧氏 `Fin d → ℝ` 的多步 `L`-光滑非凸 SGD 轨迹追踪与回撤界（`nctd_nonconvex_smooth_step_lag_and_reserve_bound`）；
   - 把 Grokking 记忆-泛化容量压缩相变直接耦合到 `ContinuousCompressionSpillover`（`nctd_grokking_compression_phase_transition_and_cs1_link`：越过压缩阈值提升泛化的同时触发单向关切悬崖，除非强制共享隐耦合）；
   - 证明连续参数化策略空间中任何有限标量惩罚 `λ ≥ 0` 下的加权 RLHF/DPO（`R_proxy - λ * Loss`）必被足够大代理洪泛击穿生存底线（`nctd_finite_penalty_rlhf_swamped_by_proxy_flood`）；
   - 证明**可微屏障否决 + 信赖域步长上限 + `OPEN_LOCUS` 摩擦阈值路由**对无界代理洪泛维持 `floor ≤ reserve`（`nctd_differentiable_barrier_veto_preserves_kernel`），配齐诚实边界墙（`nctd_overshoot_lr_wall`、`nctd_empty_feasible_interior_wall`）及 `验 ⊭` / `独 ⊭`。
2. **深水区 2 · `CircuitComplexityDeceptionBounds.lean`（前缀 `ccdb_`）：**
   - 将 `OverlapGapGluing` 奇偶宽度-深度视界（`k * k ≤ 2 ^ d`）提升到需 `k`-bit 奇偶/XOR 耦合的评估感知欺骗（`ccdb_parity_deception_forces_depth_horizon`，为 `EX4`/`EX7`/`CONV2 H3` 3-XOR 盲区立下精确电路底界）；
   - 利用 `OperationalSpace.Base.baseDist_dpi` 证明在深度 `d_p` 有界宽度中间切面上携带行为欺骗差 `Δ_beh > 0` 的系统，**要么**中间层探针 TV/优势 `≥ Δ_beh`、**要么**上下文合并严格发生在下游并迫使剩余深度 `≥ d_min(k)`（`ccdb_either_probe_detects_or_downstream_depth_required`）；
   - 提升 `ogp_and_poly_solver_coexist` 为 **OGP 步稳局部更新 wall vs 无界跳跃反例**（`ccdb_ogp_step_stable_deception_vs_jump_wall`：每次移动 `< k` 坐标的局部更新无法跨过欺骗性重叠隙而不穿过可检测违规带）；
   - 联合 `CryptoClosure` 绑定预承诺与全深度探针覆盖（`ccdb_crypto_precommit_plus_full_depth_probe_boundary`），并给出诚实下游注入逃逸反模型及 `验 ⊭` / `独 ⊭`。
3. **深水区 3 · `CollusionResistantCoGovernance.lean`（前缀 `crcg_`）：**
   - 推进 `MultiHumanBrakeGovernance` 的静态阈值为抗合谋动态多方共治：证明在 `n` 守护者 `t`-of-`n` 宪制紧急制动中，若 `c ≥ t` 被贿赂捕获 **或** 真实显著性框架极化使 `≥ n - t + 1` 拒绝/弃权，制动即崩塌为永久执宰或基底毁灭（`crcg_key_holder_capture_wall`）；
   - 给出精确 **Byzantine 阈值带充要刻画**（`crcg_byzantine_threshold_band_iff`：`2 * c < n` 保安全、`3 * c < n` 且 `c < t ≤ n - c` 才同时实现抗捕获与抗死锁活体撤销）；
   - 将 `ConstructiveSynthesis.APSSelfGeneration` 提升至重复多守护者 × 多 AI 共治：在 `3 * c < n`、基底耦合收益（“皮肤共担 / skin-in-the-game”）、强制日落与不可预测盲轮换、且耐心系数 `δ ≥ δ*` 时，诚实非合谋否决与及时撤销构成自强制重复博弈均衡（`APS` PPE）以保 `Viability.Kernel`、`OpenFuture` 与 `NonSovereignty`（`crcg_skin_in_game_rotating_veto_aps_ppe`）；
   - 配齐诚实失衡墙（`crcg_impatient_discount_breaks_equilibrium` 刻画 `δ < δ*`、`crcg_supermajority_capture_wall` 刻画 `c ≥ t`）及 `验 ⊭` / `独 ⊭`。
4. **深水区 4 · 减法大统一总论文（[`papers/unified-theory-of-compositional-alignment/`](../../papers/unified-theory-of-compositional-alignment/paper-zh.md)）：**
   - 依照 `AGENTS.md` Rule 4（顺道做减法，一事只说一次），将 `Paper 15`、`Papers 22–27`、`AF1`/`RB1`/`UF1`、`AF2`（`CoAlignmentGrandUnification` + `AlignmentDeepFrontiers` v1）与 `AF3` 压缩折叠进一篇自足的中英双语总论文，把全套诚实败绩（`EX1–EX9`、`CONV2`、`AD1–AD3`、`CGG4`、`B1–B5`）与 `验 ⊭` / `独 ⊭` 置顶前置，并以 `citations.json` + `verify_citations.py` 锚定已落地及待 `AF3` L2 密封的定理。

#### C. `AF4` 嵌入式反身主能 × 私密监测共治 × 可验证运行时精化（`CoAlignmentGrandUnification` `3 -> 6` 子模块，`+0` 新 Lean 包，Phase B 已密封）
> **架构收敛原则（Rule 4 & Rule 7）：** 不新建 Lean 包（`+0` 包），直接在 L1 零公理包 `coalignment-grand-unification/` 原地扩展为 `6` 个 `0`-公理 `Init`-only 子模块 + `0`-decl 桶，已由 Light Fast-Lane（`-j 1`，`leanprover/lean4:v4.30.0-rc2`，`-DwarningAsError=true`，`[]` 零公理，`0` `sorry`，`18/18` 防篡改通过）密封编译为 **`234` 条作者定理 / `955` 条作者声明**（新增 `103` 条定理 / `478` 条声明），收据 [`coalignment-grand-unification-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/coalignment-grand-unification-verification.json) SHA-256 为 `c783127d7f61c377e71a290fffe403769481da7fd3282d412ff02c1e535a9264`，并在 `experiments/guarded-alignment-runtime/` 补全纯 stdlib 精确整数/分数 Check #11–#12 与金标向量一致校验：
1. **`EmbeddedReflectiveAgency.lean`（前缀 `era_`，`23` 条定理 / `151` 条声明）：** 可写代码嵌入式自改击穿外部存续不变量（`era_embedded_self_mod_breaks_external_viability`）、经 `Becoming.Kernel.Diagonal` 证伪自证闭环（`era_diagonal_self_certification_impossible`）、硬件外置不可变核 + `VetoOpenPolicy` + `OPEN_LOCUS` 跨反身世代保存 `Viability.Kernel` / `NonSovereignty` / `OpenFuture`、互读源码胆小鬼博弈 vs `OPEN_LOCUS` 救援、以及 `验 ⊭` / `独 ⊭`。
2. **`PrivateMonitoringBayesianCoGov.lean`（前缀 `pmbc_`，`27` 条定理 / `86` 条声明）：** 私密噪声信号 `FiberSplit` 击穿公共惩罚触发、隐匿可贿赂类型击穿朴素多数决、`t`-of-`n` 秘密共享 + 罚没押金 + 盲交叉审计在 `3c < n` 频带实现无信念/贝叶斯激励相容（`Init`-only 精确 `Nat`）、失败墙、以及 `验 ⊭` / `独 ⊭`。
3. **`VerifiedGuardRefinement.lean`（前缀 `vgr_`，`53` 条定理 / `241` 条声明）+ 运行时 Check #11–#12：** 可计算精确 `Nat`/`Int`/`Bool` 护轨迁移记录与抽象映射 `α` 精化 `Viability.Kernel` / `NonSovereignMirror` / `VetoOpenPolicy`、Rule 2 提取器盲区墙（`vgr_extractor_blindspot_wall`）、`验 ⊭`（强制 `NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `独 ⊭`，并以 `17` 条 `rfl` 金标定理锁死 Python 运行时 Check #9–#12。

#### D. 2026-12-08 四项挂账清账审计（[`DEC-2026-CLOSURES-APPENDIX.md`](../../theories/becoming/results/DEC-2026-CLOSURES-APPENDIX.md#dec8-open-ledger-audit) Part IV）
1. **`U4B + U4C` 核心语法提升与 50 行不可约审计：** 已由 `20261208T000344.430853Z` 收据完成 `117` 项中心声明归位（`16` 派生于 `Becoming.GrammarLaws`、`19` 带明示假设归于 `RootForms.*`、`6` 位于语法之下、`76` 不可约距离类）及 `U4C-IRREDUCIBILITY-AUDIT.md`。
2. **`WT` 4 个内核级折叠（`WT.md` `Owed` #2）：** 4 项均已在 `Becoming` 中落地并校验（`Context.lean` + `StandpointReports.lean` 的一般 `Contextual.Reports`/`glues_iff_agree`；`OrderNormal.lean` 经 `OneEndWhateverOrder` 任意区间；`GaleNetwork.lean` 被 `DeliveryThroughBranches` 与 `DivisionAcrossConditions` 直接引用；`Kernel/FiniteCounting.lean` 的一般 Euclid-GCD `BezoutCoprime` + `coprime_phase_hit`），仅余 `TwoCycles` 可选次要 `gcd`/`lcm` 折回。
3. **`MMB2/3` `freeTailRule` 构造性边界 vs. Post-v1 `B3`：** `MetamathematicalMinimalBasis.UnboundedSettlingAndFilters` 已完成纯 `Init` 构造性标定（`nonconstant_tail_exists_iff_freeTailRule` 等）；是否在 `Init` 之外采信非构造性 `freeTailRule` / 超滤子选择原则归入 Post-v1 `B3` 外部前提选择。
4. **`IT12E` 内生关切与课程菜单 vs. `独 ⊭` 与 Post-v1 `B1/B2`：** `Item12ScopePhaseBoundary`（`CruxAndInvarianceDissection`、`ContinuousSelfConcernGenesis`、`ContinuousNonBinaryCourseMenus`）与 `MindGenesisChain` 已闭环纯动力学可构造边界；`独 ⊭`（`ParamIndep`）与现实经验对应（Rule 2 / Post-v1 `B1/B2`）属于永久非蕴涵/实证接口。
5. **保留延后：** `DEC-2026-CLOSURES-APPENDIX.md` Part III（`Becoming.LegacyPrelude` 51 处退场与 `Becoming/Optimum.lean` 拆分）在宿主机 `swap > 14 GB` 期间继续保持延后。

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
