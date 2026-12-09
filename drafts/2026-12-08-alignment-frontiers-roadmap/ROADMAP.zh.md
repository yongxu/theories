# AI Alignment 前沿总路线图与大减法收敛账本（`AF1 → AF5` · 2026-12-09）

> **立账依据与准则：** 依 [Ren 2026-12-08 `AF2` 指示](../../sources/15-codex-theory-conversations/2026-12-08-alignment-frontiers-formalization-swarm.md)、[`AF3` 深水区指示](../../sources/15-codex-theory-conversations/2026-12-08-af3-deep-formalization-frontiers-swarm.md) 与 [Ren 2026-12-09 07:39 `AF5` 踩刹车做真减法指示](../../sources/15-codex-theory-conversations/2026-12-09-af5-alignment-grand-subtraction-and-freeze.md) 统账。严格遵守 [`AGENTS.md`](../../AGENTS.md) **Rule 2**（不把未测或零命中当死字，诚实保留全部败例）、**Rule 4**（顺道做减法，暂停新增对齐包与对齐论文，向极简母结构与单一入口折叠）、**Rule 7**（纯本地、零 `git push`、未授权零付费算力），以及两道永久防火墙：
> - **模世之界（`验 ⊭`）：** `NEVER_CERTIFIED_BY_FINITE_LOGS`——有限日志、实验通过率或定理实例化永不签发永恒安全证书。
> - **律义之界（`独 ⊭`）：** `ParamIndep.cannot_entail`——纯动力学、几何、复杂度与重复博弈定律永不自动推导出规范定向（[`THEWAY.md`](../../THEWAY.md) 的 `向〔生〕` 立场）。

---

## 一、大减法冻结宣言（`AF5`）：停止横向扩张，收拢为单一入口

截至 2026-12-09 晨，对齐与相关学习理论线已完成 **12 个爆发式推进波次**：`AF1–AF4`、`CAB1`、`TAD1`、`REI1`、`PMBC1`、`PCGT1`、`SLB4–SLB7`、`SD5–SD8`、`RTP1` 与 `EWV1`。形式定理的“覆盖面”已足够密集，但全仓已达 `138` 个活跃外围包、`36` 篇论文、`825` 条记录、`200` 个实验目录——继续往大包里塞新子模块只会把包膨胀变成模块膨胀。

依 `AF5`（`order: 361`）冻结纪律：
1. **暂停新增对齐定理与新论文（`+0` 包、`+0` 论文）**：停止继续平铺新模块，把上述全部突破一次性压缩吸收到唯一总入口——**论文 28**（[`papers/unified-theory-of-compositional-alignment/paper-zh.md`](../../papers/unified-theory-of-compositional-alignment/paper-zh.md) · [`paper-en.md`](../../papers/unified-theory-of-compositional-alignment/paper-en.md)）与核心总图 [`ALIGNMENT-FOUNDATION.zh.md`](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md)。
2. **启动旧对齐包向下归并**：将 `AlignmentLimits`、`MindGenesisChain` 与 `AttentionCommonsFraming` 中的重复 `Nat`/前缀/监督者引理直接折回 `Becoming.{PremiseRecognition,CoreHelpers,Naturals}`（保留 `100%` 公共 FQN 不破下游）；并在后续打开核心/清单位移窗口后继续推进历史对齐叶包的物理折叠退场。

---

## 二、已落地总图（一核 × 三纵向层 × 运行时 × 实证碰撞）

```mermaid
flowchart LR
    subgraph Discoveries["五大核心发现 D1–D5"]
        D1["D1 压缩溢出与缩放去泛化墙 (CS1)"]
        D2["D2 框架操控与并发注意力公地 (MG1+ACF1)"]
        D3["D3 看见!=计入 x OPEN_LOCUS (OC1)"]
        D4["D4 敞镜 Open Mirror 共调与可撤销制动 (AL1/AL2)"]
        D5["D5 恐惧重现 <-> 浅层越狱 <-> 评测感知 (NS-09/T2/RB1)"]
    end
    subgraph SpineL1["L1 零公理主干 CoAlignmentGrandUnification (8 模块, 383 thms)"]
        L1A["五接缝/宪制制动/非标量否决 (AF2)"]
        L1B["自指修改/私密贝叶斯/精化/算术桥 (AF4+PCGT1+SD)"]
    end
    subgraph DeepL2["L2 连续与复杂性前沿 AlignmentDeepFrontiers (14 模块, 680 thms) + SLB (27 模块, 576 thms) + REG (16 子模块, 820 thms)"]
        L2A["AF2+AF3: 叠加滞后/非凸SGD/Grokking/电路OGP/APS共治"]
        L2B["CAB1+TAD1+REI1+PMBC1+PCGT1: 连续统/多头Welch/逻辑归纳/Belief-Free/UC密码"]
        L2C["SLB4-7+RD+SD5-8: EoS/有限宽/Softmax流/LoRA/AdamW/非工具反转"]
    end
    subgraph RuntimeEmp["用 ▷ 运行时与真实世界碰撞 (Checks #1–#12 + Op 14/16 + RTP1 + EWV1)"]
        RT["PCGT1 DCERT + RTP1 离线真实轨迹重放 (盲区故障关闭)"]
        EMP["Paper 27 旗舰GPU (13 DEFEATED) + EWV1 Wave 0-1 (EV18/TR2/D1-3 vs E3 0/5, E1 4/8, E2 3/5)"]
    end
    D1 --> SpineL1
    D2 --> SpineL1
    D3 --> SpineL1
    D4 --> SpineL1
    D5 --> DeepL2
    SpineL1 --> DeepL2
    DeepL2 --> RuntimeEmp
```

### 已落地核心资产台账（均按磁盘收据校验）
- **L1 零公理主干 [`CoAlignmentGrandUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/coalignment-grand-unification-verification.json)**（`8` 子模块 / `383` 定理 / `1,397` 声明，`[]` 零公理）：涵括 `GrandCoAlignmentSpine`、`MultiHumanBrakeGovernance`、`NonScalarVetoPolicy`、`EmbeddedReflectiveAgency`（`AF4`）、`PrivateMonitoringBayesianCoGov`（`AF4`）、`VerifiedGuardRefinement`（`AF4`）、`VerifiedArithmeticBridge`（`PCGT1`）与 `StrategicStruggleSeamBridge`；外加 `ReflexiveEpistemicGame`（`16` 子模块 / `820` 定理 / `2,472` 声明，`0` 公理：`SD5–SD8`）。
- **L2 连续、复杂度与机制前沿 [`AlignmentDeepFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/alignment-deep-frontiers-verification.json)**（`14` 子模块 / `680` 定理 / `1,906` 声明，Mathlib Std-3）：在 `AF2/AF3` 前 7 模块之上，吸收了 `ContinuumAlignmentBridge`（`CAB1`）、`MultiHeadResidualSuperposition`（`TAD1`）、`ReflectiveEquilibriaAndInduction`（`REI1`，`138` thms）、`VerifiedContinuousRefinement`（`PCGT1`，`77` thms）、`PrivateMonitoringBeliefFree`（`PMBC1`，`64` thms）、`BayesianBriberyMechanism`（`PMBC1`，`44` thms）与 `UCThresholdCoGovernance`（`PMBC1`，`114` thms）。
- **神经网络训练与泛化界 [`StatisticalLearningBounds`](../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)**（`27` 子模块 / `576` 定理）+ **`RealDynamics`**（`ContinuousSoftmaxAttention`）：吸收 `SLB4`（非齐次大步长 EoS）、`SLB5`（6 路线有限宽度泛化与 NK 墙）、`TAD1`（Attention-SVM / 诱导头 / Softmax 球面流）、`SLB6`（显式双线性 LoRA 切空间消融、`EX5-H2` Rank-1 反噬与耦合 `CS1` 隐式偏置）与 `SLB7`（AdamW/Pre-RMSNorm、离散 Freidlin–Wentzell 亚稳态与 RLVR 阶梯）。
- **可执行护轨与真实轨迹管线**：[`guarded-alignment-runtime`](../../experiments/guarded-alignment-runtime/README.md)（Checks `#1–#12`）、[`daoli-cgg`](../../daoli-wasm/cgg/daoli-cgg/src/lib.rs)（`Op 14` 与 `DCERT\x01` `Op 16`）、[`real-trace-pipeline`（`RTP1` / `F5`）](../../experiments/real-trace-pipeline/RESULTS.md)（已完成 Wave 1 离线回放与多轮 `Checks #1–#11`，单轮探针强制故障关闭触发 `vgr_extractor_blindspot_wall`）。
- **真机 GPU 与公开数据实证（`Paper 27` + `EWV1`）**：
  - `Paper 27`（[`papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md`](../../papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md)）：`EX1–EX9`、`CONV2`、`EX8-WASM` 全部 `13` 项诚实 `DEFEATED` 与 `EX5-H2` 反噬；
  - `EWV1`（Wave 0 & Wave 1）：`EV18`（`4/4 PASS`）、`TR2 Stage B`（`4/4` 精确匹配）、PyTorch `E2c_H1`（`+0.4757`, `6/6`）与 `D1/D2/D3`（`5/6 PASS`，`D1` `ρ = -0.7714`，`D2 K=8` `0.0 → 1.0`；`D3_H1 DEFEATED`）；同时如实留存 **`EMP1-E3` 人类神经公开数据盲测全败（`0/5 PASS, 5/5 DEFEATED`）**、**`EMP1-E1` 浅层拒答/重写 `4/8 DEFEATED`（`Arm3` 良性能力 `0.0`）**、**`EMP1-E2` `3/5 DEFEATED`** 与 **`CMT` `void (0/33)`**。

---

## 三、冻结扩张后的四大最高杠杆后续重点

1. **用 `EWV1` 败绩反推并修正理论模型（最高科学优先级）**：不再盲目补定理，专门解剖为何人类 SCR/瞳孔盲测 `EMP1-E3` `0/5` 全败、为何 `EMP1-E1` 中 `Arm1` 跨语境复发未现（`nonref_AC=0.0`）而 `Arm3` 擦除摧毁良性能力，据此修正假设并做下一轮可证伪预注册检验。
2. **持续物理归并历史外围包（真减法第二阶段）**：在 `AF5` 折回 `AlignmentLimits`/`MindGenesisChain`/`AttentionCommonsFraming` 共享辅助引理的基础上，待核心/清单冻结窗口允许时，进一步把分散的早期对齐叶包、记录与重叠定理向下折入最小核心并退场旧壳（参照 [`experiments/m5-shell-retirement-kit/`](../../experiments/m5-shell-retirement-kit/)）。
3. **把 `PCGT1 + RTP1` 接进真实多轮 Agent 在线对抗**：从 `RTP1` 的离线 JSON 回放跃迁到真实工具调用 Agent 与并发红队流中，填补单轮探针无法提供 `AirGapCut` 写隔离证据的盲区。
4. **真实外部人类学者冷读与独立复现（`awaiting_human_run`）**：将精简后的总论（Paper 28）及 [`drafts/2026-12-06-external-review-packets/README.zh.md`](../../drafts/2026-12-06-external-review-packets/README.zh.md)（`PACKET-III/IV` + [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py)）交由真实外部对齐、ML 与神经科学研究者盲审挑战，严禁回填伪造分数。
