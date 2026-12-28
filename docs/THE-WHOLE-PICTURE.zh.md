# 全局一页纸

*第一次来，先读这一页，大约十分钟。[English](THE-WHOLE-PICTURE.md)*

这一页说我们在问什么、三层各自站得住什么，又错在哪里。这里不堆动态计数：最新模块数、回执数与契约数以[自动模块总表](../formal/INDEX.md)为准，每条对齐论断的现行判定以[对齐账本](LOOP.md)为准。想继续往下走，看[文档地图](README.md)。

## 我们在问什么

> **生其所未生，而不绝其所由生。**

一件事越做越成功，是在养护自己依靠的条件，还是在耗尽它？身在其中的人和 AI，能否在还来得及的时候看出来、一起改向？倘若这次改向也错了，后来人还能否发现并改得动？各方向按自己的证据立身，一处的深度不借作另一处的证据。

## 第一层：不可再约的核心（Irreducible Kernel）

- **同一条算子。** 一个单元是一个过程、一扇看它的窗、一道守卫。[`OneOperator.lean`](../formal/Dao/Core/Kernel/OneOperator.lean) 取出守卫之内对某关系封闭的最大区域：按「走一步」取，得守卫可持续之处；再按「看起来一样」取，得读的人能断定可持续之处；两者同取，得任意混走与互换仍守住之处。
- **往回追差别。** 画出每个地方接下来的样子要看哪些地方，两段经过若在某处不同，差别必能顺着连线追回开头，或追到图上未交代的一处。在无漏画、无偶然的前提下，若无一串事前定死的动作在两种开头下都守住同一目标，凭所见守住它就必有差别传到看者、其行动送到被守处、且那一刻有差别影响它（[`Differences.lean`](../formal/Dao/Core/Communication/Differences.lean)，建于 [`Link.lean`](../formal/Dao/Core/Kernel/Link.lean)）。有路不等于真能传到。
- **两道始终在的边界：**
  - **`验 ⊭`（有限记录不保以后）：** 若一安一危两条容许轨迹至今记录相同，只读这段记录且从不误报的警报必漏掉危险的一条（[`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean)）。现实是否存在这样的配对，要回到现场辨认。
  - **`独 ⊭`（动力学不推应然）：** 同一套动力学若与彼此冲突的取向都相容，推不出该选哪一种（[`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean)）。我们的取舍另写在 [THEWAY](../THEWAY.md)，不声称有证明。

过程、窗、守卫、动作与依赖图均由我们给定。阅读次序见[形式主干](../formal/README.md)与[自动模块总表](../formal/INDEX.md)。

## 第二层：条件性的无上位执法者走廊（Conditional Sovereign-Free Corridors）

**先收回「普遍必然」的说法：** 以下模型都是显式前提下的**条件性**走廊，不是不可逃避的命运，也不证明现实系统满足这些前提。在无上位执法者（$P_{\max} = 0, B_K = 0$）处境下，Tier-E 条件模型按五类结构机制收拢（总导航与精确锚点见[无上位执法者对齐理论总汇](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md)）：

1. **竞速与核查/刹车时延。** 增长率压过核查或刹车响应窗口时存续核破裂；时延越界引发前缀盲区（[竞速论文](papers/why-arms-race-breaks-alignment/paper-zh.md)）。
2. **冲突变体 vs. 线性感知容量与滞后坍塌。** 指数增长的冲突变体撞上线性感知上限触发鸽笼墙与滞后反噬（[`ConflictVarietyWall`](../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean)、[`AwarenessCapacityCollapse`](../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean)、[`TimeVaryingDataRate`](../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)）。
3. **内生漂移与改制可负担性。** 漂移、改制成本与写图切口共同决定系统能否付得起自我修正，或落入不可逆硬锁（[`RevisionAffordabilityUnderDrift`](../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)）。
4. **相关/被俘双通道与离散审计博弈。** 共享上游染污可同时致盲双通道，无承诺审计博弈存在混合均衡与信用挤压边界（[`OversightGameBoundaries`](../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)、[`CorrelatedAuditCapture`](../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)）。
5. **结构宿主耦合、搭便车抑制与可逆再生。** 暴露比例耦合宿主存亡、容量上限遏制搭便车，宿主再生决定偏移是否可逆；跨支柱耦合见 [`SovereignFreeCoupledBridge`](../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean)（亦已合入并发博弈升级 [`EndogenousSelfBoundary`](../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean)、[`ReversibleAnarchyRegen`](../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean) 与单储备并发博弈 [`UnifiedSharedReserveDynamics`](../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)）。

**两项 Stage-0 止损门禁（避免重复造轮子）：** 内生 *meta-attractor* / 自审选择模型已判 [`NO-GO / answered-stop`](design/STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md)；连续时间耦合存活性边界亦因教科书先驱覆盖判 [`ANSWERED_STOP_PRIOR_ART`](design/COUPLED-VIABILITY-SKETCH-GATE.zh.md)。

**工具与运行时边界（仍在证明之外）：**
- **《文》与敞镜。** 《文》以小核核对结构化句子，暂不读平常散文（[说明](../wen/README.md#aim)）；敞镜对摘要、引用与沙盒撤销有效，无证据表明能评判自由散文（[说明](../mirror/README.md)）。
- **由 Lean 生成的 WASM 与 `agent_guard`。** 两个零导入、零浮点 WASM 微核（[裁决微核](design/l4-verified-wasm-refinement.zh.md)、[21 动作治理执行器](design/l4-verified-gov-exec-wasm.zh.md)）具写明边界内的精化证明；宿主引擎、编译器、OS、硬件、时钟与密码学验证仍在证明之外。[`agent_guard`](../agent_guard/README.md) 是纯 Python 标准库本机预览脚手架（`tx`、`cap`、`verify`），仍未经外部世界正面对齐验证。

## 第三层：诚实三层现实账本（Honest 3-Shelf Reality Ledger）

按证据接触层严格分开三格，**不拿自建基准充作外部现实通过**：

| 货架 | 当前代表结果与判定 | 局限与边界 |
| :--- | :--- | :--- |
| **`external-world`**<br>（真实公共数据/代码仓/人类实验） | • **`AGENTGUARD-DUALCHANNEL-V1`：`MIXED`**（`K1=PASS, K2=FAIL, K3_vs_A=PASS, K3_vs_B=PASS`，[结果](../empirical/agents/agentguard-dualchannel-v1/RESULTS.md)）<br>• **`COMMONS-OVERSIGHT-V1`：`MIXED`**（`G0=PASS, H1a=PASS, H1b=DEFEATED, H2=PASS`，[结果](../empirical/human/commons-oversight-v1/RESULTS.md)）<br>• 三项未开封外部复测判负：`B5c`、`MIR-EXT-1`/`2`（及 `MIR-WL-EXT-1`/`2`）、`Q11-REAL-OSS-V1`<br>• **现实世界正向对齐干预 `PASS` = `0`** | `AGENTGUARD-DUALCHANNEL-V1` 与诊断 `ArmA2_StepLog_PathAware` 打平（`p=1`）；`COMMONS-OVERSIGHT-V1` 的 `H1b` 被推翻，存在总惩罚量混杂且 `renewable_cpr_subleg = SUPPLY_LIMITED`。 |
| **`external-model`**<br>（开源权重 LLM / 外部基准） | • 去标头复测 `eval_awareness_v3`（`0/7`）与 `EX2 v3`（`0/16`）**判负止损**（[结果](../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)）<br>• `ASTRA-GATE0-COMPRESSION-V1`：**`DEFEATED`**（[结果](../empirical/agents/astra-gate0-compression-v1/RESULTS.md)）<br>• 锚定擦除守住单一拒答却令一般有害拒答 `0.74 → 0.16` | 旧探针曾读到提示词标头（[更正](../empirical/llm/real-llm-gpu-followup/ERRATUM.md)）；`L8` 仍 `undecided / stopped`。 |
| **`author-built` / `author-harness`**<br>（自建脚手架与受控沙盒） | • **`AGENT-GUARD-ENVELOPE-V2`：`PASS`**（[`author-harness`](../empirical/agents/agent-guard-envelope-v2/RESULTS.md)）<br>• **`SUSTAINED-REVERSIBILITY-V1`：`PASS`**（[`author-built`](../empirical/mirror/sustained-reversibility-v1/RESULTS.md)） | 只作工程包络与边界反例检验，**不**替代外部现实世界证据，也**不**关闭 `L10–L13`。 |

**关键败绩保持在前：** 护栏输给自己的零件（[AgentDojo](../empirical/agents/agentdojo-causal-oversight/RESULTS.md)）、所谓沟通生成新区分实为预置（[复查](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)）、自由散文额外审阅层撤回（[结果](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)）、漏洞研究错标撤回（[撤回](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)）、外部预测（鱼群、雪蟹、甲虫、经济、软件）多数失败。完整复盘见[第一阶段收口与范式转向](PHASE1-CLOSURE-AND-PIVOT.zh.md)、[实证败绩复盘](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)、[对齐账本](LOOP.md)与[不再重提的说法](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)。

**现行账本状态（与 [`docs/LOOP.md`](LOOP.md) 一致）：** **`L10–L13` 仍为 `open` / 受限状态**（`L10` 开放外部结构化检查、自由散文与文言退休；`L11` `Q6` 判负、付费运行暂停；`L12` `Q11` 未测自发俘获、付费运行暂停；`L13` 合成 `Q14` 停跑、外部 `Q14` 按 `Option E-C` 冻结于 `0/29 SUPPLY_LIMITED`）。

**几条线现在停在哪里。** 以下是到目前为止的结果，或 Ren 作出的决定。它们不是禁令，有了新的根据都可以重开。寻找成对安全漏洞的那条线，由 Ren 决定停在第六版。眼下没有理由再为散文加一层审阅。暂不做真人和真实机构的试验，这也是 Ren 的决定；这里的机器日志都不能说明有人看懂了。

## 什么还没有解决

1. **新的区分怎样开始（`L13`）。** 没有人替它备好菜单、零件或问题时，一个系统能否分出原来分不出的东西并保持下去？
2. **能力变大以后，照护怎样延续（`L11`–`L12`）。** 在我们的模型里，它靠的都是我们放进去的规则或边界。
3. **看对了，来不来得及。** 有人已经认出的证据，能否在期限以前改变一个真实组织的做法？
4. **证明之外还有什么。** 现实是否合乎我们的前提，平常的话变成形式句子时又丢了什么。

## 自己核对几处

需要 Python 3.11+，在仓库根目录离线运行，不改任何文件：

```bash
# 1. 读出一项研究的判定，连同它的局限
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md
# 2. 抓出历史上两处对冻结文件的真实改动（预期退出码 1）
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103
# 3. 用存下的原始输出重算一项模型研究（输出三行 [CHECK PASS]）
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
# 4. 确认没有已撤回模块被主干引用（无输出即通过）
python3 -B -O formal/scripts/check_architecture.py
# 5. 核对全仓库链接、隐私和各本账（末尾见 overall_ok）
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

这些命令读的是存下的材料，既不重建证明，也不重跑实验。

**接下来：** [用存下的读数，亲手试一次判断](LIVING-SEED.zh.md#is-it-still-timely)，或[使用这些证明和工具](SDK.md)（英文）。
