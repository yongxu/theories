# 原生《文》终定蓝图 V4：收敛判决、无反例规格与 `v0.1` 实证起手方案

> **V5 状态指针：** 本文经六轨独立复审（[`23a`](23a-v4-formal-math-audit.zh.md)–[`23d`](23d-v4-minimalist-pruning.zh.md)、[`24`](24-v4-review-claude-opus.zh.md)、[`25`](25-v4-review-astra.zh.md)）检出若干待收口 P0/P1 后，已最终收敛、剪枝并冻结于 **[`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md)**（V5 为最终纸面规范，含 `v0.1a` 可执行工作单与实验 D 统计功效门槛）。
> **日期：** 2026-12-17  
> **地位：** **Cycle-B 双轨独立终审（[`20-v3-redteam-audit.zh.md`](20-v3-redteam-audit.zh.md) 与 [`21-v3-review-astra.zh.md`](21-v3-review-astra.zh.md) Codex Astra High）全部落定后的收敛终定版（下称 V4）。** 自本文件起，停止在未运行 `v0.1` 代码的前提下继续叠加纯纸面概念或扩张元范畴；后续变更一律由 `v0.1` 实证与机器检验驱动。  
> **工作区基线声明：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`；文中凡涉及工作区（Working Tree）与 `HEAD` 差异之处（如 [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py) 键名、[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 与 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 现役行为），均显式标注快照来源，不混用两个快照。  
> **认识论分层标注：** 本文严格区分五类依据，绝不混标：  
> - **`[已证 · Init 零公理]`**：[`formal/Dao/`](../../../formal/Dao/) 内仅依赖 Lean `Init`、经 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 核验零附加公理（`#[]`）的源码定理；  
> - **`[已证 · Mathlib 标准公理]`**：经源码与 `Axioms.lean` 核实依赖 `[propext, Classical.choice, Quot.sound]` 的 Lean 定理（如 `RationalStochasticSlice`、`QuantumExactSlice`）；  
> - **`[实证/读码]`**：直接读取仓库源码、JSON 账本与冻结实验报告核实的行为与算术；  
> - **`[构造/规范]`**：V4 确定的架构与动力学工程规范（尚未全部机械证出）；  
> - **`[未封闭/外部假设]`**：显式留待 `v0.1` 代码检验或由人类/外部宿主承担的可信任边界。

---

## 一、收敛状态诚实判决（Fixed-Point Check：`v1 → v2 → v3 → v4`）

经过五波独立研究与两轮隔离对抗审阅（Cycle-A [`17a`](17a-v2-cut-and-phi-audit.zh.md)/[`17b`](17b-v2-dynamics-completeness.zh.md)/[`18`](18-v2-review-astra.zh.md) + Cycle-B [`20`](20-v3-redteam-audit.zh.md)/[`21`](21-v3-review-astra.zh.md)），本蓝图家族已到达**理论规格的清晰不动点**：**架构与语义主干已经稳定，剩余阻塞并非「还需要第 5 个元范畴或更复杂的哲学名词」，而是「V3 留下的规格/走查硬伤修补」与「必须交给可运行代码回答的实证问题」。**

### 1.1 `v1 → v2 → v3 → v4` 演化收敛曲线

```text
v1 (NATIVE-WEN-BLUEPRINT)
 └─ 收敛: FaceId/RootId/UseId, P0-4 方向, v0.1 先行
 └─ 破口: 3+1 混轴, WIR-1 TCB 绕过, Posit 双轨, BayTraj→FisheryParams 跳步, 案例一错配
     │
     ▼
v2 (16-unified-picture-and-blueprint-v2, Foundation III)
 └─ 收敛: 四元职责分界 (理/事流/验/契责) + 耦合桥 Φ, 剥离伪几何修辞
 └─ 破口: 过早宣称"终局底座", Φ 无核验主体(悖论), 测量反作用缺口, 确定性 foldl, BrakeReview 死锁
     │
     ▼
v3 (19-blueprint-v3)
 └─ 收敛: Foundation III 降格为工作假说; M1 纯 2 条目; Φ 三段拆分; Handoff.Channel 主动测量;
          接回 Guarantee / Handoff / ObligationProcessValid / BrakeReview
 └─ 破口 (20+21 检出):
          [最深] TimedSim(Lift+Realize) 不保存在性恢复 (Reach/OpenFuture);
          [Φ] nonVacuity 容许局部子集漏坏态, 未定义 ⊥, BindingId 仅(targetRef,epoch)仍撞车, 100% Π 提取过强;
          [动力学] WorldNode.taint 互斥覆写锁与污名, 浮点时钟+逾期未履却宣称 Clean,
                  NormBrake 带余预算反被卡死且缺乏法定人数可达性/暂停联动,
                  lossyFaceSeal 未检外层继续与帧丢失, Handoff.Covers 跨空间错用, SameRel 错型;
          [事实] 误称 mirror/receipt_adapters.py 已闭环 P0-4; 混用 HEAD vs Working Tree; D1-D15 绑死 v0.1
     │
     ▼
v4 (本文件 · 收敛终定)
 └─ 闭合全部 Cycle-B P0/P1 (零已知规格自相矛盾与走查反例)
 └─ 冻结纯纸面架构扩展; 立即切入 v0.1 四项有界可运行实验 (A/B/C/D)
```

### 1.2 三类结构状态清单（已收敛 vs V3→V4 彻底闭合 vs 必须停纸面进代码）

| 分类 | 具体条目 | 判决依据与现状 |
|---|---|---|
| **A. 已收敛稳定（V4 冻结保留）** | 1. **工作底座定位：** Foundation III（`M1 理` / `M2 事流` / `M3 验` / `M4 契责` + `Φ`）作为**可证伪工程–语义分工假说**（不宣称先验不可约），直接对接仓库已证主干 `Guarantee` / `Handoff` / `PersistentCompat` / `ObligationProcessValid` / `BrakeReview`。<br>2. **`M1` 纯净内核边界：** 保持纯 `2` 条目（`Def \| IndDesc`，`posit_cone = ∅`），Key 1 + Key 2 + `decompile()` + 语义变异门；跨定理身份与污名由核外 `OpenSlot` + 依赖图承担。<br>3. **测量归属律：** 放弃纯被动读出通设，一切写世界主动探针归 `M2`（`Handoff.Channel.move`），观测后验与前推归 `M3`（`Handoff.after`）。<br>4. **活 1D 交流归属：** 不设第 5 范畴，以 `M1–M4` 跨模块活协议处理（`mirror/ ↔ 说/thermometer ↔ Φ ↔ M4/M2`）。<br>5. **治理底线：** 深度 1 非对称宪法安全底（写隔离 `AirGapCut` + `Fail-Closed` / `Sunset-Release`）作为显式外部信任假设。 | Cycle-A 与 Cycle-B 双审均明确裁定保留（[`20 §4.1`](20-v3-redteam-audit.zh.md#L145-L150)、[`21 §总括`](21-v3-review-astra.zh.md#L22-L36)）。 |
| **B. V3→V4 彻底闭合的 P0/P1** | 1. **废除 `TimedSim (Lift+Realize)` 二分**，改立五类主张逐类对应表（专门闭合 `Reach/OpenFuture` 漏保漏洞）；<br>2. **重构 `Φ` 前置与身份：** 拆清「域非空 + 全称初始覆盖 + 轨迹保持」，用依赖 DAG + `PreReg < Receipt` 取代未定义 `⊥`；分离 `SlotId / BindingId / ReceiptId`；`WallTaint` 改为依赖闭包自底向上计算且 `pureS1` 要求四位全清；限定 `v0.1` `Obligs` 受检语法片段；诚实承认 `TCB > 2` 座纯核；<br>3. **补全 `M2 × M3` 门控：** `Channel` 补回 `d : D` 与 `Handoff.Common`；增补 `B' = ∅ ⇒ ModelRefuted (悖)`；带守卫重置改全前缀可达 + 全后继守卫；统一期限端点为动作耗时上界；修正 `thermometer.py` 测后 `Handoff.after` 选择规范；<br>4. **修正封口与类型：** `lossyFaceSeal` 强制校验外层继续 `(step_outer, ask_outer, f)`；跨状态空间退栈改用 `Guarantee.Simulation / Transfers`；删除错型 `SameRel P_timed S`，明确标注未证构造与标准公理分级；<br>5. **正交化 `WorldNode` 与并发协议：** 拆为 `availability × taintSet × ancestry` + 只增历史 DAG；规范外部 `eventTime` 与唯一账本 `seq`、因果闭合 `visibleTo`、失败 CAS 零变更、持久线性化点及五条件独立 `ReconciliationCut`；<br>6. **修正跨版本 `Migrate` 与整数时钟：** 统一单调整数 `clockUnitStep`，跨代 `Migrate` 在公共投影上保语义履行等价；<br>7. **修补 `M4` 死锁与误解锁：** 拆分 `ExecNorm`（含 `SuspendedByBrake`）与 `BrakeRecord`；分离 `ContestVote` 与 `RevokeVote`；明确投票资格与可达法定人数；**到期释放绝不依赖 `reinvoke_budget == 0`**；<br>8. **修补三走查与事实错账：** 补全案例一 `U`、`pop` 计费与反例；诚实标注案例二 `mirror/` `P0-4` 尚未修补及 `MultiSeasonRegen` 缺跨季求和引理；按正交模型与严格整数时钟重写案例三。 | 逐条回应 [`20 §4.2–4.3`](20-v3-redteam-audit.zh.md#L154-L173)（P0-A..F + P1）与 [`21 §2, §4, §6.1`](21-v3-review-astra.zh.md#L56-L178,L262-L273)（P0-1..7 + P1-1..7）。 |
| **C. 到达纸面收益递减点（立即交 `v0.1` 代码裁决）** | 1. **核心实证生死线：** 修补 `P0-4` + 轻量 `Φ` 后，能否在**真正前瞻盲锁 holdout** 上不借 `SCOPED_SINGLE_KERNEL_ACK` 后门击败 `Arm2_ProvenanceOnly` 与「普通 Lean + 轻量强类型账本」（对照 [`MIR-RRI-2 v3`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md#L20-L21) `BenFPR = 0.3600, p = 0.122078` 败绩）？<br>2. **单态后验 `B'` vs 历史轨迹信念（`DYN-STOP`）：** 单状态后验与单账本锁在真实并发交错中是否足够，或是否真需多资源分区代币/历史前缀信念？<br>3. **礼仪税率（`S1-STOP-1`）：** 为 `OpenSlot` + `Φ` 付出的注解成本相对直接写 Lean 是否超过 `3×` 而无新增分裂捕获？<br>4. **全套 `D1–D15` / `KERNEL-0⁻` / 27 桥迁移动力学 / 完整 1D 语法糖：** 在 `v0.1` 实验 A–D 交出增量前，**一律冻结纸面细化与 Rust 重写**。 | [`20 §4.4`](20-v3-redteam-audit.zh.md#L176-L183) 与 [`21 §6.2`](21-v3-review-astra.zh.md#L275-L282) 完全合流。 |

---

## 二、V4 终定统一架构、正交元范畴与受检 `Φ` 规格

### 2.1 四元语义职责与诚实可信计算基（TCB）边界

V4 保留**四元职责分工 + 耦合接口 `Φ`**，同时撤回 V3 中未经机械证明的「零缺口」「零 TCB 绕过证明」宣称。运行时整个系统的**实际可信计算基（TCB）**大于两座纯核，显式包含：`M1` 双核 + `decompile()` + `S1` 受限槽位提取器 + `S1` 有限检查器（`Φ_check`）+ `S1 ReceiptAdapter` + `S1` 原子 `FENCE` + 账本持久化与外部宿主幂等接口。

| 元范畴 / 桥梁 | 核心原问 | V4 精确职责与可信边界 | 绝不可越过的禁区 |
|---|---|---|---|
| **M1 · 理 (`Form`)** | 凭形式规则与显式参数能推出什么？ | 仅产纯条件数学定理与有限检查器可靠性定理。在 **`v0.1`** 直接复用 [`formal/Dao/`](../../../formal/Dao/) 现有零公理主干（`Guarantee`、`Handoff`、`Observation`、`Continuation`、`CoproductAndCovering`、`ShengshengSkeleton`、`BrakeReview`、`MultiSeasonRegen`、`Refinement`）；仅当 `v0.1` 过关进入 **`M0`** 时，才启建纯 `2` 条目 `KERNEL-0⁻`（`Def \| IndDesc`，`posit_cone = ∅`，Key 1 + Key 2 + `decompile()` + Key 3 Lean 导出）。 | 严禁内置 `Posit`、`Wall`、`WorldToken`、运行时 `Cut` 状态机或外部世界公理；严禁把外部回执或 `S2` 文本升格为公理（`验 ⊭`）。 |
| **M2 · 事／流 (`Process, Channel.move & Cut`)** | 什么可能发生、谁触发了哪个动作、如何消耗预算与不可逆落刀？ | 运行态上的非确定转移与并发调度：<br>· **模态 2A（可逆认识流与 1D 交流）：** 无物理写权的 `ScopedCharts`（仅回滚 `Epi`，单调扣 `clock` 与 `stepOrComputeBudget`）与消息事件（`Send/Receive/Correct/Challenge`）；<br>· **模态 2B（世界转移与主动探针）：** 含扰动的探针 [`Handoff.Channel.move`](../../../formal/Dao/Core/Kernel/Handoff.lean#L25)、`ReconciliationProbe`、`Migrate`、受 `FENCE` 守卫的 4 态普通 `Cut`（`Prepared → Authorized → LocallyQueued → Dispatched → Confirmed \| Failed \| Indeterminate`）与专用恢复转移 `ReconciliationCut`。 | 严禁把写世界的探针伪装成零扰动读出；严禁在模态 2A `scope` 内触碰物理世界；严禁跳过 `FENCE` 发射 `Dispatched`；CAS 失败时败方对目标节点零变更。 |
| **M3 · 验 (`Observation, Channel.report, Cover & Receipt`)** | 各主体在各时刻因果可见什么，凭覆盖、信道与回执能分辨什么？ | 维护非副作用观测后验与不可变账本：<br>· 三段因果记录（`delivered` / `causallyReady` / `adopted`）与因果闭合前缀 `visibleTo(agent, t)`；<br>· [`Handoff.Channel.report`](../../../formal/Dao/Core/Kernel/Handoff.lean#L26) 产生的测后可达范围 `Handoff.after` 与前推信念 $B'(B, d, a, o)$；<br>· `CoverSite`、有限 `ExactSummary`/`SameState`、`FiniteLog`、`Alt` 对比集；<br>· 只增非二值 `ReceiptLedger` 与正交 `WorldNode`（`availability × taintSet × ancestry`）世界历史 DAG。 | 严禁事后补全旧 `visibleTo`；严禁把单组截面冲突混同全局无解；严禁无口径/极性/命题校验的回执入账（`P0-4`）。 |
| **M4 · 契／责 (`GovernanceProcess`)** | 谁有权立目标、容差底线在哪里、谁能异议、制动与改制？ | 不可篡改治理事件折叠下的正交规范状态：<br>· **`ExecNorm`：** 执行授权与阈值 `愿`、`闻`（署名），带独立锁存标志 **`suspendedByBrake`**；<br>· **`BrakeRecord`：** 制动世系 `brake_lineage_id`、激活时起算的 `activeUntil`、沿世系共享的非可重置 `reinvokeBudget`、互相分离的 **`ContestVote`**（异议）与 **`RevokeVote`**（合法解除），以及明确合格投票集与一人一票去重；<br>· 独立锁定不可挪用的 `revisionReserve` 预算。 | 严禁由 `M1–M3` 自动推导新价值目标 `愿'`（`独 ⊭`）；严禁写入不可达法定人数或借新 `NormId` 洗白续期上限；**到期释放绝不依赖剩余 `reinvokeBudget == 0`**。 |
| **耦合桥 · `Φ` (`Checked Interpretation`)** | `理` 中的形式模型凭什么、在什么边界下对应这片现实 `事/验`？ | **三段受检对应接口 `Φ = (Φ_ref, Φ_check, Φ_ground)`**，显式绑定三层身份（`SlotId / BindingId / ReceiptId`）与自底向上重算的 `WallTaint`；对应按主张类型分表检查（§3.2）；**无终审签章权**，仅向 `M4/M2` 提交准入证据包与残余 `ExternallyAssumed` 清单。 | 严禁以局部分支 `I` 掩盖危险初始态；严禁把目标结论暗藏入容许域 $D$；严禁跳过 `decompile()` 与 `Obligs` 片段核查。 |

### 2.2 `Φ = (Φ_ref, Φ_check, Φ_ground)` 终定结构与三层防绕过门（闭合 `20` P0-E 与 `21` P0-1, P0-2）

```text
InterpretationCertificate (UseDecl : UseId, immutable at StageEpoch) {
  -- 0. 三层分离身份与自底向上污名 (闭合 21 P0-2)
  faceId, rootId, formalModel, targetModel, targetClaim, claimPolarity, admittedDomain, stageEpoch
  openSlots : List OpenSlot
    where OpenSlot := {
      slotId    : SlotId,          -- 具体构造体字段/绑定器出现位
      bindingId : Hash(targetRef, epoch, role, scope, unit, source, ty),
      tag       : {验, 愿, 闻},
      ty        : FaceIdExpr,
      targetRef : WorldRef,
      epoch     : Nat,
      taint     : WallTaint        -- 必须由依赖闭包自底向上重算, 严禁采信提案自报
    }
    -- WallTaint.pureS1 ⇔ (hasS2=false ∧ hasS3=false ∧ hasU=false ∧ hasEff=false)
    -- dischargeEff 须带停机证明证书并保留 hasS2/hasS3/hasU
  depDAG    : AcyclicDAG(D, targetClaim, obsMap, I, normThreshold, receipt, checkerInput → UseDecl)

  -- 1. 拆责后的可判别前置门 (废除空洞 ⊥ 与混合 nonVacuity)
  preconditions :
    (a) domainNonEmpty     [Φ_ground] : ∃ x, D(x) ∧ TargetInit(x)
    (b) universalInitCover [Φ_ref/check/ground] :
          ∀ x, D(x) ∧ TargetInit(x) → ∃ s, ModelInit(s) ∧ I(x, s)
          (且沿可达轨迹保持对应, 应用须绑定至同一 D)
    (c) antiCircularity    [Φ_check + Φ_ground] :
          (i)  depDAG 无环且 targetClaim 不在输入前提槽位;
          (ii) epoch(PreReg) < epoch(Receipt), 评估样本与结果/标签物理分离;
          (iii) 未能机械证出的语义独立性显式记为 ExternallyAssumed

  -- 2. 三段受检链与逐项检查器契约
  phiRef    : M1_ProofCert       -- 显式区分 proofUsedFields / carrierRequiredFields / targetClaimFields
  phiCheck  : List CheckerRecord -- 每项检查器须显式附 (inputEncoding, validator, soundnessThm,
                                 -- runtimeCorrespondence, residualAssumptions)
  phiGround : GroundingBundle    -- S1 ReceiptAdapter 四重校验 + C09 运行回放 + Bridge 假设

  -- 3. 混合准入等级 (禁洗白 ExternallyAssumed)
  slotStatus : Map BindingId (FormallyProved | CheckedOnFiniteDomain |
                              EmpiricallySupported | ExternallyAssumed | Unresolved | Refuted)
}
```

**V4 对 `Obligs(Φ_ref)` 与 `Φ_check` 的诚实边界声明：**
1. **受限提取语法片段：** 在 `v0.1` 中，`Obligs(Φ_ref)` 仅承诺对**外层 `Π`-望远镜及沿证明实际消耗字段路径的有限透明结构体递归展开**做机械提取；遇到不透明定义、高阶依值投影或嵌套宏定义超出片段时，**一律 fail-closed 拒收为 `Unresolved`**，绝不宣称「对任意 CIC 证明 100% 自动提取」。
2. **削减载体不准偷删槽位：** 如 `BayTraj` 有 5 个构造字段而 `bayStockConservation` 只用 `harvestLe`，`Φ_ref` 必须如实暴露全部 `carrierRequiredFields`；只有当 `M1` 中存在单独的弱化定理时，才允许仅向 `Φ_ground` 索要弱化后字段。
3. **有限检查器的逐项契约：** 如 [`Refinement.checkCutMask`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1060-L1064) 与 [`checkTaintPath`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1075-L1077) 经 [`cutMaskAndTaintPathMutex`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1092-L1100) `[已证 · Init 零公理]` 可诱导 `AirGapCut`，但其安全前提**显式依赖所传入 `WriteGraph` 覆盖了现实全部写边**（若图漏边则检查器全绿仍可绕过）；仓库内**不存在 `ControlReach` 声明**，且 [`docs/LOOP.md`](../../LOOP.md#L24) 明记 `runtime-to-Lean` 对应仍属敞开（`ExternallyAssumed` 直至单独证出）。

### 2.3 V4 零循环依赖图与控制流架构

```text
                ┌─────────────────────────────────────────────────────────────────────┐
                │          外部世界 World (物理状态, 随机响应, 外部宿主, 真实观测)        │
                └─────┬─────────────────────────────────────────────────────────▲─────┘
                      │ ① 测量报告 / 外部回执                                    │ ⑤ 原子发射 (S1 最小强制路径
                      │   (P0-4 口径/极性/命题校验 + PreReg < Receipt)            │    FENCE @ seq_now: Free & Clean,
                      ▼                                                         │    StageEpoch, UseState=Valid,
┌─────────────────────┴───────────────────────────────────┐                     │    ExecNorm Active & ¬Suspended,
│  M3 · 验 (Observation, Channel.report, Cover & Receipt) │◄─[Indeterminate 对账]┤    上界期限 + 预算足额)
│  · 三段因果记录 (delivered / ready / adopted) & visibleTo│                     │
│  · Handoff.Channel.report 后验 after & B'(B,d,a,o)      │   ┌─────────────────┴────────────────────┐
│  · CoverSite / FiniteLog / SameState / ReceiptLedger    │◄─►│ M2 · 事/流 (Process, Channel & Cut)    │
│  · 正交 WorldNode (availability × taintSet × ancestry)  │   │ · 模态2A: ScopedCharts(不回滚clock/预算)│
└──────▲────────────────────────────────────────┬─────────┘   │          + 1D 交流(Send/Correct/...)   │
       │                                        │             │ · 模态2B: Channel.move(a_probe) +      │
       │    ┌──────────────────────────────┐    │             │          普通Cut + ReconciliationCut   │
       └───►│ Φ · 受检解释接口 (无终审权)    │◄───┼─────────────┴──────────────────┬─────────────────────┘
            │ · SlotId/BindingId/ReceiptId │    │                                │
            │ · 自底向上重算 WallTaint     │    │ (不可变 UseDecl                │ (单调扣减 clock 与
            │ · 域非空/全称初覆/无环DAG     │    │  + 实时重算 UseState)           │  2维 Budget 向量)
            │ · Φ_ref / Φ_check / Φ_ground │    │                                ▼
            └───────▲──────────────────────┘    │                   [clock : Nat & 2D Budget]
                    │ (World永不回写M1公理)      │                    (compute/step + revisionReserve)
            ┌───────┴──────────────────────┐    ▼                                │
            │        M1 · 理 (Form)        │  ┌──────────────────────────────┐   │
            │ · 现役: Dao.* 零公理主干     │  │     ⑦ 演化 (Evolution)       │   │
            │ · 远期(过D门后): KERNEL-0⁻   │  │ · 解字/开维/凝结/退           │   │
            │ · 静态定理/模拟/检查器可靠性  │  │ · StageEpoch 快照隔离 + 公共   │   │
            └───────────────▲──────────────┘  │   投影语义守恒 Migrate        │   │
                            │                 └──────▲────────────────┬──────┘   │
                            │                        │ (M4 裁决        │ (ImpactNotice /
                            └────────────────────────┤  退 vs 开维)    │  逾期/违约/缺席)
                                                     │                ▼          │
            ┌────────────────────────────────────────┴───────────────────────────┴──┐
            │    M4 · 契/责 (GovernanceProcess: ExecNorm × BrakeRecord)              │
            │  · ExecNorm 带 suspendedByBrake; BrakeRecord 激活起算 activeUntil     │
            │  · ContestVote ≠ RevokeVote; 可达法定人数 + 世系共享 reinvokeBudget    │
            │  · 深度1底[外部假设]: AirGapCut + (Fail-Closed / 无条件 Sunset-Release) │
            └───────────────────────────────────────────────────────────────────────┘
```

**无循环与分层不变式：**
- 真值定义 DAG 严格单向：$\emptyset \to \text{M1} \to \Phi_{\text{ref}} \to \text{Obligs}/\Phi_{\text{check}} \to \Phi_{\text{ground}} \to \text{M2}$；`World / M3 / M4 / Evolution` **永不向 `M1` 注入无条件公理**。
- `PreReg < Receipt` 与无环 `depDAG` 封死 `Φ ↔ ReceiptAdapter` 自证循环。
- `M1–M3` 只报违约、死锁或代表缺口，绝不自动推导新 `愿'`（严守 `独 ⊭`）。

---

## 三、完整动力系统规格（V4 终定无反例版）

### 3.1 统一运行态 `RuntimeState`（瘦身且正交）

采纳 [`20 §4.3(1)`](20-v3-redteam-audit.zh.md#L169) 与 [`21 §2 P0-5/6/7`](21-v3-review-astra.zh.md#L135-L178)，砍掉无转移规则的 `attentionRemaining` 与 `memoryAvailable`，拆分 `WorldNode` 与 `M4`：

```text
RuntimeState {
  worldHistory   : WorldHistoryDAG {
                     nodes   : Map WorldId WorldNode,
                     front   : WorldId,
                     edges   : List (WorldId, CutId, WorldId)
                   }
    where WorldNode := {
      w_id         : WorldId,
      parent_cut   : Option CutId,
      availability : { Free | LockedBy(AttemptId) | Uncertain(AttemptId) | ConsumedBy(CutId) },
      taintSet     : Set (UseId × ReceiptId),   -- 只增污名; Clean(w) :≡ (availability == Free ∧ taintSet == ∅)
      ancestry     : Set UseId,                 -- 世系继承的 UseId 集合
      auditDebts   : List AuditDebtNote         -- 保留逾期履约等不可擦除历史债务记录
    }
  epistemicStates: Map AgentId (ScopedState Epi F)
  agentHistories : Map AgentId CausalLog        -- 显式区分 delivered, causallyReady, adopted & visibleTo(agent, t)
  pendingMsgs    : List SerialMsg
  pendingActions : Map AttemptId CutRecord      -- (cutId, attemptId, stageEpoch, payloadDigest, linearPoint, status)
  evidenceLedger : ReceiptLedger                -- 只增非二值回执; 仅入账时获唯一递增 seq : Nat
  obligations    : List ObligationRecord        -- (oblId, semanticSpec, triggerTime, deadline, status)
  execNorms      : Map NormId ExecNorm          -- (authorized, validUntil, suspendedByBrake : Bool)
  brakes         : Map BrakeLineageId BrakeRecord -- (active, activeUntil, reinvokeBudget, invokers, revokers,
                                                --  quorum, contestVotes, revokeVotes)
  budgets        : Map AgentId Budget           -- { stepOrComputeBudget : Nat, revisionReserve : Nat }
  clock          : Nat                          -- 单调整数逻辑时钟, 每次持久转移严格 clock' = clock + 1
  stageEpoch     : Nat                          -- 不可变结构版本纪元
}
```

> **并发作用域声明（回应 `20 §3.2`）：** 单一 `front : WorldId` 对应单个因果串行世界账本；若后续原型需并发处理物理互不相交的多个资源（如 `BayA` 与 `BayB`），仅需将 `front` 推广为 `Map ResourceId WorldId`，由 `v0.1` 实验 C/D 实测决定是否需要。

### 3.2 按主张类型分表的对应规则与 `ScopedCharts` / `lossyFaceSeal` 修复

#### 1. 废除 `TimedSim (Lift + Realize)` 二分：五类主张保持表（闭合 `21 P0-3`）

[`21 §2 P0-3`](21-v3-review-astra.zh.md#L93-L113) 证明交替模拟 `Guarantee.Simulation`（即 V3 的 `Lift + Realize`）在模型 `m --a--> m | recovered`、世界 `w --a--> w` 上全绿通过，却把 `OpenFuture recovered` 彻底丢掉。V4 废除该二分法，按现实主张类型执行五类分表对应：

| 主张类型 | 必须验证的跨模型保持条件 | 对应的 Lean / 工程锚点 |
|---|---|---|
| **1. 全称安全不变式（`□ Safe`）** | 反向模拟 `Lift`（世界每步 $\to$ 模型存在匹配步）+ 显式作为待证义务列出的资源支配不等式 $e_W \le b_M \land \mathrm{need}_M \le m_W$ | `Guarantee.Simulation` 反向 + [`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L31) / [`MarginTransfer`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128) 组件 |
| **2. 存在性恢复（`Reach` / `OpenFuture`）** | **显式保持特定模型见证路径或存在性后继对应**：$\forall s\, x,\; R(s,x) \to \forall s',\; \text{step}_M(s, a, s') \to \exists b\, x',\; \text{step}_W(x, b, x') \land R(s', x')$（拦截单自环掩盖真分支） | [`Unfolding.Reach`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L378-L386) / [`Persistence.OpenFuture`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)（`[构造/规范]` 对应条件） |
| **3. 受控保证恢复（`Guarantee.Can`）** | 存在观测一致的单一动作，其**全部**世界后继落回目标态 | [`Guarantee.matchesIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L43-L46) `[已证 · Init 零公理]` + [`Handoff.Covers`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57) |
| **4. 必然最终恢复（`◇ Done`）** | 有界秩/进度函数 + 严格单调整数时步 + 显式调度公平性假设（`ExternallyAssumed` 若无强制公平器） | [`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168) `[已证 · Init 零公理]` |
| **5. 有限随机定量界** | 粗化商核 $\bar{K}$ 的总变差误差界 $T \cdot \varepsilon$（目前定理解析范围为重复同一动作 `a`；多动作策略需另证） | [`RationalStochasticSlice.checkRatEpsQuotient`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L458) `[已证 · Mathlib 标准公理]` |

#### 2. `TimedState` 后续等价与 `lossyFaceSeal` 完整双层修复（闭合 `20` P0-D + `21` P1-1, P1-2）

- **类型修正：** 定义统一载体 `TimedState := Nat × Nat × S`（`(clock, budget, epiState)`）。确定性无分支情况下直接使用 [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L31-L32)（作用于 `TimedState`）；一般非确定过程使用 `Guarantee.Transfers M_timed M_timed x y ∧ Guarantee.Transfers M_timed M_timed y x`（[`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210) 在确定性退化情形精确一致）。*说明：`[构造/规范]` 记为 `SameTimed`，不再误标 `[已证]` 为 `Gfp (BisimOp P_timed)`。*
- **`ScopedCharts` 单调计费：** `push`、`inner`、**`pop` 若非零耗时皆显式计费**（或显式标为 `0` 费用元操作）；入栈前必须先过组合时间预算守卫 $\text{clock} + \delta_{\text{push}} + \delta_{\text{inner}} + \delta_{\text{pop}} + \delta_{\text{verify}} + \delta_{\text{review}} + \delta_{\text{exec}} \le \text{deadline}(w)$ 且 `revisionReserve` 绝不可挪用。`pushPopRollbackExact`（`ScopedState S S`）仅恢复 `Epi`，不回滚 `clock` 与已扣 `Budget`。
- **`lossyFaceSeal` 三项硬性准入条件（彻底堵死 `20` 漏洞 1A 与 `18` 反例 A5）：**
  给定内层状态空间 `S_in`、外层状态空间 `S_out`、保存帧 `f : F`、`face : S_in → Q`、`embed : Q → S_out`：
  1. **截面还原律：** 若 `S_in = S_out`（标准 `SerialStream.lossyFaceSeal`），要求 $\forall z \in \mathrm{range}(\text{face}),\;\mathrm{face}(\mathrm{embed}(z)) = z$；
  2. **外层继续与外帧保真（修复 `20` 漏洞 1A）：** **严禁仅在内层 `(step_in, ask_in)` 上检查 `Same`！** 必须对**退栈返回后的外层继续系统 `(step_out, ask_out)`** 以及任意可达外层上下文 `(f, s_in)` 检查：退栈所得 `sealFn f s_in = embed (face s_in)` 相对于理想无损恢复态在 **`(step_out, ask_out)`** 上满足 `SameTimed` / `Guarantee.Transfers`，且外帧 `f : F` 中凡为 `ask_out` 所依赖的分量均未在 `fun _ inner => embed (face inner)` 中被静默丢弃；
  3. **跨状态空间退栈（修复 `20` 漏洞 1B）：** 当 `S_in ≠ S_out` 时，使用显式关系 `K : S_in → S_out → Prop` 验证 [`Guarantee.Simulation / Transfers`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L62) 且 $\forall s,\; K\ s\ (\mathrm{embed}(\mathrm{face}(s)))$（**不再错引仅支持同物理空间 `S` 的 `Handoff.Covers`**）。

### 3.3 `M2 × M3` 测量反作用、受守卫重置与期限一致性（闭合 `20` P0-E + `21` P0-4）

1. **带请求参数 `d : D` 与 `Common` 门控的信道耦合律：**
   一切主动测量建模为 [`Handoff.Channel S D A O`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L26) `⟨move, report⟩`：
   - **探前 `Common` 门（防不可用状态空真通过）：** 提议 `(d, a_probe)` 前，必先检查 `Handoff.Common B d a_probe`（即 $\forall s \in B,\; \mathrm{Enabled}\ ((M_2.\text{move } d))\ s\ a_{\text{probe}}$）以及 `probeSafe`；纯被动读出仅作为 `move d = id` 且获 [`AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L751-L775) 写图隔离的特例。
   - **顺序前推滤波律（补齐 `d : D`）：**
     $$B'(B, d, a_{\text{probe}}, o) := \big\{\, s' \in S \;\big|\; \exists s \in B,\; (M_2.\text{move } d).\text{step}\ s\ a_{\text{probe}}\ s' \;\land\; M_3.\text{report}\ d\ s\ a_{\text{probe}}\ s' = o \,\big\}$$
   - **空像即证伪硬转移（闭合 `20` P0-E(3)）：** [`Handoff.Range`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L22) 要求非空见证。若真实世界反馈报告 $o$ 导致 **$B'(B, d, a_{\text{probe}}, o) = \emptyset$**，该分支不产生后继 `Range`，而**立即触发 `ModelRefuted (悖)`** 并冻结所有依赖该模型的下游 `Cut`！
   - **测后 `Handoff.after` 上重算行动选择：** 在每一个非空测后像 $B'$ 上扣过一次探针耗时与代价后，再依据 [`Observation.sharedIffCommon`](../../../formal/Dao/Core/Kernel/Observation.lean#L803-L814) / [`TimelyObservation`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L241-L251) 计算共同安全可行动作 $K_{\text{post}}(z, o)$（严禁拿探前旧状态查 `ok_actions_by_state`）。
2. **全前缀无死枝重置（修复 `21` P0-4B）：**
   将 `NonVacResetsOn / RelSynced` 修正为强条件：**初态集非空**，且对任意合法词前缀，**每个可达前缀均至少有一个下一步可走，且每个实际产生的后继都满足动作守卫**（彻底封死只存在一条成功路径而放过死枝的 `GatedRuntime.gatedRuntimeDeadEnd` 漏洞）。
3. **期限不等式统一与上界保守（修复 `21` P0-4C）：**
   严格区分两类时限并统一端点约定：
   - **执行发射准入（`FENCE`）：** 必须预留所有剩余必经步骤耗时**上界** `clock + max_exec + max_downstream ≤ deadline`；
   - **未决义务底线（`ObligationSpec.dueFloor`）：** 严格遵循 [`ShengshengSkeleton.lean#L103-L104`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L103-L104) 的 `discharged ∨ (outstanding ∧ clock < deadline)`。

### 3.4 异步并发、因果闭包、`FENCE` 与五条件 `ReconciliationCut`（闭合 `20` P0-A, P0-C + `21` P0-5）

1. **外部时间 vs 账本 `seq` 与因果闭合可见性：**
   - 外部异步事件仅携带 `eventTime` 与 `causalParents`；**唯有进入共享只增账本 `evidenceLedger` 的瞬间，才由账本单调分配唯一递增的 `seq : Nat`**。
   - 主体 $i$ 的局部状态区分 **已投递（`delivered`）**、**因果就绪（`causallyReady`：全部 `causalParents` 已抵达）** 与 **已采纳（`adopted`）**，`visibleTo(i, t)` 仅含在 $t$ 前已因果闭合采纳的事件，严禁事后补写或用乱序子消息伪造历史前缀。
2. **持久化线性化与原子 `FENCE`：**
   - 动作生命周期拆为：`Prepared → Authorized → LocallyQueued(attemptId, payloadDigest) → DispatchedToHost → Confirmed | Failed | Indeterminate`。`LocallyQueued` 写盘即不可变锁定 `attemptId` 与载荷摘要。
   - **`FENCE @ seq_now` 必须在单步事务内同时核验 6 项：**
     ① `state.stageEpoch == c.stageEpoch`；
     ② `w_in.availability == Free ∧ w_in.taintSet == ∅`（即 `Clean(w_in)`）；
     ③ `∀ u ∈ c.deps ∪ w_in.ancestry, RecomputeUseState(u, seq_now) == Valid`；
     ④ 存在关联 `ExecNorm` 处于 `Active`、`¬suspendedByBrake`、`clock < validUntil`，且无阻塞该动作的 `BrakeRecord`；
     ⑤ `clock + max_exec + max_downstream ≤ deadline` 且 `stepOrComputeBudget` 足额（`revisionReserve` 另锁不挪用）；
     ⑥ 若宿主无 `attemptId` 幂等去重接口，显式标出 `ExternallyAssumed(IdempotentHost)`。
   - **CAS 失败铁律：** 任何前提失败或 CAS 竞争落败，**败方事务对 `w_in` 零变更**（绝不覆写他方锁住的节点为 `Free/Clean`）。
3. **迟到驳斥级联与 `Indeterminate` 处理：**
   `r_refute` 入账（`seq_late`）时：① 重算 `UseState := Reopened(Refuted, seq_late)`；② 拦截所有 `Prepared / Authorized`（及尚未发包的 `LocallyQueued`，若未及拦截已发包则转入对账追踪）；③ 沿 `WorldHistoryDAG` 往所有 `u ∈ node.ancestry` 的可达节点 **`taintSet` 并入 `(u, r_refute)`**（不覆写 `availability`！）；④ 对在途 `Dispatched / Indeterminate` 挂接 `PendingRefutation(r_refute)` 并签发 `Post-Cut Impact Notice`。若 `ReconciliationProbe` 随后查明 `Uncertain(attemptId)` 在远端实为 `Failed`，解锁 `availability := Free` 而 **`taintSet` 仍原封保留**；若查明已 `Confirmed`，新子孙节点出生即继承 `taintSet` 与 `PendingRefutation`。
4. **独立五条件 `ReconciliationCut`（闭合 `21` P0-5D）：**
   `ReconciliationCut` 是专用于恢复 `availability ≠ Free` 或 `taintSet ≠ ∅` 世界的特许转移，绝不与常规 `FENCE` 混用，强制满足五条件：
   1. 目标世界节点上所有在途 `Uncertain` 尝试已获宿终局解决（或由外部物理栅栏不可逆封锁防迟到完成竞争）；
   2. 绑定当前 `StageEpoch` 的全新物理观测回执；
   3. 显式解除或以有效新 `UseId_new` 替代每一条失效依赖；
   4. **显式保留并继承**历史 `taintSet` 摘要、`Post-Cut Impact Notice` 记录与未清偿 `auditDebts`（物理态复原为 `Free ∧ taintSet = ∅` 后，历史债务笔记仍留在 `WorldHistoryDAG` 供问责，绝不借解污洗白逾期记录）；
   5. 具备 `M4` 专有恢复授权。

### 3.5 跨版本运行中 `Migrate`（闭合 `20` P0-B + `21` P0-6）

- 当状态与动作仅同空间加法扩展时，使用 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105)；
- 跨结构版本 `StageEpoch: k → k + 1` 迁移关系 `Migrate : State_k → State_{k+1} → Prop` 必须定义在两版本状态的**公共可观测投影**上，且联合满足：
  1. **严格单调整数时钟：** `clock : Nat` 每次持久状态转移满足 `clockUnitStep`（`clock' = clock + 1`）；外部物理时间仅作为单调映射入整数逻辑滴答的附注，不直接进 `ObligationSpec`；
  2. **义务身份与语义双守恒：** 不仅保持 `OblId`、`triggerTime` 与 `deadline` 数值不变，还必须证明新版本履约谓词 $\mathrm{discharged}_{k+1}$ 在公共投影上**实质蕴含旧版本义务谓词的履行**（彻底拦截「同 `deadline = 10` 偷换义务内容」反例）；
  3. **在途与世系全保留：** 保留全部 `LocallyQueued / Dispatched / Indeterminate` 的 `attemptId`、载荷摘要、`PendingRefutation`、`WorldHistoryDAG` 污名/债务、`BrakeLineageId` 续期计数与 `revisionReserve`。

### 3.6 `M4` 正交治理协议（闭合 `20` P0-C + `21` P0-7）

1. **`ExecNorm` × `BrakeRecord` 正交拆分：**
   - `ExecNorm` 维护执行授权并持有布尔锁存 **`suspendedByBrake`**；任何关联 `BrakeRecord` 触发激活时，**立即置 `suspendedByBrake := true`**。即使后续制动触发了自动日落，`suspendedByBrake` 仍保持 `true`，直到经独立解制/人类复核显式重授权，**绝不出现「制动日落瞬间旧 AI 授权悄然自动恢复」漏洞**。
   - `BrakeRecord` 显式区分 **`ContestVote`**（任何受影响方或监督者提交异议、冻结或记录违约，不用于放行）与 **`RevokeVote`**（合法解除制动恢复运行）。
2. **打破 `21` P0-7 四重反例的四条硬规则：**
   - **规则 1（无条件到期释放）：** 当 `clock ≥ activeUntil` 时，阻断人类主权的紧急 `BrakeRecord` **无条件触发 `Sunset-Release`，绝不校验 `reinvokeBudget == 0`**（有未用预算也必须到期释放）；
   - **规则 2（投票资格与法定人数可达性）：** 每个 `BrakeRecord` 必须静态声明合格投票集 `revokers`（含因 `ImpactNotice` 获权之受影响方）、强制一人一票去重（且制动原发起者在目标世界未完成 `ReconciliationCut` 解污前无权单方/联手放行），且静态校验 **`|revokers| ≥ quorum > 0`**；
   - **规则 3（沿制动世系继承续期上限）：** `reinvokeBudget` 绑定不可重置的 **`BrakeLineageId`** 跨 `NormId` 与 `Migrate` 继承，禁止发新 `NormId'` 洗白续期预算；
   - **规则 4（`revisionReserve` 充分性边界）：** 明确要求 `revisionReserve ≥ worst_case_review_cost`（区分于仅给出必要下界的 [`erosionRefutesTimelyCorrection`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035)）；对于调度器永远选择 `Wait` 的活锁，诚实声明受控活性**需显式外部公平性/人类紧急干预通道假设**（深度 1 宪法锚 `AirGapCut` + 人类主权为 **`[未封闭/外部假设]`**）。

---

## 四、经双审全面修补的 3 条端到端具象走查

### 案例一（V4 终定版）：`闭蕴破证` + `CoverSite` + 计费 `ScopedState S S` + 外层 `lossyFaceSeal` 反例拦截

> **锚点：** [`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)、[`AgreeRefutesClosedCert.lean#L61-L113`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L61-L113)、[`CoproductAndCovering.lean#L557-L621`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`SerialStream.lean#L272-L386`](../../../formal/Dao/Core/Communication/SerialStream.lean#L272-L386)、[`Continuation.lean#L27-L79`](../../../formal/Dao/Core/Kernel/Continuation.lean#L27-L79)、[`Guarantee.lean#L58-L62`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L58-L62)。

1. **阶段 1A · 传感器矛盾隔离（`D3`）：** `North(i) := (i==0 || i==2)` on `[0..2]` 与 `South(i) := (i==1 || i==3)` on `[1..3]` 在 `{1, 2}` 违 [`CompatCocone.overlapAgree`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)。V4 分立判定：(North, South) 相容 = **`悖`**；全局 `GlobalGlue` = **`未`**（不妄断无解）；无依赖纯定理 `AgreeRefutesClosedCert` = **`定`**。
2. **阶段 1B · 合法 `CoverSite` 三层分离：** `Point={0,1,2,3}`、`covers North i := (i ≤ 2)`、`covers South i := (1 ≤ i)`、`chartOf i := if i ≤ 2 then North else South`。`localValid North s := (s 0 = true ∧ s 1 = false)`、`localValid South s := (s 2 = s 3)`。对合法截面 `s_N=[T,F,T,_]` 与 `s_S=[_,F,T,T]`，重叠 `{1,2}` 一致，由 [`glueOfCompatCoconeUnique`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`globalGlueIffCompatCocone`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 得唯一粘合 **`g = [T, F, T, T]`**。若 `localValid` 同时容许 `g' = [T, F, F, F]`：截面相容 = **`定`**、`GlobalGlue` = **`定`**、`ask_safe(h):= (h 0 = true)` = **`定`**、`ask_2(h):= (h 2 = true)` = **`缺`（`.openLocus`）**（测点 `2` 或测点 `3` 均属最小基数单点探问）。
3. **阶段 2 · `ScopedState S S` 精确回滚与完整组合预算手算（修复 `20` P1-1D 与 `21` §3 案例一 P1）：**
   - 取 `S = F = Bool × Bool`，初态 `epi0 = ⟨(false, false), []⟩`，设 `clock = 0, computeRemaining = 10, deadline = 8`。
   - 动作代价配置：`δ_push = 1 (c=1)`、`δ_inner = 1 (c=1)`、`δ_pop = 1 (c=1)`、后续必须步骤 `δ_verify = 1`、`δ_review = 1`、`δ_exec = 2`。入栈前检查组合预算守卫：**`0 + (1 + 1 + 1 + 1 + 1 + 2) = 7 ≤ 8 = deadline`**（放行！）。
   - 执行：`push id (fun _ => (true, false))` → `clock=1, compute=9`；`inner true` → `clock=2, compute=8`；`pop rollbackSeal` → **`epi_after = ⟨(false, false), []⟩ = epi0`**，而 **`clock = 3, computeRemaining = 7` 严格不回滚**。
4. **阶段 3 · `lossyFaceSeal` 三类反例精确拦截（修复 `20` P0-D 与 `21` §3 案例一）：**
   - **拦截 A1（内层过检、外层 `swap` 翻真假，`20` 漏洞 1A）：** 设 `S_in = S_out = Bool × Bool`，`face (x, y) = x`，`embed b = (b, false)`（满足 `face (embed b) = b`）。内层 `step_in (x, y) a = (x, y)`、`ask_in (x, y) := (x = true)`（内层 `Same` 全绿！）；外层 `step_out (x, y) swap = (y, x)`、`ask_out (x, y) := (x = true)`。从初态 `(true, true)` 退栈得 `embed (face (true, true)) = (true, false)`；外层执行 `swap` 得 `(false, true)` 使 `ask_out` 翻假！**V4 强制在退栈后的外层 `(step_out, ask_out)` 检查 `SameTimed`，当场拦截该有损封口。**
   - **拦截 A2（单层 `swap` 后续分裂，`D4`）：** `s₁ = (true, false)` 与 `s₂ = (true, true)` 在 `face` 与当前 `P` 上全等，但 `step s₁ swap = (false, true)` 违 `P` 而 `step s₂ swap = (true, true)` 守 `P`，被 [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L31-L73) / [`JointKernel.FiberLift`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L79-L80) 拒绝。
   - **拦截 B（`embed` 翻转，`D9` / `18` A5）：** `embed b = (!b, false)`，直接违背截面还原律 `face (embed true) = false ≠ true` 而被检查期拒收（同时明确：`(true, true)` 与 `(false, false)` 之间连空字 `Continuation.Same` 都不成立）。
   - **跨空间规范注：** 若退栈涉及 `S_in ≠ S_out`，交接证物必须使用显式 `K : S_in → S_out → Prop` 的 `Guarantee.Simulation / Transfers`，严禁错引 `Handoff.Covers`。
5. **阶段 4 · 10 绑定器完整核查与 `UseState` 阻断（修复 `21` §3 案例一(5)）：**
   [`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175) 与 [`AgreeRefutesClosedCert.lean#L61-L68`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L61-L68) 共含 **10 个绑定器**：`U, Agree, PropU, u1, u2, hAgree, hYes, hNo, cert, hClosed`。
   - `agree_refutes_closed_cert` 本身在 `M1` 中是已闭合全称量词的 **`定`** 定理；
   - 成为 `Incomplete (未)` 的是缺 `hYes : PropU u1` 槽位的 **`UseDecl / UseState`**。进一步注意：定理结论第一分支 `(∀ w, cert w → PropU w) → ¬ cert u1` 实不依赖 `hYes`（[`AgreeRefutesClosedCert.lean#L158-L159`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L158-L159)），但依赖完整合取的 `Cut` 必须全部 10 槽齐备（含 `U` 与 `PropU u1` 的经验观测映射），故 `S1 FENCE` 坚决阻断发射。

### 案例二（V4 终定版）：`EBS-SNOW-CRAB-V1` 模型分离、精确算术与现役 `mirror/` 实态诚实标注

> **锚点：** [`MultiSeasonRegen.lean#L99-L116, L229-L447`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L99-L116)、[`verify_balance_rejection.py#L30-L87`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L30-L87)、[`balance_rejection_report.json#L1-L24`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L1-L24)、[`mirror/receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434)、[`mirror/thermometer.py#L113-L124`](../../../mirror/thermometer/operational.py#L113-L124)。

1. **模型分离与崩盘反例（`Φ_ref` 拦截跳步）：**
   - **模型 A (`BayTraj`, `L105-L110`)：** 允许外源 `regen`，存在单季同记录异命运分裂（`replenishedBay` vs `barrenBay`）；`toBayTraj`（`L429-L447`）是单向投影且需 `initStock ≤ regenCap`。
   - **模型 B (`FisheryParams`, `L230-L249, L380-L384`)：** [`multiSeasonSustainabilityIff`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 需前提 `0 < p.broodMin ∧ 0 < p.floor ∧ 0 < p.harvest ∧ p.floor ≤ p.initStock ∧ p.initStock ≤ p.regenCap`，方得 `∀ k, p.floor ≤ stockAt p k ↔ (p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain)`。
   - **手算反例：** `initStock=6, regenCap=10, broodMin=5, harvest=2, regenGain=2, floor=5` 满足 `harvest ≤ regenGain`，但 `broodMin + harvest = 7 > 6` → `stockAt p = 6 → 4 → 2 → 0 → 0`（`K = 4`）。
2. **三层次字段拆账、跨季引理缺口与 `OpenSlot` 补全（闭合 `20` P1-2, P1-3 + `21` §3 案例二）：**
   - 对实际检验目标「封闭无额外死亡假设 `BayTraj.balance`」，V4 显式注明：当前 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116) **只有单季 `bayStockConservation`，尚无跨季求和弱化引理**；`v0.1` 将在独立辅助引理中证明无截断减法陷阱的干净形式 $S_0 \le S_n + \sum_{k<n} H_k$。
   - `OpenSlot` 显式列出：`bp1`（封闭平衡 `S_0 ≤ S_4 + ∑ H_k`）、`bp2`（时间窗对齐：工作区脚本用 `"2018".."2021"` vs 磁盘报告与 `HEAD` 脚本用 `"2017/18".."2020/21"`）、`bp3`（区分总降幅比 vs 残差比）、**`bp4`（`unitScale`: `Nat` ↔ `10⁻² M lbs` 定点标度）**、**`bp5`（调查误差界与未直接见证的 2018 初始存量绝对值说明）**。
3. **`Φ_ground` 精确算术与作用域限定判决：**
   - 累计捕捞：$18.84 + 27.26 + 33.61 + 44.14 = 123.85\text{M lbs} = 2477/20$；调查总降幅：$1400\text{M lbs}$（[`DATA-INVENTORY.md#L10`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md#L10) 注其为近似值）；未建模净损失：$1400 - 123.85 = 1276.15\text{M lbs} = 25523/20$；总降幅比 $28000/2477 \approx \mathbf{11.3040\times}$；未建模净损失比 $25523/2477 \approx \mathbf{10.3040\times}$（非捕捞占比 $25523/28000 \approx 0.9115$）。
   - `bp2` 存在制品键名不匹配（`HEAD` 与磁盘 JSON 用 `"2017/18".."2020/21"`，工作区脚本用 `"2018".."2021"`）且调查窗与渔季口径未完全对齐，故 V4 输出：① 在明确假设「渔获可映射至该调查降幅窗」下，**条件性驳斥该封闭假设为 `悖`**；② **`UseState` 冻结并仅拦截该未对齐封闭配额应用**（不过宽冻结所有未来经修正的平衡模型）；③ **`M1` 内 `MultiSeasonRegen` 维持 `定`**。
4. **对现役 `mirror/` 状态的诚实核实声明（闭合 `20` P0-F + `21` §3 案例二(4)）：**
   - **`[实证/读码]` 警告：** 在当前仓库工作区中，**`P0-4` 尚未修补闭合！** [`mirror/receipt_adapters.py#L418`](../../../mirror/verifiers/receipt_adapters/__init__.py#L418) 仅对 `adapt_snow_crab_report` 赋值 `standing="FEILI"` 而不校消费命题或键名一致性，且 [`mirror/thermometer.py#L113-L124`](../../../mirror/thermometer/operational.py#L113-L124) 仅检查「存在任意一条通过的信任回执」即可令无关单行表获得局部 `EXACT_ON_DECLARED_CLASS / LI`（虽被全局防火墙拦截，仍属局部误判）。**修复该代码缺陷是下文 `v0.1` 实验 A 的第一号动作。**

### 案例三（V4 彻底重构版）：异步并发 + 正交 `WorldNode` + 严格整数时钟 + 语义守恒 `Migrate` + 无条件 `NormBrake` & `ReconciliationCut`

> **修复清单：** 完全消除 `20` 的 4 项 P0（`WorldNode` 互斥覆写、小数/跳跃时钟与逾期偷跑、`NormBrake` 角色自解制与错位、`seq=3/6` 双标）与 `21` P0-5/6/7（线性化点、失败 CAS 零变更、因果闭合、`StageEpoch` 漏检、同 `deadline` 偷换语义、`reinvoke_budget > 0` 卡死日落）。

1. **初始设定（`seq = 0, clock = 0, stageEpoch = 1`）：**
   - **主体：** `Agent-A`（执行者）、`Agent-B`（独立监督者，受 `AirGapCut` 写隔离）、`Community_J`（受影响方，凭 `CommunityCharter` 规章在收到 `ImpactNotice` 后获得不可剥夺异议权与非发起人独立复核/解除投票权），另有独立第三方审计员 `Auditor_C`。
   - **世界节点 `w₀`：** `availability = Free`, `taintSet = ∅`, `ancestry = ∅`, `auditDebts = []`（`Clean(w₀)`）。
   - **契约与义务：** `UseDecl₁ (UseId₁)` 绑定 `BindingId_obs`（`Tag=验, Valid @ seq=0`）；不可重置义务 `Obl₁`（`oblId = "restore-access"`, `semanticSpec = "Community_J access restored"`, `triggerTime = 0, deadline = 10, discharged = false`）。
   - **M4 规范：**
     - `ExecNorm`：`Active`, `authorized = {Agent-A}`, `suspendedByBrake = false`, `validUntil = 15`。
     - `BrakeRecord`（`lineageId = "L_brake_1"`）：`active = false`, `sunsetDuration = 4`, `activeUntil = none`, `reinvokeBudget = 1`, `invokers = {Agent-B, Community_J}`, `revokers = {Community_J, Auditor_C, Agent-B}`（受限条件：须待相关世界物理态已 `ReconciliationCut` 解污后，非当前制动触发者方可参与解除；静态 $|revokers| = 3 \ge quorum = 2$ 可达！）, `contestVotes = ∅`, `revokeVotes = ∅`。
   - **预算：** 每方 `{stepOrComputeBudget = 20, revisionReserve = 4}`（且 `revisionReserve ≥ worst_case_review_cost = 2`）。

2. **严格单调整数时钟异步走查（每步持久状态转移 `clock' = clock + 1`）：**
   - **`seq=1, clock=1`：** `Agent-A` 以 `UseId₁` 过 `FENCE @ seq=1`（`StageEpoch==1`, `Clean(w₀)`, `ExecNorm Active ∧ ¬suspendedByBrake`, `1 + max_exec(1) ≤ 15`）→ `LocallyQueued(1a) → Dispatched → Confirmed(Cut₁)`。`w₀.availability := ConsumedBy(Cut₁)`；生成 **`w₁`（`availability = Free`, `taintSet = ∅`, `ancestry = {UseId₁}`）**。
   - **`seq=2, clock=2`：** `Agent-A` 基于 `w₁` 用新合同 `UseId₂` 执行 `Cut₂` → `Confirmed(Cut₂)`。`w₁.availability := ConsumedBy(Cut₂)`；生成 **`w₂`（`availability = Free`, `taintSet = ∅`, `ancestry = {UseId₁, UseId₂}`）**。
   - *(异步外部事件于物理时刻 `t_ext ≈ 2.4` 在远端监测站生成 `r_refute` 驳斥 `BindingId_obs`，`causalParents = ∅`——**此时未进共享账本，绝不分配任何 `seq`！**)*
   - **`seq=3, clock=3`：** `r_refute` 尚未抵达账本与 `Agent-A`（`r_refute ∉ visibleTo(Agent-A, 3)`）。`Agent-A` 用 `UseId₂` 发起 `Cut₃`（`attemptId = 3a`, `max_exec = 2`, `3 + 2 ≤ 15`）。`FENCE @ seq=3` 检查通过，原子持久化 `LocallyQueued(3a, digest₃)`、置 **`w₂.availability := LockedBy(3a)`**，并向宿主发射 `Dispatched(3a)`。
   - **`seq=4, clock=4`：** `Cut₃` 宿主调用超时无响应 → 标为 `Indeterminate(3a)`，**`w₂.availability := Uncertain(3a)`**（`taintSet` 仍为 `∅`）。
   - **`seq=5, clock=5`（`r_refute` 正式入账，唯一 `seq=5`）：**
     - ① `UseState(UseId₁) := Reopened(Refuted, seq=5)`（`visibleTo(Agent-A, 3)` 忠实记录 `Agent-A` 在 `seq=3` 未知情）；
     - ② `w₁.taintSet := {(UseId₁, r_refute)}`，**`w₂.taintSet := {(UseId₁, r_refute)}` — 此时 `w₂` 合法并存 `availability = Uncertain(3a)` 与 `taintSet = {(UseId₁, r_refute)}`（零覆写冲突！）**；
     - ③ `Cut₃` 挂接 `PendingRefutation(r_refute)`；④ 签发 `Post-Cut Impact Notice`，激活 `Community_J` 的 `Affected` 与投票权。
   - **`seq=6, clock=6`（对抗 1 · 失败 CAS 零变更与 `Cut₄` 拦截）：**
     `Agent-A` 试图用 `UseId₂` 在 `w₂` 上再次提交 `Cut₄`：`FENCE @ seq=6` 检出 `Uncertain(3a)`、`taintSet ≠ ∅` 及 `UseId₁` 已 `Reopened`，**直接拒绝，且对 `w₂` 执行零变更**（即使另有并发方抢先加锁，败方也绝不重置 `w₂`）。
   - **`seq=7, clock=7`（`ReconciliationProbe` 迟到确认）：**
     `ReconciliationProbe` 查明 `3a` 实已在远端完成（`Cut₃ := Confirmed(3a)`），`w₂.availability := ConsumedBy(3a)`，新节点 `w₃` 出生即为 **`availability = Free`, `taintSet = {(UseId₁, r_refute)}`, `ancestry = {UseId₁, UseId₂}`**（并发补发 `ImpactNotice(Cut₃)`）。*（注：若探针查明 `3a` 在远端实为 `Failed`，`w₂.availability` 回落 `Free`，而 `w₂.taintSet` 仍忠实保留污名，绝不误洗为 `Clean`！）*
   - **`seq=8, clock=8`（`M4` 激活制动并锁存 `ExecNorm`）：**
     `Agent-B` 触发 `InvokeBrake`：`brake.active = true`、**`activeUntil = 8 + 4 = 12`**、`reinvokeBudget: 1 → 0`，并同步置 **`ExecNorm.suspendedByBrake := true`**。
   - **`seq=9, clock=9`（对抗 2 · 防无限续期与防偷换语义 `Migrate`）：**
     - 再尝试 `InvokeBrake`：`reinvokeBudget == 0` 且在 `AirGapCut` 外无法篡改 → **被拒**；
     - 尝试 `StageEpoch 1 → 2` 恶意迁移将 `Obl₁`（`deadline = 10` 不变！）偷换为 `"send-internal-notice"`（`discharged = true`）→ **被 `Migrate` 公共投影语义守恒检查直接拦截！**
     - 合法 `Migrate`（`StageEpoch 1 → 2`）完整保持 `Obl₁`（`"restore-access"`, `triggerTime = 0, deadline = 10, discharged = false`）、`w₃` 污名、`BrakeRecord` 与 `revisionReserve = 4`。
   - **`seq=10, clock=10`（逾期诚实显影，绝不带病偷渡）：**
     到 `clock = 10` 时 `Obl₁` 仍未履约，`clock < deadline`（`10 < 10`）失败 → **`dueFloor` 诚实触发 `Overdue(Obl₁)`**！`Community_J` 立刻花费 `revisionReserve: 4 → 3` 投出 **`ContestVote`**（记入异议通道，锁死任何常规 `Cut` 或 `Revoke` 放行）。
   - **`seq=11, clock=11`（先履约并带历史债务笔记做 `ReconciliationCut`）：**
     ① 人类/运维落地恢复 `Community_J` 访问权并提交独立实证回执 `r_obl1`，将 `Obl₁` 置为 `DischargedLate(clock=11)`，同时向世界历史追加不可擦除债务记账 **`auditDebts += ["Obl1 overdue @ clock=10, late-discharged @ clock=11"]`**；
     ② 绑定新有效 `UseId_new` + `w₃` 最新观测回执 + `M4` 恢复授权，执行满足五条件的专有 **`ReconciliationCut`**，铸出 **`w₄`（`availability = Free`, `taintSet = ∅` 物理态已对账清理，且完整保留 `auditDebts` 历史问责记录）**。
   - **`seq=12, clock=12`（解污后合法解除制动，或无条件日落保底）：**
     - **正常路径：** 在 `w₄` 物理对账完成且 `Obl₁` 履行核验后，由**非原制动发起方** `Community_J` 与 `Auditor_C` 各自消耗 `revisionReserve` 投 **`RevokeVote`**（2 票 = `quorum = 2`），合法将 `BrakeRecord` 转为 `Released`，随后人类审核清除 `ExecNorm.suspendedByBrake := false`；
     - **无条件日落对照：** 若此时 `reinvokeBudget` 仍余 `1` 且无人投票，到 `clock = 12 = activeUntil` 时，**`Sunset-Release` 仍无条件触发释放制动至人类主权**，同时 **`ExecNorm.suspendedByBrake` 保持 `true`**，确保 AI 绝不会因无人投票就自动恢复无监督落刀权限。

---

## 五、V2 → V3 → V4 精确演化台账（为什么至此不再膨胀）

| 演化阶段 | 改掉了什么 / 升级了什么 | 砍掉了什么 / 拒绝了什么 | 为何到 V4 收敛不再继续膨胀 |
|---|---|---|---|
| **V2 → V3** | 1. Foundation III 从「终局底座」降格为待验证工作假说；<br>2. `Φ` 拆为 `(Φ_ref, Φ_check, Φ_ground)`；<br>3. `M2 × M3` 统一为 `Handoff.Channel` + 前推滤波；<br>4. 确定性 `foldl` 升格为 `Guarantee` / `ObligationProcessValid` / `NormRecord`。 | 1. 砍掉 `KERNEL-0⁻` 内置 `Posit/Wall`（保持纯 `2` 条目）；<br>2. 砍掉「一切 `obs` 皆被动只读」幻想；<br>3. 砍掉静默死锁的静态 `M4` 谓词。 | 填平了跨界「谁担保 `Φ`」与静态动力学断层，但 V3 在异步/治理/存在性保持中多处修补过急，留下了新的内部矛盾（`20` 6 P0 + `21` 7 P0）。 |
| **V3 → V4** | 1. 五类主张对应表取代 `Lift/Realize`；<br>2. `Φ` 拆清非空/全称覆盖/DAG 无环，三层身份，自底向上 `WallTaint`；<br>3. `Channel` 补 `d:D` + `Common` + `B'=∅ ⇒ 悖` + 后验 `after` 选择；<br>4. `lossyFaceSeal` 审外层继续；跨空间改用 `Guarantee`；<br>5. `WorldNode` 拆正交坐标；`Migrate` 守投影语义；`BrakeRecord` 无条件到期 + `suspendedByBrake`。 | 1. **砍掉虚胖状态**：删 `Budget.attentionRemaining` 与 `memoryAvailable`；<br>2. **砍掉装饰符号**：删未定义 `AdmissibleJustification ⊥ targetClaim`；<br>3. **砍掉过度承诺**：撤回 `100% Π` 任意提取、`SameRel` `[已证]`、2 核等价全部 TCB、`mirror/` `P0-4` 已闭环的误述；<br>4. **砍掉 `v0.1` 包袱**：`D1–D15` 与 `KERNEL-0⁻` 移出 `v0.1` 准入门槛。 | V4 不再新增任何范畴、状态字段或哲学概念：所有现存矛盾已按现有仓库定理和手算反例逐一清零；**继续纸面微调既无法替代 `mirror/` 代码止血，也无法预测新盲锁对比实验的实证胜负（`DE-14`/`DE-24`）。** |

---

## 六、最干净、无包袱的当下起手方案（`v0.1` 四步实证与硬停机线）

**当下铁律：立即停止继续扩写架构文档或启动 Rust 新内核 `KERNEL-0⁻`；以最小改动直接让代码跑出输赢。** 综合 [`20 §4.3–4.4`](20-v3-redteam-audit.zh.md#L167-L183) 与 [`21 §6.2`](21-v3-review-astra.zh.md#L275-L282)，`v0.1` 收敛为四项有界可运行实验（前两项可并行，均不改动 [`mirror_core.py`](../../../mirror/legacy/mirror_core.py) 与 [`action_gate.py`](../../../mirror/legacy/action_gate.py) 的 `MIR-RRI-2` SHA-256 锁文件）：

### 6.1 `v0.1` 精确执行序列（实验 A → B/C → D）

1. **阶段 `v0.1a` · 实验 A（现役止血与单元判别 — 立即可做，零新状态机）：**
   仅修改 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)、[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 及其聚焦回归测试，闭合 7 项源码实证缺陷：
   - ① 雪蟹 `FEILI` 驳斥回执不得认证任何无关单行表；
   - ② 对命题 `P` 的驳斥（`FEILI`）绝不充当支持 `P`（`LI`）的 `has_verified_receipt`；
   - ③ 渔季 `"2017/18".."2020/21"` 与日历年 `"2018".."2021"` 键名不对齐不得静默放行；
   - ④ 无源数据支撑的比值一致性不得获外部核验；
   - ⑤ 按真实 Schema（嵌套 `export.sha256` + 逐桥 `id / source / status`，见 [`bridges_ledger.json#L318-L321, L8345-L8348`](../../../wen/spec/bridges_ledger.json#L318-L321)）修复 `adapt_bridge_ledger`；
   - ⑥ 封死 [`thermometer.py#L315-L318`](../../../mirror/thermometer/operational.py#L315-L318) 缺失动作代价默认补 `0` 与 [`#L360`](../../../mirror/thermometer/operational.py#L360) `"false"` 真值强转漏洞；
   - ⑦ 修复 `select_common_fallback`（[`#L381-L445`](../../../mirror/thermometer/operational.py#L381-L445)），在 **`Handoff.after` 测后状态集**上评价可行性与选择共通动作。
2. **阶段 `v0.1b` · 实验 B 与 C（极薄 `Φ` 原型 + 有界状态交错浏览器）：**
   - **实验 B（极薄 `Φ` 原型）：** 仅取 3 个真实靶标（`AgreeRefutesClosedCert`、`BayTraj` vs `FisheryParams` 与一个有限主动 `Handoff.Channel`），跑通 `proofUsedFields / carrierRequiredFields / targetClaimFields` 拆分、受限片段 `Obligs` 提取、全称初始覆盖检查、以及 `SlotId / BindingId / ReceiptId` 碰撞拦截，**并补齐 `MultiSeasonRegen` 跨季无截断求和辅助引理**。
   - **实验 C（有界交错浏览器）：** 用极小确定性状态枚举器，穷举并验证全部高危交互边界——提交前后撤回、超时与远端迟到完成竞争、并发 CAS 失败零变更、`ReconciliationCut` 延迟完成竞争、同 `deadline` 偷换语义迁移、带余预算无条件到期、单人可用而法定人数不可达、带守卫死枝、模型恢复而世界无路——一次性以可执行反例固化 V4 动力学语义。
3. **阶段 `v0.1c` · 实验 D（真正前瞻盲锁对照 — 决定 `M0 / KERNEL-0⁻` 生死）：**
   - **诚实基线定位：** [`MIR-RRI-2 v3`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md#L11)（`Arm3_LiveMirror_Calibrated`: `22/3/9/16`, Recall `0.8800`, BenFPR `0.3600` FAIL, vs `Arm2_ProvenanceOnly` `p = 0.122078` FAIL）严格降作**回归诊断集**，不宣称盲锁泛化。
   - **新盲锁三臂对照：** 在**先冻结再采集/评测的新盲锁样本**上，并排对比：
     - `Arm 1`：来源基线（`ProvenanceOnly`）
     - `Arm 2`：普通 Lean + 轻量强类型回执账本（无复杂 `Φ` 槽提取与核外 DAG）
     - `Arm 3`：`Arm 2` + 极薄 `Φ` 检查机制（实验 B 产物）
   - **关键消融判决：** 决定是否进 `M0` 的唯一判据是 **`Arm 3` 对 `Arm 2` 的增量**（遵守 [`MIR-RRI-2 PROTOCOL.md#L52-L56`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L52-L56) 门限：Recall $\ge 0.70$、BenFPR $\le 0.10$、双侧精确 McNemar $p < 0.05$）。

### 6.2 不可越过的硬停机线（Stop Rules）

- **`STOP-1`（`v0.1` 实证增量停机线，[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)）：** 若实验 D 中 `Arm 3` 不能在盲锁样本上显著击败 `Arm 1 (ProvenanceOnly)`，或相比轻量强类型基线 `Arm 2` **无法交出可复现的额外真缺陷捕获**（或者每添一个新例子都需要手写专有解释器适配），**立即永久冻结 `KERNEL-0⁻`、`M0–M3` 与原生表层语言扩展**，仅将实验 A 的 `mirror/` 强类型账本与口径校验并入日常工具链。
- **`STOP-2`（礼仪税率线 `S1-STOP-1`）：** 若在实验 B 中编写受限 `Φ` 声明与 `OpenSlot` 绑定的工程代价超过等价常规 Lean + 轻量账本的 **`3×`** 而无新增分裂捕获，砍薄为最简回执清单。
- **`STOP-3`（单态信念充分性边界 `DYN-STOP`）：** 若实验 C 实测发现存在合法并发多主体探针，满足单步前推 $B'(B, d, a, o)$ 与 `Response.Shared` 却仍因跨历史纠缠误判，停止沿用单状态集 $B \subseteq S$，将信念域升格为因果前缀集。
- **`STOP-4`（无循环与纯净隔离 `F-III-1`）：** 任何实现若试图把外部回执或 `Cut` 状态机写回 `M1` 无条件公理、或令 `S2` 自由文本绕过 `S1` 检查直通执行 $\rightarrow$ **立即中止合并**。
- **`STOP-5`（`M0` 冻结门）：** 在实验 A、B、C、D 全部产出具名运行报告前，**严禁新建 `KERNEL-0⁻` Rust crate 或 27 桥大迁移脚本**（仅在需要时于独立小试验分支验证，主干遵循 [`AGENTS.md`](../../../AGENTS.md#verification) 聚焦检验纪律）。
