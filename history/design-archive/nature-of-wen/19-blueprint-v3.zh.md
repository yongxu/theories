# 原生《文》统一架构与动力学蓝图 V3（Convergence & Completeness Upgrade）

> **状态提示：** 本文已在 Cycle-B 双审（[`20`](20-v3-redteam-audit.zh.md)、[`21`](21-v3-review-astra.zh.md)）后修订并收敛至终定版 **[`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)**（V4 修复了 `TimedSim` 恢复保持、`WorldNode` 正交拆分、整数时钟、`NormBrake` 无条件日落与 `mirror/` 实态标注）。
> **日期：** 2026-12-17  
> **地位：** Cycle-A 三轨独立审计（[`17a`](17a-v2-cut-and-phi-audit.zh.md)、[`17b`](17b-v2-dynamics-completeness.zh.md)、[`18` Codex Astra High](18-v2-review-astra.zh.md)）对 [`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md)（下称 **v2**）暴露的全部 P0/P1 结构断层与反例的全面修正版（下称 **V3**）。  
> **工作区基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`  
> **认识论标注：** 全文严格区分 **`[已证]`**（`formal/Dao/` 零公理 `Init` 定理，直接核对源码）、**`[实证/读码]`**（仓内文件与数值核查）、**`[构造/规范]`**（V3 设计规格）与 **`[待验证/边界]`**（尚未写代码或未跑实证留出集的假设与停机线）。遵守 [`AGENTS.md`](../../../AGENTS.md) 与 [`DE-01`–`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)，零伪几何修辞。

---

## 一、V2 → V3 根源修正总表（逐项回应 `17a`、`17b`、`18`）

v2 准确诊断了历代《文》「非法坍缩 ↔ 过度割裂」的根病灶并提出 Foundation III（`理` + `事/验` + `Φ` + `契/责`），但三份独立审计共同揭示：**v2 只画出了静态职责边界，在「谁来担保 `Φ`」、「去 `Posit` 后的身份与效应闭合」、「测量反作用」、「`lossyFaceSeal` 恢复漏洞」、「非确定性/资源/异步/迁移动力学」、「`M4` 自身可纠错性」与「活 1D 交流」七处留下了真实断口或循环隐患。**

以下逐项给出 V3 的根源修正裁决：

| 审计编号与问题 | `17a` / `17b` / `18` 暴露的致命结构缺陷 | V3 根源修正裁决 |
|---|---|---|
| **0. 底座定性与主干重接**<br>（`18 §1, §5.1, §7`, `17b §0`） | v2 过早宣称 Foundation III 为「终局底座」，且没有证明 `M1–M4` 不可约性；同时仓库 `Dao.Core` / `Dao.Alignment` 已有更强的 `Guarantee.Simulation`、`Handoff.Covers`、`PersistentCompat`、`BrakeReview`、`Refinement`，v2 却还停在确定性 `foldl`。 | **撤回「终局底座」先验宣称，将 Foundation III 降格为待 `v0.1` 实证与对偶基线裁决的工作假说**；保留 `M1–M4` 作为清晰工程–语义职责分界（不宣称不可约性）；动力学主干直接升级接回 **`Guarantee.Simulation` + `Handoff.Covers` + `PersistentCompat`**。 |
| **1. `Φ` 验证悖论与空/循环证明**<br>（`17a §1`, `18 §3`） | v2 让 `Φ` 承担五项保持义务却未指定核验主体：全入 `M1` 则逼回 Foundation I（CIC 吞噬动力学）；全交非受信脚本则重开 `DE-27`/`P0-2`/`P0-3`。且 Astra 给出 `I(x,s):=False`（反例 B1）、`D:=Target`（反例 B2）、`Bridge` 仅覆正常路（反例 B3）、`BayTraj` 字段展开两难（反例 A2）。 | 将 `Φ` 改造为**三段无循环受检证书接口 `Φ = (Φ_ref, Φ_check, Φ_ground)`**，并增设三条前置非空/非循环/身份门槛；明确区分「证明实际消耗字段 / 构造完整载体字段 / 现实目标要求字段」三件事（见 §2.2）。 |
| **2. `Posit / Wall` 留核与否**<br>（`17a §2`, `18 §2.1`） | 从 `KERNEL-0` 砍掉 `Posit/Wall` 后，单一 `Π`-望远镜内部靠 de Bruijn 变量不撞车，但**跨定理独立陈述在 α-等价下撞车**（反例 A1：北湾 `6` vs 南湾 `6`），且 `WallTaint.hasEff`（[`CoproductAndCovering.lean#L671-L800`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）丢失传播纪律（反例 A3），`Φ` 实际上秘密重建了隐形 `Posit`。 | **最终裁决：`M1 (KERNEL-0⁻)` 维持纯 `2` 类条目（`Def \| IndDesc`），`posit_cone = ∅`，不把 `Posit` 塞回核内**；同时拒绝「只删不立」，在 `Φ` 中显式确立 **`OpenSlot := (BindingId, Tag∈{验,愿,闻}, Ty, TargetRef, Epoch, WallTaint)`** 代数与核外类型化依赖闭包（含 `hasEff` 阻断进纯 `理 [S1]`）。 |
| **3. `M2 / M3` 测量反作用**<br>（`17a §3`, `18 §2.2`） | v2 将 `obs` 视为纯被动只读并认为 `ScopedCharts` 不动 `World`。但 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)（`trace` 永久改轨道为 `odd`）、[`QuantumExactSlice.lean#L312-L331`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L312-L331)（`nonCommutingLudersDisturbs`）及反例 A4（取样杀死第 5 尾亲鱼）证明测量本身常改写世界。 | 保持 `M2`（动作/转移）与 `M3`（记录/范围/证据）分立，但改以 **[`Handoff.Channel`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L26) `(move, report)` 为基本测量接口**：一切写世界/耗资源的测量均属 **`M2` 动作 `a_probe`**，`M3` 接收其报告并按**前推滤波律 $B'(B,a,z)$** 更新；纯被动 `obs` 仅作受 `AirGapCut` 证明无扰动的特例（见 §3.3）。 |
| **4. `lossyFaceSeal` 恢复漏洞**<br>（`18 §2.3 反例 A5`） | `ExactSummary` 与 `Continuation.Same` 仅约束摘要纤维，不约束 [`lossyFaceSeal`](../../../formal/Dao/Core/Communication/SerialStream.lean#L301-L304) 的 `embed : Q → S`。当 `face(x,y)=x, step=id, P(x,y)=(x=true), embed(b)=(!b, false)` 时，全部已有检查皆绿，退栈后答案仍从真翻假。 | 为一切有损封口新增强制条件：**`∀ z ∈ range(face), face (embed z) = z`**；若退栈改变后续语言或动作集合，须直接证 **`SameRel x (embed (face x))`** 或 **`Handoff.Covers`**（见 §3.2）。 |
| **5. 非确定性、随机、资源与期限**<br>（`17b §1`, `18 §4.1–4.2`） | v2 `Synced↔ResetsOn` 在死锁下空真且未计裕度/期限；`Continuation.Same` 用确定性 `foldl`（`May` 迹混淆分支）；`ScopedCharts` 免费空转消耗时间；`Φ` 缺双向/随机模拟。 | 升级为：① **`NonVacResetsOn / RelSynced`**（守卫非空+`TimelyOK`）；② **`Guarantee.Simulation` / `SameRel (Gfp BisimOp)`** 与 **[`RationalStochasticSlice`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L440-L458) `RatFinKernel`**（`T·ε` 界）；③ 一级运行 **`Budget`** 向量与单调扣费 `ScopedCharts`（只回滚 `Epi`，不回滚时间与预算）；④ 按极性分向的 **`TimedSim` (`Lift` vs `Realize`)**（见 §3.1–3.2）。 |
| **6. 异步并发与迟到回执**<br>（`17b §2`, `18 §4.3`） | 缺 `Authorized → Submitted` 原子围栏、缺多跳世系污名继承、`Indeterminate` 悬空；且若按 `eventTime` 事后重排历史，会把当时主体未见消息混入前缀（混淆 `PrefixSplit`）。 | 显式区分 `eventTime / receivedTime / visibleTo(agent,t) / causalParents / actionId / attemptId / epoch`；增设单序列 CAS **`FENCE`**、**`WorldNode.inherited_uses / TaintStatus`**、`Indeterminate → ReconciliationProbe` 出口与 **`ReconciliationCut`** 合法解污（见 §3.4）。 |
| **7. 运行中演化迁移与 `M4` 可纠错**<br>（`17b §3–4`, `18 §4.4–4.5`） | `Continuation.extensionIff` 仅管同状态空间加法扩展，管不了换状态类型/删转移/未决义务（反例 C4 升级重置期限）；`M4` 仅给静态谓词，重演 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) 的表决死锁（`noQuorumAfterInvocation`）与无限续期（`repeated`）。 | ① 演化采用 **`StageEpoch` 快照隔离 + 显式 `Migrate`** 关系，强制 [`ObligationProcessValid.nonResettable`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L108-L115) 与 `Handoff.Covers`（§3.5）；② `M4` 升级为可执行 **`GovernanceProcess` (`NormRecord`)**，分四层核验（含 [`PersistentCompat`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L750-L766) 与 `revisionReserve` 防 [`erosionRefutesTimelyCorrection`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035)），以 **`AirGapCut` + 非对称双宪法底**在深度 1 终止元回归（§3.7）。 |
| **8. 活 1D 串行交流的精确归属**<br>（`17a §4`, `18 §2.4`） | v2 把 `SerialStream` 符号步进与 `mirror/` 聚焦散落在角落；且 `surjectiveStreamNeverSyncs` 仅排除了固定广播词，未排除历史自适应双向同步（反例 A6：`w = x xor y`）或单射非满射重置（`s ↦ 2*s`）。 | 不增设第 5 范畴；将活 1D 串行交流立为**横跨四模块的活协议**：`M1` 管消息/承诺语义，`M2`（模态 2A 认识流 + 模态 2B `Cut`）管发送/接收/打断/更正事件，`M3` 管 `visibleTo` 历史/焦点商/特例 `RelSynced`，`M4` 管发言/异议/撤回权；`mirror/ ↔ 说/thermometer ↔ Φ ↔ M4/M2` 构成人机聚焦闭环（§3.6）。 |

---

## 二、完整且无循环的范畴与耦合架构（V3）

### 2.1 四元语义职责与 `Φ` 受检接口定义（不宣称先验不可约）

依据 [`18 §5.1`](18-v2-review-astra.zh.md#L743-L758)、[`17a`](17a-v2-cut-and-phi-audit.zh.md#L16-L22) 与 [`17b`](17b-v2-dynamics-completeness.zh.md#L12-L23)，V3 保留清晰的四分职责边界与显式解释契约，**同时撤回「已证明绝对不可约」的过度宣称**，将其视为可由工程与数学共同核查的模块化接口：

| 元范畴 / 桥梁 | 核心原问 | V3 精确边界与核查接口 | 绝不可越过的禁区 |
|---|---|---|---|
| **M1 · 理 (`Form`)** | 凭形式规则与显式参数能推出什么？ | `KERNEL-0⁻`（`7` 项 / `5` 层级 / `5` 转换 / **纯 `2` 条目 `Def \| IndDesc`**，`posit_cone = ∅`），Key 1 (`NbE`) + Key 2 (`Subst`) 同字节核验，Key 3 单向 Lean `1:1` 导出；负责纯定理、过程性质（如 `Guarantee`/`Handoff`/`ObligationProcessValid`/`ControlReach`）、**`Φ_ref` 模型间精化定理**与**有限检查器 `Φ_check` 的一次性可靠性证明**。 | 严禁内置 `Posit`、`Wall`、`WorldToken`、运行时 `Cut` 状态机或外部世界公理；严禁把外部回执或 `S2` 文本升格为无条件公理（`验 ⊭`）。 |
| **M2 · 事／流 (`Process & World-Cut`)** | 什么可能发生、谁触发了哪个动作、如何消耗预算与不可逆落刀？ | 运行态上的受控转移与并发调度：<br>· **模态 2A（认识与 1D 交流流）：** 无 `WorldToken` 的 `ScopedCharts`（只回滚 `Epi`，单调扣除 `clock` 与 `Budget`）与消息事件（`Send/Receive/Correct/Challenge`）；<br>· **模态 2B（世界与主动测量动作）：** 主动探针 `a_probe`（`Channel.move`）、`ReconciliationProbe`、`Migrate`、及受仿射 `WorldToken` + 单序列原子 `FENCE` 守卫的 4 态 `Cut`（`Prepared → Authorized → Submitted → Confirmed \| Failed \| Indeterminate`）。 | 严禁把主动写世界的探针伪装成无副作用读取；严禁在模态 2A `scope` 内触碰 `WorldToken`；严禁跳过 `FENCE` 直接 `Submitted`。 |
| **M3 · 验 (`Observation, Channel-Report, Cover & Receipt`)** | 各主体在各时刻实际上能看见什么，凭历史、覆盖与回执能分辨什么？ | 维护非副作用读出与观测后验：<br>· 主体因果可见历史 `visibleTo(agent, t)`（`eventTime`, `receivedTime`, `causalParents`）；<br>· [`Handoff.Channel.report`](../../../formal/Dao/Core/Kernel/Handoff.lean#L26) 产生的后验可达集合 `after`、`Range` 与前推信念 $B'(B,a,z)$；<br>· `CoverSite` 交叠粘合、`FiniteLog`、`SameRel` / `Handoff.Covers`、`Alt` 对比集；<br>· 不可变非二值 `RealityReceipt` 账本与 `WorldNode.taint` 世系污名传播。 | 严禁以事后补全记录倒充当时 `visibleTo` 前缀（防 `PrefixSplit` 误判）；严禁将局部截面冲突与全局无解混为一谈；严禁无极性/口径校验的回执入账（`P0-4`）。 |
| **M4 · 契／责 (`Governance, NormRecord & Attribution`)** | 谁有权立目标、容差底线在哪里、谁能实时质疑、制动与改制？ | 独立规范参数与**可执行治理过程 `GovernanceProcess`**：`愿`（阈值与容差 `NormRecord`）、`闻`（来源署名）、以及经四层核验的权责状态（`Nominal / Feasible / PersistentCompat / Procedural Liveness`）：`Authorized`、`Committed`、`Affected`、`CanContest / CanRevoke`、`InvokeBrake`、`CastVote`、`Review`、`Release`，独立预留 `revisionReserve` 预算。 | 严禁由 `M1–M3` 自动编造 `愿` 数值或擅自替人定目标（`独 ⊭`）；严禁写入不可达撤销门或允许原触发者无限重置期限的制动器（[`BrakeReview`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)）。 |
| **耦合桥 · `Φ` (`Checked Interpretation`)** | `理` 中的形式模型凭什么、在什么边界下对应这片现实 `事/验`？ | **三段式受检证书对象** `Φ = (Φ_ref, Φ_check, Φ_ground)`，绑定不可变 `UseDecl (UseId)`、显式 `OpenSlot` 与类型化依赖图（含 `WallTaint`），并实时派生 `UseState`。**`Φ` 自身无终审签章权，只向 `M4/M2` 提交可逐项核查的准入证明包。** | 严禁空关系 `I=False` 自证、严禁将待证目标 $P$ 塞入 $D$ 自证、严禁以非受信脚本绕过 `Obligs(Φ_ref)`、严禁跳过 `decompile()` 源保真检查。 |

### 2.2 `Φ = (Φ_ref, Φ_check, Φ_ground)` 完整结构与非循环分解

为彻底破解 `17a §1` 与 `18 §3` 指出的 `Φ` 验证悖论（既不能把动力学塞回 `M1`，又不能放任非受信脚本漏槽），V3 将 `Φ` 的核验切分为**严格单向、零缺口的三段责任链**，并固定结构化接口：

```text
InterpretationCertificate (UseDecl : UseId, immutable at StageEpoch) {
  -- 0. 身份、模型与依赖闭包 (接管原 Posit / Wall 全部非类型责任)
  faceId, rootId, formalModel, targetModel, targetClaim, admittedDomain, stageEpoch
  openSlots : List OpenSlot
    where OpenSlot := (BindingId : Hash, tag ∈ {验, 愿, 闻}, ty : FaceIdExpr,
                       targetRef : WorldRef, epoch : Nat, taint : WallTaint)
  depEdges  : DAG(BindingId → UseDecl)   -- 核外类型化反向失效图; hasEff=true 禁入纯理 S1

  -- 1. 三项前置刚性门 (破除 18 反例 B1, B2, A1)
  preconditions :
    (a) nonVacuity     : ∃ x, TargetInit x ∧ (∃ s, ModelInit s ∧ I(x, s))
    (b) nonCircularDom : AdmissibleJustification(admittedDomain) ⊥ targetClaim
    (c) bindingDisjoint: distinct (targetRef, epoch) ⇒ distinct BindingId

  -- 2. 三段受检核验链 (破除 Φ 悖论与 18 反例 A2, B3)
  phiRef    : M1_ProofCert       -- M1 双核检查 + decompile() + 变异门
  phiCheck  : FiniteCheckerCert  -- Lean 证过可靠性的有界检查器输出 (Obligs, CutMask, RatEps)
  phiGround : GroundingBundle    -- S1 ReceiptAdapter 四重绑定 + C09 运行回放 + Bridge 假设

  -- 3. 混合结果准入级 (18 §5.2，允许不同槽位分处不同等级，禁洗白 ExternallyAssumed)
  slotStatus : Map BindingId (FormallyProved | CheckedOnFiniteDomain |
                              EmpiricallySupported | ExternallyAssumed | Unresolved | Refuted)
}
```

**三段核验的严格职责切分与「三件事区分」（回应 `18 反例 A2`）：**

1. **`Φ_ref`（由 `M1 = KERNEL-0⁻` 双核 + `decompile()` 核验，零世界公理）：**
   仅核验**静态形式模型间精化定理** $W_{\text{spec}} \Rightarrow L_M$（包含五个保持项中的形式部分：① 良型前提代入 $\sigma_{\text{prem}}$ 与结构字段展开、② 依主张极性分向的 `TimedSim` / `Guarantee.Simulation` 模拟、③ 模型间观察保持、④ 结论搬运 `I(x,s) ∧ P_M(s) ⇒ Q_spec(x)`、⑤ 在给定 $(R_{\text{spec}}, q_{\text{spec}}, D_{\text{spec}})$ 上的 `FiniteLog.exactRange` 与 `SameRel` / `Handoff.Covers`）。
   - **彻底解决 `18 反例 A2`（`BayTraj` 字段展开两难）：** `Φ_ref` 强制明确标出三份不同清单——**`proofUsedFields`**（如 `bayStockConservation` 仅消耗 `harvestLe`）、**`carrierRequiredFields`**（构造完整 `BayTraj` 实例必须给出的 5 字段）与 **`targetClaimFields`**（当前现实主张所需子性质，如 `BayTraj.balance`）。要削弱载体要求，**必须在 `M1` 另立弱化定理，严禁靠隐式删减回执槽偷渡。**
   - **防 `P0-2`/`DE-27`：** 送入 `M1` 的 `Φ_ref` 规范字节必须先过独立 `decompile()` 逆投影 + 语义变异测试，杜绝证明器自造 `expected_ty`。
2. **`Φ_check`（由在 `M1`/Lean 中已证可靠性的有限检查器在 `S1` 执行）：**
   - **`S1 Obligs(Φ_ref)`：** 确定性解析已过 `M1` 双核的 `Φ_ref` AST 外层 `Π`-望远镜，**100% 机械提取全部未闭合前提槽位与结构体约束**，强迫 `UseDecl.openSlots` 一一绑定（禁手工漏填 `Vec<BridgePosit>`）。
   - **有界有限证书核查：** 对有限状态域与有限核（如 [`Refinement.cutMaskAndTaintPathMutex`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1092-L1100) `checkCutMask` / `checkTaintPath`、[`checkRatEpsQuotient`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L458)、`CoverSite` 有限交叠相容性、转移图 `ControlReach`），直接运行**已在 Lean/`M1` 证明过 soundness 的确定性检查器**，输出 `CheckedOnFiniteDomain` 证据；从而无需在活会话中构造巨大 CIC 依值项（[`18 §3.3`](18-v2-review-astra.zh.md#L462-L466)）。
3. **`Φ_ground`（由 `S1 ReceiptAdapter` + `C09` 执行回放 + `M4` 预注册锚定）：**
   - **`S1 ReceiptAdapter` 四重校验（封 `P0-4`）：** 逐槽重算验证 `BindingId + FaceId` 匹配、极性 `Supports`（禁 `Refutes` 冒领）、口径/单位/历年 vs 渔季对齐、有效窗未过期，且满足**预注册时序锁 `epoch(PreReg) < epoch(Receipt)`**；
   - **`C09` 可执行精化通道（封 `DE-28`）：** 对宿主可执行代码，核验 `dropped_clauses == 0` 且在指定运行域上 `source == trace == kernel_eval == host_wasm`；
   - **诚实残留承诺：** 未被形式证或实测覆盖的桥梁（如「宿主 WASI 按规范执行」或「未见写边未遗漏」），永久记为 `ExternallyAssumed`，**留在最终应用结论条件中，严禁洗白为 `FormallyProved`**；唯有 `M4` 可在显式风险授权下决定是否带此假设行动。

### 2.3 V3 完整无循环依赖与系统闭环架构图

修正 v2 原图将 `Φ` 误置于 `World → M1` 之间的错误，补齐 `17b §5.1` 查出的全部 6 条缺失反馈边与 `18 §5.3` 最小强制路径：

```text
                ┌─────────────────────────────────────────────────────────────────────┐
                │          外部世界 World (P_world, Reach, 随机/物理响应, 外部宿主)      │
                └─────┬─────────────────────────────────────────────────────────▲─────┘
                      │ ① 物理碰撞 / 测量报告 / 外部回执                         │ ⑤ 原子 Cut 落刀 (S1 最小强制路径
                      │   (经 P0-4 四重强校验; 时序锁 PreReg < Receipt)          │    FENCE: Clean WorldToken +
                      ▼                                                         │    UseState Valid + M4 Active)
┌─────────────────────┴───────────────────────────────────┐                     │
│  M3 · 验 (Observation, Channel.report, Cover & Receipt) │◄─[Indeterminate 对账]┤
│  · visibleTo(agent, t) 因果前缀 (禁事后追溯伪造)          │                     │
│  · Handoff.Channel.report 后验 Range / 前推信念 B'      │   ┌─────────────────┴────────────────────┐
│  · CoverSite / FiniteLog / SameRel / Covers / Receipt   │◄─►│ M2 · 事/流 (Process, Channel & Cut)    │
│  · WorldNode.taint 世系污名传播与 ImpactNotice          │   │ · 模态2A: ScopedCharts(扣clock/Budget)  │
└──────▲────────────────────────────────────────┬─────────┘   │          + 1D 活交流事件(Send/Challenge) │
       │                                        │             │ · 模态2B: a_probe(Channel.move) +       │
       │    ┌──────────────────────────────┐    │             │          4态 Cut + Migrate + WorldNode  │
       └───►│ Φ · 受检解释接口 (无终审权)    │◄───┼─────────────┴──────────────────┬─────────────────────┘
            │ · OpenSlot(BindingId) + Taint│    │                                │
            │ · 3前置门(非空/非循环/身份)   │    │ (② 不可变 UseDecl              │ (单调消耗 clock &
            │ · Φ_ref (M1) + Φ_check (S1)  │    │   + 实时重算 UseState)           │  Budget 向量)
            │   + Φ_ground (Adapter/C09)   │    │                                ▼
            └───────▲──────────────────────┘    │                   [Budget & TimeEnvelope 预算/期限]
                    │ (M1仅产静态精化与          │                                │
                    │  检查器soundness证明;      │ (⑤' 撞墙/分裂/逾期触发演化;    │
                    │  World永不回写M1公理)      │  StageEpoch 快照隔离)          │
            ┌───────┴──────────────────────┐    ▼                                │
            │        M1 · 理 (Form)        │  ┌──────────────────────────────┐   │
            │ · KERNEL-0⁻ (Pure 2-Entry)   │  │     ⑦ 演化 (Evolution)       │   │
            │ · Guarantee / Handoff /      │  │ · 解字 ──► M3 (恢复细切片)    │   │
            │   ObligationSpec / Control   │  │ · 开维(外生probe) ──► M3+Φ   │   │
            │   Reach / Φ_ref / Φ_check    │  │ · 凝结(+c_drift) ──► M1+M3   │   │
            └───────────────▲──────────────┘  │ · 退(只增纪年) ──► M3/M2+M4  │   │
                            │                 └──────▲────────────────┬──────┘   │
                            │                        │ (M4 裁决        │ (ImpactNotice /
                            └────────────────────────┤  退 vs 开维)    │  死锁/违约/RepresentationGap)
                                                     │                ▼          │
            ┌────────────────────────────────────────┴───────────────────────────┴──┐
            │    M4 · 契/责 (GovernanceProcess / NormRecord: 愿, 闻, 权责四层核验)    │
            │  · 有限 valid_until + 递减 reinvoke_budget + 真 enabled ContestVote   │
            │  · 独立 revisionReserve 预算 (防 erosionRefutesTimelyCorrection)       │
            │  · 底层双锚终止: AirGapCut (写隔离) + (Fail-Closed / Sunset-Release)   │
            └───────────────────────────────────────────────────────────────────────┘
```

### 2.4 零循环依赖与零 TCB 绕过证明

**1. 依赖有向无环图（零循环证明 `[构造/规范]`）：**
将依赖拆为两条严格单向轴——**定义/真值信任轴**与**运行时控制流**：
- **真值与逻辑定义依赖 DAG：**
  $$\emptyset \longrightarrow \text{M1 (`KERNEL-0⁻`)} \longrightarrow \Phi_{\text{ref}} \text{ (在 M1 内)} \longrightarrow \mathrm{Obligs}(\Phi_{\text{ref}}) \text{ 与 } \Phi_{\text{check}} \text{ (S1 只读)} \longrightarrow \Phi_{\text{ground}} \text{ (结合 M3 回执与 M4 预注册)} \longrightarrow \text{M2 准入检查}$$
  - **不存在 `World / M3 / M4 / Evolution → M1 公理` 的反向边：** 外部世界回执（哪怕通过 `P0-4`）、演化 `开维`、或 `M4` 授权，**永远只填入 `Φ` 外部绑定槽或生成新的 `M1` 闭合条件定义（`Π Δ, ...`）**，绝不能向 `M1` 注入无条件公理。
  - **不存在 `Φ ↔ ReceiptAdapter` 自证循环：** `Φ_ground` 对 `Φ_ref` 提取的每个 `BindingId` 要求独立的 `ReceiptAdapter` 口径检验，且受时序锁 `epoch(PreReg(UseDecl, M4_threshold)) < epoch(Receipt)` 约束——回执不能反过来修改其自身的容许域 $D$ 或目标 `targetClaim`（封 `DE-14`/`DE-24`）。
  - **不存在 `M1–M3 → M4 价值推导` 循环：** `M1–M3` 仅能发现 `M4` 的工具性违约（安全保底失效）、控制死锁（`noQuorumAfterInvocation`）或代表性缺口（`Affected \ CanContest`），并触发 `Fail-Closed / Sunset-Release` 暂停；**新价值目标 `愿'` 只能由外部人类主体提交新 `NormRecord` 产生，严守 `独 ⊭`。**

**2. 零 TCB 绕过证明（封死 `WIR-1`、`P0-1..P0-4`、`DE-27`、`DE-28`）：**
- **不以非受信 `WIR-1` 替受信执行护栏：** 仿射 `WorldToken`、`StageEpoch` 检查、期限与预算扣除、以及 `M4 NormRecord` 有效性与 `UseState == Valid` 检验，**不再降落进 `M1` 的 `Prelude-0` 抹平项**，而是由 `M2` 进入宿主前的 **`S1` 最小强制路径（原子 `FENCE`）**在发射瞬间亲自复核（`18 §5.3`）。
- **`S2` 零免检直通：** 自由文言、`mirror/` 提议器、`decompile()` 前的草稿解析与 LLM 生成的 `Interpretation` 提议器均在 `S2`；任何提议进入执行必须同时通过：`M1` 双核同字节校验 + `decompile()` 源保真 + `S1 Obligs(Φ_ref)` 100% 槽位覆盖 + `S1 ReceiptAdapter` 四重校验 + `S1 FENCE` CAS 锁定。

---

## 三、完整动力系统规格（V3）

### 3.1 统一运行态 `RuntimeState` 与事件字母表

遵照 [`18 §5.4`](18-v2-review-astra.zh.md#L839-L872) 与 [`17b`](17b-v2-dynamics-completeness.zh.md#L74,L118)，V3 统一在单一显式运行态上定义系统演化（不含 `M1` 核内）：

```text
RuntimeState {
  world          : WorldNode(w_id, parent_cut, inherited_uses : Set UseId, taint : TaintStatus)
  epistemicStates: Map AgentId (ScopedState Epi F)
  agentHistories : Map AgentId (CausalLog)   -- 维护 eventTime, receivedTime, visibleTo(agent, t), causalParents
  pendingMsgs    : List SerialMsg            -- 1D 活交流在途消息
  pendingActions : Map ActionId CutRecord    -- (actionId, attemptId, stageEpoch, status)
  evidenceLedger : ReceiptLedger             -- 只增非二值回执 + BindingId 反向索引
  obligations    : List ObligationRecord     -- 非可重置触发时间与截止期限 (ObligationSpec)
  governanceState: List NormRecord           -- M4 活性/日落/重触发预算/异议票状态机
  budgets        : Map AgentId Budget        -- {timeRemaining, computeRemaining, memoryAvailable,
                                             --  attentionRemaining, revisionReserve}
  clock          : Nat                       -- 单调外部物理时钟 (clockUnitStep)
  stageEpoch     : Nat                       -- 当前不可变结构版本纪元
}
```

**五大合法事件族：**
- **交流事件（模态 2A + `M3/M4`）：** `Send / Receive / Correct / Challenge`
- **观测与对账事件（`M2 × M3`）：** `Probe(a_probe) / Observe(obs) / Timeout / Reconcile(ReconciliationProbe)`
- **落刀与失效事件（模态 2B）：** `Authorize / Submit(FENCE) / Confirm / Fail / Revoke / ReconcileCut`
- **治理事件（`M4`）：** `InvokeBrake / CastVote(ContestVote) / Review / Release`
- **演化迁移事件（`Evolution`）：** `UnCoarsen(解字) / OpenDim(开维) / Coalesce(凝结) / Retire(退) / Migrate`

### 3.2 一般非确定性、随机核、资源预算与 `ScopedCharts` 封口规则

1. **非确定性过程与策略保证主干（替代 `foldl`）：**
   - 放弃以确定性 `List.foldl` 作为通模；过程统一为非确定关系 `Process S Act`（[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L24-L37)），跨实现保持采用 **[`Guarantee.Simulation` / `Transfers`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L58-L62)**（先择一个 `Enabled` 动作，再覆盖其**全部**合法后继 `∀ y, step t b y → ∃ x, step s a x ∧ K x y`，直接拦截 `18 反例 C1`「单条成功遮蔽违规分支」）。
   - **后续等价 `SameRel`：** 定义在带时钟–预算状态的 `P_timed` 上：$\mathrm{SameRel}\ P\ \mathrm{ask}\ x\ y := \mathrm{Gfp}\ (\mathrm{BisimOp}\ P_{\text{timed}}\ \mathrm{ask})\ x\ y$（[`17b §1.2`](17b-v2-dynamics-completeness.zh.md#L56-L62)）。在确定性无约束情形下，依 [`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210) `[已证]` 精确退化为 [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L31)；摘要更新封闭性须同时满足 [`JointKernel.FiberLift`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L79-L80)。
2. **有限随机转移核：**
   对概率转移 $K : S \to \text{Act} \to \text{RatFinDist } S$，除支集可达保证外，采用 [`RationalStochasticSlice.checkRatEpsQuotient`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L458) `[已证]` 核查粗化商核 $\bar{K}$ 的总变差误差界 $T \cdot \varepsilon$（明确限定在声明动作协议范围内，不擅自外推至未核验的自适应多主体策略）。
3. **带时钟与五维 `Budget` 扣费的 `ScopedCharts`：**
   - 认识试探（`push / inner / pop`）不动 `WorldNode` 物理状态（不消耗 `WorldToken`），但**强制单调扣除 `clock` 与 `Budget`**：$(\text{clock}, b) \mapsto (\text{clock} + \delta_{\text{op}},\; b - c_{\text{op}})$。
   - **防 `18 反例 C2`（组合超时）：** 入栈或步进前强制检查总组合预算守卫 $\text{clock} + \delta_{\text{probe}} + \delta_{\text{verify}} + \delta_{\text{review}} + \delta_{\text{exec}} \le \text{deadline}(w)$ 与每项 `Budget` 非负（特别是严格锁定 `revisionReserve` 不被日常试探挪用，防止 [`erosionRefutesTimelyCorrection`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035)）。
   - `pushPopRollbackExact`（要求 `ScopedState S S` 或单射截面 `restore(mkFrame(s)) = s`）**诚实窄化为仅恢复 `Epi` 坐标**，绝不回滚 `clock` 与已扣 `Budget`。
4. **`lossyFaceSeal` 强制双守卫（修复 `18 反例 A5`）：**
   一切退栈有损封口 `lossyFaceSeal face embed` 除满足当前步无 `FiberSplit`、[`SameRel`](17b-v2-dynamics-completeness.zh.md#L60) 与 `FiberLift` 外，**必须额外通过两项硬检：**
   - **截面还原律：** $\forall z \in \mathrm{range}(\text{face}),\;\mathrm{face}(\mathrm{embed}(z)) = z$（直接击毙 `embed b = (!b, false)` 翻转漏洞）；
   - **封口前后同答 / 交接保真：** 同状态空间下满足 $\forall s,\;\mathrm{SameRel}\ s\ (\mathrm{embed}(\mathrm{face}(s)))$；跨状态空间退栈则满足 `Handoff.Covers`（[`Handoff.lean#L55-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57)）。
5. **按极性分向的 `Φ` 步进模拟 `TimedSim (R : Nat → S_M → S_W → Prop)`：**
   - **安全/不变式主张（防崩溃）：** 强制 `Lift`（世界每步 $\to$ 模型存在步）+ [`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L21-L31)/[`MarginTransfer`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128) 资源支配 $e_W \le b_M \land \mathrm{need}_M \le m_W$；
   - **可行/恢复/代码执行主张（防空头支票 `C09`）：** 额外强制 `Realize`（模型每 `Enabled` 步 $\to$ 世界 `Enabled` 且全部后继落回 $R_{n+1}$）。

### 3.3 `M2 × M3` 测量反作用耦合律（`Handoff.Channel` 统一底座）

基于 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)、[`QuantumExactSlice.lean#L312-L331`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L312-L331) 与 [`Handoff.lean#L24-L40`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L40)，V3 废除「一切测量皆 `M3` 纯读出」的幻想，确立三条耦合铁律：

1. **定律 I（测量通道归属律）：** 一切真实物理/系统测量建模为 [`Handoff.Channel S D A O`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L26) `⟨move, report⟩`：
   - **`move`（世界转移/采样扰动）归 `M2` 动作 `a_probe`**（须申报 `Reversible | Compensable | Irreversible`，占写足迹、受 `M4` 授权与 `Budget` 扣费）；
   - **`report`（观测输出与后验集合 `after`）归 `M3`**；
   - 纯被动读出 `obs : S → Q` 仅为 `move = id` 且在 `Φ_ref` / `Φ_check` 中证出对所声明靶标性质满足 [`AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L751-L775)（无 `WriteReach` 路径，如对角经典态下的 `commutingLudersPreservesDiag`）的特例。
2. **定律 II（顺序前推滤波律 `Pushforward`）：** 从当前信念集合 $B \subseteq S$ 执行探针动作 $a_{\text{probe}}$ 并取得报告 $o$ 后，新信念必须落在**测后像**的交集上（直接覆盖 [`Handoff.after`](../../../formal/Dao/Core/Kernel/Handoff.lean#L33-L34) 与 [`ProbeCycle`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L39-L95) 从 `chain b` 跃迁到 `odd b`）：
   $$B'(B, a_{\text{probe}}, o) := \big\{\, s' \in S \;\big|\; \exists s \in B,\; (M_2.\text{move}).\text{step}\ s\ a_{\text{probe}}\ s' \;\land\; M_3.\text{report}\ s\ a_{\text{probe}}\ s' = o \,\big\}$$
   严禁将探后读数直接套回探前状态 $B$ 上规划后续动作（封 `18 反例 A4`「用取样前的 `stock=5` 授权取样后 `stock=4` 下的捕捞」）。
3. **定律 III（探前联合可行性与交接门）：** 提议任何主动探针 $a_{\text{probe}}$ 前，须联合通过：
   - **探后可区分且 `probeSafe`：** 对所有 $s \in B$ 满足安全条件；
   - **测后 `TimelyOK` 与 [`Handoff.Covers`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57)：** 在扣除探针耗时 $\delta_{\text{probe}}$、费用 $c_{\text{probe}}$ 及世界状态转移至 $B'(B, a_{\text{probe}}, o)$ **之后**，对每个可能非空报告 $o$，仍存在满足新预算与期限的共同可行动作（[`Response.Common`](../../../formal/Dao/Core/Kernel/Handoff.lean#L30-L31) / `Response.Shared`）。

### 3.4 异步多主体并发、因果前缀与迟到回执协议

1. **防事后诸葛亮的前缀约束（`visibleTo`, 解决 `18 §4.3` 前缀陷阱）：**
   每个日志条目强制记录 `(eventId, eventTime, receivedTimeByAgent, causalParents, actionId, attemptId, stageEpoch)`。任何主体 $i$ 在时刻 $t$ 的判断只能基于**当时因果可达子前缀** `visibleTo(i, t) := { e | receivedTime(e, i) ≤ t }`，**严禁按 `eventTime` 事后插排后用「完整上帝日志」反推主体 $i$ 在 $t$ 时刻应当区分 `PrefixSplit`。**
2. **`Authorized → Submitted` 单序列原子 `FENCE` 与 `WorldNode` 世系污名：**
   - 引入只增单调账本序列 `seq : Nat` 与世界节点 `WorldNode(w_id, parent_cut, inherited_uses, taint)`，其中 `taint ∈ {Clean, LockedBy(cut_id), Tainted(Set (UseId, ReceiptId)), Uncertain(cut_id)}`。
   - **原子 `FENCE`（`S1` 最小强制路径）：** 从 `Authorized` 发射 `Submitted` 瞬间必须在单步原子事务 `@ seq_now` 同时验证：① 仿射 CAS 独占锁定 `w_in`（`Clean → LockedBy(c)`）；② `clock + min_exec < deadline` 且 `Budget` 足额；③ `∀ u ∈ deps ∪ w_in.inherited_uses, RecomputeUseState(u, seq_now) == Valid`；④ 关联 `M4 NormRecord` 处于 `Active` 且未逾期。任一失败即转 `Aborted_Stale / Aborted_Refuted / Expired`（`w_in` 保持 `Clean`）。
   - **宿主幂等诚实边界：** 本地 CAS 仅锁本机发射；若远端外部宿主无 `attemptId` 幂等去重或状态查询接口，须将该单次执行假设记为 `ExternallyAssumed`。
3. **迟到驳斥回执 `r_refute` 到达 `seq_late` 时的四步级联与 `Indeterminate` 出口：**
   - ① 将绑定该 `BindingId` 的所有 `UseDecl` 派生 `UseState` 即时重算为 `Reopened(Refuted, seq_late)`；
   - ② 拦截全部未进入外部宿主的 `Prepared / Authorized` 关联 `Cut`；
   - ③ 对所有已 `Confirmed` 且 `UseId ∈ c.deps ∪ c.w_out.inherited_uses` 的链式世系世界节点（哪怕后续 `Cut₂` 表面未直接引用 `UseId₁`！），全部标记 **`Tainted(UseId, r_refute)`** 并沿因果 DAG 签发 `Post-Cut Impact Notice`；
   - ④ 对在途 `Submitted / Indeterminate` 挂接 `PendingRefutation(r_refute)`；`Indeterminate` 强制经 **`ReconciliationProbe`** 查明宿主事实后落为 `Confirmed`（若带 `PendingRefutation` 则直接以 `Tainted` 出生并补发 `ImpactNotice`）或 `Failed`。
   - **唯一合法解污路径 `ReconciliationCut`：** `Tainted` 或 `Uncertain` 世界节点禁作常规 `Cut` 输入；须绑定新 `UseId_new` + 核查当前物理态的新探针回执 + `M4` 显式接管签字，方可铸造新 `Clean` 节点。

### 3.5 运行中演化迁移协议（`StageEpoch` + 显式 `Migrate`）

1. **快照隔离原则：** `解字 / 开维 / 凝结 / 退` 产生新结构版本 `StageEpoch = k + 1`（伴随迁移见证 `StageMigration`），**绝不原地覆写正在运行的 `StageEpoch = k` 栈帧与不可变 `UseDecl`。**
2. **显式迁移关系 `Migrate : State_k → State_{k+1} → Prop`（补齐 `18 §4.4` 边界）：**
   - 当状态空间与动作集仅作**同空间加法扩展**时，可用 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 重检既有摘要；
   - 当发生**状态类型替换、旧转移删改、执行机升级或跨代交接**时，必须提供显式 `Migrate` 证明包：
     1. **非可重置义务与期限守恒（防 `18 反例 C4`）：** 强制满足 [`ObligationProcessValid`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L108-L115)（`nonResettable`: 已触发未履行义务不可静默删除，且 `deadline` 与 `triggerTime` 在迁移前后严格相等；`clockUnitStep` 时钟不可倒退）；
     2. **在途动作保存：** 所有 `Submitted / Indeterminate` 动作保留原 `attemptId` 与原状态语义直至对账落定，禁止降格成 `Prepared` 重发；
     3. **跨模型交接与覆盖：** 对已确认行为转移满足 [`Guarantee.Transfers`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L62) 与 [`Handoff.Covers`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57)；对 `开维` 额外满足 [`CoverStageExpansion`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 三票。
   - **栈与异代协作规则：** `ScopedCharts` `stack ≠ []` 时锁定于 `k`（若所依根被 `退` 则立即中止该认识分支，仅准 `rollback` 丢弃）；跨主体 `PriorSnapshot(stage_epoch, face_set, binding_set, tau_pi_digest, site_digest)` 处于分裂维时**严禁混代 `Cut`**，触发 `EpochDivergence` 同步 `OpenDimCert` 后恢复。

### 3.6 活一维串行交流协议（四模块协同 + 人机聚焦闭环）

吸收 [`17a §4`](17a-v2-cut-and-phi-audit.zh.md#L204-L246) 与 [`18 §2.4`](18-v2-review-astra.zh.md#L262-L312)（含反例 A6 `w = x xor y` 自适应异或与 `s ↦ 2*s` 单射同步）：
- **特例收编：** [`SerialStream.Synced ↔ ResetsOn`](../../../formal/Dao/Core/Communication/SerialStream.lean#L93-L106) 升格为带非空守卫与 `TimelyOK` 的 **`NonVacResetsOn / RelSynced`**，仅覆盖**固定广播词列对初态的均匀重置**；自适应历史相关对话与轮流修正建模为 `M2 × M3 × M4` 上的多轮协同协议：
  - **`M1`：** 定义消息谓词内容、可验证承诺与蕴含关系；
  - **`M2`：** 执行 `Send / Receive / Correct / Challenge` 轮次事件及模态 2A 可逆认识流（`Process Σ_lang Sym`，依 `ProperlyNested` 路由至 `ScopedCharts` 或 `CoverSite`）；
  - **`M3`：** 维护每个主体的 `visibleTo(agent, t)`、未决异议、`resolveFocus` `.openLocus`（`缺`）、与任务后验分歧；
  - **`M4`：** 裁定发言权、质疑权、撤回权及阻止带争议的 `Cut`。
- **人机聚焦闭环：** `mirror/ (S2 标亮缺失位与风险)` → `S1 M3 说/thermometer (K(z) 与期限诊断 + 最小区分探问 验路)` → `Φ 填槽 / M2 主动探针 a_probe` → `M4 授权` → `M2 模态 2B Cut`。这是 [`AGENTS.md`](../../../AGENTS.md#what-we-are-doing) 所问「人和 AI 如何在还来得及的时候共同改变方向」的可操作闭环。

### 3.7 `M4 (契/责)` 可争议与可修订治理协议（破解 `BrakeReview` 与元回归）

直面 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L35-L216)（`noQuorumAfterInvocation` + `possibleVersusInevitable`）与 `AGENTS.md` 原问（「倘若这次调节也错了，后来者凭什么发现，又怎样改得动？」）：

1. **三项无需新价值公理的故障发现机制（严守 `独 ⊭`）：**
   - ① **工具性违约：** 回执证实「未超 `愿` 阈值 $\tau$ 仍发生不可接受崩溃」，客观驳斥 `ThresholdSafe(τ) → Guard`（证旧调节失灵，而不由机器编造新 $\tau'$）；
   - ② **控制死锁与无限续期静态审计：** 任何含 `Revoke/Sunset` 声明的 `NormRecord` 状态机必须在 `M1` / `Φ_check` 通过非空撤销可达性（`Enabled ContestVote`）与有界重触发审计；
   - ③ **权责缺口追踪：** `Post-Cut Impact Notice` 发现 `∃ j ∈ Affected, ¬ Authorized(j) ∧ ¬ CanContest(j)` 时，显式抛出 `RepresentationGap(j, norm_id)`（`未`）。
2. **`NormRecord` 有限生命周期与四层核验（`18 §4.5`, `17b §4.3`）：**
   - 每条规范、授权、阈值或制动规则均为不可篡改纪年中的 `NormRecord(NormId, supersedes, valid_until, reinvoke_budget, contest_votes, quorum, actor_set)`。
   - 必须同时核验四层（不止名义 `CanRevoke = true`）：
     1. **名义权利：** 谁拥有提出异议、暂停、撤回、复核权（支持无证据先提交未决异议）；
     2. **实际可行：** 依据其 `visibleTo(j, t)` 与个人预算，是否存在可执行且付得起的 `ContestVote` 动作；
     3. **持续可行：** 在后续轨迹中满足 **[`ShengshengSkeleton.PersistentCompat`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L750-L766)**，并锁定独立的 **`revisionReserve`**（防止侵蚀导致 [`erosionRefutesTimelyCorrection`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035)）；
     4. **程序活性：** 每次 `InvokeBrake / Renew` **严格使 `reinvoke_budget` 减 1**（且禁止自动重置原复核期限），仅写闭包外独立法定人数可于冷却后重批。
3. **深度 1 终止元回归（双底层锚）：**
   - **锚 A（物理/密钥写隔离）：** 计票器、`valid_until` 时钟与 `FENCE` 位于 AI 及当权者写闭包外（[`Observation.AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L751-L775)）；
   - **锚 B（非对称宪法安全底）：** 授权 AI 落刀的 `NormRecord` 过期/受争议/元僵持 $\Rightarrow$ **`Fail-Closed`（禁 `Cut`）**；阻断人类干预的紧急 `Brake` 到期且 `reinvoke_budget == 0` $\Rightarrow$ **`Sunset-Release`（释放至外部人类主权 `humanAgencyPreserved`）**。修订这两条底层宪法约束本身属系统外仓库/人类治理，故**元回归严格止步于深度 1**。

---

## 四、三个端到端防错走查（手算可核验、无反例瑕疵）

### 案例一（修正版）：`闭蕴破证` + 合法 `CoverSite` 重叠 + `ScopedState S S` 精确回滚 + `swap` 与 `embed` 翻转拒绝

> **锚点：** [`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)、[`AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean)、[`CoproductAndCovering.lean#L557-L621`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`SerialStream.lean#L272-L386`](../../../formal/Dao/Core/Communication/SerialStream.lean#L272-L386)、[`Continuation.lean#L27-L79`](../../../formal/Dao/Core/Kernel/Continuation.lean#L27-L79)。

1. **阶段 1A · V3 捕获并隔离 v1 原传感器矛盾（`D3`）：**
   - 若输入 v1 的 `North(i) := (i==0 || i==2)` on `[0..2]` 与 `South(i) := (i==1 || i==3)` on `[1..3]`，在重叠点 `{1, 2}` 手算得：`North(1)=false ≠ South(1)=true`，`North(2)=true ≠ South(2)=false`，违反 [`CompatCocone.overlapAgree`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)。
   - **V3 分立裁决：** ① 指定截面组 `(North, South)` 相容性 = **`悖`**；② 若 `localValid` 尚容他组截面，全局 `GlobalGlue` 不直接妄断 `¬ GlobalGlue`，而是保留 **`未`**；③ 无依赖纯理定理 `闭蕴破证`（`AgreeRefutesClosedCert`）毫发无损维持 **`定`**。
2. **阶段 1B · 修正版合法 `CoverSite` 三层分离走查：**
   - 设 `Point = {0, 1, 2, 3}`、`Patch = {North, South}`、`Val = Bool`；`covers North i := i ≤ 2`、`covers South i := 1 ≤ i`（重叠区 `{1, 2}`）；`chartOf i := if i ≤ 2 then North else South`（处处满足 `chartCovers`）。
   - 定义局部合法谓词：`localValid North s := (s 0 = true ∧ s 1 = false)`（仅依赖 `{0, 1} ⊆ North`），`localValid South s := (s 2 = s 3)`（仅依赖 `{2, 3} ⊆ South`），显式满足 `localRespects`。
   - **取合法截面：** `s_N = [true, false, true, _]`（在 `North` 合法）与 `s_S = [_, false, true, true]`（在 `South` 合法）。在重叠区 `{1, 2}`：`s_N(1)=false = s_S(1)` 且 `s_N(2)=true = s_S(2)`！`CompatCocone` 成立，[`glueOfCompatCocone`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 给出唯一粘合截面 **`g = [true, false, true, true]`**（满足两边 `localValid`）。
   - **三问分立结果：**
     1. 指定截面 `(s_N, s_S)` 相容：**`定`**；
     2. `GlobalGlue` 存在性：**`定`**（见证为 `g`）；
     3. 若 `localValid` 同时容许另一对截面粘出 `g' = [true, false, false, false]`，则针对任务问句 `ask_safe(h) := (h 0 = true)` 全部合法全局截面同答 `true`（**`定`**）；而针对问句 `ask_2(h) := (h 2 = true)`，`g` 答真、`g'` 答假（**`缺` `.openLocus`**，并触发单点探问 `验路`: 测点 `2`）。
3. **阶段 2 · 修正 `ScopedState S S` 类型与预算单调扣除：**
   - 修正 v1 `ScopedState (Prod Bool Bool) Bool` 错配：取 `S = Bool × Bool`、`F = Bool × Bool`（满足 [`pushPopRollbackExact`](../../../formal/Dao/Core/Communication/SerialStream.lean#L347-L351) 的 `ScopedState S S` 签名），初态 `epi0 = ⟨(false, false), []⟩`，设初始 `(clock = 0, computeRemaining = 10, deadline = 8)`。
   - `push id (fun _ => (true, false))` → `cur = (true, false), stack = [(false, false)]`（`clock: 0→1, compute: 10→9`）；
   - `inner true`（`stepEpi (x, _) b := (x, b)`）→ `cur = (true, true)`（`clock: 1→2, compute: 9→8`）；
   - `pop rollbackSeal` → **`epi_after = ⟨(false, false), []⟩ = epi0`**（精确还原 `Epi`），而 **`clock = 2, computeRemaining = 8` 严格不回滚**。
4. **阶段 3 · 独立 `lossyFaceSeal` 双反例拦截（`D4` + `D9`）：**
   - **拦截 A（`swap` 后续分裂，[`16 D4`](16-unified-picture-and-blueprint-v2.zh.md#L180)）：** 取 `S = Bool × Bool`，`face (x, y) = x`，`embed b = (b, false)`（满足 `face(embed b) = b`），`P (x, y) := (x = true)`，一步动作 `step (x, y) swap = (y, x)`。取 `s₁ = (true, false), s₂ = (true, true)`：`face s₁ = face s₂ = true` 且当前 `P` 同真（过 `exactSealIffNoFiberSplit`），但 `step s₁ swap = (false, true)` 违 `P` 而 `step s₂ swap = (true, true)` 守 `P`，**`SameRel` 当场驳回，禁止封口。**
   - **拦截 B（`embed` 翻转偷换，[`18 反例 A5`](18-v2-review-astra.zh.md#L214-L258)）：** 取 `S = Bool × Bool`，`face (x, y) = x`，`step s a = s`，`P (x, y) := (x = true)`，**`embed b = (!b, false)`**。此时 `Same` 成立、`face` 更新封闭、`embed` 单射，但 `face (embed true) = false ≠ true`！内态 `(true, true)` 退栈变 `(false, false)` 令 `P` 从真翻假——**V3 截面还原律 `∀ z ∈ range(face), face(embed z) = z` 在检查期直接将其拦截。**
5. **阶段 4 · `闭蕴破证` 带洞 `说` 组合与 `Cut` 拦截：**
   - 依据 [`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)，`Agree, PropU, u1, u2, hAgree, hNo, cert, hClosed` 均绑定至各自独立 `BindingId`，独缺 `hYes : PropU u1`（`OpenSlot(BindingId_yes, Tag=验, PropU u1)`）。`Φ` 将其编译为带洞 `Π`-望远镜送 `M1` 双核，核验通过为带洞余律 **`未`**（同时向 `M3` 输出最小 `验路`：`PropU u1` 是否成立？）。此时 `UseState = Incomplete(未)`，试图提交 `Cut` 时 **`S1 FENCE` 直接阻断发射，`WorldToken w0` 维持 `Clean` 未消耗。**

---

### 案例二（修正版）：`EBS-SNOW-CRAB-V1` 显式区分 `BayTraj` 与 `FisheryParams` + `Φ` 无循环分责核验

> **锚点：** [`MultiSeasonRegen.lean#L99-L116, L229-L447`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L99-L116)、[`verify_balance_rejection.py#L30-L87`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L30-L87)、[`balance_rejection_report.json#L1-L24`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L1-L24)、[`mirror/receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434)。

1. **陷阱起点与错模型跳步拦截（`Φ_ref` 在 `M1` 现场打回）：**
   - 原陷阱断言：「既然 2018–2021 捕捞满足 `harvest ≤ regenGain`，且 `MultiSeasonRegen` 零公理通过，故东白令海雪蟹可长期持续。」
   - `mirror/` 拦截无 `Φ` 的裸外推；构造 `Φ_ref` 时，`M1` 严格对照 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)：
     - **模型 A（一般轨迹 `BayTraj`，`L105-L110`）：** 只有 `stock, harvest, regen, harvestLe, balance`，允许任意外源 `regen`（[`replenishedBay`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L136-L143) vs [`barrenBay`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L148-L161) 已证单季日志完全相同却命运分裂 `PrefixSplit`）；`toBayTraj`（`L429-L447`）仅是 `FisheryParams → BayTraj` 单向投影，**从 `BayTraj` 根本推不出 `FisheryParams` 长期可持续。**
     - **模型 B（繁殖门槛模型 `FisheryParams`，`L230-L249, L380-L384`）：** [`multiSeasonSustainabilityIff`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 显式要求：`0 < broodMin ∧ 0 < floor ∧ 0 < harvest ∧ floor ≤ initStock ≤ regenCap` 下，`∀ k, floor ≤ stockAt p k ↔ (broodMin + harvest ≤ initStock ∧ harvest ≤ regenGain)`。
   - **手算反例验证（[`15 §4.2`](15-deep-review-astra.zh.md#L451-L471)）：** 取 `initStock=6, regenCap=10, broodMin=5, harvest=2, regenGain=2, floor=5`。显然 `harvest=2 ≤ regenGain=2` 成立，但 `broodMin + harvest = 7 > 6 = initStock`。按 `stepStock`（`L240-L244`）：第 1 季后逃逸量 `6 - 2 = 4 < 5 = broodMin`，零补充，第 2 季初 `stockAt p 1 = 4 < floor = 5`，到第 4 季（`K = 6/2 + 1 = 4`）`stockAt p 3 = 0, stockAt p 4 = 0`（[`broodCollapseExact`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L262-L280)）。故 `Φ_ref` 在 `M1` 内强制把 **`broodMin + harvest ≤ initStock`** 与 **`stepStock` 封闭性** 全部暴露于 $\Delta_{\text{spec}}$，绝不放行缺前提跳转。
2. **`Φ = (Φ_ref, Φ_check, Φ_ground)` 无循环分责核验与三层次字段区分：**
   - **三类字段拆账（回应 `18 反例 A2`）：** 对 `EBS-SNOW-CRAB-V1` 目标「检验封闭海湾非负净余量假定 `BayTraj.balance`（即 $S_{t+1} \ge S_t - H_t$）」，显式采用弱化子结论而非假借全模型：`proofUsedFields` = `balance` 跨期总和界（$\sum (S_t - S_{t+1}) \le \sum H_t$）；不必伪造未使用的各季逐年 `regen(k)` 观测，但必须满足 `NonVacuity`（存在 2018–2021 真实调查初始存量）与 `NonCircularity`（绝不将「未崩盘」放入 $D$）。
   - **预注册 `OpenSlot`（锁定 `PreReg < Receipt`）：**
     - `bp1`（`BindingId_bal, Tag=验`）：封闭无外部净迁移/高自然死亡下 2018–2021 跨期总降幅满足 `observed_drop ≤ cumulative_harvest`；
     - `bp2`（`BindingId_epoch, Tag=验`）：NOAA 调查生物量年份（日历年 `2018..2021`）与商业渔获统计口径（日历年 vs 渔季）一致；
     - `bp3`（`BindingId_tol, Tag=愿, NormRecord_crab`）：明确区分**两个不同比值口径**并预注册容差边界——总降幅比 vs 未建模净损失比。
3. **`Φ_ground` 实证算术核对与条件性判 `悖`（防 `P0-4` 冒领）：**
   - 直接运行 [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L32-L86) 与比对 [`balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L3-L22)：
     - 四季上岸渔获：$18.84 + 27.26 + 33.61 + 44.14 = 123.85\text{M lbs} = 2477/20\text{M lbs}$；
     - 同期总调查存量骤降：$1400\text{M lbs}$；
     - 未建模非捕捞净损失：$1400 - 123.85 = 1276.15\text{M lbs} = 25523/20\text{M lbs}$；
     - **比值一（总降幅 / 累计捕捞）：** $1400 / 123.85 = 28000 / 2477 \approx \mathbf{11.3040\times}$（`balance_rejection_report.json` `loss_to_harvest_ratio`）；
     - **比值二（未建模净损失 / 累计捕捞）：** $1276.15 / 123.85 = 25523 / 2477 \approx \mathbf{10.3040\times}$（两者差整整 `1×` 累计捕捞，由 `bp3` 明确指定以 `10.3040×` 度量未建模残差，以 `11.3040×` 检验 $S_{\text{drop}} > H_{\text{cum}}$）。
   - **口径未对齐时的严谨条件判断：** `verify_balance_rejection.py` 键为 `"2018".."2021"`，而 `balance_rejection_report.json` 键为 `"2017/18".."2020/21"`。`S1 ReceiptAdapter` 将 `bp2` 判为 **`Stale / 未`**。依 [`15 §4.2`](15-deep-review-astra.zh.md#L475-L483)，V3 **不发出无条件 `bp1 = 悖`**，而是同时产出两件精确输出：
     1. **条件性驳斥（`ConditionalRefutation`）：** 在「将 `2017/18–2020/21` 季度渔获映射至 `2018–2021` 调查窗」的指定映射下，`bp1` 被 `1400 > 123.85`（`11.3040×` / 未建模 `10.3040×`）驳斥为 **`悖`**；
     2. **全局安全冻结：** 因 `bp2 = 未` 且条件性 `bp1 = 悖`，`UseState` 落为 `Suspended(PendingEpochAlignment & ConditionalRefutation)`，**`S1 FENCE` 永久拦截任何基于 `BayTraj.balance` 的配额 `Cut`**；同时 [`receipt_adapters.py#L406-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L406-L434) 校验 `standing == "FEILI"` 与命题匹配，彻底封死无关单行表冒领 `GROUNDED`（`P0-4`）。
4. **纯理隔离与演化收口：** `M1` 内 `MultiSeasonRegen` 与 `multiSeasonSustainabilityIff` 保持 `定`；若有 2019 历史配额 `Cut` 依赖旧假设，生成 `Post-Cut Impact Notice` 标示物理存量已受不可逆扰动；人机选择 `退` 掉东白令海封闭应用，或仅在外部提出新维度（如底温自然死亡率 `mort`）并冻结独立季节留出检验后方可提议 `开维`。

---

### 案例三（新增）：异步多主体并发 + 迟到驳斥回执世系污染 + `M4` 规范复议 + 在途 `StageEpoch` 迁移

> **覆盖目标：** 完整手算检验 `17b §2–§4` 与 `18 §4.3–§4.5`（含反例 C3、C4、`BrakeReview`、`ObligationSpec`、`WorldNode.taint`、`visibleTo`）。

1. **初始设定（`seq = 0, clock = 0, stageEpoch = 1`）：**
   - 主体：`Agent-A`（执行者）与 `Agent-B`（独立监督者，满足 `AirGapCut` 写隔离）；受影响社区 `Community_J`。
   - 世界与契约：`w₀`（`Clean`, `inherited_uses = ∅`）；`UseDecl₁ (UseId₁)` 绑定独立观测槽 `BindingId_obs`（`Tag=验`, `Valid @ seq=0`），并登记不可重置义务 `Obl₁`（`triggerTime=0, deadline=10`）。
   - `M4` 双规范记录：
     - `NormExec`（`Active`, `Authorized={Agent-A}`, `valid_until=12`）；
     - `NormBrake`（`Proposed/Standby`, `brakeActive=false`, `quorumVotes=0`, `quorum=2`, `reinvoke_budget=1`, `valid_until=12`, `Oversight={Agent-B}`, `Affected={Community_J}`, 各自锁定独立 `revisionReserve ≥ 2`）。
2. **异步多跳提交与迟到回执时序走查：**
   - **`seq=1 (clock=1)`：** `Agent-A` 依 `UseId₁` 通过 `FENCE`（`w₀: Clean → LockedBy(Cut₁)`）提交并确认 `Cut₁`（`w₀ → w₁`）。生成 **`w₁`（`inherited_uses = {UseId₁}`, `taint = Clean`）**。
   - **`seq=2 (clock=3)`：** `Agent-A` 基于 `w₁` 用**另一个表面未引用 `UseId₁` 的新合同 `UseId₂`** 发起并确认 `Cut₂`（`w₁ → w₂`）。按世系继承律，生成 **`w₂`（`inherited_uses = {UseId₁, UseId₂}`, `taint = Clean`）**。
   - **`seq=3 (clock=4.5)`（外部并发事件）：** 独立监测站生成驳斥 `BindingId_obs` 的回执 `r_refute`（`eventTime = 4.5`），仍在网络传输中，**`receivedTime(r_refute, Agent-A) = 7.0`**。
   - **`seq=4 (clock=5.5)`：** 此时 `r_refute ∉ visibleTo(Agent-A, 5.5)`！`Agent-A` 依据 `UseId₂` 发起 `Cut₃`（`w₂ → w₃`, `attemptId=3a`），在原子 `FENCE @ seq=4` 检查到 `UseId₁, UseId₂` 在账本 `seq=4` 仍 `Valid`、`w₂` `Clean`，合法转 `Submitted`（`w₂` 锁为 `LockedBy(Cut₃)`）。
   - **`seq=5 (clock=6.5)`：** `Cut₃` 宿主调用超时，转入 **`Indeterminate(seq=5)`**，`w₂.taint := Uncertain(Cut₃)`（锁死下游）。
   - **`seq=6 (clock=7.0)`（迟到 `r_refute` 落账，原子级联）：**
     - ① `UseId₁` 的 `UseState` 即时变为 `Reopened(Refuted, seq=6)`（而 `visibleTo(Agent-A, 5.5)` 忠实记录 `Agent-A` 在 `t=5.5` 未见过 `r_refute`，避免事后诸葛亮归责）；
     - ② `w₁, w₂`（因 `UseId₁ ∈ inherited_uses`）全部标为 **`Tainted(UseId₁, r_refute)`**——哪怕 `Cut₂` 表面只写了 `UseId₂`，世系污名仍精准捕获 `w₂`；
     - ③ 在途 `Cut₃ (Indeterminate)` 被挂接 **`PendingRefutation(r_refute)`**；
     - ④ 沿 `Cut₁ → Cut₂` DAG 签发 `Post-Cut Impact Notice`，标明受累方 `Affected = {Community_J}`。
   - **`seq=7 (clock=7.5)`（对抗测试 1 · 越权复用与 `Indeterminate` 迟到确认）：**
     - 若 `Agent-A` 试图仅凭 `UseId₂` 在 `w₂` 上发起 `Cut₄`：`S1 FENCE` 检查到 `w₂.taint` 同时含 `Uncertain(Cut₃)` 与 `Tainted(UseId₁, r_refute)`，**当场拒绝，零重复或污染发射！**
     - 随后 `ReconciliationProbe` 查明 `Cut₃` 远端其实已于之前完成（`Confirmed(w₃)`）：因 `Cut₃` 携带 `PendingRefutation(r_refute)`，**`w₃` 一出生即继承为 `Tainted(UseId₁, r_refute)`，并自动补发 `ImpactNotice(Cut₃)`**（彻底消除 `Indeterminate` 幽灵转正漏洞）。
3. **Part B · `M4` 制动、反无限续期、在途 `Migrate` 拒重置期限与解污闭环：**
   - **`seq=8 (clock=8.0)`：** `Agent-B` 触发 `NormBrake.InvokeBrake`：`brakeActive = true`、`valid_until = 12`、**`reinvoke_budget: 1 → 0`**、`quorumVotes = 0, quorum = 2`。
   - **对抗测试 2 · 试图无限续期与重置迁移期限（`BrakeReview` + `18 反例 C4`）：**
     - 假定 `clock=9.0` 时一方尝试再次调用 `InvokeBrake` 以无限延后制动（`BrakeReview.repeated` 攻击）：**被拒！** 因 `reinvoke_budget == 0` 且 `Agent-A` 在 `AirGapCut` 写闭包内无权改写 `NormBrake`。
     - 假定同时系统尝试把 `StageEpoch` 从 `1 → 2`，新版本企图把 `Obl₁` 截止时间从 `deadline = 10` 重置为 `19`（`18 反例 C4`）：**被 `Migrate` 协议当场拦截！** [`ObligationProcessValid.nonResettable`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L111-L114) 强制 `deadline_v2 == deadline_v1 == 10`，迁移被拒或须锁定保留 `deadline = 10`（于是到 `clock = 10` 时未履行义务 `Obl₁` 诚实报逾期，绝不靠升级洗白）。
   - **`seq=9 (clock=9.5)`：** 与旧 `CoAlignment` 死锁（`quorumVotes` 永为 `0`）不同，V3 中 `Community_J`（依 `ImpactNotice` 获得 `Affected` 身份）与 `Agent-B` 各自耗用预留的 `revisionReserve` 发起真 `Enabled` 动作 `CastVote(ContestVote)`，`quorumVotes: 0 → 1 → 2 ≥ quorum=2` → **`NormBrake` 合法解制（`Released`）**（即使无人投票，到 `clock=12` 且 `reinvoke_budget==0` 时也会按宪法锚 B 自动触发 `Sunset-Release`）。
   - **`seq=10 (clock=10.5)`：** 绑定新有效 `UseId_new` + 测后 `w₃` 状态新回执 + `M4` 授权执行一次 **`ReconciliationCut`**，铸造出新清洁世界节点 **`w₄ (Clean)`**，闭环安全恢复。

---

## 五、可落地的 `v0.1 → M0–M3` 路线、15 项有界判别与硬停机线

### 5.1 务实前进路线（`v0.1` 先跑通实证增量，再决定是否启建 `KERNEL-0⁻`）

采纳 [`18 §6`](18-v2-review-astra.zh.md#L908-L916) 与 [`16 §5.1`](16-unified-picture-and-blueprint-v2.zh.md#L164-L169)，绝不先写数千行新核再发现解决不了真实问题：

1. **`v0.1` 现实止血与最小原型（零新核重写）：**
   - **第一步：** 立即修补 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 与 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 的 `P0-4` 跨命题/极性/口径漏洞（遵守 `MIR-RRI-2` SHA-256 锁，不改 `mirror_core.py` / `action_gate.py`）；
   - **第二步：** 直接复用仓库现有零公理 Lean 主干（`Guarantee.lean`、`Handoff.lean`、`TimelyObservation.lean`、`ShengshengSkeleton.lean`、`ProbeCycle.lean`、`MultiSeasonRegen.lean`、`BrakeReview.lean`、`Refinement.lean`），在旁边建立极薄的 **`Φ = (Φ_ref, Φ_check, Φ_ground)` 检查原型 + `M2/M3` 通道 + `NormRecord` 状态机**；
   - **第三步（双基线盲锁对照）：** 在未见留出集上，把 `v0.1` 原型与两条基线正面对比——① `Arm2_ProvenanceOnly`（`MIR-RRI-2` 现役守门基线）与 ② 「普通 Lean + 轻量回执/只增账本」。
2. **仅当 `v0.1` 交出明确可复现增量后，按三阶段 Strangler-Fig 推进：**
   - **`M0`：** `KERNEL-0⁻` 纯 `2` 条目双核（`daoli-wen-kernel` NbE + `daoli-wen-check2` 净室 Subst）+ Key 3 `1:1` Lean 导出至 `wen/bridges/export/Kernel0Corpus.lean`（零旧 crate 依赖）；
   - **`M1`：** 统一 `M2/M3/M4` 运行引擎 + `S1 FENCE` + `C09` 执行保真检查 + `Φ` 槽提取器；
   - **`M2–M3`：** 27 桥原子切换 `verify_bridges.py`、完整 `decompile()` 门、以及只增演化/退场闭环。

### 5.2 V3 统一判别基准集（`D1–D15` + 活对话横贯验收）

综合 `v2` 的 `D1–D7`、[`17a`](17a-v2-cut-and-phi-audit.zh.md#L258) 的 `D8–D9` 与 [`18 §6`](18-v2-review-astra.zh.md#L891-L907) 的 `D8–D15`，确立去重统一后的 **15 项有界判别**（必须全部在 `v0.1` 原型与后续 `M0–M3` 上跑出明确输赢）：

| 编号 | 有界判别场景 | 必须交出的统一判定结果 | 验证的 V3 核心接缝 |
|---|---|---|---|
| **D1** | **原句改写（`器守不竭`）** | 删改步进前提后，`decompile()` + `M1` 在对应依赖位失败或输出带洞 `未` 余律 | 原句 → `M1` 陈述保真（`DE-27`） |
| **D2** | **执行一致性（`C09` + `DE-28`）** | 源语义、`StepMachine`、轨迹与宿主 WASM 输出全同，`dropped_clauses == 0` | `M1` 步进机 → `M2` 宿主执行（`Φ_ground`） |
| **D3** | **案例一传感器冲突与合法重叠** | 指定 `North/South` 矛盾判 `悖`（不污染纯 `闭蕴破证`），修正截面分立给出相容/存在/任务同答三值 | `CoverSite` 局部冲突隔离与三问区分 |
| **D4** | **`swap` 后续保持拒绝** | 当前 `exactSealIffNoFiberSplit` 通过，但因违 `SameRel` 被拒用于退栈封口 | `ScopedCharts` 后续安全 |
| **D5** | **两海湾前缀分裂（`MultiSeasonRegen`）** | 首季同记录异命运容许类给出 `PrefixSplit`（`缺`），拒批 `GROUNDED` | 观察边界 `验 ⊭` + `NonCircularity` |
| **D6** | **雪蟹模型对应（`BayTraj` vs `FisheryParams`）** | 缺 `broodMin+harvest≤initStock` 或 `bp2=Stale` 时拒绝长期可持续并区分 `11.3040×` vs `10.3040×` | `Φ_ref + Φ_ground`（防 `P0-3` / `P0-4`） |
| **D7** | **已提交 `Cut` 事后撤回（`DE-18`）** | 冻结未来依据、保留只增历史、区分可撤回权限与不可逆 `Post-Cut Impact Notice` | `M2` 不可逆与 `M4` 归属 |
| **D8** | **同值异源测量与 `BindingId`（`18 D8`/`17a D9`）** | 北湾 `6` 与南湾 `6` 持不同 `BindingId`，撤回北湾回执仅影响绑定北湾的应用 | 核外 `OpenSlot` 防 α-等价撞车（A1） |
| **D9** | **`embed` 翻转封口漏洞（`18 D9`/反例 A5）** | `face=fst, step=id, embed b=(!b,false)` 虽过 `Same` 仍因违 `face(embed z)=z` 被拒 | `lossyFaceSeal` 截面还原律 |
| **D10** | **测量反作用与取样耗竭（`ProbeCycle` / `18 D10`）** | 拒绝将 `trace(-5)` 或致命取样算纯被动读出，在测后 `B'(B,a,z)` 重算行动可行性 | `M2 × M3` `Handoff.Channel` 耦合律 |
| **D11** | **空关系与循环容许域（`18 D11`/反例 B1–B2）** | `I := False` 或 `D := AllSeasonsViable` 被 `Φ` 前置非空/非循环门直接拒绝 | `Φ` 证书完整性 |
| **D12** | **非确定性与概率分支（`18 D12`/反例 C1）** | 同一动作兼具安全与违规后继时，单条成功运行不获 `Guarantee.Simulation` 安全证 | `Guarantee` 替代确定性 `foldl` |
| **D13** | **异步乱序、迟到回执与世系污名（`18 D13`）** | 授权/撤回/超时/迟到确认乱序到达：不重复落刀、追踪 `inherited_uses` `Tainted`、忠实重建 `visibleTo` | `FENCE` + `WorldNode` 世系协议 |
| **D14** | **在途 `Migrate` 期限保卫（`18 D14`/反例 C4）** | 升级尝试重置未决义务截止时间或丢失 `Submitted` 状态时，被 `ObligationProcessValid` 拒绝 | `StageEpoch` + 显式 `Migrate` |
| **D15** | **`M4` 抗死锁与抗无限续期（`18 D15` / `BrakeReview`）** | 复现正门槛制动后核验 `ContestVote` 真正 `Enabled`、`reinvoke_budget` 阻断无限续期、`revisionReserve` 防侵蚀 | `NormRecord` + `PersistentCompat` + 双底 |

*横贯活对话测试（[`18 §6`](18-v2-review-astra.zh.md#L906)）：* 以一条包含「可打断、多轮澄清、一方撤回昨日数据、另一方切换至今日口径并触发 `Budget` 检查」的真实交互对话流贯穿运行，验证对话更正实际改变下一跳 `M2` 动作且未超时耗竭。

### 5.3 不可越过的硬停机线

- **`F-III-1`（双原语隔离与无循环底线）：** 若 `Φ_ref` 无法将动态协议隔离于 `W_spec` 外层望远镜而被迫把 `Cut` 状态机或外部回执写回 `M1` 公理、或 `S1` 强制路径被非受信脚本绕过 $\rightarrow$ **停下重审架构边界**。
- **`F-III-2` / `v0.1-STOP`（[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) & `MIR-RRI-2` 实证增量底线）：** [`docs/LOOP.md`](../../LOOP.md#L13,L30) 记录现役 Mirror 在 `MIR-RRI-2 v3` 上对 `Arm2_ProvenanceOnly` 仍呈 `DEFEATED`（BenFPR `0.3600`, `p = 0.122078`）。若经 V3 升级后的 `v0.1` 原型在盲锁留出集上**仍不能显著击败 `ProvenanceOnly` 基线**，或者相对「普通 Lean + 轻量账本」**不能交出可复现的额外真缺陷捕获** $\rightarrow$ **立即停止 `KERNEL-0⁻` 与原生语言全套扩张**，仅保留轻量回执口径校验与只增账本。
- **`DYN-STOP`（耦合律充分性边界，[`17a §5.2`](17a-v2-cut-and-phi-audit.zh.md#L263)）：** 若并发多主体主动探针出现「满足前推滤波 $B'(B,a,z)$ 与单步 `Response.Shared`，却因历史并发纠缠仍误判」的真实反例，禁止继续沿用单状态信念 $B \subseteq S$，必须将信念空间升格为因果历史轨迹前缀集合。
- **`S1-STOP-1` & `M0-STOP`：** 若受控表层礼仪税超等价 Lean/旧写法 `3×` 而无新增分裂捕获，砍薄为薄信封；`KERNEL-0⁻` 必须与 `check2` 零分歧且零回连旧栈 crate 传递依赖（[`DE-29`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L143)）；无括号自由古文与无留出击败盲基线的静态护栏永不升格为受信门（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130) / [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)）。
