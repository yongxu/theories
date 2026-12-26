# V4 蓝图奥卡姆剃刀结构审计与极简裁剪建议（`v4-minimalist-surgeon`）

> **审计对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)（下称 V4）  
> **审计约束：** 只读仓库、零代码修改；**严禁重开或削弱 V4 已闭合的任何 P0 安全/健全性修补**（[`20`](20-v3-redteam-audit.zh.md) `P0-A..F` 与 [`21`](21-v3-review-astra.zh.md) `P0-1..7`）；严格区分 **(A) 核心规格不变式** 与 **(B) `v0.1` 可裁剪/延后的参考实现细节**，并重点标出**因结构膨胀本身而制造的分歧、状态撕裂与维护灾难（`DE-14` / `DE-24` / `S1-STOP-1`）**。

---

## 总括判决：V4 语义已收敛，但规格壳层仍过重

V4 成功清零了 V3 的全部已知 P0 逻辑漏洞，并明确要求「停止纸面扩张，交由 `v0.1` 跑分裁决」。但从奥卡姆剃刀角度审视，V4 的数据类型与实施路线图仍保留了大量**从 V2/V3 继承的参考实现细节、跨层缓存字段、孤儿符号，以及在未过 `Exp D` 生死门前提前组装重型状态机的惯性**。

一句话诊断：
1. **`InterpretationCertificate` 把「编译/纪元静态声明」与「运行时账本求值」混写进同一个标称 `immutable` 的记录里**，同时残留了 3 个只在 V4 出现一次且无定义的 V3/`M0` 孤儿字段（`FaceIdExpr`、`dischargeEff`、`C09`）；
2. **`RuntimeState` 在多处同时保存「真源」与「派生物」**（`WorldNode.availability` vs `CutRecord.status`、`parent_cut` vs `edges`、`active` vs `activeUntil`、`CutId` vs `AttemptId`），甚至在 V4 自己的案例三走查中已引发 `ConsumedBy(3a)` 混号；同时 `auditDebts` 挂在 `WorldNode` 上制造了漏拷贝风险，`contestVotes` 嵌在 `BrakeRecord` 里则制造了「无刹车时无法异议」的结构错位；
3. **`v0.1` 计划把与 `Exp D` 无关的 `Exp C`（交错浏览器）绑进 `v0.1b` 前置阶段**，偏离了「`Exp A → Exp B → Exp D`（最小消融击败 `Arm 2`）」的真正关键路径。

---

## 一、P0 安全/健全性零回退护栏

以下 V4 核心 P0 闭合项**在任何裁剪中均列为不可触碰红线**，下文每项裁剪均已核验不削弱这些保障：

| V4 保留的 P0 闭合项 | 不可裁剪的本质安全边界 |
|---|---|
| `21 P0-1, P0-2` / `20 P0-E` | `proofUsedFields` / `carrierRequiredFields` / `targetClaimFields` 三分；`SlotId / BindingId / ReceiptId` 三层身份分离；`WallTaint` 自底向上重算；非空 + 全称初覆 + 无环 `depDAG` + `PreReg < Receipt` + 受限 `Obligs` fail-closed。 |
| `21 P0-3` / `20 P0-D` | 五类主张对应表（禁止以 `Guarantee.Simulation` 掩盖 `Reach/OpenFuture` 丢失）；`TimedState`；`lossyFaceSeal` 审外层继续与跨空间 `Guarantee.Simulation / Transfers`。 |
| `21 P0-4` / `20 P0-E, F` | `Handoff.Channel` 含 `d:D` + `Common` + `B'=∅ ⇒ ModelRefuted (悖)` + 测后 `after` 选择；全前缀无死枝重置；上界期限 `clock + max ≤ deadline`；诚实推进 `mirror/` `P0-4` 修复。 |
| `21 P0-5` / `20 P0-A, C` | `WorldNode` 正交 `availability × taintSet × ancestry`；外部 `eventTime` vs 账本 `seq` 单调分配与因果闭合可见性；`LocallyQueued` 持久线性化点；失败 CAS 零变更；五条件 `ReconciliationCut` 保留历史问责。 |
| `21 P0-6` / `20 P0-B` | `clockUnitStep` 严格整数推进；`Migrate` 在公共投影上保持义务语义蕴含与在途状态。 |
| `21 P0-7` / `20 P0-C` | `ExecNorm.suspendedByBrake` 锁存；`BrakeRecord` 到期无条件 `Sunset-Release`（绝不依赖 `reinvokeBudget == 0`）；`Contest ≠ Revoke`；`|revokers| ≥ quorum > 0`；沿 `BrakeLineageId` 继承续期预算；`revisionReserve` 足额边界。 |

---

## 二、`InterpretationCertificate`（`22 §2.2`）的奥卡姆剃刀裁剪

### 2.1 (A) 本质内核/规格不变式 vs (B) `v0.1` 可裁剪/简化项

| 项目 | 分类 | 处置建议 | 不破 P0 的依据 |
|---|---|---|---|
| **静态声明 vs 动态求值拆分** | **(A) 本质 / (B) 结构重构** | 将 [`22 #L76-L113`](22-blueprint-v4.zh.md#L76-L113) 拆为两样小东西：<br>1. 真正不可变的 **`UseDecl`**：`(useId, formalTargetRef, targetClaim, polarity, admittedDomain, stageEpoch, preRegEpoch, openSlots, depEdges, phiRef)`；<br>2. 无状态纯函数 **`EvalUse(UseDecl, ledger @ seq_now) → (slotVerdicts, wallTaint, useState)`**。 | 消除「标称 `immutable at StageEpoch` 的结构却内含随 `seq` 变化的 `taint` 与 `Refuted` 状态」的自相矛盾；与 `22 #L142, L259` `RecomputeUseState(u, seq_now)` 完全对齐，且强迫每次读取都从账本自底向上重算 `WallTaint`（强化 `21 P0-2`）。 |
| **`OpenSlot.taint` 与 `slotStatus`** | **(B) 冗余缓存，直接删除** | 从静态 `UseDecl` 中删除这两个字段，改由 `EvalUse` 实时返回。 | 同上；原字段只是 `depDAG` + `evidenceLedger` 的派生缓存。 |
| **`bindingId : Hash(...)`** | **(B) `v0.1` 简化为结构元组键** | `OpenSlot` 内在 `v0.1` 直接存强类型字段 `(targetRef, epoch, role, scope, unit, source, ty)`，以**结构相等（canonical tuple）**充当 `BindingId`，推迟引入 `Hash(...)` 摘要。 | 避开 V4 中 `role, scope, unit, source` 被放进 `Hash(...)` 签名却未在 `OpenSlot` 字段列表里声明的规格裂缝（`22 #L80-L88`）；三层 `SlotId / BindingId / ReceiptId` 分离与碰撞拦截（`P0-2`）完全保留。 |
| **`faceId`, `rootId`, `FaceIdExpr`, `dischargeEff`** | **(B) `M0` 冻结项，移出 V4 主规格** | 在 `v0.1` 阶段（`22 #L67` 已明确直接复用 `formal/Dao/`，冻结 `KERNEL-0⁻`），用 `formalTargetRef`（Lean 模块与声明名）+ `slotTy` 替代 `faceId / rootId / FaceIdExpr`；删去全文仅出现 1 次且无定义的 `dischargeEff` 注释（`#L90`）。 | `M0` 在 `STOP-5` 已冻结，留着 `FaceIdExpr` 与 `dischargeEff` 只会给 `v0.1` 实验 B 制造空指针/假依赖；`WallTaint` 四位布尔全清才为 `pureS1` 的要求（`P0-2`）完整保留。 |
| **`C09`（`phiGround` 中）** | **(B) V3 孤儿引用，直接删除** | `22 #L108` 的 `C09 运行回放` 在 V4 全文只出现这一次且无定义（源自 V3 `19 #L86` 绑死 `D2`/`dropped_clauses == 0` 的条件）。`v0.1` 的 `phiGround` 只需 `S1 ReceiptAdapter 校验 + Bridge 显式假设清单`。 | `v0.1` 已经移除了 `D1–D15` 门槛（`22 #L55`），保留 `C09` 属纯 V3 残影。 |
| **`CheckerRecord` 五元组** | **(B) `v0.1` 减负** | `22 #L106-L107` 要求每项检查器附带 5 个字段；在 `v0.1` Exp B 降格为最小三元组 `(checkerId, soundnessAnchor : Option LeanThm, residualAssumptions)`，仅当进入 `M0` 时再补序列化规范 `inputEncoding` 与 `runtimeCorrespondence`。 | 保持「有限检查器不可绕过依赖图覆盖假设」（`21 P0-1`）与诚实标注 `ExternallyAssumed`，同时避免未测先重导致的 `S1-STOP-1`（`>3×` 礼仪税）。 |
| **`domainNonEmpty` / `universalInitCover` / `antiCircularity` + `phiRef` 三字段区分** | **(A) 本质核心不变式，全留** | 一字不动保留 `22 #L94-L105` 与受限 `Obligs` fail-closed 片段规则。 | V4 `P0-1 / P0-E` 灵魂所在，不可裁剪。 |

---

## 三、`RuntimeState`（`22 §3.1, §3.4–3.6`）的奥卡姆剃刀裁剪

### 3.1 (A) 本质规格不变式 vs (B) 可裁剪/简化项

| 项目 | 分类 | 处置建议 | 不破 P0 的依据 |
|---|---|---|---|
| **`WorldHistoryDAG.edges` 与 `WorldNode.w_id`** | **(B) 冗余双写，删除** | `nodes` 已经是 `Map WorldId WorldNode`，且每个节点自带 `parent_cut`（建议合为 `parent : Option (WorldId × AttemptId)`）。删除独立的 `edges : List (WorldId, CutId, WorldId)` 与 `WorldNode.w_id` 字段。 | 单点真源（SSOT）防 `edges` 与 `parent_cut` 脱节；`WorldHistoryDAG` 拓扑信息零损失。 |
| **`CutId` vs `AttemptId` 双编号** | **(B) 合并为单一 `AttemptId`** | `22 #L187, L195` 同时使用 `CutId` 与 `AttemptId`，结果案例三自己在 `22 #L360` 就写出了 `ConsumedBy(3a)`（把 `AttemptId` 填进了 `ConsumedBy(CutId)`）。统一只用 `AttemptId`（既标锁与在途，又标最终消费）。 | 消除类型与走查自相矛盾；幂等 `LocallyQueued(attemptId, payloadDigest)` 与失败 CAS 零变更（`P0-5`）完整保留。 |
| **`CutRecord.status` 与 `WorldNode.availability` 重叠** | **(B) 收缩 `pendingActions` 生命周期** | 规定 `Prepared / Authorized` 为入账前纯局部提案（不进 `RuntimeState.pendingActions`）；`pendingActions` 仅保存真正在途已落盘的 `LocallyQueued(digest) | Dispatched(digest) | Indeterminate(digest)`，终态 `Confirmed / Failed` 入账后即从 `pendingActions` 移出，并与 `WorldNode.availability` 由同一原子步更新。 | 防止 `pendingActions[a].status = Failed` 而 `w.availability = Uncertain(a)` 的双状态机撕裂。保留 `LocallyQueued` 持久线性化点（`P0-5`）。 |
| **`WorldNode.auditDebts`** | **(A) 债务不可擦除不变式 / (B) 位置错放** | **将 `auditDebts` 从每个 `WorldNode` 移到 `RuntimeState` 顶层只增账本 `auditDebts : List AuditDebtNote`**（附 `worldId / oblId` 引用）。 | 保留 `ReconciliationCut` 解污后历史逾期问责绝不擦除（`P0-5D`）；同时彻底消除「每做一次 `Cut` 或 `ReconciliationCut` 都要手动拷贝全量 `auditDebts`，一旦漏拷贝就静默洗白债务」的实现隐患！ |
| **`agentHistories`（三态 `CausalLog`）+ `pendingMsgs : List SerialMsg`** | **(B) 过度通信中间件，大幅瘦身** | 在核心规格与 `v0.1` 中，替换为两项极简状态：<br>1. `unpostedEvents : List ExtEvent`（仅带 `eventTime` 与 `causalParents`）；<br>2. `agentObservedSeq : Map AgentId Nat`（或主体已采纳的事件因果闭包集）。<br>完整的 `delivered / causallyReady / adopted` + `SerialMsg` 队列延后至真实多进程 1D 协议阶段。 | `P0-5` 要防的只是两件事：(1) 未入账事件不得获 `seq`；(2) 主体在 `seq=3` 未知情 `seq=5` 入账的 `r_refute`。这两个性质仅凭 `evidenceLedger` 单调 `seq` + `causalParents` + `agentObservedSeq` 即可严格表达，无需三态广播中间件。 |
| **`epistemicStates : Map AgentId (ScopedState Epi F)`** | **(B) `v0.1` 过度包装** | 在规格上允许主体认识态按需分型：`ScopedCharts` 仅在涉及嵌套推演回滚（如案例一）时启用，一般 `M2 × M3` 探针模型直接使用显式信念集 `B ⊆ S`（闭合 `§3.1` 与 `§3.3` `B'(B, d, a, o)` 之间的类型断层！）。 | `22 §3.1` 写了 `ScopedState Epi F`，`§3.3` 却全篇写 `B ⊆ S` 而未说明 `B` 在 `RuntimeState` 里的位置；显式化 `B` 既瘦身又接通 `Handoff.after`。 |
| **`BrakeRecord.active : Bool` 与 `sunsetDuration`** | **(B) 冗余布尔 & 定义不一致** | 删除 `active : Bool`（与 `activeUntil` 重叠，容易出现 `active=true` 但 `clock ≥ activeUntil` 的脏态），统一用 `status : Inactive | Active(until : Nat) | Released`。补齐 `§3.1` 与案例三 `#L344` 对 `sunsetDuration` 的写法一致性（只作为派生 `until = clock + sunsetDuration` 的常量参数，不存冗余状态）。 | 保留 `activeUntil` 激活时起算与无条件 `Sunset-Release`（`P0-7`）。 |
| **`BrakeRecord.contestVotes`** | **(A) 异议渠道必须独立于 `BrakeRecord`** | 把 `contestVotes` 从 `BrakeRecord` 中**移出**，独立为 `contestations : List Contestation`（或直接记入阻断型 `auditDebts`）。 | **修复潜伏缺陷**：按 `22 #L199-L200`，若当前没有任何已激活的 `BrakeRecord`，`Community_J` 在案例三 `seq=10` 发现 `Obl₁` 逾期时究竟往哪张 `BrakeRecord` 投 `ContestVote`？此外 `BrakeRecord` 只有一个 `quorum` 字段，容易把 `contestVotes` 与 `revokeVotes` 混用同一法定人数。拆出后既精简 `BrakeRecord`（只管刹车与 `RevokeVote`），又让独立异议权在无刹车时同样成立。 |
| **`budgets.stepOrComputeBudget`** | **(B) `v0.1` 可选延后** | `RuntimeState` 必须保留 **`clock : Nat`**（`clock' = clock + 1`）与 **`revisionReserve : Nat`**（防挪用的审查/异议硬底线）；`stepOrComputeBudget` 在案例三 `seq=1..12` 全程从未真正消耗（只检查了 `clock + max_exec ≤ deadline`），在 `v0.1` 可设为可选字段（仅在单步耗时 ≠ 1 的算力预算试验中启用）。 | 保留 `TimeEnvelope` 期限上界（`P0-4C`）与 `erosionRefutesTimelyCorrection` 储备充足性（`P0-7`），砍掉空转记账。 |

---

## 四、`v0.1` 实施计划（`22 §6`）的奥卡姆剃刀裁剪

### 4.1 关键路径错位：把 `Exp C` 从 `Exp D` 的前提序列里解耦出来

对照 [`20 §4.3(4)`](20-v3-redteam-audit.zh.md#L172) 与 [`docs/LOOP.md`](../../LOOP.md#L13,L30)，整个项目当前最硬的实证瓶颈只有一条：**修完 `mirror/` 漏洞（`Exp A`）并加上极薄 `Φ`（`Exp B`）后，在盲锁样本上能不能不靠 `SCOPED_SINGLE_KERNEL_ACK` 后门击败轻量强类型基线 `Arm 2`（`Exp D`）？**

当前 `22 §6.1` 把 **`Exp B`（极薄 `Φ` 原型）** 和 **`Exp C`（有界交错浏览器）** 并列放在 `v0.1b`，排在 `Exp D` 之前。仔细核对依赖图可见：
- **`Exp D` 的 `Arm 3` 定义为 `Arm 2 + Exp B`（`22 #L410`）**——**`Exp D` 对 `Exp C` 零依赖！**
- 如果 `Exp D` 触及 `STOP-1`（`Arm 3` 打不赢 `Arm 2`），整个 `KERNEL-0⁻` 与复杂运行态装置都会立即冻结（`DE-14` / `DE-24`）。此时如果在 `Exp D` 之前先在 `v0.1b` 围绕整套 `RuntimeState`（`WorldHistoryDAG`, `Migrate`, `CausalLog`, `ExecNorm × BrakeRecord`）搭建一个工程化的交错浏览器，就重演了 `20 §3.1(3)` 警告的「还没看清赢不赢就先造复杂装置」。

**极简执行次序建议：**
1. **`v0.1a`（止血与真实对齐基线，零新状态机）：** 执行 **`Exp A`**（`mirror/receipt_adapters.py` + `mirror/thermometer.py` 7 项修复）。
   - *额外瘦身纪律*：项 ⑤ `adapt_bridge_ledger` 只修 `export.sha256` 与 `id/source/status` JSON 解析，**严禁顺带演进成 `27` 桥迁移动力学**（守 `STOP-5`）；项 ⑦ `select_common_fallback` 先用显式有限 `Handoff.after` 转移表修通测后状态选择与 `"false"` 强转 / 缺省 `0` 代价漏洞，不引入通用 `ScopedState` 引擎。
2. **`v0.1b-core`（极薄 `Φ` 验证，不碰 `RuntimeState`）：** 仅做 **`Exp B`**（3 个靶标：`AgreeRefutesClosedCert`、`BayTraj/FisheryParams`、1 个有限 `Handoff.Channel` + `MultiSeasonRegen` 跨季求和引理），且仅使用裁剪后的静态 `UseDecl` + `EvalUse`（不建 `CheckerRecord` 五元组、`FaceIdExpr` 或 `Hash`）。
3. **`v0.1c`（生死门直通）：** 立刻跑 **`Exp D`**（盲锁 `Arm 1` vs `Arm 2` vs `Arm 3`）。
   - *补充诚实提示*：[`docs/LOOP.md#L13,L30`](../../LOOP.md#L13) 记录 `MIR-RRI-2 v3` 上 `9/9` 良性误报全部卡在 `SINGLE_KERNEL_TRUST_BOUNDARY`。`Exp B` 检查的是跨字段/跨绑定/初始化覆盖，未必能自动消解单核信任壁垒；若 `Arm 3` 仅靠修 `Exp A` 就压低误报而相对 `Arm 2` 零增量，必须按 `STOP-1` 当场收手。
4. **把 `Exp C` 降格为「独立非阻塞的纸面无反例自检脚本」：** 不与 `Exp A/B/D` 共享代码库，不作为 `Exp D` 前置，用最小纯状态迁移脚本（< 300 行、只用裁剪后的极简 `RuntimeState`）一次性跑完 9 类并发/治理边缘边界即可丢弃或封存；除非 `Exp D` 过关进 `M0`，绝不把 `Exp C` 升级为常驻系统组件。

---

## 五、因膨胀自身直接制造的分歧与维护灾难（Bloat Hazards）

1. **Hazard 1 · 「标称不可变、实则含动态字段」的缓存撕裂（`22 #L76, L87, L111`）：**
   `InterpretationCertificate` 顶行声明 `immutable at StageEpoch`，体内却存着依赖实时账本重算的 `OpenSlot.taint` 和含 `Refuted` 的 `slotStatus`。一旦实现者按首行注释把证书对象缓存在 `StageEpoch` 级别，迟到驳斥 `r_refute` 入账后就会读到过期 `Clean` / `Valid` 状态，**直接击穿 `FENCE` 防迟到驳斥安全线**。必须物理拆分为 `UseDecl`（静）与 `EvalUse`（动）。
2. **Hazard 2 · V3 孤儿符号污染 V4 契约（`22 #L84, L90, L108`）：**
   `FaceIdExpr`、`dischargeEff`、`C09` 在 V4 全文各仅出现一次，既无类型定义也无语义规则；`sunsetDuration` 只出现在案例三 `#L344` 却不在 `§3.1 BrakeRecord` 结构里；`B ⊆ S` 在 `§3.3` 反复作为主角出现，却不在 `§3.1 RuntimeState` 里显式占位。工程人员按 V4 写 `v0.1` 时必然面对「到底要不要实现 `C09` / `FaceIdExpr` / `ScopedState`」的歧义，或各自脑补实现导致规格与代码再次漂移（`DE-27` / `DE-28` 温床）。
3. **Hazard 3 · 同一状态的双份真源引发静默不一致（`22 #L181-L200, L360`）：**
   - `WorldHistoryDAG.edges` vs `WorldNode.parent_cut`；
   - `WorldNode.availability` vs `CutRecord.status`；
   - `CutId` vs `AttemptId`（**V4 自己已在 `#L360` 写出 `ConsumedBy(3a)` 混用**）；
   - `BrakeRecord.active` vs `activeUntil`；
   - `OpenSlot.bindingId = Hash(...)` vs 字段缺失的 `role, scope, unit, source`。
   任何多处冗余真源都会在实现层变成异步更新 Bug，违背最小内核原则。
4. **Hazard 4 · 逐节点拷贝 `auditDebts` 的静默洗白漏洞（`22 #L190, L371`）：**
   把全历史追责记录 `auditDebts` 放进每个 `WorldNode`，意味着每次 `Cut` 和 `ReconciliationCut` 铸造新节点 `w_new` 时，业务代码都必须记得把 `w_old.auditDebts` 完整复制到 `w_new`。一旦某条恢复路径忘了复制，历史逾期债务就会在无报错的情况下「合法消失」——比放在全局只增账本里危险得多。
5. **Hazard 5 · `v0.1` 礼仪税与「未验证先建造」复发（`S1-STOP-1` + `DE-14` + `DE-24`）：**
   在 `Arm 3` 尚未证明能在盲锁集上击败 `Arm 2` 前，同时要求实现 5 字段 `CheckerRecord`、三态 `CausalLog`、多维 `Budget` 和 `Exp C` 交错引擎，会把工作量推过 `3×` 礼仪税红线，且一旦 `Exp D` 证实 `mirror/` 的真正胜负只来自 `Exp A` 的强类型口径锁（而非复杂 `Φ`），这些周边脚手架就沦为新的维护负资产。

---

## 六、给 `v5-finalizer` 的可操作手术清单（Δ 改动表）

| 序号 | 目标位置（`22-blueprint-v4.zh.md`） | 具体手术动作 | 收益 |
|---|---|---|---|
| **Δ-1** | `§2.2`（`#L76-L113`） | 物理拆出静态 `UseDecl` 与动态纯函数 `EvalUse(UseDecl, ledger @ seq_now)`；删去证书内存储的 `taint` 与 `slotStatus`。 | 根除静态缓存读到过期污名的安全漏洞。 |
| **Δ-2** | `§2.2`（`#L78-L90, L106-L108`） | ① 在 `v0.1` 删除孤儿字段 `FaceIdExpr`、`dischargeEff`、`C09`，将 `faceId/rootId` 延后至 `M0`；② `OpenSlot` 直接显式写清 `(targetRef, epoch, role, scope, unit, source, ty)` 作结构主键，延后 `Hash(...)`；③ `CheckerRecord` 在 `v0.1` 瘦身为 3 字段。 | 消灭 V3 残影与规格歧义，直接降低 `Exp B` 礼仪税。 |
| **Δ-3** | `§3.1`（`#L179-L195`） | ① `WorldHistoryDAG` 删 `edges` 与 `WorldNode.w_id`；② 统一 `CutId` 与 `AttemptId` 为 `AttemptId`（同步修正 `#L360` 混号）；③ `pendingActions` 仅保留已落盘在途态 `LocallyQueued \| Dispatched \| Indeterminate`，与 `availability` 原子联动。 | 消灭多份真源冲突；保持 `P0-5` 零回退。 |
| **Δ-4** | `§3.1` & `§3.4`（`#L190, L271, L371`） | 将 `auditDebts` 从 `WorldNode` 移至顶层只增账本 `auditDebts : List AuditDebtNote`（附 `worldId / oblId` 引用）。 | 从结构上封死 `ReconciliationCut` 漏拷贝导致的债务擦除 Bug。 |
| **Δ-5** | `§3.1` & `§3.6`（`#L199-L200, L286`） | `BrakeRecord` 删 `active : Bool` 改 `status : Inactive \| Active(until) \| Released`，明确 `sunsetDuration` 为配置常量；将 `contestVotes` 移出 `BrakeRecord` 成为独立的 `contestations` 通道。 | 修复「无活跃刹车时无法 `ContestVote`」的模型漏洞并消去布尔/期限不一致。 |
| **Δ-6** | `§3.1` & `§3.3`（`#L192-L194, L201`） | ① `agentHistories (3态)` + `pendingMsgs` 在核心规格瘦身为 `unpostedEvents` + `agentObservedSeq`；② 显式写明信念集 `B ⊆ S` 在运行态中的位置，区分一般 `B` 与可选 `ScopedState`；③ `stepOrComputeBudget` 标为 `v0.1` 可选字段（保留 `clock` 与 `revisionReserve`）。 | 对齐 `§3.1` 与 `§3.3` 类型；省去无用记账与过早消息中间件。 |
| **Δ-7** | `§6.1`（`#L391-L411`） | 将主路径重排为 **`Exp A → Exp B → Exp D`**；将 `Exp C` 解耦为不阻塞 `Exp D` 的独立极小纸面反例自检脚本（< 300 LOC，不进常驻基础设施）。 | 严格落实 `DE-14 / DE-24`：先低成本验证 `Arm 3 > Arm 2` 是否成立，再决定是否投资任何状态机与 `M0` 设施。 |
