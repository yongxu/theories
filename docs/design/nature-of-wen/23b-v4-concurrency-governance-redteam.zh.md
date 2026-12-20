# V4 蓝图并发、拓扑与治理语义对抗红队审计报告

> **审计对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)（只读对照 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)、[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)、[`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean)、[`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean)）  
> **审计范围：**（1）`FENCE` / `WorldNode` / `ReconciliationCut`；（2）`Migrate` / `clockUnitStep` / `ScopedCharts` / `Channel`；（3）案例三（`seq=0..12`）逐拍不变式；（4）`ExecNorm × BrakeRecord` 治理。  
> **总评结论：** V4 成功清除了 V3 的多处显性自相矛盾，但在为修补 V3 而新引入的 **正交 `WorldNode`、`ReconciliationCut`、跨代 `Migrate`、锁存 `suspendedByBrake` 与全序列计数规则** 中，仍存在 **8 项 P0 级规格漏洞/自相矛盾**、**6 项 P1 级裂痕** 与 **3 项 P2 级边缘隐患**；在 `v0.1` 实验 C（有界交错浏览器）运行前必须在 V5 中收口。

---

## 问题总览矩阵

| 编号 | 级别 | 攻击面 | 核心故障模式 |
|---|---|---|---|
| **P0-1** | **P0** | `WorldNode × ReconciliationCut` | `ancestry` 继承与 `FENCE ③` 构成两难：保留旧 `UseId` 致解污后永久活锁，删改则破坏世系与历史追责；`WorldNode` 亦缺历史污名摘要字段 |
| **P0-2** | **P0** | `FENCE × LocallyQueued` | `LocallyQueued → DispatchedToHost` 非原子窗口产生孤儿 `LockedBy` 死锁 / 宿主裂脑；`ReconciliationCut` 条件 1 漏检 `LockedBy` |
| **P0-3** | **P0** | `Migrate × StageEpoch` | `LocallyQueued(k)` 跨代撕裂；`Migrate` 仅约束 `discharged_{k+1} → discharged_k`，漏锁 `outstanding`、`ExecNorm` 与 `BrakeRecord` |
| **P0-4** | **P0** | `ScopedCharts × clockUnitStep` | 入口组合预算守卫无法防并发与多步推进导致的超期耗尽；`δ_exec=2` / `0` 费 `pop` 与 `clock' = clock + 1` 直接冲突 |
| **P0-5** | **P0** | 案例三 `seq=6, 9` | 被拒 `FENCE` / 非法操作仍推进全局 `clock` 与 `seq`，造成零预算成本的 **Clock-Pumping DoS**（直接刷穿 `deadline` 与 `activeUntil`） |
| **P0-6** | **P0** | 案例三 `seq=8, 9, 12` | `seq=8` 耗尽 `reinvokeBudget: 1→0` 与 `seq=12` 对照声称「仍余 `1`」直接矛盾；`clock=12 == activeUntil` 与 `RevokeVote` 发生边界竞态 |
| **P0-7** | **P0** | `BrakeRecord.reinvokeBudget` | 跨世系只减不补把防无限续期误做成「系统全生命周期一次性制动」，解制一次后永久丧失再次紧急制动能力 |
| **P0-8** | **P0** | `ExecNorm.suspendedByBrake` | 规范中完全缺失 `suspendedByBrake := false` 的形式化转移与 `ContestVote` 互锁：机内永久停机 vs 非形式人类审核绕过 |
| **P1-1** | **P1** | `WorldNode.ancestry × r_refute` | 缺失 `ancestry` 并集更新规则；迟到驳斥按 `node.ancestry` 传播漏掉在途 `c.deps`；`w_new` 继承 `PendingRefutation` 无对应字段 |
| **P1-2** | **P1** | `CausalLog` vs `RuntimeState` | 异步 `visibleTo`（`delivered/causallyReady/adopted`）与同步全局 `clock`/`FENCE`/`M4` 之间的归属边界未划清 |
| **P1-3** | **P1** | `Handoff.Channel.move` | 模态 2B 主动探针未规定 `FENCE`/锁/幂等性，与并发 `Cut` 竞态可误触发 `ModelRefuted (悖)` 或重放双写 |
| **P1-4** | **P1** | 案例三 `seq=1..12` 细节 | 多动作打包同 `seq/clock`、`max_exec` 超时错拍、漏检 `Obl₁.deadline`、`ImpactNotice` 漏发 `Cut₁/₂`、`ContestVote` 未撤销即放行 |
| **P1-5** | **P1** | `FENCE ④ × ExecNorm` | 存在量词「存在关联 `ExecNorm`」允许借另一 `NormId'` 绕过 `suspendedByBrake`，缺动作/资源作用域绑定 |
| **P1-6** | **P1** | `revokers × revisionReserve` | `|revokers \ invokers| < quorum` 逃过静态校验；`ContestVote/RevokeVote` 耗尽不可补充的 `revisionReserve` 致后期失能 |
| **P2-1** | **P2** | `M4` 费用不对称 | `InvokeBrake` 零费而 `Contest/Revoke` 烧 `revisionReserve`，存在非对称耗竭攻击 |
| **P2-2** | **P2** | `M4` 异步投递顺序 | `InvokeBrake/ContestVote/RevokeVote/Migrate` 是否经 `pendingMsgs` / `CausalLog` 排序未说明 |
| **P2-3** | **P2** | `WorldNode.auditDebts` | 仅声明为 `List AuditDebtNote` 文本笔记，无结构化状态与清偿门控，属只写不检元数据 |

---

## 一、攻击面（一）：`FENCE` / `WorldNode` / `ReconciliationCut`

### `[P0-1]` `ReconciliationCut` 与 `ancestry` 语义两难（永久 `FENCE` 活锁 vs 世系/历史污名抹除）

**定位：** [`22-blueprint-v4.zh.md#L184-L191, L259, L265-L272, L371`](22-blueprint-v4.zh.md#L184-L191)

**漏洞机理：**
1. `WorldNode`（L188-189）声明 `taintSet : Set (UseId × ReceiptId)` 为「只增污名」，同时声明 `ancestry : Set UseId` 为「世系继承的 `UseId` 集合」。
2. `FENCE @ seq_now` 条件 ③（L259）要求：`∀ u ∈ c.deps ∪ w_in.ancestry, RecomputeUseState(u, seq_now) == Valid`。
3. 在案例三 `seq=11`（L371）与 §3.4.4（L270-271）中，`ReconciliationCut` 在受污节点 `w₃`（`w₃.ancestry = {UseId₁, UseId₂}`，其中 `UseId₁` 处于 `Reopened(Refuted, seq=5)`）上铸出新节点 `w₄（availability = Free, taintSet = ∅）`，却**未定义 `w₄.ancestry` 的计算规则**，导致无论怎样实现都会破环：
   - **分支 A（若 `w₄.ancestry` 忠实继承 `w₃.ancestry`）：** 则 `UseId₁ ∈ w₄.ancestry` 且 `UseState(UseId₁) == Reopened(Refuted)` 永远为真。即便 `w₄` 已完成 `ReconciliationCut` 物理对账且 `BrakeRecord` 在 `seq=12` 已解除，**此后一切基于 `w₄` 的常规 `FENCE` 仍在条件 ③ 永久失败**（全系统永久活性死锁）。
   - **分支 B（若 `ReconciliationCut` 条件 3「解除/替代失效依赖」从 `w₄.ancestry` 中剔除 `UseId₁`）：** ① 破坏了 `ancestry` 作为物理因果世系的单调性（`UseId₁` 确曾塑造过 `w₁ → w₂ → w₃ → w₄` 的物理世界，却从世系中被静默擦除）；② `w₄` 与旧树枝之间出现世系断层，若后续又有针对 `UseId₁` 衍生物理残留的新驳斥回执或事后审计沿 `w₄.ancestry` 回溯，`UseId₁` 已不可见。
4. **字段类型错配：** §3.4.4(4)（L271）要求 `w₄`「显式保留并继承历史 `taintSet` 摘要、`Post-Cut Impact Notice` 记录与未清偿 `auditDebts`」，但 `WorldNode` 结构体（L184-191）**根本没有 `historicalTaintSummary` 或 `impactNotices` 字段**（只有无类型约束的 `auditDebts : List AuditDebtNote`），使「历史污名保留」在规格层无处落盘。

**反例轨迹：**
- `seq=1`: `Cut₁(UseId₁)` 落刀生 `w₁ (ancestry={UseId₁})`；`seq=2`: `Cut₂(UseId₂)` 生 `w₂ (ancestry={UseId₁, UseId₂})`；
- `seq=5`: `r_refute` 驳斥 `UseId₁` → `UseState(UseId₁) := Reopened`；
- `seq=11`: 对 `w₃` 执行 `ReconciliationCut(UseId_new)` 得 `w₄`；
- `seq=12`: `Brake` 解除，`Agent-A` 用有效 `UseId_new` 提交 `Cut₅` 走常规 `FENCE` on `w₄` → 若 `UseId₁ ∈ w₄.ancestry` 则 `FENCE ③` 永久拒绝（活锁）；若 `UseId₁ ∉ w₄.ancestry` 则物理曾受 `UseId₁` 影响的 `w₄` 丢失 `UseId₁` 世系锚点。

---

### `[P0-2]` `LocallyQueued → DispatchedToHost` 非原子窗口导致的孤儿 `LockedBy` 死锁与裂脑

**定位：** [`22-blueprint-v4.zh.md#L181, L187, L255-L263, L265, L268`](22-blueprint-v4.zh.md#L181)

**漏洞机理：**
1. §3.4.2（L255）明确把执行流水线拆为两个前后阶段：`LocallyQueued(attemptId, payloadDigest) → DispatchedToHost`。然而 `FENCE`（L256-262）和案例三 `seq=3`（L351）把「持久化 `LocallyQueued`、置 `w.availability := LockedBy(attemptId)`、向外部宿主发射 `Dispatched`」描述成同一步。
2. 在无跨宿主 2PC 的真实分布式系统中，本地 WAL 写盘与远端宿主 RPC 之间必存在可观测间隙，产生两类 P0 漏洞：
   - **孤儿 `LockedBy` 永久活锁：** 若进程在 `LocallyQueued(3a)` 写盘（已置 `w.availability := LockedBy(3a)`）后、`DispatchedToHost` 发出前崩溃，或如 §3.4.3（L265）所述被迟到 `r_refute`「拦截尚未发包的 `LocallyQueued`」——**V4 没有为「未发包即撤回的 `LocallyQueued`」定义把 `w.availability` 从 `LockedBy(3a)` 退回 `Free` 的转移规则**，且 `ReconciliationProbe` 仅处理 `Uncertain(attemptId)`，导致 `w` 永久卡死在 `LockedBy(3a)`。
   - **撤回/发射并发裂脑：** 若拦截线程把尚未看到发包回执的 `LocallyQueued(3a)` 标记撤回并释放 `w.availability := Free`，而并发调度线程恰在此时把已从 WAL 读出的 `3a` 发往宿主，宿主真实执行了 `3a`，而本地已放行下一个 `Cut₄` 写入同一 `w`，构成经典**裂脑双写**。
   - **`ReconciliationCut` 条件 1 漏检 `LockedBy`：** §3.4.4(1)（L268）仅校验「所有在途 `Uncertain` 尝试已获宿终局解决」，遗漏了卡在 `LockedBy(attemptId)` 的尝试，且单 `front : WorldId`（L181）设计下，宿主网络分区导致 `Uncertain` 无法终结且无外部物理栅栏时，全局所有无关资源全部饿死。

---

### `[P1-1]` `ancestry` 缺更新式、驳斥传播漏掉在途 `c.deps`、`PendingRefutation` 无字段

**定位：** [`22-blueprint-v4.zh.md#L184-L195, L265, L360`](22-blueprint-v4.zh.md#L184-L195)

1. V4 从未给出 `Cut` 确认后 `w_next.ancestry` 的严格定义（应为 `w_in.ancestry ∪ c.deps`；若漏并 `c.deps`，则 `Cut` 当步使用的 `UseId` 根本不进后代 `ancestry`）。
2. 假设 `Cut₃` 在 `seq=3` 使用了新契约 `UseId₃`（`UseId₃ ∉ w₂.ancestry`），`w₂` 处于 `LockedBy(3a)` / `Uncertain(3a)`。`seq=5` 时 `r_refute` 驳斥 `UseId₃`：按 §3.4.3(③) 沿 `node.ancestry` 传播，**`w₂.taintSet` 仍为空**；按(④) 仅对 `Cut₃` 挂接 `PendingRefutation(r_refute)`。到了 `seq=7`（L360）若 `3a` 确认为 `Confirmed`，按 L360「新子孙节点 `w₃` 出生即继承 `taintSet` 与 `PendingRefutation`」——但 **`WorldNode` 上并无 `pendingRefutations` 字段**，且 `w₃.taintSet` 若不把 `(UseId₃, r_refute)` 并入，`Clean(w₃) :≡ (availability == Free ∧ taintSet == ∅)` 将错误判定为 `true`！

---

### `[P1-2]` 异步 `CausalLog (visibleTo)` 与同步 `RuntimeState` 边界未划清

**定位：** [`22-blueprint-v4.zh.md#L193, L251-L253, L351, L354`](22-blueprint-v4.zh.md#L193)

§3.4.1（L252-253）为 `agentHistories` 定义了 `delivered / causallyReady / adopted` 与 `visibleTo(agent, t)`，但并未界定：
1. `visibleTo(agent, t)` 中的 `t` 是逻辑时钟 `clock`、账本 `seq` 还是 `eventTime`？
2. 哪些操作读本地 `visibleTo`（如主体提议 `Cut`），哪些操作读全局同步快照（如 `FENCE`、`M4`、`RecomputeUseState`）？若 `Agent-A` 基于本地滞后 `visibleTo` 运行多步 `ScopedCharts`（扣 `RuntimeState.budgets` 与 `clock`），之后被全局 `FENCE` 驳回，已扣除的全局 `clock` 与他人共享时间窗将直接被本地滞后视图污染。

---

## 二、攻击面（二）：`Migrate` / `clockUnitStep` / `ScopedCharts` / `Channel` 转移

### `[P0-3]` `Migrate (StageEpoch k → k+1)` 跨代并发撕裂与语义偷换漏洞

**定位：** [`22-blueprint-v4.zh.md#L76, L257, L274-L280, L365-L366`](22-blueprint-v4.zh.md#L76)

**漏洞机理与反例：**
1. **在途 `LocallyQueued(stageEpoch=k)` 跨代死锁/绕过：**
   `FENCE` ①（L257）要求 `state.stageEpoch == c.stageEpoch`；`UseDecl` 在 `StageEpoch k` 不可变（L76）。若 `Attempt 3a` 在 `stageEpoch = 1` 通过 `FENCE` 进入 `LocallyQueued(3a)`（`w₂.availability = LockedBy(3a)`），尚未发包时系统执行 `Migrate (1 → 2)`（§3.5(3) 原样保留 `LocallyQueued`）。此时 `state.stageEpoch = 2 ≠ c.stageEpoch = 1`：
   - 若发包器不再复查 `stageEpoch`，则 `StageEpoch 1` 的旧契约/载荷绕过 `StageEpoch 2` 的类型与规范约束发射到宿主（**版本隔离绕过**）；
   - 若发包器阻断发射，V4 未定义取消 `LocallyQueued` 后如何释放 `LockedBy(3a)`（**跨代锁死**）。
2. **`Migrate` 只守卫 `discharged_{k+1} → discharged_k` 的四重绕过反例：**
   §3.5(2)（L279）只要求维持 `(OblId, triggerTime, deadline)` 数值不变及 `discharged_{k+1}` 在公共投影上蕴含 `discharged_k`。
   - **反例 A（空真不可达偷换）：** `Migrate (1 → 2)` 将 `Obl₁` 的 `discharged₂` 改为 `False`（或把 `Obl₁` 从 `outstanding` 改为需要一个已被 `ExecNorm₂` 禁止的动作才能满足），`False → discharged₁`  vacuously 成立，**表面守恒、实质永久剥夺履约可能**。
   - **反例 B（私有状态投影逃逸）：** 若 `discharged₁` 依赖 `State_1` 中未落入公共投影的字段，则「在公共投影上 `discharged₂ → discharged₁`」根本无法良定义。
   - **反例 C（`ExecNorm` / `BrakeRecord` 跨代静默篡改）：** §3.5(3)（L280）仅显式保留 `BrakeLineageId` 续期计数与 `revisionReserve`，**遗漏了 `ExecNorm.authorized`、`ExecNorm.suspendedByBrake`、`BrakeRecord.active`、`BrakeRecord.revokers`、`quorum` 与 `contestVotes` 的跨代不变性要求**！恶意 `Migrate` 可在 `Brake` 激活期间保持 `deadline` 与 `reinvokeBudget` 不变的同时，于 `State_{k+1}` 中把 `ExecNorm.authorized` 扩权或清除 `contestVotes`。

---

### `[P0-4]` `ScopedCharts` 入口组合守卫失效与 `clockUnitStep` 直接冲突

**定位：** [`22-blueprint-v4.zh.md#L202, L226, L278, L304-L306`](22-blueprint-v4.zh.md#L202) · [`ShengshengSkeleton.lean#L110`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L110)

**漏洞机理与反例：**
1. **入口一次性守卫防不住并发推进与多步 `inner`：**
   L226 要求入栈（`push`）前检查一次：`clock + δ_push + δ_inner + δ_pop + δ_verify + δ_review + δ_exec ≤ deadline(w)`。但 `clock` 是全局共享字段（`RuntimeState.clock`, L202）。
   - **并发推进反例：** `Agent-A` 于 `clock=0, deadline=8` 通过守卫（`0 + 1+1+1+1+1+2 = 7 ≤ 8`）进入 `push`（`clock=1`）；在 `Agent-A` 执行 `inner` 期间，`Agent-B` 提交两笔账本/治理事件使全局 `clock` 推进至 `4`；`Agent-A` 退出 `pop` 时 `clock=5`，此时剩余必需步骤耗时 `1+1+2 = 4` 导致 `5 + 4 = 9 > 8 = deadline`！`Agent-A` 已不可逆消耗 `computeBudget` 与时间，最终被 `FENCE ⑤` 拦截，形成可被他方节奏触发的**预算耗尽 DoS**。
   - **嵌套/多步反例：** `ScopedCharts` 规则未限制 `inner` 只能走 1 步或禁止嵌套 `push`，若 `inner` 走 2 步以上，单次静态 `δ_inner` 上界即失效。
2. **与 `clockUnitStep` 的硬冲突：**
   §3.5(1)（L278）与 `ObligationProcessValid.clockUnitStep`（[`ShengshengSkeleton.lean#L110`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L110)）要求**每一次**状态转移严格满足 `clock' = clock + 1`。然而 L226 允许 `pop`「显式标为 `0` 费用元操作」，且案例一（L305）设 **`δ_exec = 2`**（单步执行跨 2 拍）！
   - 若 `exec` 单步使 `clock' = clock + 2`，则直接违背 `clockUnitStep`（破坏 `runClockExact` 与 `dueFloorForcesDischargeByDeadline`）；
   - 若 `0` 费用 `pop` 修改了 `epistemicStates` 却不加 `clock`，同样违背「每次持久转移 `clock' = clock + 1`」（除非明确将多步微观动作拆解为原子单位步，并禁止 `0` 时钟持久转移）。

---

### `[P1-3]` `Handoff.Channel.move` 主动探针缺失 `FENCE`/幂等边界，并发下可误触发 `ModelRefuted (悖)`

**定位：** [`22-blueprint-v4.zh.md#L68, L235-L241`](22-blueprint-v4.zh.md#L68) · [`Handoff.lean#L24-L34`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L34)

1. §2.1 M2（L68）把 `Handoff.Channel.move` 归入**写世界主动探针（模态 2B）**，与 `Cut` 并列；但全文从未规定 `Channel.move` 是否须过 `FENCE`、是否锁定 `WorldNode.availability := LockedBy(...)`、是否在 `WorldHistoryDAG` 上产生边：
   - **若不过 `FENCE`/不加锁：** 并发 `Cut`（或两次重放的 `Channel.move`）在探针执行期间改变了物理世界状态，导致报告 $o$ 与探前信念 $B$ 经 `M₂.move d` 的前推像 $B'(B, d, a_{\text{probe}}, o) = \emptyset$，按 L240 **直接错误触发 `ModelRefuted (悖)`** 并冻结全部下游 `Cut`（并发误杀）；且探针超时重放将执行两次非幂等写世界扰动。
   - **若完全套用常规 `FENCE`：** 则一旦 `w` 处于 `Uncertain`、`taintSet ≠ ∅` 或 `suspendedByBrake = true`，连诊断型主动探针（如案例三 `seq=7` 的 `ReconciliationProbe`）也会被阻断，陷入无观测可对账的死局。
2. L240 的 `ModelRefuted (悖)` 仅说「冻结所有依赖该模型的下游 `Cut`」，未说明其如何映射回 `UseState := Reopened(Refuted)` 与 `WorldNode.taintSet`。

---

## 三、攻击面（三）：案例三（`seq=0..12`）逐拍状态不变式审计

逐拍对照 [`22-blueprint-v4.zh.md#L338-L375`](22-blueprint-v4.zh.md#L338-L375) 与 §3.1–3.6 规范：

| 拍号 (`seq, clock`) | 案例三宣称行为 | 核对 V4 规格不变式 | 判定与具体问题 |
|---|---|---|---|
| `seq=0, clock=0` (`epoch=1`) | 初始化 `w₀`、`UseId₁`、`Obl₁(dl=10)`、`ExecNorm(vu=15)`、`BrakeRecord(reinvokeBudget=1, quorum=2)`、各 `budget=20, reserve=4` | `revokers={Community_J, Auditor_C, Agent-B}`，排除触发者 `Agent-B` 后余 2 ≥ `quorum=2` | **缺失记账：** `UseId₂` 从未在 `seq=0..2` 注册或过 `Φ` 即在 `seq=2` 投入使用；`Agent-A` 的 `stepOrComputeBudget=20` 在后续所有步骤从未追踪扣减 |
| `seq=1, clock=1` | `FENCE @ seq=1` 检查 `1 + max_exec(1) ≤ 15` → `LocallyQueued(1a) → Dispatched → Confirmed(Cut₁)` → `w₁` | §3.4.2 声称 6 态流水线；§3.5(1) 要求单步 `clock'=clock+1`；§3.4.2 ⑤ 要求 `clock + max_exec + max_downstream ≤ deadline` | **[P1-4a] 三重失配：** ① `LocallyQueued → Dispatched → Confirmed` 三个可异步中断阶段压进单拍 `seq=1, clock=1`；② 检查式漏掉 `max_downstream` 与 `Obl₁.deadline=10`；③ `FENCE` 处 `clock` 取 post-step 值 `1` 而非 pre-step 值 `0` |
| `seq=2, clock=2` | `Cut₂(UseId₂)` on `w₁` → `Confirmed` → `w₂` | `FENCE` 应核验 6 项并扣 `Agent-A` 预算 | **省略不规范：** 跳过 `FENCE` 检查与预算扣减，且未写出 `w₂.ancestry := w₁.ancestry ∪ {UseId₂}` 的一般更新律 |
| `t_ext ≈ 2.4` | 远端生成 `r_refute`，`causalParents = ∅`，不分配 `seq` | §3.4.1 外部事件未入账不赋 `seq` | **注：** 若 `r_refute` 驳斥 `BindingId_obs`，令 `causalParents = ∅` 将脱离观测因果链 |
| `seq=3, clock=3` | `Agent-A` 发起 `Cut₃(3a, max_exec=2)`，`3 + 2 ≤ 15`，`LocallyQueued` + `LockedBy(3a)` + `Dispatched(3a)` | §3.4.2 线性化点 vs §3.4.3 拦截窗口 | **[P0-2] 混并原子：** 把 `LocallyQueued` 与 `Dispatched` 合并到同拍，掩盖了 §3.4.3 宣称的「拦截尚未发包的 `LocallyQueued`」竞态窗口 |
| `seq=4, clock=4` | `Cut₃` 超时 → `Indeterminate(3a)`，`w₂.availability := Uncertain(3a)` | `max_exec = 2`（从 `seq=3` 起算应至 `clock = 5`） | **[P1-4b] 时序自相矛盾：** `seq=3` 发射时 `max_exec=2`，仅过 1 拍到 `clock=4` 即超时（除非起算时刻为 `clock=2`） |
| `seq=5, clock=5` | `r_refute` 入账 `seq=5`；`UseId₁` 重开；`w₁,w₂` 并入污名；对 `Cut₃` 挂 `PendingRefutation` 并签发 `ImpactNotice` | §3.4.3 仅列对 `Dispatched/Indeterminate` 挂 `PendingRefutation` | **[P1-4c] 漏签已确认切口：** `Cut₁` 与 `Cut₂` 已用 `UseId₁` 落刀确认，`seq=5` 却未对 `Cut₁/Cut₂` 签发 `Post-Cut Impact Notice`；同时 `seq=7` 又对 `Cut₃` 重复补发 `ImpactNotice(Cut₃)` |
| `seq=6, clock=6` | `Agent-A` 尝试 `Cut₄` 被 `FENCE @ seq=6` 拒绝，对 `w₂` 零变更 | §3.5(1) 仅「持久状态转移」才 `clock'=clock+1`；§3.4.1 账本入账才赋 `seq` | **[P0-5] Clock-Pumping DoS 漏洞（致命）：** 零变更的失败 `FENCE` 竟推进了全局 `seq: 5→6` 与 `clock: 5→6`！见下方完整反例轨迹 |
| `seq=7, clock=7` | `ReconciliationProbe` 确认 `3a` 已 `Confirmed`，生 `w₃ (Free, taint={(UseId₁, r_refute)})` | §3.4.3 称 `w₃` 继承 `taintSet` 与 `PendingRefutation` | **[P1-1] 字段缺失：** `WorldNode` 无 `PendingRefutation` 字段；`Channel/Probe` 未过 `FENCE` 却推进了全局 `seq/clock` |
| `seq=8, clock=8` | `Agent-B` 触发 `InvokeBrake`：`active=true`, `activeUntil=12`, **`reinvokeBudget: 1→0`**, `suspendedByBrake:=true` | §3.6.2 规则 3 | **记录锚点：** 此拍过后 `reinvokeBudget` 已严格变为 **`0`** |
| `seq=9, clock=9` | ① 尝试再 `InvokeBrake` 被拒（因 **`reinvokeBudget == 0`**）；② 恶意 `Migrate` 被拒；③ 合法 `Migrate 1→2` | 1 拍内混装 2 次失败拒绝与 1 次成功迁移 | **[P0-5] 同源失范 + [P0-3] 跨代漏锁：** 恶意/失败操作与成功迁移混占同一 `seq=9, clock=9`；合法 `Migrate` 未说明对 `ExecNorm`、`BrakeRecord` 与 `StageEpoch 1` 下 `UseId₁/₂` 的跨代绑定处理 |
| `seq=10, clock=10` | `clock=10` 未履约 → `dueFloor` 失败触发 `Overdue(Obl₁)`；`Community_J` 耗 `revisionReserve: 4→3` 投 `ContestVote` | `ContestVote`「锁死任何常规 `Cut` 或 `Revoke` 放行」 | **注：** `dueFloor` 在 `clock=10` 已永久破缺（`ShengshengSkeleton` 的 `ObligationProcessValid` 对全运行成立 `dueFloor` 为前提） |
| `seq=11, clock=11` | ① `r_obl1` 记 `DischargedLate(11)` + `auditDebts`；② `ReconciliationCut` 铸 `w₄ (Free, taint=∅)` | §3.4.1 每次回执入账递增 `seq`；§3.5(1) 每次持久转移 `clock+1`；§3.4.4(4) | **[P0-1] + [P1-4d]：** ① 两笔独立持久转移（`r_obl1` 入账与 `ReconciliationCut` 铸 `w₄`）违规合占同一 `seq=11, clock=11`；② `w₄.ancestry` 留 `UseId₁` 则后续 `FENCE` 永久活锁，删 `UseId₁` 则毁世系 |
| `seq=12, clock=12` | 正常路径：`Community_J` 与 `Auditor_C` 投 `RevokeVote` → `Released` → 人类清 `suspendedByBrake`；对照路径：若 `reinvokeBudget` 仍余 `1`，`clock=12` 触发 `Sunset-Release` | `seq=8` 已耗尽 `reinvokeBudget=0`；`seq=10` `ContestVote` 锁死 `Revoke`；`activeUntil=12` | **[P0-6] 直接自相矛盾 + 边界竞态 + [P0-8]：** ① 对照路径宣称「`reinvokeBudget` 仍余 `1`」直接违背 `seq=8` 的 `1→0` 与 `seq=9` 的 `==0`；② `seq=10` 的 `ContestVote` 未撤回却在 `seq=12` 直接 `Revoke` 放行；③ `clock=12 == activeUntil` 在拍首已满足日落条件，与 `RevokeVote` 发生边界竞态 |

#### 重点具体反例：`[P0-5]` 失败 `FENCE` 推进 `clock` 导致的 Clock-Pumping 攻击轨迹

假设沿案例三 `seq=5`（`clock = 5, Obl₁.deadline = 10`）状态，恶意或故障循环中的 `Agent-A`（无需任何外部执行权限，且失败 `FENCE` 不扣 `stepOrComputeBudget`）连续 5 次在 `w₂` 上提交非法 `Cut`（如 `Cut₄..Cut₈`）：
1. 按案例三 `seq=6` 的语义，每次被拒的 `FENCE` 令 `seq := seq + 1, clock := clock + 1`。
2. 经过 `seq=6, 7, 8, 9, 10`，**`clock` 已被空转推进至 `10`**！
3. **`Obl₁` 在没有任何真实推进工作的情况下于 `clock=10` 被迫违约逾期（`Overdue(Obl₁)`）**；同理，若在 `seq=8` 激活 `BrakeRecord(activeUntil=12)` 后，任意一方连续提交 4 次非法 `FENCE` 或非法 `InvokeBrake`（若其也加 `clock`），**直接将 `clock` 刷至 `12`，强行提前打穿紧急制动的 `Sunset-Release` 保护窗口**！

---

## 四、攻击面（四）：`ExecNorm × BrakeRecord` 治理协议

### `[P0-7]` `reinvokeBudget` 跨世系永久不可恢复耗尽陷阱（一次性制动）

**定位：** [`22-blueprint-v4.zh.md#L70, L290, L344, L362, L374`](22-blueprint-v4.zh.md#L70) · [`BrakeReview.lean#L21-L24`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L21-L24)

**漏洞机理：**
[`BrakeReview.lean#L21-L24`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L21-L24) 指出的漏洞是「**单次制动事件激活期间**可无限重复 `.invokeBrake` 推迟日落」。V4 规则 3（L290）为堵死借新 `NormId'` 洗白续期上限，把 `reinvokeBudget` 绑死在不可重置的 `BrakeLineageId` 上且跨 `NormId` / `Migrate` 继承，却**未区分「激活态续期（extend while active）」与「经 `ReconciliationCut` + 人类重授权后的新一轮事故独立制动（new incident after full release）」**。

**反例轨迹：**
1. `seq=0`: `BrakeRecord(lineageId = "L_brake_1", reinvokeBudget = 1)`；
2. `seq=8`: `Agent-B` 合法制动一次 → `reinvokeBudget: 1 → 0`；
3. `seq=11..12`: 世界完成 `ReconciliationCut`，制动经 `RevokeVote` 合法解除，人类清 `ExecNorm.suspendedByBrake := false`，系统恢复正常生产；
4. `seq=20`: `Agent-A` 在新合同下再次触发严重异常，`Agent-B` 与 `Community_J` 试图调用 `InvokeBrake` 紧急叫停 → **因 `L_brake_1.reinvokeBudget == 0` 永久不可重置，且规则 3 禁止发新 `NormId'` 重置，全部监督者与受影响方永久丧失再次触发制动的能力！**

---

### `[P0-8]` `ExecNorm.suspendedByBrake := false` 缺失形式化门控（永久停机 vs 权限绕过两难）

**定位：** [`22-blueprint-v4.zh.md#L285, L373-L374`](22-blueprint-v4.zh.md#L285)

**漏洞机理：**
1. §3.6.1（L285）规定制动触发时置 `suspendedByBrake := true`，且日落时保持 `true` 直到「经独立解制/人类复核显式重授权」。
2. **V4 既没有定义把 `suspendedByBrake` 置回 `false` 的 `M4` 形式化事件/操作名，也没有给出它的前置门控**（谁有权执行？是否要求 `BrakeRecord.active == false`？是否要求 `w_front` 满足 `Clean(w_front)`？是否要求全部 `ContestVote` 已裁决结案？）。
3. 这直接造成二选一死局：
   - **若按形式机严格语义看（无转移规则置 `false`）：** 一旦发生过任意一次 `InvokeBrake`，`suspendedByBrake` 成为单向锁存位，系统进入**不可恢复停机（Unrecoverable Halt）**；
   - **若允许未建模的「人类审核」直接外部改写 `suspendedByBrake := false`：** 假设在案例三 `seq=10` `Community_J` 已投出 `ContestVote`，`seq=12` `activeUntil=12` 触发 `Sunset-Release` 后，**人类运维在 `w₃` 仍受污或 `ContestVote` 未结案时直接外部清除 `suspendedByBrake := false`**——这便**彻底绕过了 `Community_J` 的 `ContestVote` 异议锁与 `ReconciliationCut` 门控（Authority Bypass）**！

---

### `[P1-5]` 多 `ExecNorm` 存在量词与缺作用域绑定导致的 `suspendedByBrake` 权限绕过

**定位：** [`22-blueprint-v4.zh.md#L198-L199, L260, L285`](22-blueprint-v4.zh.md#L198-L199)

`RuntimeState` 允许多个 `ExecNorm`（`Map NormId ExecNorm`），而 `FENCE` ④（L260）写的是「**存在**关联 `ExecNorm` 处于 `Active`、`¬suspendedByBrake`、`clock < validUntil`，且无阻塞该动作的 `BrakeRecord`」。V4 未定义 `BrakeRecord` 如何约束**动作类 / 目标资源**而非仅绑定单个 `NormId`：
- **绕过反例：** 若 `Agent-A` 同时持有覆盖同一世界节点 `w` 的 `Norm₁`（已因 `L_brake_1` 置 `suspendedByBrake = true`）与 `Norm₂`（另一 `NormId`，`suspendedByBrake = false`），则 `FENCE` ④ 的「存在关联 `ExecNorm`」在 `Norm₂` 上为真；只要 `L_brake_1` 仅关联 `Norm₁` 而不覆盖目标资源 `w` / 动作集合，`Agent-A` 可凭 `Norm₂` 继续对同一受污或危险资源发射 `Cut`，**直接架空制动锁存**。

---

### `[P1-6]` 制动原发起者排除致法定人数死锁，以及 `revisionReserve` 不可补充耗尽失能

**定位：** [`22-blueprint-v4.zh.md#L289, L344, L368, L373`](22-blueprint-v4.zh.md#L289)

1. **静态可达性失效反例：** 设 `invokers = {Agent-B, Community_J}`, `revokers = {Agent-B, Community_J}`, `quorum = 2`。静态检查 `|revokers| = 2 ≥ quorum = 2 > 0` 通过。但一旦 `Agent-B` 发起制动，若规则在解污前排除 `Agent-B` 尚属合理，而 V4 未明言 `ReconciliationCut` 后原发起者是否恢复放行投票权（按案例三 L373「由**非原制动发起方** `Community_J` 与 `Auditor_C` 投 `RevokeVote`」似乎永久排除原发起者）。若永久排除，本例在 `ReconciliationCut` 后合法可用投票者仅剩 `{Community_J}`（`1 < quorum = 2`），**`RevokeVote` 永久不可达**。
2. **`revisionReserve` 耗尽致异议与解制失能：** 案例三中 `ContestVote`（`seq=10`）与 `RevokeVote`（`seq=12`）均消耗有限且无补充规则的 `revisionReserve`（初始仅 `4`）。经历多轮争议后，即便 `Community_J` 的「不可剥夺异议权」在法理上存在，其 `revisionReserve` 归 `0` 后既无法投 `ContestVote` 也无法投 `RevokeVote`——合法监督权被预算耗尽静音。

---

### `[P2-1..P2-3]` 边缘机制与一致性瑕疵

- **`[P2-1]` 费用不对称攻击：** 案例三 `seq=8` 中 `Agent-B` 调用 `InvokeBrake` 不消耗 `revisionReserve` 也不消耗 `stepOrComputeBudget`（或未计费），而 `Community_J` 投 `ContestVote` 与 `RevokeVote` 却消耗 `revisionReserve`。应明确各方动作费用对称性及去重规则（`ContestVote` 每人每事件限投一票不叠扣）。
- **`[P2-2]` `M4` / `Migrate` 与 `CausalLog` 通道关系未明：** `RuntimeState` 含 `pendingMsgs : List SerialMsg` 与 `CausalLog`，但 `InvokeBrake`、`ContestVote`、`RevokeVote` 与 `Migrate` 未写明是否走异步因果投递还是原子直写账本。
- **`[P2-3]` `auditDebts : List AuditDebtNote` 写而不查：** 当前 `auditDebts` 仅做字符串追记，`FENCE`、`ReconciliationCut` 与 `HumanReauthorize` 均不校验其清偿或强制告知状态，属纯装饰记录。

---

## 五、供 V5 收口采纳的最小修补建议（无需扩张新范畴）

1. **解决 `[P0-1]`（`ancestry` vs `ReconciliationCut`）：** 将 `WorldNode` 的「物理世系溯源（`lineageAncestry : Set UseId`，永久只增供审计）」与「当前有效依赖前哨（`activeDeps : Set UseId`，`ReconciliationCut` 可显式结清并替换为 `UseId_new`）」拆为两栏；`FENCE ③` 检查 `c.deps ∪ w_in.activeDeps`，`WorldNode` 显式增加 `clearedTaints : Set (UseId × ReceiptId)` 留存历史污名摘要。
2. **解决 `[P0-2]` & `[P1-1]` & `[P1-3]`（发射线性化与主动探针）：** 规定 `FENCE` 仅原子锁定 `LocallyQueued(attemptId)` + `LockedBy(attemptId)`；增加 `AbortLocalQueue(attemptId)` 转移（在确认未发包前提下释放 `LockedBy → Free`），禁止在未获终局回执或撤回确认前发包；`Channel.move` 显式走带 `ProbeLock`（与普通 `Cut` 互斥、允许在 `taint/brake` 下只读隔离或受控执行）或作为 `Cut` 原子步骤入图；补全 `w_next.ancestry := w_in.ancestry ∪ c.deps`。
3. **解决 `[P0-3]`（`Migrate` 守恒）：** `Migrate (k → k+1)` 必须声明：**①** 清空或完成全部 `StageEpoch k` 的 `LocallyQueued` 后才可切换纪元；**②** 不变量覆盖 `ExecNorm.authorized`、`ExecNorm.suspendedByBrake`、`BrakeRecord` 全字段与 `ObligationSpec` 的 `(outstanding, discharged)` 双态（并要求 `outstanding_k` / `discharged_k` 通过公共投影分解）。
4. **解决 `[P0-4]` & `[P0-5]`（`clockUnitStep` 与拒绝操作不推时钟）：** 严格规定**仅已入账的有效状态转移（`Cut` 阶段推进、有效回执入账、有效 `M4` 事件）才递增 `seq` 与 `clock := clock + 1`**；被拒 `FENCE` / 非法 `InvokeBrake` / 失败 CAS 不推进 `clock` 且对被攻目标 `WorldNode` 零变更（可选记入只读拒绝计数器或扣提议方 `stepOrComputeBudget` 防垃圾轰炸）；`ScopedCharts` 统一拆为单位时步（删去 `δ_exec=2` 与 `0` 费持久转移），或在组合守卫中为多步加时间锁存 `deadline` 检查。
5. **解决 `[P0-6]` & `[P0-7]` & `[P0-8]` & `[P1-5]` & `[P1-6]`（`M4` 完整状态机）：**
   - 区分 `reinvokeBudgetPerIncident`（单次激活期内防无限续期日落）与经 `ReconciliationCut` + 人类重授权后的跨事故重置；
   - 显式增加 `HumanReauthorize(normId, targetWorld, evidence)` 转移，强制前置条件 `BrakeRecord.active == false ∧ Clean(w_front) ∧ allContestVotesResolved` 方可置 `ExecNorm.suspendedByBrake := false`；
   - 规定 `BrakeRecord` 绑定至目标 `ResourceId / ActionScope` 而非单一 `NormId`，并要求静态校验 `|revokers \ invokers| ≥ quorum`（当原发起者被排除时）；
   - 修复案例三：`seq=6` 失败不推 `clock`（或改写为由有效事件推进）；核对 `seq=8`（`1→0`）与 `seq=12` 对照文本；将 `seq=11` 两件事拆为 `seq=11, 12` 两拍；明确 `seq=10` `ContestVote` 在 `seq=11` 履约核验后的显式撤销/结案规则，以及 `clock == activeUntil` 时 `Sunset-Release` 与 `RevokeVote` 的优先级。
