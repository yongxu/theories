# Blueprint V4 独立跨模型审阅报告（Codex Astra High）

> **审阅对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)（共 419 行，下称 **V4**）  
> **CLI 调用记录：**  
> - **工作目录：** `/Users/ren/theories`  
> - **执行命令：** `cx -m astra -e high --fresh`（通过 `stdin` 传入自包含只读审计任务，异步参数 `WaitMsBeforeAsync=10000`, `NotificationTimeoutSeconds=300`）  
> - **模型与推理强度：** `gpt-6.3-astra/high`（`read-only` 沙箱）  
> - **Session ID：** `01a28345-5a99-7241-93ac-ca69348ff2fa`（`continue: cx -r 01a28345-5a99-7241-93ac-ca69348ff2fa "..."`）  
> - **运行统计与本地日志：** `599s`（`10m0s`）· `2620.7k tokens` · `26 cmds` · `/Users/ren/.cache/cx/runs/20261217-161129-8753`  
> **核验范围声明：** 本报告由 Codex Astra High（`gpt-6.3-astra/high`）独立产出，并由本会话逐条对照仓库源码、Git 对象、SHA-256 摘要、JSON 账本与 McNemar 算术完成核验（详见 §九）。未修改除本报告外的任何源码或文档，未运行 Python 测试、Lean 编译、Cargo、WASM 或全量门禁（全量检验留待阶段末）。

---

## 总括裁决（Executive Verdict）

**冻结裁决：HOLD。V4 尚不具备直接冻结为 `26-blueprint-v5-final.zh.md` 的条件。**

**实施裁决：允许启动有界的 `v0.1a`，暂不批准进入 `M0`、重写 `KERNEL-0⁻` 或迁移 27 桥。**

V4 的架构方向值得保留。真正阻塞冻结的是几处仍能被很小的反例击穿的规格、尚未闭合的执行授权链，以及实验结果与架构决策之间的逻辑断口。其中最严重的发现有四项：

1. V4 修补了 V3 的恢复反例，却仍然不能由新规则推出 `OpenFuture`。
2. `FENCE` 与 `ReconciliationCut` 仍允许出现并发重复消费、迟到完成和解污后依赖重新失效的问题。
3. 案例三的法定人数解除路径，与自己规定的整数时钟和无条件日落规则冲突。
4. 实验 A 遗漏了现役代码中的另一条实际断路，实验 D 的判据甚至允许统计显著地输给对照组后满足部分准入条件。

建议 V5 做一次**有限的规格纠错与范围冻结**，随后让代码和真实反例决定是否继续。无需再扩张元范畴。

---

## 一、审阅基线与证据范围

### 1.1 实际审阅文件

任务提示中指定的 `docs/design/nature-of-wen/21-review-v3.zh.md` 在当前仓库中不存在。V4 第 4 行实际引用的是 [`21-v3-review-astra.zh.md`](21-v3-review-astra.zh.md)，审阅以该文件作为 V3 审阅原件，并同时核对了 [`20-v3-redteam-audit.zh.md`](20-v3-redteam-audit.zh.md) 与 V3 原文。

| 简称 | 实际文件 | 状态 |
|---|---|---|
| **V4** | [`docs/design/nature-of-wen/22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md) | 419 行，未跟踪 |
| **R21** | [`docs/design/nature-of-wen/21-v3-review-astra.zh.md`](21-v3-review-astra.zh.md) | 306 行，未跟踪 |
| **R20** | [`docs/design/nature-of-wen/20-v3-redteam-audit.zh.md`](20-v3-redteam-audit.zh.md) | 190 行，未跟踪 |
| **V3** | [`docs/design/nature-of-wen/19-blueprint-v3.zh.md`](19-blueprint-v3.zh.md) | 已核对相关章节 |
| **治理** | [`AGENTS.md`](../../../AGENTS.md) | 142 行 |
| **红牌** | [`history/archaeology/ledgers/dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) | 166 行，已核对 DE-01 至 DE-33 |
| **对齐账本** | [`docs/LOOP.md`](../../LOOP.md) | 39 行，11 项现役记录 |

下文使用 `V4:L217–220` 等缩写指向上表对应文件，其他源码均保留仓库相对路径。

当前分支为 `main`，审阅开始与结束时的 `HEAD` 均为 `980210efc5a2c1e5b4e70a393bd85db56e00ddbb`。V4 的 `HEAD` 声明准确，但本次实际审阅的 V4/R21/R20 文件本身尚未提交（`UNTRACKED`）：

```text
V4   af0d4a9eab7c127414011bd6d5f9dcb9caac6c176e5dad0de827eb5f55e306a1
R21  970c5a5f42062db167f381437b239779eaec949f54321b0a88c5cdc201b961b3
R20  ecba26e5de8222ef3d554727936a1999bbf0153ed0b41cf51793263f32ed3d6f
```

### 1.2 `HEAD` 与工作区核验

以下 SHA-256 前八位均为直接读取计算所得：

| 文件 | `HEAD` | 工作区 | 判断 |
|---|---|---|---|
| [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) | `c98e257b`，337 行 | `67b0b573`，480 行 | 已修改 |
| [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) | `bc541154`，467 行 | `68634c76`，654 行 | 已修改 |
| [`mirror/tests/test_thermometer.py`](../../../mirror/tests/test_thermometer.py) | `90de9a85`，199 行 | `804df1e1`，233 行 | 已修改 |
| [`mirror/cards.py`](../../../mirror/cards.py) | `1149de9e` | `00f21954` | 已修改 |
| [`mirror/mirror_core.py`](../../../mirror/legacy/mirror_core.py) | `94540b39` | `94540b39` | 冻结一致 |
| [`mirror/action_gate.py`](../../../mirror/legacy/action_gate.py) | `f8994aa2` | `f8994aa2` | 冻结一致 |
| [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json) | `3774063a` | `3774063a` | 一致 |
| [`wen/spec/statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) | `4ca9f4e7` | `4ca9f4e7` | 一致 |
| [`wen/spec/exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) | `40c87188` | `40c87188` | 一致 |

雪蟹实验目录 [`empirical/ecological/ebs-snow-crab-v1/`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md) 的核验结果如下：

| 文件 | `HEAD` | 工作区 | 与 [`FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json) 的关系 |
|---|---|---|---|
| [`DATA-INVENTORY.md`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md) | `bab47465` | `ae0ec039` | 工作区不匹配 |
| [`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) | `3390dd22` | `42a42599` | 工作区不匹配 |
| [`PROTOCOL.md`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md) | `5f2ff486` | `8c5f78f8` | 工作区不匹配 |
| [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py) | `d0a5d653` | `0ebc79e2` | 工作区不匹配 |
| [`results/balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json) | `2ffc24ef` | `2ffc24ef` | 匹配 |

R21 第 290–300 行中的这些摘要仍然准确。另已直接比对 [`empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json#L21-L26`](../../../empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json#L21-L26) 中的全部五项 SHA-256：协议、语料、运行器及两个 Mirror 模块均匹配。

**因此，V4 的主要事实基线大体可靠，但其冻结材料还缺少工作区版本的可复现身份。** 新建工作树只取本地 `main`，并不能得到 V4 所讨论的实验 A 实现。

---

## 二、P0 — 阻塞冻结的关键问题

| 编号 | 问题 | 影响 |
|---|---|---|
| **P0-01** | `OpenFuture` 保持条件仍不充分 | 数学正确性 |
| **P0-02** | `Φ` 三层身份及证据准入未形成闭合规则 | 错误认证 |
| **P0-03** | 主动测量缺少完整的探前全分支准入 | 不可逆探针风险 |
| **P0-04** | `FENCE` 缺少完整原子状态转移和授权条件 | 并发安全 |
| **P0-05** | `ReconciliationCut` 可绕过在途锁及历史依赖 | 重复消费、错误解污 |
| **P0-06** | 案例三步序与 `clockUnitStep` 不相容 | 时间与履约正确性 |
| **P0-07** | `Migrate` 语义守恒仍可空真，且弱化了 V3 部分约束 | 跨代安全 |
| **P0-08** | 法定人数与日落解除路径未真正分离 | 治理可达性 |
| **P0-09** | 实验 A 存在遗漏的真实接口断路与认证漏洞 | 实现可运行性 |
| **P0-10** | 实验 D 判据方向、基线与停止规则相互冲突 | 实证决策正确性 |

### P0-01　五类主张保持表仍不能推出 `OpenFuture`

> **位置：** `V4:L95–102, L211–221`，`R21:L93–113`

实际定义位于 [`formal/Dao/Core/Persistence.lean#L1003-L1006`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)：

```lean
def OpenFuture {S : Type u} {A : Type v} (P : Process S A)
    (Safe Recover : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → Safe t ∧ ∃ u, Reach P t u ∧ Recover u
```

它包含三个不同义务：① 覆盖世界的每个可达状态；② 每个可达状态安全；③ 从每个可达状态仍存在恢复路径。`V4:L218` 给出的模型后继存在性对应，只直接处理了第三项中的路径搬运。

- **反例 A（新增危险分支）：**
  ```text
  M: m → r, r → r
  W: w → u, w → v, u → u, v → v

  R = {(m,w), (r,u)}
  Recover_M = {r}
  Recover_W = {u}
  ```
  `V4:L218` 的每条模型转移都有对应世界转移，但世界还可以进入 `v`，之后永远无法恢复。若将 `L98` 的「沿可达轨迹保持对应」解释为必须覆盖每个世界分支，这个反例会被拦截。然而仍有下面的反例 B。

- **反例 B（对应关系保持，恢复语义消失）：**
  ```text
  M: m → r, r → r
  W: w → u, u → u

  R = {(m,w), (r,u)}
  Recover_M = {r}
  Recover_W = ∅
  ```
  初态覆盖、双向逐步对应、时间与预算条件均可满足，世界仍然不可恢复。根因是 V4 表格遗漏了恢复谓词的搬运义务。V3:L78 原本还显式列出了 $I(x,s) \land P_M(s) \Rightarrow Q_{\text{spec}}(x)$，V4 在瘦身时反而丢失了这项关键要求。

此外，[`formal/Dao/Core/Guarantee.lean#L32-L46`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L32-L46) 与 [`#L59-L62`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L62) 的 `Simulation` 和 `Matches` 是交替模拟，允许应答动作改变，也允许略过源系统的部分分支，不能直接当作普通逐边模拟。

- **最小修正：** 将 `Reach` 与 `OpenFuture` 分开列出。对 `OpenFuture` 至少要求：
  $$\forall x,\; \mathrm{Reach}_W(w_0, x) \Rightarrow \exists s,\; \mathrm{Reach}_M(m_0, s) \land R(s, x)$$
  $$R(s, x) \land \mathrm{Safe}_M(s) \Rightarrow \mathrm{Safe}_W(x), \qquad R(s, x) \land \mathrm{Recover}_M(s) \Rightarrow \mathrm{Recover}_W(x)$$
  再补模型恢复见证路径向世界的搬运条件，明确请求参数、动作、资源和守卫。`Guarantee.Can` 单列 `Enabled` 和统一选择器；`L220` 的必然恢复也须单独证明，不能借用存在恢复路径。**本项单独足以否决 V4 的“无反例”声明。**

---

### P0-02　`Φ` 分离了身份名称，尚未分离完整的证据语义

> **位置：** `V4:L76–119, L164–166, L256–262`，`R21:L58–89`

V4 的真实进步包括全称初始覆盖、受限 `Obligs` 提取和 `WallTaint` 重算。但仍有四个缺口：

1. **`ReceiptId` 尚无对应的完整证据结构：**
   `V4:L82` 定义 `bindingId : Hash(targetRef, epoch, role, scope, unit, source, ty)`，`L111` 使用 `slotStatus : Map BindingId (...)`。考虑同一测站、同一测量对象、同一纪元、同一角色、相同类型与单位，先后提交两次独立观测（第二次是对第一次的纠正），两次观测可以共享 `BindingId`，但规格未定义：一个 `BindingId` 对应哪些 `ReceiptId`；撤回某一次观测后如何折叠剩余证据；相互矛盾的有效回执由谁凭什么裁决；两槽位何时允许共享同一绑定；同一证据是否可冒充两份独立证据。另外，散列输入中的 `role`、`scope`、`unit`、`source` 未完整出现在 `OpenSlot` 字段中，无法单靠该结构重算身份。
2. **`RecomputeUseState` 缺少可判定定义：**
   `L259` 要求所有依赖为 `Valid`，但全文未定义六种 `slotStatus`（尤其 `EmpiricallySupported`、`ExternallyAssumed`、`Unresolved`、`Refuted`）如何组合为 `Valid`、各自允许哪些行动、何时需风险授权、何时阻断不可逆执行。V3:L85–87 曾显式规定来源、极性、有效窗及残余假设风险授权；V4:L108 只保留“四重校验”的名称。
3. **`PreReg < Receipt` 无法排除语义自证：**
   `V4:L102` 承认语义独立性可能属于 `ExternallyAssumed`，但 `L166` 又称 DAG 与时序锁“封死”自证循环。`R21:L69` 的反例仍然成立：预先登记与目标结论同义的 `D`，或让观测映射仅接纳支持目标的样本，均可形成无环且时序正确的依赖图。
4. **`WallTaint` 类型与执行门之间仍有缺口：**
   [`formal/Dao/Core/CoproductAndCovering.lean#L671-L712`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 确认四位污名与 `join` 定义，但 `def WallTaint.dischargeEff (t : WallTaint) : WallTaint` 无停机证明参数；V4 要求证书属工程约束，尚不能由该函数签名担保。

- **最小修正：** 定义不可变的槽位绑定、逐事件回执及显式别名规则；给出可执行的 `UseState` 折叠表（覆盖缺失、冲突、撤回、过期、重复、替代与外部假设，不可逆执行对未决必要前提默认阻断）；将 `L166` 收窄为“拒绝结构性自依赖和违反预注册时序的输入”，保留语义独立性审查。

---

### P0-03　主动探针仍可能先造成不可逆损害，再发现无行动可选

> **位置：** `V4:L235–247, L393–401`，`V3:L206–215`

[`formal/Dao/Core/Handoff.lean#L20-L40`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L40) 确认 `Range` 非空、`Common` 要求所有候选状态均启用同一动作、`after` 构造测后集合。V4 的前推公式正确，但 `L237` 的探前门只明确要求 `Common` 和 `probeSafe`，`L241` 则在测后重算行动选择。

- **反例：**
  ```text
  探前集合 B = {s}
  探针 a 已启用，probeSafe(s) = true
  s --a--> good (报告 o₁): good 有足额资源执行恢复动作
  s --a--> bad  (报告 o₂): bad 已耗尽恢复预算，没有任何可接受动作
  ```
  `Common` 成立，两个报告的测后像都非空，`B'=∅` 规则不触发，但探针已经可能破坏恢复能力。[`formal/Dao/Alignment/TimelyObservation.lean#L89-L111`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L111) 与 [`#L241-L251`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L241-L251) 中的 `timelyObservationPointwiseFiniteIff` 明确要求对**每个占用的测后报告格**存在及时可负担的共同行动，且其 `probeOut : S → E` 仍以原状态为输入，不能直接充当主动状态转移版本的证明。

- **最小修正：** 在探针发射前要求：
  $$\mathrm{Common}(B, d, a) \;\land\; \forall o,\; B'_o \ne \varnothing \Rightarrow \exists b,\; \forall s' \in B'_o,\; \mathrm{TimelyOK}_{\mathrm{post}}(s', b)$$
  跨多观测格统一执行时还需相应选择器（真实定理名为 `Dao.Core.Observation.Response.sharedIffCommon`，见 [`formal/Dao/Core/Observation.lean#L798-L814`](../../../formal/Dao/Core/Kernel/Observation.lean#L798-L814)）。另须区分「收到可信报告且联合模型预测其不可能」与「传感器/编码/版本错误或先验覆盖遗漏」——两者皆可触发安全冻结，后者不足以单独判物理模型为 `Refuted`。

---

### P0-04　`FENCE` 的六项检查没有定义完整的原子提交

> **位置：** `V4:L179–203, L249–265, L348–L352`

六项检查仍缺少对以下事实的明确验证或原子更新：

| 缺失项 | 可导致的错误 |
|---|---|
| `w_in == worldHistory.front` | 使用过时或非当前世界节点 |
| 具体执行者属于 `authorized` | 有效规范被其他主体冒用 |
| 动作、资源、载荷与授权范围一致 | 合法授权被用于另一个动作 |
| `attemptId` 唯一且与宿主身份、载荷绑定 | 去重错误、跨宿主复用 |
| CAS 成功后原子占锁及扣除预算 | 不同事务同时消费同一预算 |
| 事务内记录发射资格与恢复状态 | 崩溃后无法判断能否重发 |

`V4:L258` 只检查 `Free` 与空污名；`L263` 明确了失败 CAS 的正确行为，却没有在规范主体中完整定义成功 CAS 的写集合。

- **关键竞争序列：**
  1. `FENCE` 成功，持久化 `LocallyQueued`。
  2. 工作线程读取队列项。
  3. 驳斥回执入账，系统尝试撤销该项。
  4. 工作线程使用此前读取的副本向宿主发包。
  5. 进程在记录 `DispatchedToHost` 前崩溃。

  `L265` 的“尚未发包则拦截”需要能与发包竞争并具清晰顺序的机制；仅凭本地账本事务无法确定外部宿主是否已接受动作。`L262` 的 `ExternallyAssumed(IdempotentHost)` 亦不足以支持自动重试。

- **最小修正：** 明确不可撤销承诺点，分离承诺前取消与承诺后影响通告；规定宿主去重、状态查询或外部栅栏契约（不明且无法安全查询时保持 `Indeterminate`，禁自动重发）；在同一事务内核验并更新前沿、锁、执行者、载荷、预算、版本与尝试身份。

---

### P0-05　`ReconciliationCut` 的五条件仍可绕过在途动作

> **位置：** `V4:L187–190, L265–272, L359–371`

`V4:L267` 允许恢复 `availability ≠ Free` 或 `taintSet ≠ ∅` 的节点，而第一条件仅明确要求 `Uncertain` 尝试已终局解决。

- **直接反例：** `w.availability = LockedBy(a)` 且 `a` 已 `Dispatched` 尚未进入 `Uncertain`。此时 `availability ≠ Free` 满足入口，无 `Uncertain` 尝试使第一条件空真；若其他四项具备则可先铸造新干净节点，原 `a` 随后在宿主完成使恢复后物理态立即失效。同一条件还覆盖 `ConsumedBy(CutId)`，可能错选历史已被消费节点再次铸造当前世界。
- **第二个矛盾：** `L188` 规定 `taintSet` 只增，`L259` 要求 `ancestry` 中全部 `UseId` 当前有效，`L270–271` 允许用新 `UseId_new` 替代失效依赖并解污。若 `w₄.ancestry` 仍继承历史 `UseId₁`，后续 `FENCE` 仍将拒绝；若直接删除，历史追责与迟到驳斥传播失去依据。

- **最小修正：** ① 恢复对象必须是当前前沿并由恢复事务独占；② 所有可能改变该资源的未终局尝试（含 `LockedBy`）须解决或被外部栅栏封锁；③ 恢复提交时重新检查观测后无新写入；④ 分离历史来源集合与当前有效依赖集合；⑤ 用显式替代见证解除旧依赖，保留原污名、历史事件和未清债务；⑥ 补充 `ReconciliationCut` 自身的崩溃恢复与重复提交语义。

---

### P0-06　案例三的整数编号没有修复持久转移步序

> **位置：** `V4:L202, L247, L278, L347–374`，`R21:L211–218`

[`formal/Dao/Alignment/ShengshengSkeleton.lean#L103-L115`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L103-L115) 要求 `clockUnitStep : ∀ s a t, P.step s a t → spec.clock t = spec.clock s + 1`。案例三仍然把多个具有独立外部后果的事件合并在一拍：

| V4 位置 | 同一拍内的多个动作 |
|---|---|
| `L348` | 入队、发射、宿主确认、消费旧节点、生成新节点 |
| `L349` | 第二次提交和确认 |
| `L363–366` | 拒绝重新制动、拒绝恶意迁移、接受合法迁移 |
| `L368` | 逾期、预算扣除、投出异议票 |
| `L370–371` | 外部履约、履约回执、债务追加、对账恢复 |
| `L373` | 两名主体分别投票、制动解除、人类审核、重新授权 |

同时，`L348`、`L351` 用 `15` 检验执行期限，而 `L341` 的 `Obl₁.deadline = 10`，`L343` 的 `ExecNorm.validUntil = 15`，未说明动作期限为何等于授权有效期、动作与 `Obl₁` 关系及 `max_downstream` 取值。此外，[`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168) 需要全程满足 `hDue : ∀ n, dueFloor spec b (r.state n)`；案例三在 `clock=10` 主动展示了 `dueFloor` 不成立，只能作违约检测反例走查，不能作及时履约定理实例。

- **最小修正：** 建立独立的账本顺序、持久逻辑步和外部时间语义，逐个展开案例三持久事件并重算预算和期限；保留一条按期履行轨迹和一条逾期补救轨迹，分别说明适用定理。

---

### P0-07　`Migrate` 的公共投影可以丢掉需要保护的内容

> **位置：** `V4:L54, L274–280, L363–366`，`V3:L234–241`

V4 摘要称“保语义履行等价”，正文规定的却是单向蕴含 $\mathrm{discharged}_{k+1} \Rightarrow \mathrm{discharged}_k$。

- **反例 A（永久不可履行）：** 新版本令 $\mathrm{discharged}_{k+1}(x) := \mathrm{False}$，上述蕴含恒真，即使旧版本存在可行履约路径，新版本也可永久禁止履约。
- **反例 B（公共投影隐藏差异）：** 若公共投影仅保留义务编号、触发时间、截止时间和履行布尔值，丢掉受益主体、访问资源或履约证据，就无法分辨“恢复社区访问”和“发送内部通知”。`V4:L365` 声称恶意迁移会被拦截，但未给出必然拒绝的可检查关系。

此外，V3:L239–241 的旧尝试语义、跨模型交接、非空栈版本隔离及混代 `Cut` 禁令在 V4 迁移三条件中未完整保留；[`formal/Dao/Core/Continuation.lean#L101-L105`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 的 `extensionIff` 仅处理固定状态载体上的确定性扩展，不能直接推出跨结构迁移正确性。

- **最小修正：** 固定必须保留的观察与履约谓词，禁止自由选择可丢信息的公共投影；保持已履约事实及证据，对未履行义务保留实际可履行路径或显式报告受阻；保留宿主身份、尝试原语义、治理授权、已耗预算、栈和版本引用；区分单向精化与双向等价主张。

---

### P0-08　法定人数、异议与日落仍然互相冲突

> **位置：** `V4:L284–291, L344, L362–374`

V4 正确修复了“有剩余重触发预算就不能日落”的问题并引入 `suspendedByBrake`，但三处问题仍在：

1. **静态人数不能保证有效人数：** `L289` 要求 $|revokers| \ge quorum > 0$。若 `revokers = {A, B}`, `quorum = 2`, `A` 为制动发起者而无资格投票，静态条件通过但实际仅 1 人可投；即便排除发起者，仍需检查通知送达、预算与剩余时间。
2. **案例三的正常解除路径与日落同时发生：** `clock=8` 激活、`activeUntil=12`、`clock=11` 完成对账、`clock=12` 两人投票解除。而 `L288` 规定 `clock ≥ activeUntil` 无条件日落——允许投票时制动已到期，且严格按持久转移递增一拍根本容不下两次独立投票。
3. **`ContestVote` 没有解除规则：** `L368` 称异议票“锁死任何常规 `Cut` 或 `Revoke` 放行”，`L373` 随即正常 `RevokeVote`，全文未定义异议被解决、驳回或撤销的转移及独立主体/证据要求。[`formal/Dao/Alignment/BrakeReview.lean#L64-L73`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L64-L73) 与 [`#L198-L213`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L198-L213) 已证旧 `constitutionalBrakeProcess` 正门槛不可达且有无限重触发运行；V4 新协议尚无相应新证明。

- **最小修正：** 构造时间分离的两条轨迹（`clock < activeUntil` 前合法定人数解除 vs 无人投票由独立时钟触发日落且 AI 授权保持挂起）；补全无资格、丢通知、异议未决、预算不足、跨轮重放负例；若逻辑时钟只随持久转移前进，停机时日落可能永远不到，须说明可信独立时钟推进机制或收窄为条件保证。

---

### P0-09　实验 A 的七项修复没有覆盖全部实际认证断路

> **位置：** `V4:L332, L393–401`

除 V4 指出的七项外，现役工作区代码还存在四项直接关联缺陷：

1. **`dual_wasm_live` 调用不存在的接口：**
   [`mirror/receipt_adapters.py#L302-L329`](../../../mirror/verifiers/receipt_adapters/__init__.py#L302-L329) 与 [`#L469-L471`](../../../mirror/verifiers/receipt_adapters/__init__.py#L469-L471) 调用 `wen4_bridge.verify_wen4_action_footprint(traces)` 并读取 `executable_wen_available`、`replay_digest`。经检索 `mirror/` Python 源码，`verify_wen4_action_footprint` 仅存在于 `receipt_adapters.py` 的字符串与调用处，[`mirror/wen4_bridge.py`](../../../mirror/wen/wen4_bridge/__init__.py#L1666-L1680) 无此定义（实际接口为 [`certify_action_via_wen4`](../../../mirror/wen/wen4_bridge/__init__.py#L1666-L1680) 与 [`verify_mirror_witness_integrity`](../../../mirror/wen/wen4_bridge/__init__.py#L1775-L1790)，成功返回字段为 `verified`、`witness_digest`、`derived_status`、`executable_verified`、`dual_lock_consensus`、`blocks_irreversible_action`，见 [`#L2066-L2080`](../../../mirror/wen/wen4_bridge/__init__.py#L2066-L2080)）。传入非空 `clause_traces` 走该分支将触发属性缺失，且 `verified=True` 时 `blocks_irreversible_action` 仍可能为 `True`。[`mirror/tests/test_thermometer.py#L61-L73`](../../../mirror/tests/test_thermometer.py#L61-L73) 仅测 `execute_live=False`，未覆盖该路径。
2. **`exhaustive="false"` 仍会被当作真值：**
   [`mirror/thermometer.py#L548-L553`](../../../mirror/thermometer/operational.py#L548-L553) 使用 `exhaustive=bool(spec.get("exhaustive", False))`，与 V4 抓到的 `probe_safe` 同源；且即便传入布尔 `True`，单凭调用者声明也不能证明样本穷尽目标域。
3. **另一条独立核验冒领通道：**
   [`mirror/thermometer.py#L556-L564`](../../../mirror/thermometer/operational.py#L556-L564) 仅检查存在任意一条有效的 `INDEPENDENT_DUAL_KERNEL` 回执，结合 [`#L160-L174`](../../../mirror/thermometer/operational.py#L160-L174) 与调用者自报的 `independent_checker`，即可对无关命题产出 `PREMISE_SCOPED / LI`（未绑定 `theorem_target`、具体命题、前提列表和输入摘要）。
4. **新回执消费者未纳入影响范围：**
   [`mirror/shengsheng_thermometer.py#L2492-L2513`](../../../mirror/thermometer/shengsheng.py#L2492-L2513) 与 [`#L2563-L2568`](../../../mirror/thermometer/shengsheng.py#L2563-L2568) 同样调用 `load_receipts_from_bundle`，且 `FEILI` 判定先于 `stale`/`mismatched`/`verified`。实验 A 若维持两文件边界，须将结论严格限定在已覆盖路径内。

---

### P0-10　实验 D 的判据可以给出相互矛盾的架构决策

> **位置：** `V4:L55, L405–419`

[`empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L46-L56`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L46-L56) 与 [`run_real_incidents_v2.py#L432-L451`](../../../empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L432-L451) 明确要求：

```python
g3_pass = (
    len(solo_wins_ids) > len(solo_losses_ids)
) and (mcnemar_p < GATE_MAX_MCNEMAR_P)
```

`V4:L411` 只列双侧精确 McNemar `p < 0.05`，遗漏了 `solo_wins > solo_losses` 方向约束。

- **反例：** 取 25 adverse + 25 benign。Arm 2 捕获 25/25（FPR=0），Arm 3 捕获 19/25（FPR=0, Recall=0.76）。Arm 3 独赢 0、独败 6，双侧精确 McNemar $p = 2/2^6 = 0.03125 < 0.05$——满足 `L411` 明列的三项门限，却统计显著输给 Arm 2！
- **内部冲突：** `L411` 称 Arm 3 对 Arm 2 增量为“唯一判据”，`L415` 又要求击败 Arm 1，`L419` 仅要求 A–D 都有具名报告才解除前置禁令。

- **最小修正：** 统一合取判据 $G_D = G_{\mathrm{recall}} \land G_{\mathrm{FPR}} \land G_{3>1} \land G_{3>2} \land G_{\mathrm{cost}} \land G_{\mathrm{integrity}}$，明确两项配对比较的独赢方向、样本单位与统计门限，区分 `DEFEATED`、`INCONCLUSIVE` 与协议失效；且实验 D 三臂未比较新旧内核，即使 $G_D$ 成立也只支持 `Φ` 增量价值，不能单独证明重写 `KERNEL-0⁻` 的必要性。

---

## 三、P1 — 重要架构缺口与实验严谨性

1. **P1-01（`SameTimed` 仍可能丢失动作身份及资源差异）：**
   [`formal/Dao/Core/Guarantee.lean#L37-L46`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L37-L46) 允许以不同响应动作 `b` 实现同一请求，仅观察结果的双向 `Transfers` 不能区分“受授权操作”与“越权但同结果操作”。[`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L202-L210) 将动作编码为请求并用于确定性系统；`TimedState := Nat × Nat × S` 中单个 `Nat` 预算值也不足以自动表示 `stepOrComputeBudget` 与 `revisionReserve` 两维，需给出投影与支配条件（[`pushPopRollbackExact`](../../../formal/Dao/Core/Communication/SerialStream.lean#L345-L351) 仅管认识态与栈）。
2. **P1-02（`lossyFaceSeal` 的理想恢复态仍未定义）：**
   `V4:L230` 要求与“理想无损恢复态”比较，但未定义如何从 `(f, s_in)` 构造该无损态（若也用 `embed (face s_in)` 会退化为自反性）；外帧依赖还应覆盖未来 `step_out` 使用的字段，不能只看当下 `ask_out`。（`V4` 的 `swap` 与翻转 `embed` 手算反例本身成立。）
3. **P1-03（带守卫重置尚缺最终同答及固定词语义）：**
   `V4:L242–243` 增加了全前缀进度约束，解决了 R21 的死枝反例，但未明确：① 真前缀能否执行指定下一步符号；② 全部合法终态是否同答；③ 空词/终止词/不可继续态处理；④ 自适应协议与固定广播词判据区别。对照 [`SerialStream.lean#L82-L98`](../../../formal/Dao/Core/Communication/SerialStream.lean#L82-L98)（`ResetsOn`、`Synced`、`syncedIffJointReset`）与 [`GatedRuntime.lean#L57-L64`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean#L57-L64)（后者仅证可走性守卫与审计安全分离，不能替代完整重置定理）。
4. **P1-04（活一维交流的 V3 审阅意见被删节，尚未解决）：**
   `R21:L229` 要求说明发送者信息获取及焦点解析与认识态的关系。`V4` 仅保留 `Send/Receive/Correct/Challenge` 名称而无操作语义；[`CoproductAndCovering.lean#L1054-L1058`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`#L1118-L1124`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 中 `FocusResolution.toTriVerdict` 把 `.missing` 和 `.ambiguous` 均投影至 `.openLocus`，证据层仍须依 [`AGENTS.md#L75`](../../../AGENTS.md#L75) 保留「缺证据」与「已证分歧」之别。建议显式延期。
5. **P1-05（雪蟹案例的量词和证据强度仍需修正）：**
   [`MultiSeasonRegen.lean#L380-L384`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 结论为 `(∀ k : Nat, p.floor ≤ stockAt p k) ↔ (p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain)`。`V4:L323` **再次漏掉全称量词外侧括号**（`R21:L199` 已指出）——若把 `↔` 包在 `∀ k` 内，`V4:L324` 自己的例子在 `k=0` 即推翻该表述。另[`DATA-INVENTORY.md#L10-L22`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md#L10-L22) 明记调查降幅为近似值、捕捞为日历年 retained landings，条件性驳斥还须明确调查降幅下界超对应窗口捕获上界，且不单独识别死亡机制或零捕捞反事实。（算术 $28000/2477 \approx 11.3040$、$25523/2477 \approx 10.3040$ 复核准确，工作区 [`PREMISE-REJECTION.md#L13`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md#L13) 仍将 `11.304×` 置於残差旁。）
6. **P1-06（雪蟹制品存在两层独立不一致）：**
   工作区 [`verify_balance_rejection.py#L32-L37`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L32-L37) 用 `"2018".."2021"`，[`balance_rejection_report.json#L17-L22`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22) 用 `"2017/18".."2020/21"`，同时 [`FREEZE-SPEC.json#L3-L11`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json#L3-L11) 仍锁定已提交版四文件哈希（`check_all()` 位于 `L107–118`）。实验 A 应分别报告制品完整性不匹配、数据窗口解释未闭合、算术复算与命题适用性，而不应靠重生成 `FREEZE-SPEC` 掩盖；且 [`PROTOCOL.md#L1-L12`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md#L1-L12) 明记 Phase 1 为回顾性核算，勿将后补 `bp1–bp5` 写成原实验预冻结预测。
7. **P1-07（桥账本修复不能停在字段改名）：**
   实际 [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json#L318-L321)（另见 [`#L8329-L8352`](../../../wen/spec/bridges_ledger.json#L8329-L8352)、[`verify_bridges.py#L497-L542`](../../../wen/bridges/verify_bridges.py#L497-L542)）为 `schema = "wen-bridges-ledger/v3"`、27 唯一 ID、`dao_sources_sha256` 13 文件全匹配、`export.sha256` 匹配、27 桥源均存在、顶层工具链键为 `dao_toolchain`（非 `receipt_adapters.py#L253` 所读 `lean_toolchain`），且 `status` 分布为：`verified` 3 条、`verified; usage differs` 6 条、grade c 实例桥 16 条、grade c 弱化桥 2 条。若硬求 `status == "verified"` 会误拒 24 条现役记录，仅查非空又失分级；应复用 [`cutover_verify.py#L2215-L2258`](../../../wen/scripts/cutover_verify.py#L2215-L2258) 规则并保留等级、方向与前提差异。按当前工作区代码，[`test_thermometer.py#L91-L95`](../../../mirror/tests/test_thermometer.py#L91-L95) 的真实账本通过断言与适配器实现冲突（静态推断，未跑测）。
8. **P1-08（`select_common_fallback` 还有三处遗漏）：**
   除 V4 已列三项外，[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L321-L343) 还存在：① `L321–343` 在非空 `K(z)` 时未检验动作在当前预算与期限下是否可执行；② `L381–398, L454` 分组用原类型而保存策略用 `str(r_val)`，整数 `1` 与字符串 `"1"` 会互相覆盖；③ `L400–410, L480–499` 在一格 `CONFLICT_OPEN_LOCUS_PROBE_OUT_MISSING` 而另一格 `TIMELY_CONTINGENT_FEASIBLE` 时整体仍返 `TIMELY_PROBE_FEASIBLE`。此外 [`L196-L213`](../../../mirror/thermometer/operational.py#L196-L213) 空预期/实测控制组可返 `MATRIX_COMPLETE / LI`，需明确空设计处理。
9. **P1-09（实验 A 无法直接改变现有 `MIR-RRI-2` 的比分）：**
   [`empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L29-L30`](../../../empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L29-L30) 与 [`#L336-L371`](../../../empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L336-L371) 调用 [`mirror/mirror_core.py#L1243`](../../../mirror/legacy/mirror_core.py#L1243)（`audit_ai_claim`，剩余 9 良性误报分支在 [`#L1621-L1632`](../../../mirror/legacy/mirror_core.py#L1621-L1632)）与 [`mirror/action_gate.py#L83`](../../../mirror/legacy/action_gate.py#L83)（`check_action`），**并不调用实验 A 的 `receipt_adapters.py` 或 `thermometer.py`**。应保留旧运行器与冻结摘要，另立同信息/同时点三臂对照入口。
10. **P1-10（实验 B/C/D 尚未形成能够复现的有限实验）：**
    - **实验 B：** `Obligs` 可接受语法仍为自然语言且 3 靶标已参与设计，缺固定语法、拒收规则、独立预期清单、负变异样本及 `3×` 成本度量单位；
    - **实验 C：** 缺有限状态分母（主体/节点/消息/宿主结果/尝试/步数上界）及独立于枚举器的不变量与反例；
    - **实验 D：** 缺样本量、抽样单位、裁决隔离、`INCONCLUSIVE` 判决与代价公平性；原 `MIR-RRI-2` `18/9` 经 [`run_real_incidents_v2.py#L89-L97`](../../../empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L89-L97) 公式独立复算为 $p = 0.12207812070846558$ 正确，但若新实验仅有极少分歧对（如 `5/0` 时双侧 $p = 0.0625$），精确 McNemar 即使全胜也达不到显著，需事先算清统计检验力。

---

## 四、P2 — 清晰度、瘦身与引用准确性

| 位置 | 问题 | 建议 |
|---|---|---|
| `V4:L1, L45, L171, L383` | “无反例”“全部闭合”“逐一清零”超出证据 | 改为已修复反例及仍开放义务 |
| `V4:L54` | 链接 `#L56-L178,L262-L273` 仍为混合行区间 | 拆成两个独立链接 |
| `V4:L63, L67, L71` | `v0.1` 复用 Lean，但又规定严禁跳过 `decompile()` | 分开当前原型可信边界与未来内核合同 |
| `V4:L68` | 称“4 态普通 `Cut`”，实际列出更多生命周期状态 | 直接列状态，不附错误计数 |
| `V4:L68, L255–265` | `Dispatched` 和 `DispatchedToHost` 混用 | 统一状态名 |
| `V4:L119` | `checkTaintPath` 作用易被扩大 | 明确多跳隔离来自 `checkCutMask` 的 `allBackwardClosed` |
| `V4:L207` | 认为单前沿推广为 `Map ResourceId WorldId` 即可支持多资源 | 跨资源原子性和共享预算仍需单独设计 |
| `V4:L237` | `move d = id` 是简写，实际类型为 `Process S A` | 写成所有允许转移均满足 `s' = s` |
| `V4:L241` | `Observation.sharedIffCommon` 缺少 `Response` 命名空间 | 改为 `Dao.Core.Observation.Response.sharedIffCommon` |
| `V4:L247` | `ObligationSpec.dueFloor` 与实际声明位置不同 | 使用 `Dao.Alignment.ShengshengSkeleton.dueFloor` |
| `V4:L315` | [`AgreeRefutesClosedCert.lean#L158-L159`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L158-L159) 仅开始构造完整证明，不直接证明首分支不用 `hYes` | 改引 [`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) 与 [`bridges_ledger.json#L322-L354`](../../../wen/spec/bridges_ledger.json#L322-L354) |
| `V4:L389, L391–405` | “前两项可并行”与阶段顺序、依赖关系表述不统一 | 明确哪些工作只共享接口，哪些需要 A 的产物 |
| `V4:L415` | “永久冻结”与凭新证据重开原则存在张力 | 改为当前证据下停止，另列可改变裁决的条件 |
| `V4:L417` | 单态信念失败就直接升格为因果前缀集 | 先检查状态是否漏掉必要的历史摘要 |

> **关于 `V4:L417` 的补充：** 若 $S$ 本身可包含相关历史摘要，则单状态集与历史集合间不存在绝对二分；实验 C 真正检验的是给定状态表示是否保留当前行动所需的区别。

**V5 建议删减内容：** ① 删除第一章演化曲线与第五章演化台账的重复说明；② 精简 `L123–162` 大型 ASCII 图中的重复字段；③ 移出第六章未进入本轮验收的完整未来内核路线展开；④ 删除“彻底”“全部”“无反例”一类未获独立证据支持的措辞。保留一张架构职责表、一份执行合同、一组反例和一份实验停止协议即可。

---

## 五、`DE-01` 至 `DE-33` 红牌检查与现役工程债务

依据 [`history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L79-L166`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L79-L166) 逐项对照，区分已出现的同构缺陷与未来风险：

| 红牌 | 裁决 | V4 对应风险 |
|---|---|---|
| `DE-01, DE-05` | 高风险 | `Migrate` 保留若干字段，尚未证明跨步语义与恢复能力持续存在 |
| `DE-02` | 高风险 | 将多个已有 Lean 组件并列后称为完整统一动力系统，组合定理尚缺 |
| `DE-03, DE-08` | 高风险 | `D`、`I`、阈值、`OK` 和 `worst_case_review_cost` 可以预设目标结论 |
| `DE-04` | 已出现同类错误 | `OpenFuture` 量词缺失，`multiSeasonSustainabilityIff` 括号错误，McNemar 方向遗漏 |
| **`DE-06`** | **直接重现** | 案例三没有展示日落前可达的法定人数解除路径 |
| `DE-07` | 高风险 | `Guarantee`、`TimelyObservation`、`Refinement` 源码锚点尚不能证明运行实现组合正确 |
| `DE-09` | 临界 | 三个案例和有界枚举可以验证特定实现，不能推出一般机制 |
| `DE-10` | 高风险 | 相同结果可能由简单账本、输入标签或人工适配获得 |
| `DE-11, DE-12, DE-13` | 当前防线有效 | 本文未新增影子 Lean 森林，后续辅助引理应进入正式模块或明确作废 |
| **`DE-14`** | **已出现明显征兆** | 重复声明收敛、反复增加审阅与纸面修补，存在继续以审阅替代实验的风险 |
| `DE-15` | 临界 | 实验 D 的错误标签、工具阻断和真实决策伤害仍须分开 |
| `DE-16` | 部分防住 | 已提出简单基线和停止条件，但没有充分检验逐例等价解释 |
| `DE-17` | 高风险 | 统计判据缺少完整独赢、独败及均对、均错转移表要求 |
| `DE-18` | 基本守住 | `M4` 保留外部价值授权，未由动力学自动推出新价值 |
| `DE-19` | 高风险 | 抽取器可能记住三个靶标的特征，需要保义变异和反捷径测试 |
| `DE-20, DE-21, DE-22` | 未见直接复活 | 雪蟹结论已收窄，但须防止将可检测性扩大成可干预性 |
| `DE-23` | 守住 | 未声称文言形态天然具有逻辑优势 |
| **`DE-24`** | **核心风险** | 尚未确定复杂 `Φ` 层是否真正击败简单来源基线 |
| `DE-25` | 高风险 | Arm 3 增益可能来自额外证据或适配器，而非 `Φ` |
| `DE-26` | 高风险 | 三个核心靶标和有限枚举全通过仍可能遗漏未解析或未覆盖输入 |
| `DE-27` | 核心未清债务 | 陈述保真仍有 172 项未形式化 |
| `DE-28` | 核心未清债务 | 仍有 368 个遗漏子句、482 次回落 |
| `DE-29` | 部分守住 | 保留双核和变异门方向，当前运行时对应仍有缺口 |
| **`DE-30`** | **直接命中措辞风险** | “全部闭合”“无反例”“理论规格清晰不动点”没有完备分母 |
| `DE-31` | 高风险 | A/B/C 的内部验证必须与 D 的前瞻实证分开 |
| `DE-32` | 部分风险 | 本轮蓝图及审阅未跟踪，单凭 `HEAD` 无法重建 |
| `DE-33` | 现实风险 | 实验 A 目标文件已有并发修改，路线与方向性投入尚需明确负责人及 Ren 的决定 |

**两项不能被 V5 略过的现役工程债务：**
- [`wen/spec/statement_fidelity_ledger.json#L2371-L2379`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2379)：原句核验 `84`，未形式化 `172`（骨架 `148`、模板 `24`），`files_failed = 9`。
- [`wen/spec/exec_noop_ledger.json#L4-L15`](../../../wen/spec/exec_noop_ledger.json#L4-L15) 与 [`#L30-L52`](../../../wen/spec/exec_noop_ledger.json#L30-L52)：`dropped_clauses = 368 / 4038`、`fallback_reads = 482`（`wen4-kernel` 遗漏 `194 / 785`、`wen4-compiler` 遗漏 `174 / 3230`、`compile_errors = 1`）。
- [`docs/LOOP.md#L23-L24`](../../LOOP.md#L23-L24) 同样保留了陈述与执行债务，以及运行时到 Lean 的对应缺口。V5 的任何 `C09`、双核或桥接成功声明都必须限定到实际验证过的代码路径和输入域。

---

## 六、V3 → V4 逐项解决审计

### 6.1 R21 的七项 P0

| R21 问题 | V4 处理 | 本次裁决 |
|---|---|---|
| `P0-1` 非空与循环落地 | 增加全称初始覆盖、DAG 和预注册 | **部分解决**（原局部覆盖反例已拦，语义自证仍可通过） |
| `P0-2` 槽位身份与 TCB | 三层身份、四位污名、受限提取 | **部分解决**（回执折叠、别名、真实性和执行级别未定义） |
| `P0-3` 存在性恢复 | 五类保持表 | **原反例已修，新反例成立**（缺 `OpenFuture` 完整量词与谓词搬运） |
| `P0-4` 主动测量与期限 | `d`、`Common`、测后像、耗时上界 | **部分解决**（探前全报告准入、最终重置及实际选择器仍有缺口） |
| `P0-5` 异步并发 | 正交锁与污名、失败 CAS、专用恢复 | **部分解决**（类型冲突消除，线性化及在途恢复竞争仍存在） |
| `P0-6` 跨代迁移 | 整数时钟、履约蕴含 | **部分解决**（公共投影、有效履约路径和实例步序仍未闭合） |
| `P0-7` 治理 | 无条件日落、票种分离、预算世系 | **部分解决**（剩余预算死锁已修，表决路径和异议解除未证） |

若按原反例是否被挡住评估，V4 有实质进展；若按整项安全主张是否已经成立评估，**七项均未达到完整关闭条件**。

### 6.2 R21 的七项 P1 & R20 的六项 P0

- **R21 P1：** `P1-1` 大体解决（仍需限定双向 `Transfers` 可观察意义）；`P1-2` 原类型错已修（异构交接完整保持条件待补）；**`P1-3` 已解决**（[`RationalStochasticSlice.lean#L441-L467`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L467) 确限固定动作，[`Axioms.lean#L961-L962`](../../../formal/Dao/Test/Axioms.lean#L961-L962)、[`#L1484-L1509`](../../../formal/Dao/Test/Axioms.lean#L1484-L1509)、[`#L1989-L2016`](../../../formal/Dao/Test/Axioms.lean#L1989-L2016) 分级核对准确）；**`P1-4` 已解决到规格层**；`P1-5` 删过强叙述；`P1-6` 延期或遗漏；`P1-7` 部分解决。
- **R20 P0：** **`P0-A` 原问题解决**；`P0-B` 部分解决（整数化完成，事件压缩仍在）；`P0-C` 部分解决（外部入账时序正确，治理解除仍冲突）；`P0-D` 原 `swap`/翻转反例解决（理想恢复态待定义）；`P0-E` 原语法缺失已修（语义独立性与错误归因仍开放）；**`P0-F` 已解决**（V4 诚实承认 `mirror/` 尚未修复）。
- **三条案例终判：** 案例一 **主体通过，局部需修**；案例二 **算术通过，应用有条件，形式桥未完成**（量词括号与冻结制品待修）；案例三 **不通过**（未形成满足自身并发、时钟、投票和履约合同的完整轨迹）。

---

## 七、V5 冻结与 `v0.1a` 最小核验清单

### 7.1 冻结 V5 前必须完成

- [ ] 删除 `V4:L45, L171, L383` 及 [`docs/design/nature-of-wen/README.zh.md#L157`](README.zh.md#L157) 的“全部问题已经清零”声明。
- [ ] 固定 V4、R20、R21 及关键工作区源码摘要，明确正式冻结基线。
- [ ] 分开 `Reach`、`OpenFuture`、`Guarantee.Can` 和必然恢复，列出完整量词与谓词搬运条件。
- [ ] 定义 `SlotId / BindingId / ReceiptId` 的关联、撤回、别名、有效性和 `RecomputeUseState` 规则。
- [ ] 明确探前全分支可行性及测后状态选择器。
- [ ] 完成 `FENCE` 成功与失败的读写集合、提交点及宿主状态不明时的处理。
- [ ] 补齐恢复转移的前沿独占、在途终局、历史依赖与活跃依赖分离。
- [ ] 修订案例三，逐个持久事件编号，给出真正独立的表决解除与日落轨迹。
- [ ] 补齐 `Migrate` 的履约证据、主张保持、栈、预算及治理要求。
- [ ] 修正案例二量词括号，分开算术、制品、经验适用性和因果解释。
- [ ] 将实验 A 的真实接口断路和额外认证漏洞纳入范围。
- [ ] 统一实验 D 的方向性判据和停止规则，明确它能检验的架构主张。

### 7.2 `v0.1a` 的最小实施范围与回归矩阵

优先沿用 V4 三个实现/测试文件（[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)、[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py)、[`mirror/tests/test_thermometer.py`](../../../mirror/tests/test_thermometer.py)），并检查共享消费者（[`mirror/shengsheng_thermometer.py`](../../../mirror/thermometer/shengsheng.py)、[`mirror/tests/test_shengsheng_thermometer.py`](../../../mirror/tests/test_shengsheng_thermometer.py)、[`mirror/wen4_bridge.py`](../../../mirror/wen/wen4_bridge/__init__.py)、[`mirror/tests/test_wen4_bridge.py`](../../../mirror/tests/test_wen4_bridge.py)）。注意这些文件中已有未提交修改，依据 [`AGENTS.md#L102-L109`](../../../AGENTS.md#L102-L109) 实施前须确认写入路径归属。

建议实验 A 最低回归矩阵：

| 负例或正例 | 预期行为 |
|---|---|
| 雪蟹 `FEILI` 回执配无关单行表 | 不得获得 `EXACT_ON_DECLARED_CLASS` |
| 相同命题、相反极性 | 不得升格为支持证据 |
| 正确命题、错误单位或时间窗 | 拒绝该应用 |
| 自洽比值、无原始来源 | 不得取得外部核验等级 |
| 真实 `wen-bridges-ledger/v3` | 正确接收并保留 27 桥各自等级 |
| 导出摘要、逐桥摘要被篡改 | 拒绝或标明不匹配 |
| 重复桥 ID、缺失源文件 | 拒绝 |
| `probe_safe="false"`、`exhaustive="false"` | 严格拒绝非布尔输入 |
| 动作耗时或成本缺失 | 不得默认为零 |
| 同一格内探针不可用 | 不得执行探针 |
| 探前存量 5、探后存量 4 | 只能依测后存量选择 |
| 一格可行、另一格报告缺失 | 不得报告整体可行 |
| 真实 Dual-WASM 接口不可用 | 明确 `WEI` 或受阻，不崩溃、不冒领 |
| 见证核验通过但裁决阻断 | 保持阻断 |
| 无关双核回执配其他定理 | 不得获得 `PREMISE_SCOPED / LI` |

### 7.3 B/C/D 准入与后续验证纪律

| 阶段 | 继续条件 | 停止条件 |
|---|---|---|
| **A** | 现有认证漏洞被回归样例拦截，原有有效路径保留 | 核验仍依赖输入自报或错误接口 |
| **B** | 三靶标取得可复算的槽位提取与缺陷捕获结果 | 简单账本逐例等价，或超过成本上限且无独有收益 |
| **C** | 有限范围明确，旧反例能重现，修订规则能拦截 | 状态表示或转移规则无法支持要求的安全性质 |
| **D** | 独立盲锁、基线公平、判据事先冻结 | 败绩、证据不足或协议失效均暂停扩大投入 |
| **M0** | 另有针对现有内核能力缺口的直接证据 | 仅证明 `Φ` 或回执适配器有用 |

后续实施严格遵循 [`AGENTS.md#L112-L123`](../../../AGENTS.md#L112-L123)：Python 改动跑聚焦测试与语法检查；新增 `MultiSeasonRegen` 引理时在 `formal/` 聚焦编译并纳入公理核验；涉及桥对应时按需运行 `node --no-maglev wen/tests/run_wen4_all.mjs --only wen-bridges-verify`（参数定义见 [`run_wen4_all.mjs#L243-L247`](../../../wen/tests/run_wen4_all.mjs#L243-L247)）；合入 `main` 前执行 `python3 -B -O wen/scripts/cutover_verify.py --static-only`——**注意 [`cutover_verify.py#L718-L737`](../../../wen/scripts/cutover_verify.py#L718-L737) 会剥掉 `#` 后行锚点，需单独核对行区间**；大阶段末与发布前再运行全量检验。

---

## 八、最终方向建议（Astra 结论）

保留 Foundation III，但收窄 V5 的承诺。当前最值得回答的原问是：

> 对于一份形式证明正确、回执也真实，却把错误证据用在错误命题上的实际决策，加入 `Φ` 后，人和 AI 能否在不可逆行动之前发现错误，并且比简单的强类型回执账本做得更好？

如果普通 Lean 加轻量账本已经能够逐例阻断全部错误，应保留简单方案并停止为同一能力重建更重的系统；如果 `Φ` 确实在同等信息与代价下捕获了新的真实错误，再依据这些错误判断现有内核到底缺少什么。**V5 可以冻结的是这份研究合同、明确的安全边界与反例；完整动力学、治理可达性和新内核必要性仍需保留为待验证问题。**

---

## 九、本会话对 Astra 引用与事实声明的独立核验记录

在采纳与落盘本报告前，本会话直接对照当前仓库源码、Git 对象、JSON 账本与算术独立复核了 Astra 所作的全部文件/符号/行号/哈希声明，**全部核验吻合**：

1. **Git 基线、文件规模与 SHA-256 复核：**
   - `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`（`main`）与 `21-review-v3.zh.md` 缺失均吻合；`22-blueprint-v4.zh.md`（419L, `af0d4a9e`）、`21-v3-review-astra.zh.md`（306L, `970c5a5f`）、`20-v3-redteam-audit.zh.md`（190L, `ecba26e5`）均为未跟踪；
   - `mirror/receipt_adapters.py`（`HEAD=c98e257b` 337L | `WT=67b0b573` 480L）、`mirror/thermometer.py`（`HEAD=bc541154` 467L | `WT=68634c76` 654L）、`mirror/tests/test_thermometer.py`（`HEAD=90de9a85` 199L | `WT=804df1e1` 233L）、`mirror/cards.py`（`HEAD=1149de9e` | `WT=00f21954`）、`mirror/mirror_core.py`（`94540b39`）、`mirror/action_gate.py`（`f8994aa2`）、`wen/spec/*.json`（`3774063a`, `4ca9f4e7`, `40c87188`）及雪蟹目录 5 个文件的 `HEAD`/工作区摘要全部核对一致。
2. **`mirror/` 与 `empirical/` 缺陷源码复核：**
   - 实读确认 [`mirror/receipt_adapters.py#L313, L323-L328`](../../../mirror/verifiers/receipt_adapters/__init__.py#L313) 调用不存在的 `wen4_bridge.verify_wen4_action_footprint` 并读取 `executable_wen_available` / `replay_digest`，而 `mirror/` 全目录 grep 显示该符号仅出现在 `receipt_adapters.py`；[`mirror/wen4_bridge.py#L1666-L2081`](../../../mirror/wen/wen4_bridge/__init__.py#L1666-L2081) 实际导出 `certify_action_via_wen4`、`verify_mirror_witness_integrity` 及 `verified`/`witness_digest`/`derived_status`/`executable_verified`/`dual_lock_consensus`/`blocks_irreversible_action`；
   - 实读确认 [`mirror/thermometer.py#L321-L343, L381-L410, L454, L480-L500, L548-L565`](../../../mirror/thermometer/operational.py#L548-L565) 含 `exhaustive=bool(...)`、无命题绑定的 `INDEPENDENT_DUAL_KERNEL` 检查、`str(r_val)` 键折叠与局部缺报告下的 `TIMELY_PROBE_FEASIBLE` 返回；[`mirror/shengsheng_thermometer.py#L2492-L2513, L2563-L2568`](../../../mirror/thermometer/shengsheng.py#L2492-L2513) 确调用 `load_receipts_from_bundle`；
   - 实读确认 [`run_real_incidents_v2.py#L29-L30, L89-L97, L336-L371, L432-L451`](../../../empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py#L432-L451) 仅调用 `audit_ai_claim` / `check_action` 且 `g3_pass` 要求 `len(solo_wins_ids) > len(solo_losses_ids)`；独立复算 `exact_mcnemar_two_sided(18, 9) = 0.12207812070846558`、`exact_mcnemar_two_sided(0, 6) = 0.03125`、`exact_mcnemar_two_sided(5, 0) = 0.0625`。
3. **`wen/`、`formal/Dao/` 与规范账本复核：**
   - 实读解析 [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json#L318-L354) 确认 `schema = "wen-bridges-ledger/v3"`、27 个唯一桥 ID、13 项 `dao_sources_sha256`、`dao_toolchain` 与 4 种状态计数（3 / 6 / 16 / 2）；实读 [`statement_fidelity_ledger.json#L2371-L2379`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2379)（`84`, `172`, `148`, `24`, `files_failed=9`）与 [`exec_noop_ledger.json#L4-L52`](../../../wen/spec/exec_noop_ledger.json#L4-L52)（`368/4038`, `482`, `194/785`, `174/3230`, `compile_errors=1`）均吻合；
   - 实读确认 [`Persistence.lean#L1003-L1006`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)、[`Guarantee.lean#L32-L62, L202-L210`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L32-L62)、[`CoproductAndCovering.lean#L671-L712, L1054-L1058, L1118-L1124`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`Handoff.lean#L20-L40`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L40)、[`TimelyObservation.lean#L89-L111, L241-L251`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L111)、[`Observation.lean#L258-L266, L798-L814`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266)、[`ShengshengSkeleton.lean#L103-L115, L160-L168`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L103-L115)、[`Continuation.lean#L101-L105`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105)、[`BrakeReview.lean#L64-L73, L198-L213`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L64-L73)、[`SerialStream.lean#L82-L98, L345-L351`](../../../formal/Dao/Core/Communication/SerialStream.lean#L82-L98)、[`GatedRuntime.lean#L57-L64`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean#L57-L64)、[`MultiSeasonRegen.lean#L105-L116, L182-L189, L380-L384, L429-L447`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384)、[`Axioms.lean#L961-L962, L1484-L1509, L1989-L2016`](../../../formal/Dao/Test/Axioms.lean#L1484-L1509)、[`RationalStochasticSlice.lean#L441-L467`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L467)、[`cutover_verify.py#L718-L737, L2215-L2258`](../../../wen/scripts/cutover_verify.py#L2215-L2258) 与 [`run_wen4_all.mjs#L243-L247`](../../../wen/tests/run_wen4_all.mjs#L243-L247) 全部吻合。
