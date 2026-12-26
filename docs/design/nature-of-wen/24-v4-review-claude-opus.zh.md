# Blueprint V4 独立审阅报告（Claude Opus 5.5 High · Antigravity 托管）

> **外部 CLI 阻塞记录：** 按 `claude-and-codex` 技能规定在 `/Users/ren/theories` 下以 stdin 调用 `claude -p --model opus --effort high --permission-mode plan --no-session-persistence`，立即以退出码 `1` 失败：`Claude Code can't use your Claude subscription, usually because a payment is past due · Pay or renew at https://claude.ai/settings/billing ...`。  
> **因此下文不是 `claude -p` 产出。** 协调者（#100）将本审阅者就地切换为 Antigravity 托管的 **Claude Opus 5.5 (High)**（`claude-opus-5-5-high`），以下全部结论由该模型在本会话中只读完成。

> **审阅对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)（419 行，下称 **V4**）  
> **对照：** [`21-v3-review-astra.zh.md`](21-v3-review-astra.zh.md)（任务单中的 "21-review-v3"）、[`20-v3-redteam-audit.zh.md`](20-v3-redteam-audit.zh.md)、[`AGENTS.md`](../../../AGENTS.md)、[`docs/LOOP.md`](../../LOOP.md)、[红牌登记簿](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)  
> **独立性：** 本审阅未读 `23a–23d` 与 `25` 正文（只在看板上见过一行摘要），结论独立形成；与它们的重合由 V5 终审者核对。  
> **核验纪律：** 下文每条文件/行号/符号引用，均为本会话亲自 `sed`/`grep`/`shasum` 读到的内容。基线 `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`，未特别说明时指当前工作区。**未运行任何测试、Lean 编译或门禁脚本**（审阅者只读；全量检验按 AGENTS.md 留到阶段末）。

---

## 〇、总判决（Executive Verdict）

| 问题 | 判决 |
|---|---|
| V4 是否闭合 Cycle-B 的全部 P0？ | **大部分闭合，但没有全部闭合。** 五类主张表的第 1 类和第 2 类正好落在 21 P0-3 的修补点上，仍有可构造的反例（本文 P0-1、P0-2）。"零已知规格自相矛盾与走查反例"的宣称因此不成立。 |
| 架构是否自洽？ | **主干自洽**（M1–M4 + Φ 分工、TCB 诚实化、正交 `WorldNode`、`suspendedByBrake`、无条件日落都站得住）。**治理与恢复转移的交界处仍有洞**：`ReconciliationCut` 的原子性、制动与义务期限的交互、投票是否耗用修订预留。 |
| `v0.1a`（实验 A）能否开工？ | **Conditional-Go。** 前提有二：先厘清工作区脏文件的归属和雪蟹冻结锁的状态（P1-2）；第 ⑦ 项不属于 bug 修复，移出 `v0.1a`（P1-1）。①–⑥ 可直接执行。 |
| V5 能否冻结？ | **Conditional-Go。** 冻结前必须做三项小手术：改正第 1、2 类的保持条件；在规格中写出 `ReconciliationCut` 的原子门；把实验 D 写成可执行的规格（P0-3）。三项都只需改写文字或补几条定义，**不需要新范畴，也不需要再开一轮研究**。 |
| 红牌风险 | 最大的是 **DE-14（元过家家）**：一天之内写了 30 份设计文档，`formal/`、`wen/`、`mirror/` 却仍然只有别的会话留下的未提交改动。其次是 **DE-30**（"终定/无反例"的措辞）、**DE-09/31**（实验 C 只是自测），以及实验 D 中 Φ 标注可能泄漏标签（AGENTS.md 所说的"过家家"）。 |

---

## 一、P0 级发现（3 项）

### P0-1. 第 1 类（`□ Safe`）的 Lean 锚点方向错误，且缺少"安全性回推"条件

- **V4 原文**（§3.2 表第 1 行，L217）：「反向模拟 `Lift`（世界每步 → 模型存在匹配步）…… `Guarantee.Simulation` 反向」。
- **源码实情**（[`Guarantee.lean#L37-L40`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L37-L40)、[`#L58-L59`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L58-L59)）：`Matches L R K s t d` 的意思是：对 **L 的每个**可用动作 `a`，R **选一个** `b`，使 **R 的每个**后继都在 `K` 下对应 L 的某个后继；`Simulation` 还要求 `L.ask c s → R.ask c t`（正向搬运答案）。这是**交替模拟**，与"世界每一步都被模型覆盖"不是一回事。
  - 取 `L = Model, R = World`：只约束世界中被选中的那个动作 `b`，世界的其他动作可以走进不安全态，所以 `□Safe` 不保。
  - 取 `L = World, R = Model`（即"反向"）：后继方向反了（要求模型后继对应世界后继），`ask` 的极性也反了（推出的是"世界安全 ⇒ 模型安全"）。
  - **两个方向都推不出"模型 `□Safe` ⇒ 世界 `□Safe`"。**
- **反例（`L = World, R = Model` 方向）：** 世界 `x0 --a--> x0`、`x0 --b--> xbad`，`Safe(xbad) = false`；模型 `s0 --a--> s0`，全安全；`K = {(x0, s0)}`。验证：世界动作 `a` 由模型动作 `a` 回应，模型后继 `s0` 对应世界后继 `x0`；世界动作 `b` 也由模型动作 `a` 回应（只要求每个模型后继有对应的世界后继，`b` 的后继 `xbad` 不受约束）。`Simulation World Model K` 成立，世界却能一步走到 `xbad`。
- **最小修正：** 第 1 类改写为非交替的反向模拟 `∀ x b x', step_W(x,b,x') → ∀ s, R(s,x) → ∃ a s', step_M(s,a,s') ∧ R(s',x')`，再加两条：**安全回推** `R(s,x) ∧ Safe_M(s) → Safe_W(x)`，以及 Φ (b) 的全称初始覆盖。锚点标为 `[构造/规范]`。仓库里没有现成的 Lean 定理能直接充当这条锚点，**不得**再写成 `Guarantee.Simulation`。

### P0-2. 第 2 类（`Reach / OpenFuture`）只保 `Reach`，不保 `OpenFuture`；公式中 `a` 未绑定

- **V4 原文**（L218）：`∀ s x, R(s,x) → ∀ s', step_M(s,a,s') → ∃ b x', step_W(x,b,x') ∧ R(s',x')`，宣称"专门闭合 `Reach/OpenFuture` 漏保漏洞"。
- **核验：** [`Persistence.OpenFuture`](../../../formal/Dao/Core/Dissipation/Deadlines.lean) 定义为 `∀ t, Reach P s t → Safe t ∧ ∃ u, Reach P t u ∧ Recover u`，它对**世界上每个可达态**做全称量化。V4 给出的前向条件只把**模型路径**搬成世界路径，世界自身多出来的分支一条也不约束。
- **反例：** 模型 `s0 --a--> srec`、`srec --a--> srec`；世界 `x0 --a--> xrec`、`x0 --a--> xdead`（`xdead` 无后继、不恢复）、`xrec --a--> xrec`；`R = {(s0,x0), (srec,xrec)}`。前向条件全绿，模型满足 `OpenFuture`。但 `xdead` 在世界中可达，且永远不能恢复。（V4 的条件确实能拦下 21 P0-3 的原反例，但换一个方向的反例它就拦不住了。）
- **最小修正：** 把第 2 类拆成两种主张：
  - (2a) **`Reach` 存在性**：只需前向条件，并显式量化 `∀ a`，再加 `R(s,x) ∧ Recover_M(s) → Recover_W(x)`；
  - (2b) **`OpenFuture` 全称–存在**：需要第 1 类的反向覆盖（保证世界每个可达态都有对应的模型态）、(2a) 的前向见证搬运，以及 `Recover` 回推。三者缺一不可。

### P0-3. 实验 D 还不是可执行的实验：两个对照臂在样本域上没有定义，判据前后不一（只卡 `v0.1c`）

- **样本域不匹配：** [`MIR-RRI-2 PROTOCOL.md`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md)（§2）的样本是 AI **自然语言声明 + 引用 + scope 文本**以及动作元数据，`Arm3` 调用的是 `audit_ai_claim` / `check_action`。V4 的 `Arm 2`（"普通 Lean + 轻量强类型回执账本"）和 `Arm 3`（"`Arm 2` + 极薄 `Φ`"）都不是**作用在这类样本上的函数**：一条事故声明要先变成 `InterpretationCertificate`（选定 `D`、`I`、`OpenSlot`），Φ 才能检查。这个转换由谁来做、何时做、看不看得到标签，V4 都没有交代。
- **"过家家"风险**（AGENTS.md〈我们用 Lean 追问生成的原理〉）：如果由知道结局的人事后为每个案例写 Φ 声明，那么"我们替它写好读法，它次次走对"。实验 D 的增量就会来自标注者，而不是 Φ。
- **判据自相矛盾：** §6.1 L411 说"唯一判据是 `Arm 3` 对 `Arm 2` 的增量"；§6.2 `STOP-1`（L415）却要求"显著击败 `Arm 1` **或**……对 `Arm 2` 有可复现的额外捕获"，两者是不同的检验。
- **统计效力：** `Arm 3 ⊇ Arm 2`（嵌套）时，双侧精确 McNemar 要达到 `p < 0.05`，最少需要 `6:0` 的不一致对（`p = 0.03125`；`5:0` 时 `p = 0.0625`，`7:1` 时 `0.0703`，`8:1` 时 `0.0391`，`10:2` 时 `0.0386`，均为本会话精确计算）。所以 Φ 必须在**盲锁样本**里额外抓到 ≥ 6–10 个 `Arm 2` 漏掉的真缺陷，同时几乎不新增误报。若这类"解释缺口型"缺陷在不利样本中的占比为 π，所需不利样本量约为 `10/π`。
- **命名冲突：** V4 的 `Arm 2` 指 Lean+账本，而 MIR-RRI-2 的 `Arm2` 指 `ProvenanceOnly`，与 PROTOCOL L54 的 `G3_beats_arm2` 字面冲突。
- **冻结前必须写清（只是规格文字，无需新研究）：**
  1. 样本来源与枚举规则（例如冻结日 T 之后仓库中所有符合某模式的声明），以及标签裁决人（对各臂输出盲）；
  2. Φ 声明**必须由声明作者在结局可知之前提交**（前瞻），或由冻结后的机械转换器生成，二者择一；
  3. `Arm 2` 冻结为一份固定代码，投入与 `Arm 3` 对等，避免拿一个稻草人基线来比；
  4. 主判据只取一个（建议 `Arm 3` vs `Arm 2`，沿用 G1/G2/G3），`Arm 1` 只作参考；
  5. 预注册最小不一致对数与样本量；
  6. 臂改名为 `D-Prov / D-Ledger / D-Phi`。

---

## 二、P1 级发现（11 项）

**P1-1. 实验 A 第 ⑦ 项不是 bug 修复，而是改变模型，会破坏代码与 Lean 的现有对应。**
[`TimelyObservation.ProbeSpec`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L97) 只有 `probeSafe / probeOut / probeDelay / probeCost / …`，**没有探后状态**；`TimelyOK`（L101-L104）在**探前状态 `s`** 上评估 `OK s a`。[`thermometer.py#L413-L440`](../../../mirror/thermometer/operational.py#L413-L440) 用 `ok_actions_by_state.get(st)` 在探前态上求交，正是对这条 Lean 判据的**忠实实现**（L266 的 docstring 自称实现 `TimelyObservation K(z)`）。"`stock = 5` 采样后变成 `4`"属于 `TimelyObservation` 的建模缺口（它把探针当作只耗时、耗费的无扰动操作），不是代码偏离了 Lean。要改用 `Handoff.after`，需要新的输入模式（`state → post-state` 映射）**和**新的有限判据定理（目前 `Handoff` 只有命题定义，没有可判定的检查器定理）。
→ **建议：** `v0.1a` 只加一道 fail-closed 守卫：声明会扰动状态的探针一律返回 `OPEN`。真正的测后选择移到 `v0.1b`，与实验 B 一起补齐定理。

**P1-2. 工作区实态使实验 A 和案例二无法直接按 V4 开工（DE-33）。**
- `git diff --stat`：`mirror/receipt_adapters.py` +241/−、`mirror/thermometer.py` +357/−、`mirror/tests/test_thermometer.py` 均**未提交**，属于别的会话留在工作区的改动。V4 把这些行为称为"现役"，实验 A 也要在上面继续改。按 AGENTS.md §6"保留别人的工作现场"，必须先查明归属，由所有者落盘或交接。
- **雪蟹冻结锁已破：** [`FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json) 锁定 4 个文件；本会话 `shasum -a 256` 实测 `PROTOCOL.md`（`8c5f78f8…` ≠ `5f2ff486…`）、`DATA-INVENTORY.md`（`ae0ec039…` ≠ `bab47465…`）、`PREMISE-REJECTION.md`（`42a42599…` ≠ `3390dd22…`）、`verify_balance_rejection.py`（`0ebc79e2…` ≠ `d0a5d653…`）**4/4 不符**，只有报告 JSON（`2ffc24ef…`）相符。V4 §6 只声明不碰 MIR-RRI-2 的锁，没有提到这把锁；`bp2` 键名错位正是由这份未提交的脚本改动造成的。
- [`formal/Dao/Core/SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 是**未跟踪**文件，由已修改的 `Core.lean` 第 42 行导入，且不在 `Test/Axioms.lean` 中。按 V4 自己的认识论分层，它的定理**不能**标为 `[已证 · Init 零公理]`。V4 把它当作"标准 `SerialStream.lossyFaceSeal`"引用，需加注"未入主干"。

**P1-3. `ReconciliationCut` 是绕开 `FENCE` 的特许转移，却没有自己的原子门；还可能造成永久死锁。**
- §3.4.4 的五条件里没有**单步事务 / CAS / `stageEpoch` 核验 / 与制动的关系**。它和并发的 `FENCE` 或 `Migrate` 作用于同一节点时没有定序。"`M4` 专有恢复授权"在制动生效、`ExecNorm` 被挂起时由谁签发，也没有定义；如果执行方自己能签，这就是一条绕过制动的通道。
- **死锁：** `FENCE` ③ 检查 `c.deps ∪ w_in.ancestry`。案例三 seq=11 铸出 `w₄`，但没有写 `w₄.ancestry`。如果按惯例继承 `{UseId₁, UseId₂, …}`，那么 `UseId₁` 永远是 `Refuted`，`w₄` 上**任何常规 Cut 都过不了 `FENCE` ③**，对账形同虚设。
→ **修正：** `ReconciliationCut` 复用 `FENCE` 的 ①②⑥ 与 CAS 语义（输入允许 `¬Clean`），并显式指定 `w_new.ancestry := 替换后的有效集合`（旧世系只保留在历史 DAG 中）。授权人必须独立于执行方；若授权人就是制动发起方，须同时满足 §3.6 规则 2 的限制。

**P1-4. 制动与义务期限交互时会制造"被迫逾期"，规格没有规定顺延或归责。**
案例三：seq=8 制动挂起 `ExecNorm`，seq=10 `Obl₁` 随即 `Overdue`，seq=11 写入 `auditDebts`，**但没有说这笔债记在谁名下**。`dueFloor` / `nonResettable`（[`ShengshengSkeleton.lean#L101-L112`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L101-L112)）禁止改期，所以每次合法制动都可能把被制动方推入违约。这会形成"不敢制动"的反向激励，或者让人借制动嫁祸。
→ 二选一写入规格：(a) 记录 `BrakeExcused(oblId, brakeLineageId)`，债务归属转到制动世系；(b) 制动不顺延期限，但违约记录必须标注因果来源。期限本身仍不可改。

**P1-5. 异议与解除投票耗用 `revisionReserve`，会让"不可剥夺异议权"被耗尽；而 `ContestVote` 的生命周期没有定义。**
- 案例三 seq=10 与 seq=12 中 `Community_J` 的预留从 `4 → 3 → 2`，正好贴着 `worst_case_review_cost = 2` 的下限。对手只要反复触发 `ImpactNotice`，就能耗干受影响方的预留。投票应当零成本，或由单独的、不可被他方耗用的配额支付。
- seq=10 说 `ContestVote` "锁死任何常规 Cut 或 Revoke 放行"，seq=12 的 `RevokeVote` 却在异议未撤回、未裁决的情况下放行了。异议的消解条件（撤回 / 裁决 / 被履约吸收）必须写明。

**P1-6. "法定人数可达"的静态检查不等于真可达；规则 2 与案例三自相矛盾。**
§3.6 规则 2 只做静态检查 `|revokers| ≥ quorum > 0`。但合格资格是动态的：`Community_J` 要在 `ImpactNotice` 之后才获权，原发起方在解污前被排除。案例三在 seq=5 之前、或制动发生在任何影响通告之前时，合格票集为 `{Auditor_C}`，只有 1 张，小于 `quorum = 2`。活性实际上靠的是无条件日落，并非"可达法定人数"，应如实这样写。另外，规则 2 允许原发起方**解污后**投票，案例三（L344）却写"非当前制动触发者方可参与解除"，两处要统一。

**P1-7. `Migrate` 的"语义守恒检查"建立在自由文本 `semanticSpec` 上，无法机械执行；规格也没有合法修订义务的通道。**
案例三的 `semanticSpec = "Community_J access restored"` 是字符串。"新履约谓词实质蕴含旧义务"在 `v0.1` 中无法判定，所以 seq=9 写的"被 `Migrate` 公共投影语义守恒检查**直接拦截**"是过度宣称。
→ 可判定的替代规则：同一 `OblId` 的 `semanticSpec` 摘要不得变；`Migrate` 不得把 `discharged` 从 `false` 翻成 `true`（迁移不是履约事件）；义务内容确需修订时，走**独立的 `M4` 修订程序**，须受影响方同意并保留原义务的历史。现在的规格把义务内容永久锁死，不给后来者"重新审视目的的余地"（AGENTS.md 总纲）。

**P1-8. 案例三违反 V4 自己规定的 `clockUnitStep`，`FENCE` ⑤ 的 `deadline` 也没有定义。**
- seq=1 在一个时钟滴答内完成了 `LocallyQueued → Dispatched → Confirmed` 三次持久转移；seq=11（履约 + `ReconciliationCut`）和 seq=12（两票 + 释放 + 人工清除）也是一拍多步。这与"每次持久转移 `clock' = clock + 1`"（L202、L278）矛盾。另外全程 `seq ≡ clock`，二者之一是冗余字段。
- `FENCE` ⑤ 要求 `clock + max_exec + max_downstream ≤ deadline`，但一个 Cut 的 `deadline` 从哪里来（关联义务？`ExecNorm.validUntil`？），规格没有说。案例三 seq=1 用的是 `validUntil = 15`（`1 + 1 ≤ 15`），seq=3 也一样，既没有 `max_downstream`，也没有引用 `Obl₁.deadline = 10`。

**P1-9. Φ 缺少"真实世界当前态 ∈ `D`"这条落地义务。**
`domainNonEmpty` 只要求 `∃ x, D(x) ∧ TargetInit(x)`；`universalInitCover` 只对 `D` 内部做全称。最容易出问题的地方在于提案者把 `D` 收窄到只含安全态：(a)(b) 照样全绿，现实却不在 `D` 里。应当在 `Φ_ground` 中显式要求 `actualInD : Receipt(x_now ∈ D)`，带独立的 `BindingId`，并受 `PreReg < Receipt` 约束；否则 `(c)(iii)` 中的 `ExternallyAssumed` 会把这个核心缺口一并吞掉。

**P1-10. 第 4 类锚点过度宣称；"终定 / 无反例"的措辞触犯 DE-30。**
[`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L155-L168) 以 `hDue : ∀ n, dueFloor spec b (r.state n)` 为**前提**，也就是把"沿途每一步都守住期限底线"当作假设，再推出按期履约。它不是"秩函数 + 公平性 ⇒ `◇Done`"的活性定理。表中应改写为"安全不变式 + 单位时钟 ⇒ 期限内履约；不变式本身的维持另需活性论证或外部假设"。标题和 L45 的"零已知规格自相矛盾与走查反例""无反例规格"已被本文 P0-1、P0-2 证伪，建议改为"已知反例清单（截至 V5）"。

**P1-11. `lossyFaceSeal` 的规则 2 在 Lean 中没有载体；规则 1 冗余。**
[`SerialStream.lean#L283-L304`](../../../formal/Dao/Core/Communication/SerialStream.lean#L283-L304) 中，`evalChartOp` 的内层和外层共用**同一个** `step`，`lossyFaceSeal` 的定义 `fun _ inner => embed (face inner)` 完全丢弃帧 `f`。因此 V4 拦截 A1 所用的"`step_in ≠ step_out`"结构在现有形式化中**根本表达不出来**。规则 2 是 `[构造/规范]`，需要新的两层结构才能检查，`v0.1` 不应把它写成可以直接核验的门。此外，规则 2（外层上 `embed ∘ face ≈ id`）已经拦下了拦截 B 的 `embed` 翻转（空字处 `ask_out` 就不同），所以规则 1 可以作为快速预检保留，但不是必要条件，可以剪掉。

---

## 三、P2 级发现（勘误与剪枝）

1. **引用错位：** 案例一阶段 4（L315）称"第一分支实不依赖 `hYes`（`AgreeRefutesClosedCert.lean#L158-L159`）"。这两行实际是 `wenFromDao` 的函数体。结论本身正确，但正确出处是 [`01_c1_four_laws.wenz#L158-L159`](../../../wen/wen-native/01_c1_four_laws.wenz#L158-L159)（`函 hSound hc1 → hNo (hSound u2 (hClosed u1 hc1 u2 hAgree))`）与 [`Observation.lean#L264`](../../../formal/Dao/Core/Kernel/Observation.lean#L264)（`Closed.notEntails hClosed hSound hAgree hNo`）。
2. **类型错位：** 案例三 seq=7 写 `ConsumedBy(3a)`，但 L187 定义的是 `ConsumedBy(CutId)`，`3a` 是 `AttemptId`。
3. **命名漂移：** 案例一用 `computeRemaining`，`RuntimeState` 用 `stepOrComputeBudget`。
4. **案例二"`K = 4`"含义不明：** 实测 `stockAt` 为 `6, 4, 2, 0, 0`。`k = 1` 时已跌破 `floor = 5`，`k = 3` 时归零。应写明 `K` 指什么。
5. **`B' = ∅ ⇒ ModelRefuted` 归因过窄：** 空后验证伪的是"模型 ∧ 信道 ∧ 适配器 ∧ 先验 `B`"这个合取（迪昂–奎因问题），适配器 bug 也会导致空像。建议标为 `Inconsistent(悖)`，冻结下游，然后另做诊断。
6. **`reinvokeBudget` 语义：** seq=8 首次触发就把预算从 `1` 扣成 `0`，这算"首次"还是"重触发"？seq=12 的对照又假设"仍余 `1`"。需要定义清楚。
7. **`Migrate` 在制动期间的授权：** seq=9 在制动生效时发起迁移，规格没有规定 `Migrate` 需要谁授权、是否受制动阻断。
8. **所有权：** `availability` 是可变的运行态，由 `M2/FENCE` 写入，却挂在声明"只增不可变"的 `M3` 账本下面。建议划给 `M2`，`M3` 只持有 `taintSet` 与历史。
9. **污名传播的对象：** §3.4.3 ③ 写"往所有 `u ∈ node.ancestry`……并入 `(u, r_refute)`"，应限定为**因 `r_refute` 而转为 `Refuted` 的** `u`。
10. **`STOP-2` 的"3× 工程代价"没有度量口径**（行数？人时？token？），因此无法证伪。必须在实验 B 开始前冻结口径。
11. **实验 C 的定位（DE-09 / DE-31）：** 用自己写的枚举器去穷举自己列出的反例，本质是**可执行规格兼回归测试**，不是证据。它的通过不得计入 `M0` 门，也不得写成"验证了 V4 动力学"。
12. **第 3 类"观测一致"：** `Guarantee.Can` / `matchesIff` 不含观测。"观测一致的单一动作"应改引 [`Observation.sharedIffCommon`](../../../formal/Dao/Core/Kernel/Observation.lean#L812-L815)，或删去"观测一致"四字。
13. **第 1 类资源支配不等式的锚点：** [`MarginTransfer.lean#L126-L127`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L127) 是 `PaidFromMargin` 的定义（"可读分数的增益由隐藏余量一比一支付"），与 `e_W ≤ b_M ∧ need_M ≤ m_W` 只是松散相关，应改为"受其启发的 `[构造/规范]`"。

---

## 四、经本会话核实为真的 V4 事实陈述（可直接沿用）

| V4 陈述 | 核验结果 |
|---|---|
| `Handoff.Channel ⟨move, report⟩`、`Common`、`after`；`observed` 只在 `∃ t, after` 时产生后继 | ✓ [`Handoff.lean#L20-L38`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L38)。`B'` 公式与 `after` 逐字对应；`Covers` 要求两条信道作用于同一个 `S`（L55-L57），V4 不再跨空间引用它，正确 |
| `Guarantee.matchesIff`、`sameIff` 在确定性情形下退化 | ✓ L43-L56、L208-L210 |
| `WallTaint` 四位；`pureS1` 是值；`dischargeEff` 不带停机证明 | ✓ [`CoproductAndCovering.lean#L671-L712`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) |
| `checkCutMask` / `checkTaintPath` / `cutMaskAndTaintPathMutex` 只相对传入的写图成立；仓库内没有 `ControlReach` | ✓ [`Refinement.lean#L1060-L1100`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1060-L1100)；`LOOP.md#L24` 记有 "runtime-to-Lean open" |
| `checkRatEpsQuotient` 的 `T·ε` 界只针对重复同一动作 `a` | ✓ [`RationalStochasticSlice.lean#L441-L458`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L441-L458) |
| `BayTraj` 5 字段；`bayStockConservation` 只用到 `harvestLe`；没有跨季求和引理 | ✓ [`MultiSeasonRegen.lean#L105-L116`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116)。补这条引理只需几行：由 `balance` 与 `harvestLe` 得 `stock k ≤ stock (k+1) + harvest k`，再归纳求和 |
| `multiSeasonSustainabilityIff` 的前提与结论；反例 `6, 10, 5, 2, 2, 5` 的逐季存量 | ✓ L380-L384；由 `stepStock`（L240-L244）手算得 `6 → 4 → 2 → 0 → 0` |
| 雪蟹算术：`123.85 = 2477/20`，`28000/2477 ≈ 11.3040`，`25523/2477 ≈ 10.3040`，`0.9115` | ✓ 逐项复算无误 |
| 10 个绑定器；第一分支不用 `hYes` | ✓（出处见 P2-1） |
| `has_verified_receipt` 不看 target 和极性，`FEILI` 回执也计入 | ✓ [`thermometer.py#L113-L118`](../../../mirror/thermometer/operational.py#L113-L118)、[`receipt_adapters.py#L418`](../../../mirror/verifiers/receipt_adapters/__init__.py#L418) |
| 缺省动作代价补 `0`；`bool("false")` 为真 | ✓ `thermometer.py#L317`、`#L360` |
| `adapt_bridge_ledger` 读顶层 `export_sha256`，而实际模式是嵌套的 `export.sha256` | ✓ `receipt_adapters.py#L226` 对照 `bridges_ledger.json#L8345-L8348` |
| MIR-RRI-2 v3：`22/3/9/16`，`p = 0.122078`；G1/G2/G3 门限 | ✓ `RESULTS.md#L11`、`PROTOCOL.md#L52-L54` |
| `GatedRuntime.gatedRuntimeDeadEnd` 存在；`NonVacResetsOn/RelSynced` 不在 `formal/` 中（仅为文档概念） | ✓ `GatedRuntime.lean#L59` |

---

## 五、红牌陷阱检视（DE-*）

| 红牌 | V4 现状 | 风险 |
|---|---|---|
| **DE-14 元过家家** | V4 自己宣布停止纸面扩写，这个方向正确。但 `docs/design/nature-of-wen/` 整个目录未跟踪，当天写了约 30 份文档（v1 → v4 只用了几个小时）；本轮又追加 6 份评审和 1 份 V5。每次外部纠偏都转译成新一轮局部修补，这正是 DE-14 的根因。 | **高。** 建议 V5 的篇幅**短于** V4，并且是最后一份蓝图。之后任何改动都必须由 `v0.1` 的运行结果触发。 |
| **DE-30 终极 / 100% 包装** | 标题和 §1.2 B 栏用了"收敛终定""无反例规格""零已知……反例"，已被 P0-1、P0-2 证伪。 | 中。改为"已知反例清单"。 |
| **DE-24 叠加层 vs 简单基线** | 实验 D 的大方向正确（必须赢过来源基线和轻量基线）。 | 中。设计缺陷见 P0-3。 |
| **AGENTS.md "过家家"** / **DE-10** | 实验 D 的 Φ 声明如果在事后由知情者编写，增量就来自标注者。 | **高**（P0-3 第 2 条）。 |
| **DE-09 / DE-31 自测全绿** | 实验 C 自己枚举、自己验证。 | 中。只把它当回归规格（P2-11）。 |
| **DE-33 并发失控 / 他人现场** | 实验 A 直接改动别的会话未提交的文件；雪蟹冻结锁已破。 | **高**（P1-2）。 |
| **DE-06 制动不可达空真** | V4 用无条件日落加 `suspendedByBrake` 正确收窄了这一项。 | 低。但"法定人数可达"仍是过度宣称（P1-6）。 |
| **DE-28 / DE-27《文》空壳** | V4 不涉及《文》表层，冻结了 27 桥迁移，正确。 | 低。 |

---

## 六、冻结 V5 前必须补的缺口（最小清单）

1. **改写五类表**：第 1 类改为非交替反向模拟加安全回推（P0-1）；第 2 类拆成 2a/2b（P0-2）；第 4 类诚实写出前提（P1-10）。
2. **`ReconciliationCut`**：加原子门和 CAS，独立授权人，`w_new.ancestry` 替换规则（P1-3）。
3. **治理三条**：制动 × 义务的归责或顺延（P1-4）；投票零成本或单独配额，以及 `ContestVote` 的消解条件（P1-5）；把"可达法定人数"如实改写为"活性由日落保底"（P1-6）。
4. **`Migrate`**：可判定规则（摘要不变、不得翻转 `discharged`），外加独立的义务修订通道（P1-7）。
5. **时钟**：规定"一拍一次持久转移"或"一拍一个事务"二者之一，并重写案例三的拍号；`FENCE` ⑤ 的 `deadline` 来源（P1-8）。
6. **Φ**：增加 `actualInD` 落地义务（P1-9）。
7. **实验 D 规格**：P0-3 列出的六项写成冻结前的预注册文本。
8. **工作单前置**：脏文件归属、雪蟹冻结锁的处置（恢复原文件或登记偏差）、`SerialStream.lean` 是否入主干及其 `Axioms.lean` 登记（P1-2）；`⑦` 移到 `v0.1b`（P1-1）。
9. **剪枝**：规则 1 降为预检（P1-11）；`seq` 与 `clock` 合并；`availability` 划给 `M2`（P2-8）；`STOP-2` 冻结度量口径（P2-10）。

以上都是**改写或补定义**，不需要新的范畴、状态维度或研究轮次。

---

## 七、就绪度总判决

- **V5 冻结：Conditional-Go。** 硬条件是第六节第 1–7 项写入 V5。其余 P2 可以随 V5 一并勘误，不阻塞冻结。
- **`v0.1a`（实验 A ①–⑥）：Go。** 前提是先完成第六节第 8 项的现场核对（归属与锁）。⑥ 与 ①② 对应的源码缺陷均已由本会话核实存在。**⑦ 不在 `v0.1a` 内。**
- **`v0.1b`（实验 B / C）：Conditional-Go。** B 须先冻结 `STOP-2` 口径；C 定位为回归规格。
- **`v0.1c`（实验 D）：No-Go，直到 P0-3 的预注册文本冻结**，并在开始采集任何样本之前完成。
- **对原问的回答：** V4 已经把理论主干推到了"再写下去不会更清楚"的地方，这一点我同意。剩下的不确定性，P0-1 和 P0-2 靠改写就能消除；Φ 是否真有增量（DE-24），只有实验 D 能回答。**纸面阶段应止于 V5。**

---

*审阅者：Claude Opus 5.5 (High)，Antigravity 托管（swarm 成员 `v4-review-claude`）。外部 `claude -p` 因账单问题不可用，本报告**不是** Claude Code CLI 的产出。审阅全程只读，未运行测试或构建；全量检验按 AGENTS.md 留到阶段末。*
