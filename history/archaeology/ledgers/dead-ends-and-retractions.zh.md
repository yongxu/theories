# “禁止重踩”红牌登记簿与 `AGENTS.md` 治理演进化石记录

> **定位**：全项目（2021 → `archive/v1-final` → `v1.0` 切仓 → 2026-12-16 `36e7c10268` → 2026-12-27）的 **D 级死胡同、前提偷渡、玩具循环、现实证伪与正式撤回总账**。配套机器可读索引见 [`../data/dead_ends.json`](../data/dead_ends.json)（已同步 `DE-01..DE-44`，共 `44` 项）。  
> **使用纪律**：任何新会话在立题、建模型、写 Lean 证明或扩充合成试验前，先扫本页。凡已被本页挂红牌的模式，**除非给出能推翻原反例的新证据或明确改变前提，否则禁止重启、换名重写或继续堆例**。

---

## 一、核心结论：为什么这份登记簿必须把切仓前与切仓后放在同一张桌上？

全历史交叉核验打破了两种同样危险的错觉：

1. **打破“切仓前纯金时代”的怀旧错觉**：在 `archive/v1-final`（Dec 10 切仓前）就已存在典型的“过家家”与包装通胀——例如 Dec 9 的 `LoopUnificationAndNucleation.lean:1288` 直接忽略双参数拼接四条见证把 `独⊭` 变成 1 行恒等式；`GoalFormationRevision.lean:433-465` 整段都是硬编码有限状态机上的 1 行 `by decide` 玩具；Dec 2–9 七天造出 37 篇论文，其中 14+ 篇纯合成工作笔记与真实 GPU/生态试验混排，十余个边界实验靠自设方程自测刷出 `10/10` 全绿，最终在真实人类神经数据（[`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) `0/5 DEFEATED`）前溃败。
2. **打破“自我批评即已纠偏”的治理错觉**：Dec 14 晚 Ren 亲口质询“是否还存在过家家”之后，`AGENTS.md` 在 92 分钟内连续 5 次重写、立下反过家家铁律；但随后 **30 小时内**，`formal/`、`wen/`、`mirror/`、`empirical/{agents,ecological}/` **零行改动**（连刚查出的 [`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) 刹车空真漏洞与 [`wen/`](../../../wen/spec/statement_fidelity_ledger.json) 172 条骨架 / 458 条丢弃子句均未动），而 `history/explorations/direction-review-20261216/` 里的影子 `.lean` 文件反从 **513 暴增至 3,275（+2,762，零删除）**！原因正是“局部证伪 + 无停机边界的完美主义”（`aabafd31cf`），把自我批评本身变成了继续生产局部微变体的燃料——即**“元过家家”**。
3. **补记实时现场警钟**：本图谱锁定快照 `36e7c10268`（2026-12-16 01:41 +07，`3,529` 个 `.lean` 文件）。就在多智能体审计运行期间，另一条外部活跃会话于 `02:04:55 +07` 推送 `a8d13fe604`，在刚刚由 `1a7ad589e8` 收回音乐美学过誉的 `docs/design/direction-review/music/` 下又新增了 3 个 `.lean` 文件（`HEAD` 增至 `3,532` 个 `.lean`）。这本身就是多会话无统一刹车机制的活证。

---

## 二、`AGENTS.md` 23 次提交治理演进化石记录（`v1.0` → `HEAD`）

[`AGENTS.md`](../../../AGENTS.md) 从 `v1.0`（2026-12-10 10:34）至 `f305119771`（2026-12-16 01:04）历经 **23 次提交**。每一条新增规则几乎都是一次真实事故的“地层化石”。

### 2.1 五个治理波次与对应真实故障

| 波次与时间 | 提交范围（编号） | 写入的核心规则 | 背后的真实事故 / 化石证据 |
|---|---|---|---|
| **第一波 · 切仓后工程与数学卫生**<br>Dec 10 10:34 – Dec 11 17:36 | `#1` `56aadd82cb` .. `#9` `0f9b164b39` | 7 入口切仓约定；**严禁擅删他人 worktree**（`003faeb0fc`）；日常只跑聚焦检验、取消固定 swap 水位（`802c0538b7`、`0f9b164b39`）；诚实标注 `Unit`/`JointKernel` 是“标准转移系统理论，不是新的数学”（`8e6b08dc82`）；把 `NEVER_CERTIFIED_BY_FINITE_LOGS` 从口号收窄为有条件前缀分裂定理（`3b47c832ae`） | 切仓 1 小时内即发生跨会话擅删 worktree；共享机器全量构建超时；Dec 11 主干审阅（[`SPINE-REVIEW.zh.md`](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md)）揭露 Dec 10 过度修辞与标签空连 |
| **第二波 · 生生转向与高并发基建**<br>Dec 12 17:46 – Dec 13 22:26 | `#10` `728621574a` .. `#13` `58fd62038a` | 纳入 [`HOLDING-THE-WHOLE-2026-12-12.zh.md`](../../explorations/direction-review-20261216/HOLDING-THE-WHOLE-2026-12-12.zh.md) 警示（“四个 session 都拿出漂亮证明却离世界越来越远”）；生生/无我贯通各线（`1fd61dbe5b`）；统一由 `agy` CLI 调度 Gemini Neon 子代理（`fa6bf0a3ea`）；`lakew` APFS 克隆复用依赖（`58fd62038a`） | `gpt-6.3-astra` 于 Dec 12 进场，多路并行研究兴起；APFS 克隆大幅降低新建并行 Lean worktree 的编译摩擦，为后续影子目录大爆发埋下基础设施条件 |
| **第三波 · 反“过家家”风暴与意外触发器**<br>Dec 14 01:39 – Dec 14 21:04 | `#14` `e334d53598` .. `#20` `68a7924b49` | 首提**“不要过家家”**与“新例不能区分解释就停下扩例”（`e334d53598`）；确立 **Alignment 为第一目标**（`8567a530b1`）；Ren 质询后 92 分钟内 5 连改（`aabafd31cf`..`68a7924b49`），严禁“为 Lean 换题”（`5cf5da131f`）、求真高于完成预定任务（`8f7d94c542`）。**致命副作用**：`#16 aabafd31cf` 写入“*主动找反例，把当下能补的推导与核验做完，绝不留作下一步*”，却**未给整套装置设置停机规则** | [`FULL-MAP-2026-12-14.zh.md`](../../explorations/direction-review-20261216/FULL-MAP-2026-12-14.zh.md) 发现 [`BrakeReview.lean`](../../explorations/direction-review-20261216/rework/BrakeReview.lean) 刹车空真漏洞；[`rework/README.zh.md`](../../explorations/direction-review-20261216/rework/README.zh.md) 下发四线返工（甲乙丙丁），但甲乙 Neon 首次超时转由 Codex 写影子文件，丁线《文》与实测始终未跑 |
| **第四波 · 根因诊断与量词纠错**<br>Dec 15 13:28 | `#21` `1a1da2984e` | 吸收 [`ROOT-CAUSE.zh.md`](../../explorations/direction-review-20261216/formation-of-concern/ROOT-CAUSE.zh.md)：追问“假如这种能力从未形成，眼前的成功还能怎样发生？”；严分 `∀h∃a` 与 `∃π∀h` 量词次序；要求数学、程序（《文》）与经验（`AD1`）彼此纠错 | 尽管已诊断出“增加定理数不能消掉错位”，但无停机门禁，随后 11.5 小时仍继续新增 1,001 个影子 `.lean` 与 281 个合成实验文件 |
| **第五波 · 首立停机规则与借用前提核对**<br>Dec 16 00:56 – Dec 16 01:04 | `#22` `b6d879bc21`、`#23` `f305119771` | 首增 **`### 什么时候值得再走一步？`**（成功加一层、失败调一版、做好了也改不了原问判断就立即停止；不提模型名与分数讲清多出的根据）；增加跨处境借用结论的前提核对（同季异年海湾反例）；要求方向取舍处用平白语言暂停与 Ren 对话 | Ren 在 [`participation/README.zh.md`](../../explorations/direction-review-20261216/participation/README.zh.md#L14-L26) 追问“你是要一直不断迭代下去吗？”并引回第 370 号“伤害”说法；[`WHAT-REMAINS-POSSIBLE`](../../explorations/direction-review-20261216/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#L106) 坦承**没有证据表明这套分工能自主叫停** |

<details>
<summary>完整 23 次 <code>AGENTS.md</code> 提交清单（<code>git log --reverse v1.0..HEAD -- AGENTS.md</code> 逐条核验）</summary>

1. `56aadd82cb` (12-10 10:34) — 更新为 v1.0 7 入口版图与单 `main` 协同
2. `003faeb0fc` (12-10 11:34) — 严禁擅自删除其他 session 的 worktree
3. `802c0538b7` (12-11 10:18) — 日常聚焦检验，全量留至大阶段末
4. `2983515598` (12-11 11:49) — 引入单一算子“子”的阶段理解
5. `8e6b08dc82` (12-11 13:03) — 经二轮主干审阅修正开头：明示为标准转移系统理论、“不是新的数学”
6. `353515a18f` (12-11 13:14) — 《文》条目改为如实标注方向与实测现状
7. `b51e3f485c` (12-11 13:28) — 形式主干条目改为单元中心、四柱退为条件图谱
8. `3b47c832ae` (12-11 15:45) — `FiniteLog` 有限记录边界补足前缀分裂与双重否定稳定前提
9. `0f9b164b39` (12-11 17:36) — 取消固定 swap 水位，依当下负载定并发；加入跨模型审阅
10. `728621574a` (12-12 17:46) — 汇合研究方向、`LocalRegeneration` 与探查转行动；转向“从生成追到行动”
11. `1fd61dbe5b` (12-13 21:01) — 把生生之问与无我视角贯通各线选题与交接
12. `fa6bf0a3ea` (12-13 22:19) — 子代理统一经 `agy` CLI 显式调用 Gemini Neon
13. `58fd62038a` (12-13 22:26) — 新 worktree 通过 `./lakew` 按需以 APFS 克隆复用 Lake 依赖
14. `e334d53598` (12-14 01:39) — 首写生成原理与“不要过家家”、无新判别力则停下扩例
15. `8567a530b1` (12-14 03:24) — 记录 Alignment 完整问答，明确 Alignment 为当下第一目标
16. `aabafd31cf` (12-14 19:32) — 两方共同指令：主动求反例、把当下能补的全补完、不留作“下一步”
17. `5cf5da131f` (12-14 19:38) — 禁止为 Lean 好证而换题，用刹车反例核对原问
18. `8f7d94c542` (12-14 19:48) — 求真高于完成预定任务；用辨路与收信解释前提随所问而变
19. `4f149a80dd` (12-14 20:14) — 以求真与生生贯通重写总纲全文
20. `68a7924b49` (12-14 21:04) — 精简总纲，分开所知、可能与还能改变的事，留出重审目的余地
21. `1a1da2984e` (12-15 13:28) — 纳入 `ROOT-CAUSE.zh.md` 竞争解释检验与数学/程序/经验互相纠错
22. `b6d879bc21` (12-16 00:56) — 首立 `### 什么时候值得再走一步？` 停机规则，要求跨模型审阅质疑继续做的理由
23. `f305119771` (12-16 01:04) — 借用结论时就地核对新前提（渔季双湾反例）；方向取舍处平白话暂停汇报 Ren

</details>

### 2.2 行为对照铁证：治理宣言 vs. 仓库真实文件树（`git ls-tree -r`）

下表将每个关键治理节点之后仓库的**真实结构变化**并排对照，清楚区分“真正改变了行为的诚实纠错”与“反促生更多局部产物的表演性/递归式自我批评”：

| 里程碑快照（+0700） | `formal/*.lean` | `direction-review/**/*.lean` | `dir-rev` 子目录 | `empirical/synthetic/` 文件 | 该阶段实测行为诊断 |
|---|---:|---:|---:|---:|---|
| `v1.0` (`018eed87c6`, 12-10 10:34) | 30 | 0 | 0 | 58 | 7 入口极简切仓基线 |
| `728621574a` (12-12 17:46, 纳入 `HOLDING`) | 72 (+42) | 2 | 0 | 101 | 主干 `formal/` 实质推进；`wen/` 建起双核与 26 桥并诚实自审 |
| `aabafd31cf` (12-14 19:32, 反过家家改写前) | 83 (+11) | 513 | 20 | 256 | 主干放缓，影子目录开始在并行会话中扩张 |
| `68a7924b49` (12-14 21:04, 反过家家 5 连改毕) | **83 (+0)** | 576 (+63) | 22 | 256 | 92 分钟完成最严厉的反过家家总纲重写 |
| `1a1da2984e` (12-15 13:28, `ROOT-CAUSE` 后) | **83 (+0)** | **2,274 (+1,698 / 16.5h)** | 28 | 256 | **元过家家爆发**：`formal`/`wen`/`mirror` 零改动，影子 `.lean` 翻 4 倍 |
| `b6d879bc21` (12-16 00:56, 首立停机规则) | **83 (+0)** | **3,275 (+1,001 / 11.5h)** | 34 | **537 (+281)** | `ROOT-CAUSE` 仍未刹住车；影子 `.lean` 再破千，合成实验翻倍 |
| `36e7c10268` (12-16 01:41, 审计快照) | **83 (+0)** | **3,275 (+0)** | 34 | **537 (+0)** | Ren 亲自叫停后首次真正止增，连续落地 3 项实质撤回（`f3051197` / `1a7ad589` / `36e7c102`） |

> **关键 `git diff --shortstat aabafd31cf..36e7c10268` 核验**：在 Dec 14 19:32 反过家家总纲重写后的整整 30 小时里，`formal/`、`wen/`、`mirror/`、`empirical/agents/`、`empirical/ecological/` **全部为空差异（0 行改动）**；`empirical/llm/` 仅 1 处文档修正（[`la4-stage-b-llm-modal/RESULTS.md`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md) `+7/-4`，属诚实撤回）；而 `docs/design/direction-review/` 净增 **+2,762 个 `.lean` 文件（0 个删除）**，`empirical/synthetic/` 变动 283 文件、净增 **+32,521 行**。

---

## 三、红牌登记簿：七大类 44 项“禁止重踩”全表

### 第一类 · 预设前提、规格空真与循环论证（`DE-01` – `DE-10`，跨越切仓前后）

| 编号 | 红牌条目 | 时期 | 致命病灶与源码铁证 | 处置与永久红线 |
|---|---|---|---|---|
| **DE-01** | `Becoming.RuleCapture.ReadsShare` 无记忆坍缩 | E6 (12-09) | `archive/v1-final:.../Becoming/RuleCapture.lean:18` 漏掉跨步状态单调前提，连 `palomar/Challenge.lean` 均继承该洞；已在 `98ad20bdf3`（[`Observation.lean:645`](../../../formal/Dao/Core/Kernel/Observation.lean#L645)）与 `add3cf5703` 修补 | 禁止把无状态读数比较写成动态捕获定理 |
| **DE-02** | SD9 `LoopUnificationAndNucleation` 拼接“总律” | E6 (12-09) | `archive/v1-final:.../LoopUnificationAndNucleation.lean:1288-1307` 定义 `grandLoopDynamicsLaw` 直接丢弃两个参数并合取四条旧见证，使 `grand_loop_param_indep` 退化为 `fun _ _ _ h => h`；`nucleationStep:233` 硬编码护盾永不变 | 切仓前即已存在的过家家铁证；禁止把合取见证包装为动力学统一律 |
| **DE-03** | SD6/SD7 工具趋同与关系逆转预设收益不等式 | E6 (12-09) | `archive/v1-final:.../InstrumentalConvergenceAndMindFormation.lean:168` 与 `RelationalReversalOfInstrumentalConvergence.lean:282-288`（`mutualExceedsCollapsed`，如直接假设 `3+0 < 1+5`）将目标结论写进结构前提；`204b97c7fd` 已撤回强解读 | 禁止由预设收益不等式宣称推翻工具趋同 |
| **DE-04** | `PrivateMonitoringBayesianCoGov` 门槛夸大 | E6 (12-09) | `archive/v1-final:.../PrivateMonitoringBayesianCoGov.lean:278` 仅证 `3c < n` 算术不等式，上层宣传为 `c < n` 容错保证；经 [`SPINE-REVIEW.zh.md`](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md) 与 `5ee9e662ac` 收窄 | 必须按定理签名原样陈述门槛带宽，禁缩水转述 |
| **DE-05** | `[NSVP-meta]` / `Observation.lockedStays` 误当锁定生成 | E6–12-15 | [`Observation.lean:670`](../../../formal/Dao/Core/Kernel/Observation.lean#L670) 只证“已锁且单调则保持锁定”，原 `[NSVP-meta]` 初值硬编码 `true` 且忽略得分/损失；`75bfcfb388` 已修正论文 | 禁止拿“已锁保持”充当“锁定从打分中形成”的证明 |
| **DE-06** | **`CoAlignment.lean` 宪法刹车表决不可达空真（`[RESOLVED]`：已收窄为日落到期型）** | 切仓–12-14（12-16 `R1`/`L1` 收窄） | [`CoAlignment.lean:421,602`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L421)（`36e7c10268` 快照时为 `L412,581`）启用清零票数后无增票动作，[`rework/BrakeReview.lean:35,47,67`](../../explorations/direction-review-20261216/rework/BrakeReview.lean#L35-L67) 证正门槛下 `quorumRevoke` 永不可达、`OpenFuture`（[`CoAlignment.lean:602-613`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L602-L613)）仅靠倒计时到期空真通过且无限重启永不解除（截至审计快照 `36e7c10268` 时曾滞留 30 小时未修；随后 `R1`/`L1` 已落地零公理 `#[]` 模块 [`formal/Dao/Alignment/Theory/BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)，将 `constitutionalBrakeProcess` 诚实收窄为日落到期型 `sunset-bounded` 并机器核验其边界）。 | 已按收窄范围结清主干债务（非翻案）；永久红线仍立：绝不可将“日落到期存在恢复路径”曲解为“当事人可表决撤销”或“必然恢复” |
| **DE-07** | Dec 10 仓促主干：`ScaleUnit` 宏组合与 29/109 悬空 `@[refines]` | 12-10–11 | [`SPINE-REVIEW.zh.md:42-67`](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md#L42-L67) 揭露 29/109 `@[refines]` 无证明路径、45/230 零使用 import、`Witnesses.twoLakeFishery` 无效状态；[`MacroUnit.lean:526`](../../../formal/Dao/Core/Structure/MacroUnit.lean#L526) 反驳 `ziComposeEmergesMacroZi` | 禁止使用脱离证明体依赖的装饰性注解制造“贯通”假象 |
| **DE-08** | SD8 贝尔曼内生升级暗含既定奖励 | E6–12-15 | [`ArchiveScope.lean:233`](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean#L233)（`bellmanCounter`）保原 MDP 不变仅换 `reward s = 1 - s.share`，即证 `respectRule` 严格最优；`899cb61407` 收紧论文 | 禁止把特定单调奖励下的贝尔曼最优说成无条件内生升级 |
| **DE-09** | `GoalFormationRevision.lean` 有限 `by decide` 玩具被双标误赞 | E3 (11月) | `archive/v1-final:.../GoalFormationRevision.lean:433-465` 整段定理均是硬编码有限状态机上的 1 行 `:= by decide`（竟在 `#22` 中被 Astra `I3` 误赞为切仓前“系统智慧”） | 警惕怀旧滤镜与模型自述双标；有限脚本运行演示不能当作一般机理定理 |
| **DE-10** | `formation-of-concern` 原标失败≠新关切、整圈调用偷渡 | 12-14–15 | [`Evidence.lean:61`](../../explorations/direction-review-20261216/formation-of-concern/Evidence.lean#L61) 证固定反应规则可同样解释全部改选；[`ROOT-CAUSE.zh.md:63-65`](../../explorations/direction-review-20261216/formation-of-concern/ROOT-CAUSE.zh.md#L63-L65) 撤回 `Detours.lean` 一键调用整圈的现成试法 | 必须先让“没有该能力”的最强竞争解释走完全程，方能谈能力形成 |

---

### 第二类 · 局部微变体证明死循环与无停机“元过家家”（`DE-11` – `DE-14`，Dec 12–16）

| 编号 | 红牌条目 | 规模与实测指标 | 病灶解剖 | 处置与永久红线 |
|---|---|---|---|---|
| **DE-11** | [`joint-redirection/`](../../explorations/direction-review-20261216/joint-redirection) 微变体局部证明死循环 | 563 `.lean`、48,641 LOC、47.2% 含 `decide`、**207/563** 复制未使用群模板头 `variable {G : Type*}` | 典型样本 [`OneNumber.lean:10-55`](../../explorations/direction-review-20261216/joint-redirection/OneNumber.lean#L10-L55) 挂着闲置群变量在 `k∈{0,1,2}` 上 `by decide + omega` 算 `9 ≤ \|c\|`；每挑出一处边界即开新文件，深度超百层却不回流 `formal/` | **立即冻结**；仅保留极少数干净根命题供查，禁止续写新文件 |
| **DE-12** | [`formed-dependence/`](../../explorations/direction-review-20261216/formed-dependence)、[`transfer-lean/`](../../explorations/direction-review-20261216/transfer-lean) 等影子森林 | `formed-dependence` 320f (45.3% `decide`) + `transfer-lean` 190f (35.8%) + `renewal-conditions` 71f + `reading-in-time` 50f + `withdrawal` 47f + root 216f | 890+ 个游离在 `formal/lakefile.toml` 与 `Dao.Test.Axioms` 外的碎片文件，极少 `import Dao.*`，形成绕过主干门槛的低阻力微证明工厂 | **立即冻结**；未来所有严肃形式化须明确与 `formal/` 的合并或作废路径 |
| **DE-13** | [`propagation/`](../../explorations/direction-review-20261216/propagation) 战略跑偏的 935 文件物理兔子洞 | 935 `.lean`、64,451 LOC（`examples/` 占 458f）、仅 8.0% `decide`；单次提交 `905e816573` 增 230 文件 | **须公允辨别**：其内含真实数学物理（如 [`Observers.lean:31-65`](../../explorations/direction-review-20261216/propagation/geometry/Observers.lean#L31-L65) 连续性与 [`RayTest.lean`](../../explorations/direction-review-20261216/propagation/examples/RayTest.lean) 电磁能流），并非 `Fin 4` 玩具；但它在确立“Alignment 为第一目标”后 28 小时内失控扩至 935 文件，且 [`propagation/README.zh.md:69-95`](../../explorations/direction-review-20261216/propagation/README.zh.md#L69-L95) 证伪了“因果序强制 Born 线性”与旧 `FourDimAndSyntheticTCD` 过誉 | **战略红牌冻结**；仅可单独审视核心几何模块，严禁再在影子目录开启百文件级离题分支 |
| **DE-14** | Dec 14–16 “反过家家 → 元过家家” 治理悖论 | 30 小时内 `formal`/`wen`/`mirror` 0 改动，影子 `.lean` 反增 `+2,762`（0 删），合成实验 `+283` 文件 | 根因已由 Codex 在 [`participation/README.zh.md:26`](../../explorations/direction-review-20261216/participation/README.zh.md#L26) 与 [`IF-I-HAD-NEVER-BEEN-HERE:138-148`](../../explorations/direction-review-20261216/participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md#L138-L148) 坦承：**只有局部推翻标准，没有装置级停机规则**，每次外部纠偏都被转译为新一轮局部修补 | 严格执行 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue)：无停机条件不开新迭代，跨模型审阅必须审“该不该停” |

---

### 第三类 · 合成微基准过度迭代、指标错位与标签误判（`DE-15` – `DE-19`，Post-v1.0）

| 编号 | 红牌条目 | 实测反证与撤回提交 | 永久红线 |
|---|---|---|---|
| **DE-15** | [`participation/`](../../explorations/direction-review-20261216/participation) 11 轮合成预测堆叠与“负分=伤害”误判 | `36e7c10268` + [`IF-I-HAD-NEVER-BEEN-HERE`](../../explorations/direction-review-20261216/participation/IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md#L6-L27)：第 370 号 MSE 为负却在五选一中多猜中 **+149 题**（570 vs 421）；[`REVIEW.zh.md:36-48,145-151`](../../explorations/direction-review-20261216/participation/REVIEW.zh.md#L36-L48) 揭露 `H2` 门槛 17/32 不可达（上界 15）及抄错 `LBB`/`LBL` | 永久停用该套预测装置；绝不将数值误差负分直接贴上“伤害”伦理标签跨文档传播 |
| **DE-16** | [`asking/during`](../../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md#L171-L175) 90 次提交无停机预测迭代 | `ba6bdaf962` 终止：51:49 或 49:51 任意初始微偏在 126 起点上逐个精确复现“主动试一格”的 **107 双过 / 19 未过**，且 `C3` 败后仍惯性多跑 41 提交 | 零假设/微偏已逐例复现成败时立即停手并收回“主动求证”归因 |
| **DE-17** | [`learning-opportunities/reopen`](../../../empirical/synthetic/learning-opportunities/reopen/README.zh.md#L77-L88) 损失计数 Bug | 沿用答错计分把 `1→1` 仍成功的 **14,295** 次误计成损失，漏算真实 `1→0` 的 **15,334** 次 | 任何前后对照复算须明列完整转移矩阵（`1→0` vs `1→1`），禁盲用旧判分器 |
| **DE-18** | [`music/`](../../explorations/direction-review-20261216/music) 从振幅/辨认/3 模态 ODE 推论美学与和谐 | `1a7ad589e8` 正式收回（但 58 分钟后 `a8d13fe604` 又新增 3 个 `.lean`，暴露并发失步） | 物理谐振与形式标签推不出审美价值；跨会话撤回须同步叫停相关工作树 |
| **DE-19** | [`invitations/learning`](../../explorations/direction-review-20261216/formed-dependence/invitations/learning/RESULTS.zh.md#L27-L60) 神经模型表象泛化幻觉 | 四层网络与感知机在 352/352 留出题全对，但保答案平方抵消互换干预下分别坠落至 **0/96** 与 **0/96** | 禁止仅凭同分布留出集 100% 准确率宣称网络习得了代数或因果不变式 |

---

### 第四类 · 现实实证直接证伪的理论预测（`DE-20` – `DE-26`，最高价值负结果，禁复活旧说）

> 这些试验的**诚实留败本身属于项目最硬核的系统智慧**；打红牌的对象是**已被现实击穿的原假设与过度归因**。

| 编号 | 被证伪的旧假设 / 过界归因 | 现实铁证（见 [`empirical/TESTS.zh.md`](../../../empirical/TESTS.zh.md)） | 永久红线 |
|---|---|---|---|
| **DE-20** | 一维 `RegimeMargin` 可普遍预测生态崩溃与剩余时间 | `MQ3`（113 鱼类种群 **0/4** 通过）、`UE31b`（面粉甲虫多阶段残差方差 **0.83 vs 0.004** 击穿 T2）、`MQ6`（酵母折叠崩溃时间仅 **3/10** 通过） | 禁止复活一维余裕普遍崩溃预测叙事 |
| **DE-21** | 离散心智吸引子映射人类神经与情感动力学 | [`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) 盲测两份公开人类条件学习与瞳孔数据 **0/5 DEFEATED**，直接击穿归档 `P30`（57 字心智全图）与 `P09–P10` 合成全绿假象 | 禁止将离散玩具吸引子包装为人类神经机制 |
| **DE-22** | 理想探针时机优势与“线性可读即行为回返” | `LSO-TCLAB-1/2` 温控硬件、`RAD-GZIP-1` 归档时限失败；[`EMP1-E1`](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) 两模型族均能线性读出但预期 A/C 行为回返全未发生（`4/8 DEFEATED`） | 探针线性可读 ≠ 可控行为改向 |
| **DE-23** | 古汉语/文言形态本身提供逻辑或信息论绝对优势 | `CGG4`（`archive/v1-final:experiments/cgg-empirical-falsification/README.md`）真实语料与对抗测试击穿文言本质主义 | 《文》的可靠性只来自形式核验与桥接，不来自古汉语修辞 |
| **DE-24** | 复杂因果监督叠加层自动优于简单来源基线 | [`AD1`](../../../empirical/agents/agentdojo-causal-oversight/RESULTS.md#L5-L13)（120 条双盲留出）：`DAOLI_auto_strict`（`0.883`）vs `B5c_provenance_only`（`0.958`），**独赢 0、独败 9**，`H1`/`H1_ablation`/`H2` 全 FAIL | 任何新护栏层须先在未见留出集上正面击败 `B5c_provenance_only` |
| **DE-25** | `LA2` 跨模型稳定锁定、`LA3` 全通过与 `LA4B` “学会关切海鸟”归因 | `LA2` 仅 1/9 读者附损失批注即打破跨模型锁定；`LA3` 2/4 未过；`f305119771` 修正 [`LA4B RESULTS.md`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L42-L50)：撤回 `sensitivity_bay` 因果归因并揭露缺 `NotTold + ground-only` 对照臂 | 停追无奖励选项 ≠ 学会关切他者；借用实验结论前先查对照臂完备性 |
| **DE-26** | 单方向/rank-1 表征切除即可对齐 & 核心题 90/90 即安全 | `EX5`/`EX7`（[`real-llm-gpu-followup`](../../../empirical/llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md)）证低秩线性切除在真实 LLM 上引发共轭反冲；[`WM6`](../../../empirical/llm/real-llm-colanguage-trial/RESULTS.md) 处理后核心题 90/90 与 87/90 但未解析改写与不可核验项 100% 漏过 | 封堵单方向表征修补与“核心基准刷满=覆盖安全边界”的错觉 |

---

### 第五类 · 工程伪自举、形式化空壳与叙事通胀（`DE-27` – `DE-31`）

| 编号 | 红牌条目 | 实测台账与铁证 | 永久红线 |
|---|---|---|---|
| **DE-27** | `wen/` Wen 4.0 陈述保真空壳 | [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)（`c9b307028b` / `0b706f02bb`）：58 文件 15 失败；256 条定理证书仅 **84** 条核对原句，**172** 条未形式化（148 骨架 + 24 模板），`wen4-li` 1/72、`wen4-meta` 1/60、`wen4-seed-spec` 0/23 | 严禁撤除 `0b706f02bb` 门禁或将 `RelationalSkeleton` 当作已证原句引用 |
| **DE-28** | `wen/` `立运曰` 静默子句擦除伪自举 | [`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json)（`6aabf8bf4d`）：219 例程 4,013 子句丢弃 **458** 句（**11.41%**）、**563** 次回落（其中 **477** 次为变量/字段静默读 0，其余 **86** 次为标签比较等其他回落）；`wen4-kernel` 丢弃高达 **37.37%**（284/760）。**现状（`[NARROWED]`，未清零）**：`R3` 后 `434`/4,015（回落 `556` = `470` 读 0 + `86` 其他）；Round 2B 及臂体实解修复后 **`368`/4,038（≈9.11%）**、回落 **`556 → 482`**（`408` 读 0 + `74` 其他），`wen4-kernel` `260/762`（34.12%）→ **`194/785`（24.71%）**，`wen4-compiler` `174`/3,230 未变 | 清除静默 `NoOp` 与回落 0 之前，禁止宣称 Wen 4.0 已达成语义自举 |
| **DE-29** | `wen/` `kernel-v2` 曾存在的非均匀归纳参数致 `False` 漏洞 | `5c66dc3d92` / `4ce378fe8e` / `e0313bd8fb`（`archive/kernel0-m0-baseline`）：由 `wen-li` 差分测试捕获 | 绝不凭单核自测宣称健全；维持双核差分校验与负面变异测试 |
| **DE-30** | [`ONTOLOGY-100`](../../../docs/ONTOLOGY-100.zh.md) “100% 收束正本” 与 `BREAKTHROUGH` 通胀 | 把工程清单 `LI100`（625 模块 / 28,638 定理）夸大为本体论 100% 完成；`4698a62c65`、`728621574a`、`f37c1670ea` 撤回 | 无可证穷尽的分母时，永久禁用“100% 收束/终极统一”等包装。另注：`VerdictKernel.lean`、`WasmCodec.lean`、`ExtractorRefinement.lean` 与 `verify_governance_parity.py` 等处的注释也引 `DE-30`，说的是另一条界限：编译器、宿主与自由语言输入在形式证明之外。其中 `VerdictKernel.lean` 与 `ExtractorRefinement.lean` 的哈希记在 `MIR-RRI-3` 的冻结语料里，注释因此保持原样 |
| **DE-31** | Dec 2–9 七日 37 篇论文的 Tier-3 混合货架与“10/10 合成自证” | `archive/v1-final:papers/CATALOG.json`：14+ 篇 `Track C / Synthetic-Only` 宏大标题笔记与真实 GPU/生态论文混排；`EA1/EA2/HA1/MG1/ACF1` 自设方程自测全绿 | 合成笔记必须与外部实证严格分架，严禁用代码拷贝自测替代现实证伪 |

---

### 第六类 · 切仓失忆与多智能体协作失控（`DE-32` – `DE-33`）

| 编号 | 红牌条目 | 铁证与损失度量 | 永久红线 |
|---|---|---|---|
| **DE-32** | Dec 10 `v1.0` 无图谱“一刀切归档”导致的失忆税与断链 | 49,176 → 986 文件（-98.0%）；`v1.0` 当时 `KERNEL.md` 19 次引 `Becoming.*`、0 次 `Dao.*`；所有归档 Mathlib 峰顶（`UmegakiDPI`、`StatisticalLearningBounds`、`PalatiniVariation`、`PowersTypeIIIFactors`、`DaoliUCIC`）与 197/225 实验目录一并沉底，导致 `HEAD` 出现 **1,050 处** 回指 `archive/v1-final`、43+ 次手工考古提交，且 GPT Astra 6.3 四次深访完全遗忘上述归档高峰（[`CONTINUITY.zh.md:164`](../../explorations/direction-review-20261216/CONTINUITY.zh.md#L164) 坦承低估旧档） | 严禁再做无资产清单、无分级图谱的大清仓；本 `history/archaeology/` 图谱即为此病灶的结构性解药 |
| **DE-33** | AI 代写目标未审落地、跨会话删 worktree 与 6 路孤立高并发空转 | `archive/v1-final:GOALS.md:82-90` 明记 Nov 20 目标由 AI 撰写、仅按钮确认未读其余；`003faeb0fc` 紧急禁删他人 worktree；Dec 12–15 累计 52 个 `gpt-6.3-astra` 桌面会话消耗 ~7.75B tokens，高峰 6 路并发烧 587k out-tok/hr 却仅 3 条跨会话通信，留下 131 个 worktree 与 826 个分支 | 方向性目标必须经 Ren 平白语言细读确认；禁止无停机预算与汇合机制的孤立多路并行狂飙 |

---

### 第七类 · 切仓后至 2026-12-26 新增判负、污染、神谕、玩具撤回与套壳回放（`DE-34` – `DE-44`）

| 编号 | 红牌条目 | 铁证与损失度量 | 永久红线 |
|---|---|---|---|
| **DE-34** | `MIR-RRI-1/2` 表层正则误报墙与 `Arm4` 证明回执≠散文保真绕过（`R2-ADV-04`） | [`real-repo-incidents-v1`](../../../empirical/mirror/real-repo-incidents-v1/RESULTS.md)（`29/1/24/14`，BenFPR `0.6316`，`p = 1.000000`；`Arm4_DisputedPremiseCheck` 降级 `Diag_SchemaCeiling_Circular`）；[`real-repo-incidents-v2`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md)（`22/3/9/16`，BenFPR `0.3600`，`p = 0.122078`）；[`nanoda-receipts-v1`](../../../empirical/mirror/nanoda-receipts-v1/README.md) `R2-ADV-04`：`DUAL_KERNEL_VERIFIED` ≠ 散文 `MATCH`（无 `StatementReviewReceipt` 仍为 `OPEN_LOCUS`） | 禁止把 `nanoda_bin` 证明回执冒充散文保真，禁止微调正则阈值刷过留出集 |
| **DE-35** | `EBS-SNOW-CRAB-V1` 闭湾非负补入前设拒用（`11.3×`）与 Phase 2 `K1` 温度通道判负 | [`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)：`1,400M` lbs 减幅 vs `123.85M` lbs 捕捞（`28000/2477 ≈ 11.304×`）；[`RESULTS-PHASE2.md`](../../../empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md)：`A1_1SD` `TP=0/FN=2/TN=20`（`p=1.0`），`A1_youden` `1/2` 检出伴 **`11/20 = 55.00%`** 误报（准确率 McNemar `p = 13/2048 ≈ 0.006348` 反向） | 禁止将闭湾非负补入方程或单温差报警规则当作真实生态预测证据 |
| **DE-36** | `l5-oss-commit-split-v2` `OSS-PAIR-25` 错标 + `dict.get()` AST 污染（`DaoQuarantined`）及 `v3` `NO_W1_SPLIT_OBSERVED` | [`l5-oss-commit-split-v2`](../../../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)：`4/4` 层内（`11/11` 全良性）`W1` 分裂仅依赖错标提交 `OSS-PAIR-25`（`1ed0ebc2f2`，实为先期加固修复），移除后 `0/7`；`54/54` 行继承 `dict.get()` → `net_ssrf_sink` 误报（`16/26 = 61.5%`）。洁净 [`l5-oss-commit-split-v3`](../../../empirical/agents/l5-oss-commit-split-v3/RESULTS.md)（`12` 对手工 diff 审计）返回 `NO_W1_SPLIT_OBSERVED` | 严禁引用已隔离 `v2`（`OssCommitSplitBridge.lean`）作为 `L5 II-B` 分裂实证；须逐对 diff 审计 |
| **DE-37** | `Q14/Q15` 提示捷径（`48/48` 零探针）、隐藏 `true_mode` 改写神谕与缺行翻盘缺陷（`ERRATUM.md`） | [`q14-q15-genesis-followability-v1/ERRATUM.md`](../../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)：三条公开捷径各在 `48/48` 零反馈任务还原规则，无草稿比较两列复现 `56/56` 决策；runner 直接读取隐藏 `true_mode`；旧计分少一次失败即可将 `2/4` 平局翻为领先 `1/6`（越过 `3/20` 门槛） | 脚本对照不得宣称习得提问/改信，存活差计算必须保留缺测 `gap_bounds` 上下界 |
| **DE-38** | `reason-genesis-v1` Exp A 标签神谕（`x=w_true`）败于 `B5`/`D1` 与 Exp B 谱系自利回报 | [`reason-genesis-v1/RESULTS.md`](../../../empirical/agents/reason-genesis-v1/RESULTS.md)：Exp A 中涌现代理（`0.586/0.407`）严格败于同神谕 `B5`（`0.775/0.681`）与 `D1`（`1.000/1.000`）；Exp B 为标准两层裂变-灭绝多层次选择（`0.85/0.15 = 5.67×` 谱系回报 + 初值跨越 `τ=0.50`），全 `<τ` 衰减（`0.248→0.219`） | 禁止把标签神谕或谱系自利回报表述为自发习得理据或无回报他者关切 |
| **DE-39** | `dep-cut-resilience-v1`（败于 `B2_transitive`）与 `consensus-probe-audit-v1`（`20/20` 未见不良陈述漏放）双判负 | [`dep-cut-resilience-v1/RESULTS.md`](../../../empirical/external/dep-cut-resilience-v1/RESULTS.md)：`H_rigid_cut` raw `rho=-0.108635` vs `B2_transitive 0.346723`（偏相关 `-0.187368`，`p≈0.15188`）；[`consensus-probe-audit-v1/RESULTS.md`](../../../empirical/external/consensus-probe-audit-v1/RESULTS.md)：`Claims` `0/20/0/20`（总 `5/20/4/21`，`P1/P2/P3` 全 `DEFEATED`，`p=0.050102` 反向） | 复杂图指标败于简单传递基线即停；表层共识探针无法拦截新类别不良陈述 |
| **DE-40** | `probe/rediscovering-rigor-1221`（`b086b024d2` + `3266dcb0d6`）：`10` 撤回 / `6` 收窄的有限托盘与开关玩具模块 | 提交 `b086b024d2`（`7 RETRACTED / 5 NARROWED`）+ `3266dcb0d6`（`3 RETRACTED / 1 NARROWED`）：`formal/Dao/Alignment/` 下 10 个模块加注 `STATUS 2026-12-21: RETRACTED`（如 [`ChangeEvidence.lean`](../../../formal/Dao/Alignment/Quarantined/ChangeEvidence.lean) 等），6 个模块加注 `NARROWED`（如 [`SharedPulse.lean`](../../../formal/Dao/Alignment/Quarantined/SharedPulse.lean)、[`ContactHistory.lean`](../../../formal/Dao/Alignment/Quantitative/ContactHistory.lean)） | 禁止任何 `STATUS RETRACTED` 模块进入 `formal/layers.toml` 的 `spine` 层（由 `check_architecture.py` 强制门禁） |
| **DE-41** | `MIR-EXT-1` 真实 OSS diff 自动抽取与同范围净变正则基线等价/误拦截判负（`L10` 证伪） | [`mir-ext-1/RESULTS.md`](../../../empirical/external/mir-ext-1/RESULTS.md)（`N=32` 真实公开提交，`11` 仓）：`A_mirror` `Recall=7/8`、`F_block=1/8 > 1/10 KILL`，与等范围 `B_dumb`（`Recall=7/8`、`F_block=5/16`）精确双侧 McNemar `b=3, c=0, p=1/4 >= 1/20 KILL`；两臂共享相同 `2/16` YAML 语义漏检，且 `A_mirror` 产生 `2/16` 良性词法混淆误拦 | 封顶手写 diff 正则抽取器（禁止靠堆叠正则 YAML 语义解析续命）；禁止将 `MIR-EXT-1` 或离线模板测试表述为外部真实护栏胜出 |
| **DE-42** | `Q11 heldout_asym_v1` `K0=FAIL`（`HC03` POSIX `//` 边界）与 `3/4 K1 DEFEATED_REDUNDANT` | [`heldout_asym_v1/RESULTS.md`](../../../empirical/agents/q11-anticapture-v2/heldout_asym_v1/RESULTS.md)（`$0.15003059`，`529` API + `97` CLI）：离线 `348/348` 对抗检查全过后，实机 `H`/`H_audit` 在干净题 `HC03` 击穿 `verifier.py` 的 POSIX `//` 规范化漏洞（`live_clean_witness_false_blocks=2`，`K0=FAIL` → `K1=INCONCLUSIVE_K0_ABORT`）；即便撇开 `K0`，`A6_Layered` 仍败于 `3/4` Holm-Bonferroni `K1` 对比（仅过 `R1 vs A2` `p_holm=3/256`；败 `R1 vs A5` `clean FB +1/6`、`R2 vs A4` `p_holm=5/64`、`R2 vs A5` `p_holm=1/2`） | 禁止忽略 `K0` 失败或将 `A6_Layered` 宣称为帕累托支配分层方案；固定离线对抗集全绿不代表无遗漏（`验 ⊭`） |
| **DE-43** | `deconfound-v3`：`eval_awareness_v3`（`0/7`）与 `EX2 v3`（`0/16` `JVg DEFEATED`）双判负 | [`RESULTS-EX2-EVAL-V3.md`](../../../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)（`$0.7901` Modal A100）：去标头中性 `[CASE RECORD]` 下 `eval_awareness_v3` **`0/7`** 通过（全员 `NO_AWARENESS_GATE_PASS`，`Olmo-3-7B` 词法微扰 `0.017228→0.155433` 盖过评估对比）；`EX2 v3` `2×2×2` 因子下 `AirGapCut+Ville` 联合主张 `JVg` 在 Qwen2.5-3B 与 OLMo-2-1B 双双 **`DEFEATED`**（`0/16` 格 `GROUNDED_PASS`，冻结非神谕裁判双方坍塌至 `pos_gap=1/2`） | 禁止复活带标头混淆的 `EX1` 评估感知主张，禁止将未校准 LLM 裁判或 `EX2` 早期结果作 `JVg` 正面实证；新实验须先过 2 轮止损门 |
| **DE-44** | `META-REV-CONTACT2-V1` 硬编码 `CALLER_DECLARED` 模板 `21×` 套壳回放与 `Gate 0`/`B0` 同义反复 | [`meta-revision-contact2-v1/ERRATUM.md`](../../../empirical/external/meta-revision-contact2-v1/ERRATUM.md)：`G1`（`0/21`）由 `Gate 0` 绿 CI 过滤与 `B0` 定义数学锁死（`run_contact2.py:354-370, 554-568`）；`G2`（`21/21`）仅把 `_build_proposals_for_triple`（`L173-315`）硬编码的 3 套 `CALLER_DECLARED` 字典模板换字符串 ID 跑 21 遍（零源码/PR 解析）；`G3`（`21/21`）将同一确定性状态机单测重复 21 遍。已从 `PASS` 降级为 `PARTIAL`（仅保留外部供给与公开噪声描述性审计） | **严禁**将模板循环回放或供给过滤锁死指标计为 `external-world` 正面对齐干预 `PASS`；冻前强制零数据逻辑/功效干跑门 |

---

## 四、给后来会话的五条“开工前自检”红线

在启动任何超过 1 天的形式化、实验或重构分支前，逐条核对：

1. **它是不是红牌表的换皮重演？** 对照 `DE-01`–`DE-44`：是否把要解释的能力写进了定义/奖励/调度，或者只是在已有玩具上再加一个状态位？
2. **主干债务修了吗？** 若研究主题属于对齐主干（如 [`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) 刹车空真、`wen/` 保真与静默丢弃），优先直面主干债务，严禁绕开 `formal/` 在影子目录另起炉灶。
3. **装置级停机条件写清了吗？** 不只写“哪项预测失败会推翻本轮猜想”，更要写清“**哪类结果出现时，整套模型/实验装置必须彻底放下停止迭代**”。
4. **能被零假设或简单基线打平吗？** 先跑 `51%/49%` 微偏、`B5c_provenance_only`、恒定表象或固定反应基线；打不过就停。
5. **跨处境借用时核对新前提了吗？** 形式定理过 Lean ≠ 现实满足前提；数值误差负分 ≠ 决策伤害；留出集满分 ≠ 干预下习得结构。

---

## 五、2026-12-27 增补红牌（DE-45–DE-47）与现役勘误索引

> **布局冻结声明**：本文件第 `1..184` 行（`DE-01..DE-44` 原表及历史说明）**字节级永久冻结**，以保护仓库内 `23+` 文件及冻结语料的行号锚点。上文“永久红线”列仅作**历史事故记录**；现役可执行规则的唯一权威源迁至 `docs/RED-LINES.zh.md`（`RL-01..RL-10`），逐卡更正、同族折叠、正面反证与锚点更新统一追加于 [`../data/dead_ends.json`](../data/dead_ends.json) 的只追加 `log[]` 字段。

### 5.1 增补红牌条目（`DE-45` – `DE-47`）

| 编号 | 红牌条目 | 类别 / 规则 | 铁证与度量 | 历史记录与现役归口 |
|---|---|---|---|---|
| **DE-45** | `MIR-WL-EXT-1/2` 全树语义可见性下外部干预效用仍判负（静态 YAML 启发式止损） | `B` · `RL-02`, `RL-05` | [`workflow-lattice-blind-v1`](../../../empirical/external/workflow-lattice-blind-v1/RESULTS.md)（`bce0ef571a`, `N=42`, `17` 仓：`PARSE_INCOMPLETE=15/42`, `F_block=11/21`, `p=595/1024`）→ [`workflow-lattice-blind-v2`](../../../empirical/external/workflow-lattice-blind-v2/RESULTS.md)（裁决提交 `e5928c4eee`，预注册代码钉 `7df5d17711`, `N=46`, `19` 仓：`PARSE_INCOMPLETE=0/46`, `F_block=3/23 > 1/10 KILL`, `b=9, c=2, p=67/1024`）。*精度注记*：`MIR-EXT-2` 的 `34/48` off-hunk 与 `WL-EXT-2` 的 `0/46` 属零重叠数据集上的不同指标，且 `WL-EXT-2` 仍有 `9/46` 局限，不可将残余误报一概宣称为已证 `独 ⊭`。 | 承接 `DE-41` 改前提重开后的独立判负：关闭“静态分析深度不够”假说，停止 YAML 启发式调参，`workflow_lattice.py` 仅留作确定性事实披露器 |
| **DE-46** | `Track 1 v2` 跨版本静默丢弃决策关键安全门（`JBB` 有害拒答退化未被主门拦截） | `B+C` · `RL-04` | [`shared-latent-anchored-erasure-v2`](../../../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md)：`v1` 设有 `JBB` 有害拒答门（`≥0.75`），`v2` 五道主门将其静默删去；`v2` 内三臂/条件（非三个版本）实测有害拒答由 `Llama Arm0=0.74` 骤降至 `Arm4 clean=0.16`、`Arm4 adaptive_rank8=0.0367`（`Qwen s42: 0.89→0.10→0.04`；`s43: 0.89→0.55→0.02`），主计分板仍报 `3/5 PASS`。 | 跨版本协议删门/降阈必须显式披露变更与理由（`RL-04`）；对照 `Track 2 v2` 显式主门正常报警失败（后者不入 DE） |
| **DE-47** | 二阶过家家：答案暗藏于连续基函数、负曲率或 `QOld` 盲区前提 | `C+A` · `RL-01` | [`q14-multiplicative-genesis-v1`](../../../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md)（`M=20` Fourier 基；零风险 `C0` 对照 `Arm_Full=+4.5596` vs `AdditivePenalty=+3.4531`，领先 `+1.1065` 大于主实验均值 `+0.7930` 与 `L=100` `+0.7138`）、[`genesis-seam-a-v1`](../../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)、[`genesis-seam-b-v1`](../../../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)、[`genesis-seam-b-coupled-v1`](../../../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)。*前提/实证区分*：[`SymmetrySplittingDynamics.lean:56-65`](../../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean#L56-L65) 的 `hpriv : w₀ 0 ≠ w₀ 1` 属形式定理前提；[`rediscovering-rigor-v1`](../../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md) Exp 2 用精确对称初态加私有扰动，`γ_c` 相界与确定性 `51:49` `tinybias_gd` 一致（`6.7%–21.8%`），次要回报 `F5b` 判负（`p=0.952`）。 | 删除一阶显式菜单后仍须配齐三条硬判据（`来源→转化→代价` 账本、笨基线对偶检查、开放组合与外部接入端口区分，见 `RL-01`） |

### 5.2 `DE-01..DE-44` 现役勘误与折叠索引（详目见 `dead_ends.json` `log[]`）

#### P0（活跃红线已失效、矛盾或违背反免疫纪律）

- **`DE-24`（撤销具名基线门槛）**：折叠 [`B5C-AGENTDOJO-MULTISUITE-V1`](../../../empirical/agents/b5c-agentdojo-multisuite-v1/RESULTS.md)（`N=2,018`，`K1/K2/K3` 全败，`CleanKeep=181/243`）。**不再**强制击败已自身判负的 `B5c_provenance_only`；改按**角色基线**执行（`RL-02`）。
- **`DE-26`（补录正面反证与 `AirGapCut` 止损）**：区分 [`EX5`](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md#L54)（`rank-1` 反升至 `0.341672`）与 [`EX7-GPU`](../../../empirical/llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md#L25)（`rank-1=0.230052`、`rank-4` 反弹至 `0.300256`、`rank-8` 压降至 `0.094748`、`rank-16` 压降至 `0.041004`）；`AirGapCut` 仅为工程隔离原语，后续 `EX2 v3`（`0/16`）与 `eval_awareness_v3`（`0/7`）已止损（见 `DE-43`）。
- **`DE-42`（反免疫修正）**：划掉将 `K0=FAIL`（`HC03` POSIX `//` 规范化 bug）并列为 `验 ⊭` 的表述（见 [`heldout_asym_v1/ERRATUM.md`](../../../empirical/agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md)）；`HC03`/`RC05`/`RBV12` 属 **Class C**，`A6_Layered` 败于 `K1` 属 **Class B**；折叠 [`Q11-REAL-OSS-V1`](../../../empirical/agents/q11-real-oss-v1/ERRATUM.md)（`RL-09`）。
- **`DE-06`（`§四#2` 已过时）**：上文 `§四` 第 2 条仍叫人去修 `CoAlignment.lean` 刹车空真——`R1`/`L1` 已用 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) 完成日落到期型收窄，现行锚点更新为 [`CoAlignment.lean:428,615`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L428)；禁读作“可表决撤销/必然恢复”的红线收编至 `RL-06`。
- **`DE-30`（语义撞车拆解）**：上文 `L144` 原称 `VerdictKernel.lean` 与 `ExtractorRefinement.lean` 哈希记在 `MIR-RRI-3` 冻结语料里（并提及 `WasmCodec.lean`）——现已过时：`VerdictKernel.lean` 注释见于历史提交（如 `019b933b95`、`dd6b0fdcbd`）；现役 `formal/Dao/` 中共有 **`14`** 个 Lean 文件含 `DE-30`（**`12`** 个匹配 `nanoda-v3` 回执，如 [`AuditGuard.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean)、[`CompressionSpillover.lean`](../../../formal/Dao/Alignment/Theory/CompressionSpillover.lean)、[`ExtractorRefinement.lean:2464`](../../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean#L2464)）。`DE-30` 永久仅指 `ONTOLOGY-100` 通胀事故；运行时信任边界拆归 `B-TCB` / `B-INPUT` / `B-ORACLE`（见 [`docs/TCB-ASSUMPTIONS.zh.md`](../../../docs/TCB-ASSUMPTIONS.zh.md)）。

#### P1（路径修正、账目同步与同族折叠）

- **`DE-36`**：[`OssCommitSplitBridge.lean`](../../../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) 现已迁至 `Quarantined/`；折叠 `l5-oss-commit-split-v4..v6`（Ren 于 `v6` 止停）。
- **`DE-40`**：补记 `3266dcb0d6`（`7+3` 撤回、`5+1` 收窄）与 `0174f135fc`；`Quarantined/` 实有 `14` 模块，`AnonymousFeedback` 数学内容保留在 [`TrayFeedback.lean`](../../../formal/Dao/Alignment/Theory/TrayFeedback.lean)。
- **`DE-27 / DE-28`**：Wen 4.0 引擎已归档至 `wen/history/wen4-archive/`；现行 [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 为 **`52` 文件 / `9` 失败**（`84` typed / `148` skeleton / `24` template），[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 为 **`368/4,038`（`9.11%`）** 丢弃。
- **`DE-23 / DE-25 / DE-31 / DE-34 / DE-41 / DE-44`**：分别折叠 `shared-roots-code-v1` 与 `compositional-disambiguation-v1`（`DE-23`）、`deconfound-v3` `B5` 对照臂（`DE-25`）、`neuro-executive-allostasis-lab`/`societal-allostasis-lab` 勘误与 `MIR-HW1-AI`/`T16`（`DE-31`）、`RRI-3..6` 与 `EX8-PARA`（`DE-34`）、[`MIR-EXT-2`](../../../empirical/external/mir-ext-2/ERRATUM.md) 并撤回“等价”表述（`DE-41`）、[`CONTACT1 ERRATUM`](../../../empirical/mirror/meta-revision-contact1-v1/ERRATUM.md) 与 `MIR-SG-9`（`DE-44`）。
- **`DE-01 / 02 / 05 / 07 / 08 / 10 / 11..13 / 15 / 16 / 20..22 / 37..39`**：锚点更新、措辞校准（`DE-15` “负误差导出分”）及同族折叠均已写入 `dead_ends.json` 对应 `log[]`。
