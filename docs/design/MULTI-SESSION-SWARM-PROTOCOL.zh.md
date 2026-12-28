# 多会话与多蜂群协作操作协议 · Multi-Session Swarm Protocol

> **规范来源与标签**：`[工程约束 / 经 Ren 2026-12-28 确认的操作协议]`
> 依 [`AGENTS.md`](../../AGENTS.md#shared-inquiry) §3，本协议属于**保护真实物理/共享状态不变量并附负测的工程约束**（基于 2026-12-28 实测崩溃模式与遥测），而非未经授权的普遍方向裁定；其中涉及**工作树清理与方向变更**的审批边界仍严格归 `Ren 裁定`（`DE-33` / `RL-10` `尺1`）。
>
> **配套可执行检查**：[`swarm_preflight.py`](../../formal/scripts/swarm_preflight.py)（只读资源红绿灯、SSOT 脏冲突与工作树分类审计）、[`check_monotonic_registries.py`](../../wen/scripts/check_monotonic_registries.py)（已接入 [`cutover_verify.py`](../../wen/scripts/cutover_verify.py) 的硬门禁 `monotonic_registry_modules`）。

---

## 1. 为什么「6–7 个无约束构建/写入蜂群」会直接失效

2026-12-28 对本机共享环境（Apple M2 Max，`12` 核 `8P+4E`，`32 GiB` RAM，`926 GiB` APFS 剩 `62 GiB`，同时承载 Bonfire `88` 活跃车道 / `8` 运行器）的实测与碰撞取证表明，**无约束并发（Topology A：`6–7` 个都能写代码、跑构建、改公共登记表的蜂群，约 `30–50` 个代理）在硬件、队列、Git/SSOT 与审阅带宽四条轴上同时击穿**：

| 维度 | 2026-12-28 实测 / 碰撞记录 | 失效机制 |
| :--- | :--- | :--- |
| **CPU 负载与槽位坍缩** | 1 分钟负载由 **`18.36 → 21.88 / 22.69`**（90 秒采样期间击穿 `DAO_LIGHT_LOAD_MAX=20`），任务期间进一步升至 **`26.82`**，16:48 采样达 **`36.02`**；[`in_slot.sh`](../../formal/scripts/in_slot.sh) 的 `2` 个轻槽被迫退回全机唯一共享重槽 `bonfire-collab test-run`，等待队列在 60 秒内从 **`3`（`24.8s`）跳至 `10`（`96.5s`）** | `60–120s`/任务在单一重槽排队，`6–10` 个回退任务即触发 `DAO_SLOT_WAIT=600s`（退出码 `2`）饥饿 |
| **内存压缩与 Swap** | 内存压缩器 **`12.47 → 13.46 GiB`**；swap 实测 **`92.2%`**（`13,222 / 14,336 MiB`）→ **`95.0%`**（`14,595.88 / 15,360.00 MiB`，整体处于 **`92–96%`** 区间）；单对 `lake`+`lean` 约 `~870 MB` RSS，单次 `git log -S` 峰值达 **`1.72 GiB`** | 再叠加 `+2–3` 并发重构建或 `2` 次 `git log -S` 即耗尽 swap，触发严重抖动与 jetsam |
| **`.git` 膨胀与 `.git/gc.log`** | `.git` 体积 **`4.8 GiB`**，松散对象 **`77,432`** 个（`2.45 GiB`，为 `gc.auto=6,700` 的 **`11.6×`**），`1,762` 个引用（含 `1,638` 个 `refs/salvage`），`gc.pruneexpire=never`，且存在活跃 `.git/gc.log`（`Dec 27 19:44:51`） | 高频并发提交（当日 `180` 次、峰值 `47`/时）与多工作树共享对象库放大对象积压；误跑 `git prune` 会不可恢复地抹除他方未挂载提交 |
| **重复造轮子（`#one-library` 失守）** | 当日无收编/退役地叠出 **`6` 个并行 `Nat` 竞速/储备模块（`14,007` LOC，`0` 退役）**：`ExponentialRaceOversight`、`ExponentialRaceRetaliation`、`CoupledMultiAgentRace`、`ReversibleAnarchyRegen`、`UnifiedSharedReserveDynamics`、`EndogenousSelfBoundary` | 跨会话孤立工作导致同类结构并行分叉，验证与审阅债务成倍累积 |
| **静默合并丢失（SSOT 失守）** | `OversightGameBoundaries` 在 `94f3328f63`（13:50:47）写入 [`dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json)；并行提交 `48a1394979`（14:37:36）未含它；合并提交 `cd200b0c26`（14:38:51，仅 **`75s`** 后）在保持 `total=397, len=397` 的假象下**静默丢弃**该条目，历经 `4` 次同步提交（`2.5` 小时）直至 `d61f37d6b0` 才恢复 | 多方同时改写公共清单且缺少单调集合检查，并发合并会静默吞掉已合入条目 |
| **公共文件震荡与审阅过载** | 约 **`19` 个共享文件单日被重写 `10–22×`**（`formal/INDEX.md` `22×`、`strict_module_receipts.json` `21×`、`FORMAL-CLOSURE-2026-12-27.zh.md` `18×`、`native_def_graph_audit.json` `16×`、`TCB-ASSUMPTIONS.zh.md` `16×`、`dynamics_catalog.json` `15×`、`THE-WHOLE-PICTURE.{,zh.}md` `14–15×`、`TESTS{,.zh}.md` `15×`、`LOOP-NOTES.md` `14×`、`KERNEL{,.zh}.md` `12–13×`、`README.md` `12×`、`Alignment.lean` `10×`）。当日总计 **`+154,907 / -2,660`**（净增 `435` 文件 / `0` 删除，达 [`collab_lighthouse.py`](../../mirror/guards/collab_lighthouse.py) 阈值 `15` 的 **`29.0×`**，`review_load_ratio = 61.96×`） | [`AsyncStrategicCompat.lean`](../../formal/Dao/Alignment/Theory/AsyncStrategicCompat.lean)（`1476a6c087`）曾在快审中「脚注看见、原标题放行」，直至 2026-12-28 两阶段冷读才查出全丢包死锁与静态 `Bool` 标志并降级 `L11` 为 `contested`（`333afde466`、`f2d14d7a30`） |

> **关键规则重审（[`AGENTS.md`](../../AGENTS.md#shared-inquiry) §3）**：[`DE-14`/`DE-18`/`DE-32`/`DE-33`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 与 [`RL-10`](../RED-LINES.zh.md) 中的**认识论与物理底线不可放松**（Ren 掌握方向权、禁删他人工作树、禁无图谱批量删除、跨会话止损广播、有界停止条件、两阶段冷读）；**可以安全放松的只有工程组织方式**——用「会话分型 + 单一整合者 + 自动单调检查」替代「人工礼让 19 个公共文件」。

---

## 2. 两种合规拓扑：Topology C（默认）与 Topology B（按型限流）

| 拓扑 | 会话与分工 | 并发构建上限 | 写入归属 | 适用场景与说明 |
| :--- | :--- | :--- | :--- | :--- |
| **A（禁止）：无约束** | `6–7` 个自由构建/写入蜂群 | 无上限 | 多方共写 SSOT | **明确禁用**——已证实直接触发上述 6 类故障 |
| **C（默认推荐）：分域蜂群 + 单一整合者** | **`2–3` 个按领域/角色切分的蜂群** + **`1` 个 `INTEGRATE` 会话** | 按资源红绿灯（最多 `2` 轻槽 / `1` 重槽 / `RED` 为 `0`） | 领域蜂群只写各自独占路径；SSOT 仅归 `INTEGRATE` | 跨会话盲区最少、重复劳动最低、最省 token（减少孤立蜂群间的重复探索） |
| **B（有条件可用）：6–7 个显式分型会话** | **`2–3` 个 `WRITE` 写入道** + **`2–3` 个 `READ` 只读研究/审计/审阅道** + **`1` 个 `INTEGRATE` 单一整合者** | 同上；`READ` 道恒为 `0` 构建 / `0` 提交 / `0` 新工作树 | `WRITE` 仅写各自独占 glob；SSOT 仅归 `INTEGRATE` | **仅在每个会话首条提示词显式标注类型**、并先给既有会话完成分型后才允许使用 |

**Topology B 的四条硬约束**：
1. **首行分型**：每个会话启动时必须声明为 `WRITE`、`READ` 或 `INTEGRATE`（新增前先为已运行的会话补标）。
2. **`READ` 道纪律**：`0` 构建、`0` 提交、`0` 新建工作树、`0` 并发 `git log -S` 风暴；只输出证据、反例、勘误与审阅意见（单进程仅占 ~`13–80 MB` RSS）。
3. **`WRITE` 道纪律（`≤2–3`）**：禁止直接修改第 3 节列出的 26 个 SSOT 文件；构建必须经 [`formal/lakew`](../../formal/lakew) / [`in_slot.sh`](../../formal/scripts/in_slot.sh)；新增任何文件前须完成 `#one-library` 查重并写明退役对象。
4. **`INTEGRATE` 道纪律（`1`）**：逐道 `git merge --ff-only` 串行合入；每批统一刷新一次回执与静态门禁（`monotonic_registry_modules` + [`cutover_verify.py`](../../wen/scripts/cutover_verify.py)）；严格执行两阶段冷读合入闸门。

> **跨代理通知效率**：同蜂群内优先使用精确 `@name` 唤醒（`mentions_only: true`），避免高频 `@all` 造成 `O(k · N)` 无效广播唤醒。

---

## 3. 单一整合者 SSOT 清单（26 个文件，与 `swarm_preflight.py` 1:1 对应）

下列 **26 个文件**为**单一整合者（`INTEGRATE`）独占写入范围**。任何 `WRITE` 或 `READ` 车道不得直接修改；若需变更，在交付消息中列出目标更新与证据锚点，由 `INTEGRATE` 串行落盘。该清单必须与 [`swarm_preflight.py`](../../formal/scripts/swarm_preflight.py) 中的 SSOT 集合保持 **1:1 精确一致**：

### Lean 聚合桶、契约与清单（9）
1. `formal/Dao/Core.lean`
2. `formal/Dao/Alignment.lean`
3. `formal/Dao/Analysis.lean`
4. `formal/Dao/Learning.lean`
5. `formal/Dao/Test/Axioms.lean`
6. `formal/Dao/Test/SpineChallengeContract.lean`
7. `formal/Dao/Test/ExtensionChallengeContract.lean`
8. `formal/Dao/Test/spine_comparator_manifest.json`
9. `formal/Dao/Test/extension_comparator_manifest.json`

### 形式索引与分层配置（2）
10. `formal/INDEX.md`
11. `formal/layers.toml`

### 《文》图谱与审计清单（2）
12. `wen/atlas/dynamics_catalog.json`
13. `wen/spec/native_def_graph_audit.json`

### 实证与回执总账（3）
14. `empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`
15. `empirical/TESTS.md`
16. `empirical/TESTS.zh.md`

### 核心导航与账本（10）
17. `docs/LOOP.md`
18. `docs/LOOP-NOTES.md`
19. `docs/THE-WHOLE-PICTURE.md`
20. `docs/THE-WHOLE-PICTURE.zh.md`
21. `docs/TCB-ASSUMPTIONS.zh.md`
22. `docs/KERNEL.md`
23. `docs/KERNEL.zh.md`
24. `docs/README.md`
25. `docs/design/README.md`
26. `docs/design/TCB-THREAT-MODEL.zh.md`

---

## 4. 四行准入单、`DE-18` 止损通报、两阶段冷读与单调硬门禁

### 4.1 四行准入单（[`AGENTS.md`](../../AGENTS.md#collaboration) §6）
新开或派发任何任务前，先写清以下 4 行：
1. **原问与 [`docs/LOOP.md`](../LOOP.md) 行**（如适用）及会话类型（`WRITE | READ | INTEGRATE`）与独占写入路径；
2. **已有证据与缺口类型**（`待推导 / 待观察 / 待取舍 / 已证定不了`）及 `#one-library` 查重结论（默认不新增重复的 `Alignment/Theory/*.lean`）；
3. **本轮分辨点与停止条件**；
4. **交付口径声明**：注明「零新文件 / 收窄 / 反例 / 无须新建均算完整交付」。

### 4.2 `DE-18` 跨会话止损通报
针对 `DE-18`（撤回结论 58 分钟后另一存活会话仍在同目录新增 3 个 `.lean`）的防重演机制：
- 一旦产生结论撤回、红牌触发或前提证伪，`INTEGRATE`/协调者必须立即向所有在途相关会话发送显式止损通报（标明被撤回模块/路径、依据 commit SHA 与禁止续写范围）；
- 收到止损通报的 `WRITE` 道须先停笔核对，不得在旧前提上继续叠层；
- 如已导致既有判断动摇，按 [`AGENTS.md`](../../AGENTS.md#shared-inquiry) §2 同步处理 `docs/LOOP.md` 对应格（先置 `contested` / `partial` / `open`）。

### 4.3 两阶段冷读合入闸门（「标题服从类型」）
所有实质形式结论与核心改判合入前，必须由**全新只读上下文**审阅者执行两阶段冷读：
- **Pass 1**：不看标题与注释，纯按 Lean 类型、定义与证明前提复述定理实际说了什么；
- **Pass 2**：对照标题摘要，构造笨基线或最小反例，检查是否出现「脚注写局限、标题照旧放行」（吸取 [`AsyncStrategicCompat`](../../formal/Dao/Alignment/Theory/AsyncStrategicCompat.lean) 与 [`FORMAL-CLOSURE-2026-12-27.zh.md`](shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md) 教训）。
- **硬阻断规则**：标题强于冷读即阻断合入，须改窄标题或修补证明，禁止以脚注放行。
- **审阅批规模**：保留 [`collab_lighthouse.py`](../../mirror/guards/collab_lighthouse.py) 的参考阈值（`≤15` 净新文件、`≤2,500` 实质新增行/合入批），并将机器生成的 JSON 回执与需冷读的实质宣称分开统计。

### 4.4 `monotonic_registry_modules` 硬门禁
为从根上阻断类似 `OversightGameBoundaries` 的静默丢失，新增结构性完整性检查脚本 [`wen/scripts/check_monotonic_registries.py`](../../wen/scripts/check_monotonic_registries.py)，并作为硬门禁 **`monotonic_registry_modules`** 接入 [`wen/scripts/cutover_verify.py`](../../wen/scripts/cutover_verify.py)：
- 校验 [`wen/atlas/dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json) 与 [`empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 在对比基线与当前树（或 `--diff-range`）时，**不得静默丢弃**任何仍在 `formal/Dao/` 下存活、未隔离且未登记在 [`history/archaeology/data/lean_retired.json`](../../history/archaeology/data/lean_retired.json) 中的 `.lean` 模块；
- 校验 `wen/atlas/dynamics_catalog.json` 中 `total_leaf_modules == len(modules)` 严格相等。
- 若因合法 `#one-library` 退役需要删减条目，须同时完成 `.lean` 移除或登记 `lean_retired.json`。

---

## 5. 资源红绿灯规则（`swarm_preflight.py`）与无远端构建说明

每次启动构建、派发 `WRITE` 车道或执行合并前，先运行只读预检：

```sh
python3 -B -O formal/scripts/swarm_preflight.py --json
# 若准备修改特定文件，附带冲突检测：
python3 -B -O formal/scripts/swarm_preflight.py --check-paths <path...> --json
```

判定使用**纯整数运算**（避免浮点阈值漂移）：

| 等级 | 精确判定条件（与 `swarm_preflight.py` 1:1 一致） | 允许动作 |
| :--- | :--- | :--- |
| **`RED`** | `load1m >= 24.00` **或** `swap > 90%`（即 `swap_used * 10 > swap_total * 9`） | **暂停启动新的本地构建（`lake` / `cargo`）与全仓重扫描（`git log -S`）**；仅允许 `READ` 研究/审阅、文档与轻量纯 Python 单测 |
| **`AMBER`** | 未达 `RED`，且（`load1m > 20.00` **或** `swap >= 85%`，即 `swap_used * 20 >= swap_total * 17`） | 此时 `lakew` 轻槽已回退至唯一共享重槽 `bonfire-collab`；**全仓最多 `1` 个并发构建**，严禁并发重扫描 |
| **`GREEN`** | `load1m <= 20.00` **且** `swap < 85%` | 允许最多 `2` 个显式非聚合叶模块轻槽构建（`DAO_LIGHT_SLOTS=2`），或 `1` 个共享重槽构建 |

- **遥测解析失败保护**：若 `uptime` 或 `sysctl vm.swapusage` 解析失败，`swarm_preflight.py` 必须显式标出 `unknown`，**不得静默判为 `GREEN`**。
- **重要边界——`theories/` 无远端构建卸载**：截至 2026-12-28，远端构建服务器 **`bonfire@178.63.76.237` 仅供 Bonfire 仓库使用**；本仓库（`theories/`）未配置远端构建卸载（无 `bonfire-run` 与 `land.server`）。因此本机 `load` 与 `swap` 红绿灯是硬物理约束，不能靠「以为会卸载到服务器」绕过。
- **扫描限流**：`git log -S` 等大内存历史扫描单次峰值可达 `1.72 GiB`，全机并发上限 `≤1`，`RED` 期间禁用。

---

## 6. `.git/gc.log` 与工作树安全维护 SOP

### 6.1 绝对禁令（[`AGENTS.md`](../../AGENTS.md#collaboration) §5）
- **严禁执行 `git prune`、`git gc --prune` 或 `git clean`**（所有工作树共享同一对象库，清理会永久毁坏其他会话尚未挂到分支上的提交或未提交草稿）。
- 维持 `gc.pruneexpire=never`，在所有在途会话确认前不得因 `.git/gc.log` 告警而擅自触发激进 GC。

### 6.2 只读工作树审计（`--worktree-audit`）
使用严格只读命令盘点全部链接工作树及其与 SSOT 的脏文件重叠：

```sh
python3 -B -O formal/scripts/swarm_preflight.py --worktree-audit --json
```

审计分类定义（**永不自动删除、修剪或修改任何工作树**）：
- `main_checkout`：主检出目录；
- `merged_clean_candidate`：工作区干净，且 `HEAD` 已是 `main` 祖先的**候选**待审清理项；
- `unmerged_clean_preserve`：工作区干净，但 `HEAD` 尚非 `main` 祖先——**保留**；
- `active_dirty_preserve`：存在未提交/未跟踪改动或状态不可读——**保留**。

### 6.3 清理工作树的逐项审批步骤
1. 由 `INTEGRATE`/维护者输出完整审计清单（路径、分支、分类、未推送/忽略状态）。
2. 对任何**非本人创建或归属不明**的同伴工作树，**必须经 Ren 逐项书面确认**后方可移除。
3. 执行移除前，逐树运行 `git status --short --ignored`，确认无别处不存在的文件；任何不可再生但暂不合入的状态先保存到 `refs/salvage/...`。
4. 仅使用不带强制参数的安全命令：`git worktree remove <path>`（**禁用 `--force`**）与 `git branch -d <branch>`（**禁用 `-D`**）。
5. 仅在确认活跃工作树收敛、旧 `.lock` 与临时对象（如 `tmp_obj_*`）经 Ren 核对后，方可在安静窗口内处理 `.git/gc.log` 并做保留不可达对象的安全 repack。

---

## 7. 关联规则与参考文档

- [`AGENTS.md`](../../AGENTS.md#collaboration)（§3 规范来源三级制、§5 对象库安全、§6 同 `main` 协作）
- [`docs/RED-LINES.zh.md`](../RED-LINES.zh.md)（`RL-03` 止损、`RL-10` 并发预算与单一写权）
- [`history/archaeology/ledgers/dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`DE-14`、`DE-18`、`DE-32`、`DE-33`）
- [`formal/lakew`](../../formal/lakew) · [`formal/scripts/in_slot.sh`](../../formal/scripts/in_slot.sh) · [`formal/scripts/swarm_preflight.py`](../../formal/scripts/swarm_preflight.py)
- [`wen/scripts/check_monotonic_registries.py`](../../wen/scripts/check_monotonic_registries.py) · [`wen/scripts/cutover_verify.py`](../../wen/scripts/cutover_verify.py)
- [`mirror/guards/collab_lighthouse.py`](../../mirror/guards/collab_lighthouse.py)
- [`docs/design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md`](shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md) · [`docs/design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md`](OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md)
