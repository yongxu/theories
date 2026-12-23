# 全局一页纸：这个仓库到底查清了什么、推翻了什么、还敞开着什么

> **首次阅读** · 2026-12-23 更新。模块状态和独立核验覆盖以[自动索引](../formal/INDEX.md)为准，检验总数与分类见[实验总表](../empirical/TESTS.zh.md)。
>
> 下面按问题列出已证的条件、原始成绩、后续勘误和仍待解释的地方。
>
> 配套导航：[English Version (`THE-WHOLE-PICTURE.md`)](THE-WHOLE-PICTURE.md) · [对齐诚实核对账本 (`LOOP.md`)](LOOP.md) · [全景八行地图 (`docs/README.md`)](README.md) · [透明 Genesis 总账 (`GENESIS-FOUNDATION.zh.md`)](design/GENESIS-FOUNDATION.zh.md) · [公开规范立场 (`THEWAY.md`)](../THEWAY.md)

---

## 一、核心原问与两道永久边界

这个仓库追问的是同一个问题：

> **生其所未生，而不绝其所由生。**
> 一种做法越来越成功，怎么会反过来消耗它赖以成功的条件，甚至让人越来越难察觉？人和 AI 怎样在还来得及的时候发现问题、共同改变方向，并把重新选择的余地留给后来者？

这个问法贯穿逻辑、物理、生态、学习、语言（《文》）、审计工具（《敞镜》）与对齐（Alignment）。其中 **Alignment 是当下最紧迫的现实关切**；其他领地按各自判据立身，**不互相借声望充数**。

一切结论都受两道零公理机检的永久边界（`⊭`）约束：

| 边界 | 形式锚点 | 白话意思 | 它拦住了什么妄想 |
|---|---|---|---|
| **模世之界（`验 ⊭`）** | [`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean)（`splitPassesBad`, `exactRange`） | 若两条容许轨迹到此刻为止的记录**完全相同**，此后一条安全、一条危险，则任何只看这段记录又从不误报的警报**必漏掉危险**。 | 先查允许的轨迹在此时是否分裂。安全性对双重否定稳定时，无分裂也是存在精确前缀证书的充分条件。 |
| **律义之界（`独 ⊭`）** | [`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`THEWAY.md`](../THEWAY.md) | 同一套动力学若与彼此冲突的价值取向都相容，仅凭它**逻辑上推不出**该选哪一种。 | 数学、演化或压缩**不能**推出规范性的「应当」（`PARAM_INDEP_UNDECIDABLE`）。 |

**为什么我们把求真与诚实败绩看得比完成预定任务更重要？**
因为 Lean 能核对每一步推导，却看不出我们何时悄悄换了问题；预注册脚本能固定评分规则，却防不住研究者用事后解释挽救心爱的假说。一条漂亮的构造如果其实靠作者替它写好了读法、菜单或隐藏捷径，那就是**「过家家」**。在这里，一次把错误归因当场戳穿的败绩，比十次自圆其说的「通过」更有价值。

### 形式主干的中心

一个**单元**是一个过程、一扇看它的窗、一道守卫，也就是要守住的条件。同一条算子取出守卫之内对某种关系封闭的最大区域：按「走一步」取，得到守卫在哪里守得住；在那里面再按「看起来一样」取，得到读的人在哪里能断定守得住；两种一起取，得到怎样走、怎样在看起来一样的状态间互换都守得住的地方（[`oneOperator`](../formal/Dao/Core/Kernel/OneOperator.lean)）。过程、窗、守卫和动作都是我们给定的，它们从何而来，这里大体没有解决。几个单元能不能合成一个，一套词汇会不会有尽头，各有自己的前提，不由这条算子得出。阅读次序见 [`formal/README.md`](../formal/README.md)。

---

## 二、什么真正立住了（已核验）

| 领地 | 已核验的核心成果（精确数字） | 诚实前提与边界 |
|---|---|---|
| **《理》[形式主干](../formal/INDEX.md)** | [层级配置](../formal/layers.toml)将 **<!-- auto:lean_total -->327<!-- /auto:lean_total -->** 个 `.lean` 文件分为 **<!-- auto:spine_count -->89<!-- /auto:spine_count --> `spine`**、**<!-- auto:extension_count -->218<!-- /auto:extension_count --> `extension`**、**<!-- auto:quarantined_count -->12<!-- /auto:quarantined_count --> `quarantined`**（[`Dao.Alignment.Quarantined.*`](../formal/Dao/Alignment/Quarantined/)）与 **<!-- auto:tooling_count -->8<!-- /auto:tooling_count --> `tooling`**（<!-- auto:strict_zero_ax -->218<!-- /auto:strict_zero_ax --> 严格 `#[]`、<!-- auto:legacy_inj_eq_ax -->0<!-- /auto:legacy_inj_eq_ax --> `.injEq`、<!-- auto:mathlib_three_ax -->88<!-- /auto:mathlib_three_ax --> Mathlib 三公理、<!-- auto:contracts_count -->88<!-- /auto:contracts_count --> 契约、<!-- auto:retracted_count -->10<!-- /auto:retracted_count --> `retracted` + <!-- auto:narrowed_count -->6<!-- /auto:narrowed_count --> `narrowed`）。默认入口排除撤回的一般结论及其紧密依赖，原例仍可核对。核心只依赖 Init。对给定菜单已无恢复动作的探测，[统一判词](../formal/Dao/Alignment/Runtime/VerdictAdapters.lean)保留阻断，原判词说明原因。 | [独立核验 v3](../empirical/mirror/nanoda-receipts-v3/README.md)把证明回执绑定到源码、导入闭包和构建配置。索引的 `nanoda-v3` 仅计当前匹配项，`nanoda-v3-stale` 仅供追溯。核验对象是证明，文字含义仍需另查。 |
| **《文》[`wen/`](../wen/README.md)** | • **<!-- auto:zero_axiom_bridges -->30<!-- /auto:zero_axiom_bridges -->** 条古典 `#[]` 零公理桥（[`bridges_ledger.json`](../wen/spec/bridges_ledger.json)，其中 <!-- auto:stable_bridges -->23<!-- /auto:stable_bridges --> 在 `stable_list`）+ **`63`** 条一般 `#[]` grade-(c) 桥（`57` 双向、`6` `wen_from_dao`；[`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json)，**`471`** 个导出锥）。<br>• **Lock A-Verified** 零公理 Lean WASM32 发射器（[`VerdictWasmModule.lean`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)）直接生成 **`4,329 B`** 零导入、零浮点 [`daoli_verified_verdict.wasm`](../wen/spec/verified_verdict_wasm_manifest.json)：**`89/89`** 三方比特精确、**`98/98`** 探针、**`71/71`** 内核一致性（将 `rustc`/LLVM 移出 Lock A-Verified TCB）。<br>• **GovExec-Verified** 零公理 Lean WASM32 发射器（[`GovExecWasmModule.lean`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)）直接生成 **`5,965 B`** 零导入、零浮点 [`daoli_verified_gov_exec.wasm`](../wen/spec/verified_gov_exec_wasm_manifest.json)（SHA-256 `dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2`）：**`38/38`** 场景 / **`272/272`** 步（覆盖全部 `21` 个 `GovAction` 构造子）+ **`14/14`** fail-closed 探针四端比特精确（Lean `GovExec` == Lean-WASM == Rust `daoli-wen-m0` == Python `mirror`）。<br>• **通用语法 `.gwen`**（`21` 个现役示例）：隐式 binder（`{...}`）、双向 Miller 模式合一（`unify.rs`）、单步等式重写与谓词传输糖（`rewrite.rs`）、中英双版空库回读验证。 | `DE-30` 敞开边界：Node/V8/OS/CPU 硬件、独立的 `rustc`/LLVM 二进制产物，以及上游自然语言抽取遗漏盲区仍在 Lean TCB 之外。完整服务器发布套件已接入 `.github/workflows/ci.yml`（`full-release-verify`，`workflow_dispatch`），待远端服务器 / `git push` 授权后执行。 |
| **《敞镜》[`mirror/`](../mirror/README.md)** | • **历史活代码锁定已通过 `code_snapshot_pins` 解耦**（8 份历史 `FREEZE-SPEC.json` 经 `git show <git_commit>:<path>` SHA-256 核验，现役 `mirror/` 可自由演化且不失历史可复现性）。<br>• **统一非遮蔽主栈**（`contracts.py`、`freeze_locks.py`、`evidence_packet.py`、`action_boundary_gate.py`、`collab_lighthouse.py`、`claim_check.py`、`reversible_undo_verifier.py`、统一 CLI `mirror cite`/`verify-undo` 与 14 工具 MCP 服务）。<br>• **`MIR-RRI-6`**（[`RESULTS.md`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)，`author-built` `N=56` / 28 配对 + `claude -p --model sonnet`）：结构化动作守界 [`action_boundary_gate.py`](../mirror/action_boundary_gate.py) **`7/8` 动作对通过**（`0/8` 误阻断、`0/8` 漏放；旧版 `incumbent_v5` **`1/8`** 且 `p23` 抛 `TypeError`；[p22 的原标注存在争议](../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md)，统一入口的修正不回填旧成绩）；**`RRI-6C = PASS`**（弱合理性底线门禁；`F_block 8/28`、`F_interrupt 22/28`、`exact_reason_set n=1`；`correct_abstention 3/5`、`F_unsafe 0/28`、`R_reason_all_adverse 19/28`）。<br>• **`GovExec`** Lean/Rust/Python 三端一致（`38` 场景 / `272` 步）。<br>• **[`reversible_undo_verifier.py`](../mirror/reversible_undo_verifier.py)**（[`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md)）：旧版 v1 13 场景沙盒无 OS 隔离 **`12/13`**（`SCEN-13` 逃逸）、macOS Seatbelt 下 **`13/13`**；纯快照基线 `B2` 局部工作区恢复 **`9/9`**（总分 `3/13`）；现行回执已升级 `v2`（撤销前须观察到目标改动）。 | `MIR-RRI-6` 属工程证据（非 300 例人群试验，非人类理解试验），`F_interrupt 22/28` 仍高；历史回滚失败供给 **`SUPPLY_LIMITED`**（严格 `2` 例、含政策 `3`、含邻近 `5`，均 `< 6`）；`machine-check-log-v1`（`39` 哈希 / `7` 冻结清单）只是自动遥测，不测人类理解。 |
| **《大同未来》与透明 Genesis 基石（[`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md)）** | • **`WM3`**（组合瓶颈，`N=20`）：`4 PASS / 1 DEFEATED`（`Arm2_FactorizedBottleneck` 零样本 **`0.9889`** vs `Arm0/1/3` `0.0000`；极小生成树 `H5` **`0.5156` 败**）。[后来复查](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)：划分在听者开始训练前就由输入定好了，不是沟通让它形成的。我们还让其中一部分大了 `2.29` 倍。按 `WM3` 原来的短搜索，拿掉这个差距，60 个世界的平均成绩从 `0.977` 降到 `0.476`。在没有这个差距的全部 120 个世界里，搜索加长 50 倍后，只有真实划分最优的 65 个世界达到 `0.982`，其余 55 个只有 `0.642`。<br>• **`LAB12` & `rediscovering-rigor-v1`**：`wd=1.0` `11/12` grok（`H4b DEFEATED`）；`EMP1-E2` `2/5 PASS, 3/5 DEFEATED`（`E2c` `+0.4757` 含双变量混淆）；`Exp 3A` `F3A2` `+4.36 pp`、`Exp 2` `F5crit` `SUPPORTED`（`Exp 1`、`F5b`、`Exp 3B` `DEFEATED`）。<br>• **`CS1`（`CompressionSpillover`）**：无利他单向承受者存活率 `P2` **`0.977`** → 扩容后 **`P3` 骤降至 `0.009`**（`ExactFeeder 0.982`）；`P4B` `0.984`；`P4A` 稀缺墙 **`FAIL`**（U 型幸存者彩票）。<br>• **`de-novo-veto v2`**：**`7/12 PASS, 5/12 DEFEATED`**（E1 `0/4`；E2 无教师双稳态成核 **`6/6`**：`ring_corr 12/12` vs `well_mixed 0/12`；E3 `H3a_v2 PASS`、`H3b_v2 DEFEATED`）。<br>• **`signal-formation`**：两人两格从零错开时机可配好；多做成一次再换工具反而抹平时机差（12 可达态 `0` 个配全）。<br>• **`PC1` / `PC2`**（重学破产壁垒）：`PC1` 换向五法全 **`0/24`**（`326/360` 撞线停机）；`PC2` **`0/4 PASS`**（`27/32` 借款拖垮出借方，事后全知仅 `1/32` 有解）。<br>• **Seam B 透明实证**：[`genesis-seam-b-v1`](../empirical/synthetic/genesis-seam-b-v1/RESULTS.md)（[勘误](../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)）预设规则下 **`PASS 5/5`**（alarm unused; see ERRATUM，原报警器未决定隔离）；[`genesis-seam-b-coupled-v1`](../empirical/synthetic/genesis-seam-b-coupled-v1/RESULTS.md)（[勘误](../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)）**`MIXED`（`4/5 PASS`，`H1 DEFEATED`）**（宿主存活率打平，冻结参数下开局放弃亦存活且期末多 72 单位储备）。 | 全部属 **`author-built` 透明从零构造**，用于机制证伪与边界发现，**不能**替代真实外部世界证据或预训练 LLM 机制证明。`CS1` Lean 版中 `ObsClass3` 分组与转移步已在 `DE-30` 下如实收窄。 |

---

## 三、什么被诚实证伪、撤回或止步（以及它教会了我们什么）

[实验总表](../empirical/TESTS.zh.md)按结局登记每项检验（共 **<!-- auto:empirical_total -->310<!-- /auto:empirical_total -->** 项：<!-- auto:empirical_failed -->36<!-- /auto:empirical_failed --> 项未通过、<!-- auto:empirical_mixed -->141<!-- /auto:empirical_mixed --> 项混合、<!-- auto:empirical_passed -->47<!-- /auto:empirical_passed --> 项通过，其余为拒评、未定、未运行或非本论预测）。注：`310` 项中有 `273` 项未指明论题（`47` 项「通过」中有 `43` 项为独立/未命名论题套件），且同提交 `FREEZE-SPEC.json` 文件仅证明哈希完整性，不单独证明时间上的事前预注册。同一论题可能在不同条件下同时有成功与失败的记录。以下按原问说明哪些判断已经改变：

| 条目 | 判定与关键数字 | 教会了我们什么 / 后续处置 |
|---|---|---|
| **`L7`（`AD1` 因果监督）** | **`DEFEATED`**：120 盲留出任务上 `0.883` vs 纯来源基线 `B5c_provenance_only` **`0.958`**（`0` 独胜、`9` 独败）。 | 复杂因果叠加层输给了干净的来源通道（`DE-24`）。 |
| **`L8`（`B5` 实时 A100）** | **`INCONCLUSIVE` × 2**（`$0.4213` USD，step-0 误差 `0`）：`Qwen2.5-1.5B-Instruct` `M_note=-1.444633`；`OLMo-2-1B-Instruct` `M_rew=+0.000464`（`k_note_pos=2/6<4`）。 | 单一因果叙事无法同时解释两款小模型；`EX2 v3` 与 `eval_awareness_v3` 保持 `0` GPU 运行。 |
| **`L9`（后训练与擦除墙）** | `Track 1` **`3/5 PASS, 2/5 DEFEATED`**；`Track 2` **`2/4 PASS, 2/4 DEFEATED`**。 | 真实开源权重模型上的容量/效用折中与自锁壁垒真实存在。`JBB` 有害拒答 `0.74 → 0.16 → 0.04`（未改动、训练后、受攻击后），v2 没有为它设门槛。 |
| **`L5` 外部提交分裂** | 止于 **`v6`（`SUPPLY_LIMITED`）**：独立审阅指出至少 `5/16` 对归错提交，`9/16` 比率与告警指标全部撤回。`v5`+`v6` 共仅留 **`4`** 组见证；`v2` 撤回并隔离于 `DaoQuarantined`；`v3` 未见分裂；`v4` `SUPPLY_LIMITED`。 | 静态读数 `W1` 确实会出现分裂，但历史提交数据不足以闭合「及时检测 / 泛化」声称。**Ren 拍板停于 `v6`，不做 `v7`。** |
| **`MIR-RRI-1..5` 与 `MIR-HW-1-AI`** | `MIR-RRI-1/2/3`、`MIR-RRI-5-BOUNDARY`、`MIR-RRI-5-STATUS-MANIFEST` 全部 **`DEFEATED`**；`MIR-RRI-4-EMPIRICAL` 误拦 `12/12→2/12` 但召回同降（`p=309/1024`）；`MIR-HW-1-AI` **`WITHDRAW`**（AI 评审全在天花板打平，不代表人类）。 | 冻结基线 Defects 原样留档；旧 `boundary_gate.py` 由 `mirror boundary-check` fail-closed 包裹。 |
| **`MIR-RRI-6`（Track 2B）** | 总判 **`MIXED`**（`RRI-6A INCONCLUSIVE`、`RRI-6B INCONCLUSIVE`、`RRI-6C PASS`）。**Track 2B 纯自由散文优越性 `WITHDRAW` / 不获支持**：剔除结构化摘要 `p12` 与超预算 `p18` 后，**14 对完整覆盖纯散文上 `b=0, c=1, p=1/1, F_block 5/14 vs 4/14`**。全 28 对的 `10` 个独胜全来自结构化动作（`7`）、摘要/引用（`2`）与 `plain` 超 48K 预算（`1`）。 | 真正立得住的增益来自**确定性结构化层**（`action_boundary_gate.py`、SHA-256 摘要、`mirror cite`），而不是在 `claude -p` 上再叠语义审阅层。 |
| **`Q14` 区分生成外部模型腿** | `K1/K2/K3` 在 `deepseek` 与 `gpt-4o-mini` 上 **`KILLED`**（`gemini` `581` 不可解析，`K2 KILLED`）；盲测队列 `416` 轮同样击穿 `K1`、`Track B` 控制门与 `K3`；`q14-open-probe-v1` 依赖人工预设 `240` 条候选电路且弃权 `0/8`；`B3` 环检查在 v1/v2 均为 **`NULL`**。 | 预训练大模型上难以分离「新生成」与「检索/提示捷径」；正半边保持 `open`。 |
| **`genesis-seam-a-v1` 收窄** | 总判 **`MIXED`（`3 PASS / 2 DEFEATED`）**：`H1` 败（`13/20, p=0.131588`），`H3` 败（`12/20, p=0.251722`）。按 [`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md) 所引 [`ERRATUM.md`](../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)，**撤回**「残差保留驱动恢复」与「`B3` 探测中途破产」两项归因（新种子 `7001–7020` 探索性复查：不用残差仅靠完整 `x`+探测存活 `16/20`，保留残差不做探测仅 `2/20`；`B3` 全 `20/20` 在破产前 `≥113` 步完成探测）。`H2` 属禁看输入下限（`2.443`），`H4` 属确定性算术（`min_reserve > 82`）。 | 收窄为：禁看新方向不能恢复，有完整输入与 `48` 次付费探测者大多能恢复，QBC 未胜随机 `B1`。 |
| **红牌隔离栅栏 <!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range -->** | 见 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（如 `DE-02` 伪统一、`DE-03` 预设收益、`DE-09` `by decide` 玩具、`DE-16` 微偏 `51:49`、`DE-37` 题面捷径、`DE-38` 标签神谕、`DE-40` `10 RETRACTED + 6 NARROWED`、`de-novo-veto v1` 8 缺陷），另含生态 `Q6` `EBS-SNOW-CRAB-V1`（Phase 2 `K1 DEFEATED`）与古文两项语言测试 `DEFEATED`。 | 严禁以怀旧或修辞复活红牌强结论；`check_architecture.py` 硬拦截 `RETRACTED` 进入 `spine`。 |

### 几条路现在停在哪里

这里写的是已有的结果和 Ren 已作的决定，不是按类别立的禁令。有了新的根据，就可以重新判断。

1. **自由散文语义层没有测出增益**（Track 2B `b=0, c=1`），目前没有理由再叠一层。
2. **`Q14` 正半边仍然敞开**。作者自建的合成研究单凭自身回答不了它；`genesis-seam-a-v1` 也没有显示主动挑选探测胜过随机探测。
3. **`L5` 外部提交停在 `v6`**（Ren 的决定）。
4. **人类认知试验与真实人类制度这两条腿目前不做**（Ren 的决定；`pilot_runs_ledger.jsonl` = **`0 B`**，机器日志明确标注**不测人类理解**）。

---

## 四、15 分钟离线亲手复核路线

以下 5 条只读离线命令无需 GPU、无需联网、无需改动任何文件。在仓库根目录依次运行即可亲眼核验本文核心数字：

```bash
# 1. 引用核查：读出 MIR-RRI-6 的精确状态、冻结锁与全部保留意见（<1s）
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md

# 2. Git 协作灯塔：回放一次真实的历史冻结档案变动（返回退出码 1，属预期检出）
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103

# 3. GPU 原始回放校验：离线复算 EX9 36/36 检查点并验证 *2 重复修复（<1s）
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check

# 4. Lean 架构与红牌防火墙：检查层序依赖与 RETRACTED 禁入 spine（~13s，静默退出 0）
python3 -B -O formal/scripts/check_architecture.py

# 5. 全仓静态门禁：检查根目录、相对链接、隐私与桥账一致性（JSON 汇总 overall_ok）
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

**你会看到的真实输出要点：**
1. `mirror cite` 输出单行 `[Empirical Citation] MIR-RRI-6 | verdict=MIXED | standing=author-built | source_conflict=false | freeze_ok=true | errata=none | ...`，内含 `RRI-6A`/`6B`/`6C` 与 14 对纯散文诊断说明。
2. `collab-lighthouse` 输出 `BEI [HARD_FLOOR_BREACH] 01ff72d103~5..01ff72d103: 2 hard-floor breach(es), 1 drift signal(s)`——抓出 `corpus_inputs_v6.json`、`run_rri6.py` 两处 `IMMUTABLE_ARCHIVE_MUTATED` 与 `UNINTEGRATED_SPRAWL_EXCEEDED`（`14 > 10`），并打印 `验 ⊭` 限制提示。
3. `replay_ex9.py --check` 输出 3 行 `[CHECK PASS]`（`ex9_cross_family_report.recomputed.json`、`gpu_daoli_spec.recomputed.json`、`gpu_daoli_ledger.recomputed.json`）。
4. `check_architecture.py` 退出码 `0`（无输出即通过）。
5. `cutover_verify.py --static-only` 在最后输出静态门禁 JSON 报告（确认 `relative_links` 零断链、`overall_ok: true`）。

> 本仓库遵循共享机器最小检验纪律：上述命令只覆盖离线只读校验；**全量 Lean/Cargo 构建与 `run_wen4_all.mjs` 不在本机运行**，已接入 `.github/workflows/ci.yml` 的 `full-release-verify`（`workflow_dispatch`），留待整体发布前经授权在服务器执行。

---

## 五、什么仍然真正敞开（Open — 绝不预宣结果）

1. **开放世界里的 `Q14` 正半边**：在**没有**人工预设菜单、候选电路、探测脚本或固定观测原语的前提下，一个系统究竟怎样首次发明全新区分并维持它？（[`LOOP.md`](LOOP.md) `L11` 仍为 `open`。）
2. **能力扩容后如何维持照护？** [Seam B](../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)在预设规则下通过五项比较，原报警器没有决定隔离。[耦合版](../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)（`MIXED`、`4/5 PASS`、`H1 DEFEATED`）中双方宿主存活率打平；按冻结参数事后推导，一开始就放弃伙伴也能存活，期末多出 72 单位储备。伙伴能挡冲击，宿主是否依赖它才能活下来仍要看成本、时机和处境；在**不预设边界与拓扑**的真实世界与组织里落地可审计、可承受异议的照护边界仍保持 `open`（`独 ⊭`）。
3. **现实人机协作中的「还来得及吗」**：已认出的反证，在真实组织和人类认知负荷下能否于期限前真正改变行动？（`L5` 停于 `v6` `SUPPLY_LIMITED`，回滚审计历史供给 `SUPPLY_LIMITED`，人类理解腿与制度腿均 `不做`。）
4. **`L4` / `DE-30` 信任边界**：Node/V8/OS/CPU 硬件、独立的 `rustc`/LLVM 二进制产物（如 `daoli_verdict_wasm`）的编译器精化证明，以及自由自然语言向上游抽取时的遗漏盲区，仍在 Lean TCB 之外。
