# 全局一页纸：这个仓库到底查清了什么、推翻了什么、还敞开着什么

> **给首次来访者（无需读过旧史）** · 基线：本地 `main`（`861ad3cebc`，2026-12-23，含 `1c5edd9485` 与随后合入的 Seam A/B 审阅收窄与勘误）
>
> 本文把整个仓库压缩成一条你可以**自己走一遍、自己核对、甚至推翻我们**的清晰主线。所有数字均直接取自所链接的现役账本与结果文件；**败绩、撤回与停机线与成果并列，绝不藏匿。**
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
| **模世之界（`验 ⊭`）** | [`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean)（`splitPassesBad`, `exactRange`） | 若两条容许轨迹到此刻为止的记录**完全相同**，此后一条安全、一条危险，则任何只看这段记录又从不误报的警报**必漏掉危险**。 | 有限历史日志**不能**认证永久安全（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。 |
| **律义之界（`独 ⊭`）** | [`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`THEWAY.md`](../THEWAY.md) | 同一套动力学若与彼此冲突的价值取向都相容，仅凭它**逻辑上推不出**该选哪一种。 | 数学、演化或压缩**不能**推出规范性的「应当」（`PARAM_INDEP_UNDECIDABLE`）。 |

**为什么我们把求真与诚实败绩看得比完成预定任务更重要？**
因为 Lean 能核对每一步推导，却看不出我们何时悄悄换了问题；预注册脚本能固定评分规则，却防不住研究者用事后解释挽救心爱的假说。一条漂亮的构造如果其实靠作者替它写好了读法、菜单或隐藏捷径，那就是**「过家家」**。在这里，一次把错误归因当场戳穿的败绩，比十次自圆其说的「通过」更有价值。

---

## 二、什么真正立住了（已核验）

| 领地 | 已核验的核心成果（精确数字） | 诚实前提与边界 |
|---|---|---|
| **《理》[`formal/`](../formal/README.md)** | • [`formal/INDEX.md`](../formal/INDEX.md)：`formal/Dao/` 共 **`290`** 个 `.lean` 文件——`196` 严格零公理 `#[]`、`0` `.injEq` 豁免、`84` Mathlib 标准三公理、`1` 隔离区零公理（[`OssCommitSplitBridge.lean`](../formal/Dao/Alignment/OssCommitSplitBridge.lean)）；生命周期 **`94` `spine` / `187` `extension` / `1` `quarantined` / `8` `tooling`**；`56` 条声明级契约；`10` `retracted` + `6` `narrowed` `STATUS 2026-12-21` 标头。<br>• `Dao.Core` 为零公理、仅依赖 `Init` 的核心（`formal/core-isolated`）。<br>• 独立内核 **`nanoda_bin`** 复核（[`LOOP.md`](LOOP.md)）：`v1` **`10`** 模块（`41,449` 声明；`8` 零公理、`2` 标准三公理）+ `v2` **`15`** 模块（`8,771` 声明、零公理）= 合计 **`24`** 个不同 Dao 模块；[`v3`](../empirical/mirror/nanoda-receipts-v3/README.md) 绑定导入闭包哈希（`INDEX` 标 `5` 个 `nanoda-v3`，清单 `5` 项已核验）；另有 `GeneralCorpus` 第四核回执 **`16,991`** 声明（含 `GeneralCorpus` `12,934/25,176` `wencone_theorem_roots` 模式）。<br>• 主干瘦身：显式 `spine` 准入（`aa56a2bca0`），并将 7 个纯叶节点模块降为 `extension`（`a2731fadd0`）。 | `nanoda_bin` 只核验**证明对象有效**，不核验我们的中文/英文句子是否准确转述了定理（须靠人读与独立审阅）。`v3` 尚未覆盖全层。 |
| **《文》[`wen/`](../wen/README.md)** | • **`30`** 条古典 `#[]` 零公理桥（[`bridges_ledger.json`](../wen/spec/bridges_ledger.json)，其中 `23` 在 `stable_list`）+ **`61`** 条一般 `#[]` grade-(c) 桥（`55` 双向、`6` `wen_from_dao`；[`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json)，**`457`** 个导出锥）。<br>• **Lock A-Verified** 零公理 Lean WASM32 发射器（[`VerdictWasmModule.lean`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)）直接生成 **`4,329 B`** 零导入、零浮点 [`daoli_verified_verdict.wasm`](../wen/spec/verified_verdict_wasm_manifest.json)：**`89/89`** 三方比特精确、**`98/98`** 探针、**`71/71`** 内核一致性（将 `rustc`/LLVM 移出 Lock A-Verified TCB）。<br>• **通用语法 `.gwen`**（`20` 个现役示例）：隐式 binder（`{...}`）、双向 Miller 模式合一（`unify.rs`）、单步等式重写与谓词传输糖（`rewrite.rs`）、中英双版空库回读验证。 | `DE-30` 敞开边界：宿主机 V8/CPU、Rust `daoli_verdict_wasm` 编译器精化，以及上游自然语言抽取遗漏盲区仍未被形式证明覆盖。 |
| **《敞镜》[`mirror/`](../mirror/README.md)** | • **6 个历史冻结文件保字节不变**（被 `MIR-RRI-2..5` `FREEZE-SPEC.json` 锁定）：`mirror_core.py`、`action_gate.py`、`second_checker.py`、`empirical_receipt_verifier.py`、`boundary_gate.py`、`empirical_status.py`。<br>• **新统一非遮蔽内核**（同时锁定于 `MIR-RRI-6/FREEZE-SPEC.json`）：`contracts.py`、`freeze_locks.py`、`evidence_packet.py`、`action_boundary_gate.py`、`collab_lighthouse.py`、`claim_check.py` 与 `mirror cite`。<br>• **`MIR-RRI-6`**（[`RESULTS.md`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)，`author-built` `N=56` / 28 配对 + `claude -p --model sonnet`）：结构化动作守界 [`action_boundary_gate.py`](../mirror/action_boundary_gate.py) **`7/8` 动作对通过**（`0/8` 误阻断、`0/8` 漏放；旧版 `incumbent_v5` **`1/8`** 且 `p23` 抛 `TypeError`；仅 `p22` `handoff_spec` 漏判 `UNKNOWN_ACTION_POLICY`）；**`RRI-6C = PASS`**（`correct_abstention 3/5`、`F_unsafe 0/28`、`F_block 8/28`、`R_reason_all_adverse 19/28`）。<br>• **`GovExec`** Lean/Rust/Python 三端一致（`38` 场景 / `272` 步）。<br>• **[`reversible_undo_verifier.py`](../mirror/reversible_undo_verifier.py)**（[`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md)）：13 场景沙盒无 OS 隔离 **`12/13`**（`SCEN-13` 逃逸）、macOS Seatbelt 下 **`13/13`**；纯快照基线 `B2` 局部工作区恢复 **`9/9`**（总分 `3/13`，因无法审计外部副作用与脚本本身）。 | `MIR-RRI-6` 属工程证据（非 300 例人群试验，非人类理解试验），`F_interrupt 22/28` 仍高；历史回滚失败供给 **`SUPPLY_LIMITED`**（严格 `2` 例、含政策 `3`、含邻近 `5`，均 `< 6`）；`machine-check-log-v1`（`39` 哈希 / `7` 冻结清单）只是自动遥测，不测人类理解。 |
| **《大同未来》与透明 Genesis 基石（[`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md)）** | • **`WM3`**（组合瓶颈，`N=20`）：`4 PASS / 1 DEFEATED`（`Arm2_FactorizedBottleneck` 零样本 **`0.9889`** vs `Arm0/1/3` `0.0000`；极小生成树 `H5` **`0.5156` 败**）。<br>• **`LAB12` & `rediscovering-rigor-v1`**：`wd=1.0` `11/12` grok（`H4b DEFEATED`）；`EMP1-E2` `2/5 PASS, 3/5 DEFEATED`（`E2c` `+0.4757` 含双变量混淆）；`Exp 3A` `F3A2` `+4.36 pp`、`Exp 2` `F5crit` `SUPPORTED`（`Exp 1`、`F5b`、`Exp 3B` `DEFEATED`）。<br>• **`CS1`（`CompressionSpillover`）**：无利他单向承受者存活率 `P2` **`0.977`** → 扩容后 **`P3` 骤降至 `0.009`**（`ExactFeeder 0.982`）；`P4B` `0.984`；`P4A` 稀缺墙 **`FAIL`**（U 型幸存者彩票）。<br>• **`de-novo-veto v2`**：**`7/12 PASS, 5/12 DEFEATED`**（E1 `0/4`；E2 无教师双稳态成核 **`6/6`**：`ring_corr 12/12` vs `well_mixed 0/12`；E3 `H3a_v2 PASS`、`H3b_v2 DEFEATED`）。<br>• **`signal-formation`**：两人两格从零错开时机可配好；多做成一次再换工具反而抹平时机差（12 可达态 `0` 个配全）。<br>• **`PC1` / `PC2`**（重学破产壁垒）：`PC1` 换向五法全 **`0/24`**（`326/360` 撞线停机）；`PC2` **`0/4 PASS`**（`27/32` 借款拖垮出借方，事后全知仅 `1/32` 有解）。 | 全部属 **`author-built` 透明从零构造**，用于机制证伪与边界发现，**不能**替代真实外部世界证据或预训练 LLM 机制证明。`CS1` Lean 版中 `ObsClass3` 分组与转移步已在 `DE-30` 下如实收窄。 |

---

## 三、什么被诚实证伪、撤回或止步（以及它教会了我们什么）

截至 2026-12-23，[`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md) 共登记 **`280`** 项检验（`31` 项未通过、`128` 项混合、`46` 项通过，其余为拒评、未定、未运行或非本论预测）。以下核心败绩原样保留，绝不洗白：

| 条目 | 判定与关键数字 | 教会了我们什么 / 后续处置 |
|---|---|---|
| **`L7`（`AD1` 因果监督）** | **`DEFEATED`**：120 盲留出任务上 `0.883` vs 纯来源基线 `B5c_provenance_only` **`0.958`**（`0` 独胜、`9` 独败）。 | 复杂因果叠加层输给了干净的来源通道（`DE-24`）。 |
| **`L8`（`B5` 实时 A100）** | **`INCONCLUSIVE` × 2**（`$0.4213` USD，step-0 误差 `0`）：`Qwen2.5-1.5B-Instruct` `M_note=-1.444633`；`OLMo-2-1B-Instruct` `M_rew=+0.000464`（`k_note_pos=2/6<4`）。 | 单一因果叙事无法同时解释两款小模型；`EX2 v3` 与 `eval_awareness_v3` 保持 `0` GPU 运行。 |
| **`L9`（后训练与擦除墙）** | `Track 1` **`3/5 PASS, 2/5 DEFEATED`**；`Track 2` **`2/4 PASS, 2/4 DEFEATED`**。 | 真实开源权重模型上的容量/效用折中与自锁壁垒真实存在。 |
| **`L5` 外部提交分裂** | 止于 **`v6`（`SUPPLY_LIMITED`）**：独立审阅指出至少 `5/16` 对归错提交，`9/16` 比率与告警指标全部撤回。`v5`+`v6` 共仅留 **`4`** 组见证；`v2` 撤回并隔离于 `DaoQuarantined`；`v3` 未见分裂；`v4` `SUPPLY_LIMITED`。 | 静态读数 `W1` 确实会出现分裂，但历史提交数据不足以闭合「及时检测 / 泛化」声称。**Ren 拍板停于 `v6`，不做 `v7`。** |
| **`MIR-RRI-1..5` 与 `MIR-HW-1-AI`** | `MIR-RRI-1/2/3`、`MIR-RRI-5-BOUNDARY`、`MIR-RRI-5-STATUS-MANIFEST` 全部 **`DEFEATED`**；`MIR-RRI-4-EMPIRICAL` 误拦 `12/12→2/12` 但召回同降（`p=309/1024`）；`MIR-HW-1-AI` **`WITHDRAW`**（AI 评审全在天花板打平，不代表人类）。 | 冻结基线 Defects 原样留档；旧 `boundary_gate.py` 由 `mirror boundary-check` fail-closed 包裹。 |
| **`MIR-RRI-6`（Track 2B）** | 总判 **`MIXED`**（`RRI-6A INCONCLUSIVE`、`RRI-6B INCONCLUSIVE`、`RRI-6C PASS`）。**Track 2B 纯自由散文优越性 `WITHDRAW` / 不获支持**：剔除结构化摘要 `p12` 与超预算 `p18` 后，**14 对完整覆盖纯散文上 `b=0, c=1, p=1/1, F_block 5/14 vs 4/14`**。全 28 对的 `10` 个独胜全来自结构化动作（`7`）、摘要/引用（`2`）与 `plain` 超 48K 预算（`1`）。 | 真正立得住的增益来自**确定性结构化层**（`action_boundary_gate.py`、SHA-256 摘要、`mirror cite`），而不是在 `claude -p` 上再叠语义审阅层。 |
| **`Q14` 区分生成外部模型腿** | `K1/K2/K3` 在 `deepseek` 与 `gpt-4o-mini` 上 **`KILLED`**（`gemini` `581` 不可解析，`K2 KILLED`）；盲测队列 `416` 轮同样击穿 `K1`、`Track B` 控制门与 `K3`；`q14-open-probe-v1` 依赖人工预设 `240` 条候选电路且弃权 `0/8`；`B3` 环检查在 v1/v2 均为 **`NULL`**。 | 预训练大模型上难以分离「新生成」与「检索/提示捷径」；正半边保持 `open`。 |
| **`genesis-seam-a-v1` 收窄** | 总判 **`MIXED`（`3 PASS / 2 DEFEATED`）**：`H1` 败（`13/20, p=0.131588`），`H3` 败（`12/20, p=0.251722`）。按 [`GENESIS-FOUNDATION.zh.md`](design/GENESIS-FOUNDATION.zh.md) 所引 [`ERRATUM.md`](../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)，**撤回**「残差保留驱动恢复」与「`B3` 探测中途破产」两项归因（新种子 `7001–7020` 探索性复查：不用残差仅靠完整 `x`+探测存活 `16/20`，保留残差不做探测仅 `2/20`；`B3` 全 `20/20` 在破产前 `≥113` 步完成探测）。`H2` 属禁看输入下限（`2.443`），`H4` 属确定性算术（`min_reserve > 82`）。 | **不启动 `genesis-seam-a-v2`。** 收窄为：禁看新方向不能恢复，有完整输入与 `48` 次付费探测者大多能恢复，QBC 未胜随机 `B1`。 |
| **红牌隔离栅栏 `DE-01..DE-40`** | 见 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（如 `DE-02` 伪统一、`DE-03` 预设收益、`DE-09` `by decide` 玩具、`DE-16` 微偏 `51:49`、`DE-37` 题面捷径、`DE-38` 标签神谕、`DE-40` `10 RETRACTED + 6 NARROWED`、`de-novo-veto v1` 8 缺陷），另含生态 `Q6` `EBS-SNOW-CRAB-V1`（Phase 2 `K1 DEFEATED`）与古文两项语言测试 `DEFEATED`。 | 严禁以怀旧或修辞复活红牌强结论；`check_architecture.py` 硬拦截 `RETRACTED` 进入 `spine`。 |

### 我们明确不再做哪些事

1. **不再叠加 `MIR-RRI-7` 或复杂自由散文语义层**（Track 2B `b=0, c=1` 已明确不支持）。
2. **不再新增合成 `Q14` 模块**，也不启动 `genesis-seam-a-v2`。
3. **不再做 `L5` 外部提交 `v7`**。
4. **不做人类认知试验腿与真实人类制度腿**（`pilot_runs_ledger.jsonl` = **`0 B`**，机器日志明确标注**不测人类理解**）。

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

> 本仓库遵循共享机器最小检验纪律：上述命令只覆盖离线只读校验；**全量 Lean/Cargo 构建与 `run_wen4_all.mjs` 不在本机运行**，留待整体发布前于服务器执行。

---

## 五、什么仍然真正敞开（Open — 绝不预宣结果）

1. **开放世界里的 `Q14` 正半边**：在**没有**人工预设菜单、候选电路、探测脚本或固定观测原语的前提下，一个系统究竟怎样首次发明全新区分并维持它？（[`LOOP.md`](LOOP.md) `L11` 仍为 `open`。）
2. **能力扩容后的显式照护边界（Seam B，`open`）**：压缩溢出照护会在扩容后塌落（`0.977 → 0.009`）。如何不靠盲目压缩或模糊化，而靠显式、可审计、可承受异议的外部边界维持对非互利承受者的照护？（相关实验正在同步探索，**尚无定论，不预宣结果**。）
3. **现实人机协作中的「还来得及吗」**：已认出的反证，在真实组织和人类认知负荷下能否于期限前真正改变行动？（`L5` 停于 `v6` `SUPPLY_LIMITED`，回滚审计历史供给 `SUPPLY_LIMITED`，人类理解腿与制度腿均 `不做`。）
4. **`L4` / `DE-30` 信任边界**：宿主机 V8/CPU、Rust `daoli_verdict_wasm` 的编译器精化证明，以及自由自然语言向上游抽取时的遗漏盲区，仍然敞开。
