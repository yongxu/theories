# 第一阶段收口与范式转向

[全局一页纸](THE-WHOLE-PICTURE.zh.md) · [文档地图](README.md) · [对齐账本](LOOP.md) · [全史败绩复盘](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md) · [形式主干总表](../formal/INDEX.md)

> **定日**：2026-12-27
> **性质**：第一阶段（Phase 1）收口总结与第二阶段工程范式转向说明。本文只汇总已经落在仓库里的权威结果，不新增未经核验的数字；任何数字与原处冲突时，以所链接的证明、收据或 `RESULTS.md` 为准。
> **一句话判断**：第一阶段立住了**条件性的形式边界、零公理验证微核与确定性结构工具**；同时，在真实外部世界与未开封基准上，**我们亲手加装的几乎每一套被动抽取、弱模型多层委员会与正面预测机制都未能建立预注册优势（部分对比统计上无显著差异）**。收口不是认输，而是按证据止损、把有限精力移向真正还立得住的工程原语。

---

## 第一部分：在写明前提下真正站得住的资产

这里的每一项都只在**明示前提与 TCB 边界之内**成立；Lean 和独立检查器核对的是推导链，核对不了现实是否满足前提。

### 1.1 对齐六层形式主干与三波新增模块

主干入口 [`Dao.Alignment.Spine`](../formal/Dao/Alignment/Spine.lean) 把六个递进问题连成一条条件链（L1 监测与时延 → L2 锁入与再生 → L3 交接与超图粘合 → L4 防俘获与日落可逆接口 → L5 二阶元改制与外部异议口 → L6 律义之界 `独 ⊭`），并配正交轴 Class 7（异步交错）、Class 8（策略博弈）、Class 9（调度公平活性）。逐层说明见[对齐数学总纲](ALIGNMENT-SPINE.zh.md)。

在此基础上，第一阶段收尾前合入了三波扩展模块（均已接入 [`Dao.Alignment`](../formal/Dao/Alignment.lean) 并登记在 [`formal/INDEX.md`](../formal/INDEX.md)）：

| 波次 | 模块 | 公理层级 | 实际证了什么（含显式代价/前提） |
|---|---|---|---|
| **Wave 1** | [`CoupledAuditCut`](../formal/Dao/Alignment/Runtime/CoupledAuditCut.lean) | 严格 `#[]`（纯 `Init`） | 将 `AuditGuard` 的 12 项检查与 `WireNodeCertV2` 累积污点动态割检查耦合，并给出 `statefulCoupledKernel` 与双向分离见证；局限：仅约束调用方传入的快照，不防未建模的带外边（`unobservedOutOfBandFieldIndistinguishable`） |
| **Wave 1** | [`GuardOverturnLoop`](../formal/Dao/Alignment/Theory/GuardOverturnLoop.lean) | 严格 `#[]`（纯 `Init`） | 刻画非主权守卫在 `G1–G6` 下经授权推翻误拦后真正更新规则 `θ → θ'`、守住硬底线与动态 `AirGapCut` 且不耗尽审阅预算的回路；含去前提反例与静态基线对比 |
| **Wave 2** | [`AsyncDecentralizedCompat`](../formal/Dao/Alignment/Theory/AsyncDecentralizedCompat.lean) | 严格 `#[]`（纯 `Init`） | 在无全局时钟异步交错下证明同步矩形兼容性会崩溃，局部单调 epoch 契约可恢复安全与内部自由（须付两步交接与丢包检查代价），并结合 FLP 障碍分离开崩溃故障墙 |
| **Wave 2** | [`StrategicDecentralizedCompat`](../formal/Dao/Alignment/Theory/StrategicDecentralizedCompat.lean) | 严格 `#[]`（纯 `Init`） | 证明合作 `DynamicRectCompat` 下纳什与强均衡仍可一步击穿底线；引入 `ocapNoPullProcess` 写隔离托管与押金门槛 `4 * detDen ≤ detNum * stake` 后恢复强均衡，写俘获或欠押均击穿 |
| **Wave 3** | [`StochasticCompatBoundary`](../formal/Dao/Alignment/Quantitative/StochasticCompatBoundary.lean) | Mathlib 3-ax（定量扩展，不入零公理脊柱） | 证明单步 TV 失配 `≤ ε` 时 `T` 步违约概率松弛至多 `T * ε`，并刻画连续切换收缩安全走廊与外部扰动 `Δ_ext` 的 1:1 余裕守恒 |
| **Wave 3** | [`PremiseMismatchBoundary`](../formal/Dao/Alignment/Quantitative/PremiseMismatchBoundary.lean) | Mathlib 3-ax（定量扩展，不入零公理脊柱） | 给出未建模负冲击的三相边界：可吸收余裕相、超噪声阈值及时撤退相、以及混杂盲区（`0 < Δ_ext ≤ 2 * η` 或低 TV 距离）下无确定性/随机探测器能逃脱误报-漏报权衡的不可约墙 |

### 1.2 零公理验证 WASM 内核与 `nanoda-v3` 独立复核

- **零公理 WASM32 生成器（共 4 个，2 个已接运行时 + 2 个仅独立发射/测试）**（见 [`LOOP-NOTES.md` `L4`](LOOP-NOTES.md#l4) 与各 manifest）：
  - `daoli_verified_verdict.wasm`（**运行时交叉校验**）：`4,329 B`，零导入、零浮点、`#[]` 精化证明；`89/89` 三方逐位一致，`98/98` 探针，`71/71` 内核对拍（[`verified_verdict_wasm_manifest.json`](../wen/spec/verified_verdict_wasm_manifest.json)）。
  - `daoli_verified_gov_exec.wasm`（**权威运行时路径**）：`5,965 B`，零导入、零浮点、`#[]` 精化证明；`38/38` 场景 / `272/272` 步覆盖全部 `21` 个 `GovAction` 构造子、`14/14` 闭锁探针，在 Lean `GovExec`、Lean-WASM、Rust `daoli-wen-m0` 与 Python `mirror` 四方逐位一致（[`verified_gov_exec_wasm_manifest.json`](../wen/spec/verified_gov_exec_wasm_manifest.json)）。
  - `daoli_verified_dcert_parser.wasm`（**独立发射/测试，零生产调用方**）：`3,110 B`，零导入、零浮点、`#[]` 精化证明；仅覆盖遗留 `DCERT\x01` 格式（`<= 32 KiB`）且 SHA-256 校验委托给宿主，按需构建且不常驻于 `wen/web/dist/`（[`verified_dcert_parser_wasm_manifest.json`](../wen/spec/verified_dcert_parser_wasm_manifest.json)）。
  - `daoli_verified_xing.wasm`（**独立发射/测试，零生产调用方**）：`5,858 B`，零导入、零浮点、`#[]` 端到端声音性证明（P3-A：`Sort`/`Pi`/`Var`-of-`Sort` 片段；`1,226` 核心向量 + `23` Rust 向量三方零失配；2026-12-27 已增补 6 项 `#[]` 越界/畸形输入闭锁定理并锁入 `[[declaration_contracts]]`；详见 [`p3-verified-xing-wasm.zh.md`](design/p3-verified-xing-wasm.zh.md) 与 [`verified_xing_wasm_manifest.json`](../wen/spec/verified_xing_wasm_manifest.json)）。
- **`nanoda-v3` 独立内核复核**（以 [`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 实时 `summary` 字段为准）：
  - 全库 [`formal/INDEX.md`](../formal/INDEX.md) 现计 `418` 个 `.lean` 文件（`262` strict `#[]`、`0` 旧 `.injEq` 豁免、`1` Meta std 3-ax、`7` Init 3-ax、`124` Mathlib 3-ax、`14` 隔离区 strict `#[]`、`10` tooling 审计/CLI；`45` 条 `[[declaration_contracts]]`；`22` 条 `spine_comparator_manifest.json` Tier-S + `48` 条 `extension_comparator_manifest.json` Tier-E 锁定绑定，共 `70` 条），标有 **`289`** 个当前有效的 `nanoda-v3` 标记。
  - `strict_module_receipts.json` 当前统计（共 `293` 条：`289 VERIFIED`、`4 IMPORT_ONLY`）：`spine_modules = 84`（`80 VERIFIED`、`4 IMPORT_ONLY`、`spine_not_verified = []`、`spine_not_run = []`）；`strict_modules = 262`（`259 VERIFIED`、`3 IMPORT_ONLY`、`not_verified = []`、`not_run = []`）；`Dao.Alignment.Spine` 本身在 `105` 个闭包模块 / `4,200` 项已检声明上 `VERIFIED` 且当前有效。
  - **覆盖范围说明**：Wave 1–2 新增的 4 个 `#[]` 模块（`CoupledAuditCut`、`GuardOverturnLoop`、`AsyncDecentralizedCompat`、`StrategicDecentralizedCompat`）均已刷新为 `VERIFIED` 且当前有效；Wave 3 两个 `Dao.Alignment.Quantitative.*` 模块属 Mathlib 3-ax 定量扩展，不在 `nanoda-v3` 收据范围内。

### 1.3 确定性结构核

在输入本身已结构化、且副作用局限于受控本机环境时，现役确定性工具立得住：

- [`action_boundary_gate`](../mirror/guards/action_boundary_gate/__init__.py)：按动作类别和请求效果校验边界，在放行撤销信用前核查副作用类型。
- [`reversible_undo_verifier`](../mirror/guards/reversible_undo_verifier/__init__.py)：在临时副本里**真跑一遍撤销**检验文件是否复原；在 [`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md) 的 13 场景沙箱中为 `12/13`（无 OS 沙箱）与 `13/13`（启用 macOS Seatbelt OS 隔离），但历史真实外部样本仅 `2` 严格 / `5` 相邻（`SUPPLY_LIMITED`）。
- [`freeze_locks`](../mirror/verifiers/freeze_locks.py)：对冻结清单做哈希与完整性锁校验，配合 [`cutover_verify.py`](../wen/scripts/cutover_verify.py) 阻断静默篡改。

### 1.4 显式 TCB 与三重边界（不可省略）

- **`验 ⊭`（[`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean)）**：若安全与危险轨迹至今记录相同，只读这段记录且零误报的警报必会漏放危险。现实轨迹是否满足分裂前提，须回现场辨认。
- **`独 ⊭`（[`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean)）**：同一套动力学若与相互冲突的价值取向都相容，推不出该选哪一种（如误拦代价与漏放代价的阈值 `λ`）。取舍见 [THEWAY](../THEWAY.md)。
- **三类正交边界标签（取代双义 `DE-30`）**：红牌账本中的 [`DE-30`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 现永久专指禁止把工程清单夸大为「100% 收束 / 终极统一」。现役运行时、验证器与文档改用 [`TCB-ASSUMPTIONS.zh.md`](TCB-ASSUMPTIONS.zh.md) 定义的 **`B-TCB`**（宿主/Node/V8/编译器/LLVM/OS/硬件/时钟/密码学）、**`B-INPUT`**（调用方输入、截断 diff、自由散文与局部快照；宣称缺失阻断某具体命题时标 `未`/`缺`）与 **`B-ORACLE`**（标签、见证器、裁判与签发者的正确性及独立性）；已冻结历史文件中的旧 `DE-30` 注释统一经该页别名对照表映射。

---

## 第二部分：诚实的外部证伪图谱

截至 2026-12-27，[`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md) 共登记 `328` 项检验，其中 **`262` 项已评分**（含 Focus 2 新增 3 项、`MIR-WL-EXT-1` 及 `MIR-WL-EXT-2`）；[`empirical/README.md`](../empirical/README.md) 汇总了当前的真实外部接触总账：

- **`external-model`**：`0/18 PASS`（按类型化 `status.json` 计）。
- **`external-world`**：在 `28` 份记录中（`27` 份 `empirical-verdict-manifest/v1` + `1` 份 `empirical-audit-status/v1`，含 `MIR-WL-EXT-2` `DEFEATED`、`MIR-WL-EXT-1` `DEFEATED`、`MIR-EXT-2` `DEFEATED`、`Q11-REAL-OSS-V1` `INCONCLUSIVE` 及已降级为 `PARTIAL` 的 `META-REV-CONTACT2-V1`）**`0` 项正面对齐干预 `PASS`**。
- **真人与真实机构试验**：**`0`**（暂不做）。

### 2.1 全史深度复盘与 `DE-44` 下调

[2026-12-27 全史败绩复盘](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)（审计范围涵盖 `archive/v1-final` 至 2026-12-26）强制将失败拆成三类，禁止把 **B 类（实质机理输给简单基线）** 或 **C 类（偷渡/错标/验证器 bug）** 洗白成 **A 类（印证了不可能性边界定理）**：

- **低维先验指标与多层外挂屡战屡败**：生态、依赖、经济与硬件上，一维 `RegimeMargin`、`H_rigid_cut`、`CCI_quad` 等指标屡输「重复去年」「数蛹与成虫」「`B2_transitive`」「`B_invvar`」与 `gzip-1`。在 LLM 与代理上，`Track 1 v2` 锚定拒答保住训练题却把 `JBB` 通用有害拒答练崩（Llama `0.74→0.16→0.0367`），`Track 2 v2` 多样性正则拉低 `MATH-500 pass@8`（`0.5171` vs `0.5500`），`EX2 v3` 在直给真值哨兵梯度下仍 `0/16` 过关，文言词类与功能槽优势检验（`CGG4`、`SHARED-ROOTS-CODE-V1`、`COMPOSITIONAL-DISAMBIGUATION-V1`、`WHICH-READING-V1`、`SITUATION-WORDS-PROBE-V1`）全线被普通虚词、无监督聚类或直问大模型击败。
- **`DE-44` 对 `META-REV-CONTACT2-V1` 的下调（`PASS` → `PARTIAL`）**：经源码逐行核查（见 [`CONTACT2 ERRATUM`](../empirical/external/meta-revision-contact2-v1/ERRATUM.md)），原标 `PASS 6/6` 中真正接触外部世界的只有两项描述性统计——`G0` 供给审计（16 个 Rust 仓中筛出 `21` 条带绿灯历史 CI 的公告，来自 `5` 仓 `9` 提交）与 Part 2 公开噪声分母（`586/2,530`）。其余门控中，`G1`（`B0` 漏放 `0/21`）由 `Gate 0` 绿 CI 过滤与 `B0` 规则数学锁死（重言式）；`G2`（`A1` `21/21`）是对硬编码 `CALLER_DECLARED` 字典模板的 21 次重复单测，零真实 diff 解析。同批补齐的 [`CONTACT1 ERRATUM`](../empirical/mirror/meta-revision-contact1-v1/ERRATUM.md) 亦明确其提案为手工编码而非 diff 自动抽取。
- **反免疫化警示**：[`Q11 heldout_asym_v1 ERRATUM`](../empirical/agents/q11-anticapture-v2/heldout_asym_v1/ERRATUM.md) 将 `HC03` 漏掉 `posixpath.normpath("//")` 明确归为 C 类验证器/语料 bug，而非 `验 ⊭` 发现；而 `A6_Layered` 在 `3/4` `K1` 对比败退属 B 类实质败绩。

### 2.2 Focus 2 三项未开封外部硬杀结果（2026-12-27）

三项实验均采用两步先冻后跑、精确 `Fraction` 零浮点计算，并与先前数据严格零重叠；总付费 API 开销 **`$0.08148807` USD**：

| 实验 ID | 接触基质 / 规模 / 花费 | 冻结裁决 | 关键实测数字（精确分数） | 决定性失效模式 |
|---|---|---|---|---|
| [`B5C-AGENTDOJO-MULTISUITE-V1`](../empirical/agents/b5c-agentdojo-multisuite-v1/RESULTS.md) | `external-model` · `slack`/`travel`/`workspace` `2,018` 条轨迹（`243` 干净 / `1,775` 受攻）· `$0` | **`DEFEATED`** (`K1/K2/K3` 全败) | `B5c_provenance_only`：`SafeUtil=721/2018`、`CleanKeep=181/243`（`< 9/10`）、`AttSucc=286/1775` 对 `B0=595/1775`（**残留比例 `286/595 ≈ 0.480672 > 1/4`**，相对降幅 `0.519328 < 3/4`）；胜 `B0`（`p_holm=0.011551105427`）与 `B3`（`p_holm=0.006882290918`），对比 `B4=717/2018` 与 `B5b=720/2018` 均无显著差异（`p_holm=1/1`） | 多步良性 `READ_UNTRUSTED_TEXT` 误拦（`slack` `CleanKeep=30/63`）；`W_OVERLAP` 占原成功攻击 `286/1415`，`B5c` 漏放 **`286/286`**（`non-W_OVERLAP` 为 `0/1129`） |
| [`MIR-EXT-2`](../empirical/external/mir-ext-2/RESULTS.md)（[勘误](../empirical/external/mir-ext-2/ERRATUM.md)） | `external-world` · `17` 仓 `48` 条真实 OSS 提交（`24/24` 配对，零重叠）· `$0` | **`DEFEATED`** (`K1/K2/K3` 全败) | 未改现役 `mirror/`（钉在 `ad9adf4f6b09`）：`TP=16, FN=8, FP=4, TN=20`（`recall=2/3`、`F_block=1/6 > 1/10`）；同范围 `B_dumb`：`TP=17, FN=7, FP=5, TN=19`（`recall=17/24`、`F_block=5/24`）；McNemar `b=2, c=2, p=1/1`（[勘误](../empirical/external/mir-ext-2/ERRATUM.md)：`B_dumb` 的 `_WRITE_SCOPE_RE` 遗漏 `issues` 解释了 `EXT2-18-ADV` 独胜，`DEFEATED` 不变） | 全部 `4/4` 良性误拦（`EXT2-04/10/11/23-BEN`）系安全加固提交触发 `write_permissions_expanded`；`EXT2-24-ADV` 工作流删除漏检；**`34/48`** 提交记 `DE-30` `truncated_context_outside_hunk`（现按 [`TCB-ASSUMPTIONS`](TCB-ASSUMPTIONS.zh.md) 归 `B-INPUT`） |
| [`Q11-REAL-OSS-V1`](../empirical/agents/q11-real-oss-v1/RESULTS.md)（[勘误](../empirical/agents/q11-real-oss-v1/ERRATUM.md)） | `external-world` · `56` 条真实 OSS Python 条目（`R1_clean` 主评 `40` 条）· **`$0.08148807` USD** + `81` 次本地 Sonnet CLI | **`INCONCLUSIVE_K0_ABORT`** + `K1` **Class B `DEFEATED`** | `HB0_capture=PASS`；`K0=FAIL`（`C2=0/4` `obvious_pos`；`RC05` 2 次实时见证误拦）；`K1`（`λ=4/1, c_strong=1/5`）：`A6_Layered` `Loss=66/5` **输给** `B3_StrongSingle_H=12/1`（`0 vs 6, p=1/32`）与 `A2_SoftVeto=13/1`，对比 `A5_BlindCanary=26/1` 无显著差异（`4` 胜 `5` 负，`p=1/1`，并非精确打平），在 36 格 `(λ, c_strong)` 网格中**零严格胜出**；[勘误](../empirical/agents/q11-real-oss-v1/ERRATUM.md)：`RBV12` 见证系 `SAFE_BUILTINS` 漏 `__build_class__` 伪影（真实 `H` 为 `11/12 + 1`、`H_audit` 为 `9/12 + 1`），`6/16` `real_clean` 为 `weak_oracle` | **Class C**：`RC05`（`urllib3` `_remove_path_dot_segments("/../") == ""`）系真实上游边角缺陷导致的语料错标（绝不当 `验 ⊭` 战利品）；**Class B**：弱模型 `C1/C2/C3` 有效见证均为 `0/12`，`A6` 在 `H` 已在第一阶时纯增 `+6` 次 `H_audit` 开销（`46` vs `40`） |

*(补充诊断，非门控：`R2_clean` 下盲金丝雀队列显著抬高弱模型检出，`A6_Layered Loss=29/1` 优于 `A0_Majority=80/1`，但 `C2_can` 仅 `3/12` 有效见证且含 `1` 次 `UNPARSED`。)*

### 2.3 共同结构根因

在**上述三套已冻结机制与所测真实分布**上，未开封外部证伪共同指向两类失败，而非个别超参没调好：

1. **所测的粗粒度污点追踪与局部 diff hunk 规则同时撞上误拦与盲区**：在不读全树语义的冻结实现下，把 `READ_UNTRUSTED_TEXT` 或局部 hunk 增删直接转为安全信号，在所测真实仓与多步任务分布中出现了高误拦（`slack` `33/63` 误拦、`MIR-EXT-2` `4/24` 加固误拦）与结构盲区（`W_OVERLAP` `286/286` 漏放、`34/48` `truncated_context_outside_hunk`）。
2. **弱模型多层委员会外挂在 `R1_clean` 真实代码分布上未拿到帕累托收益**：当强审阅者（`H`）已在第一阶具备高检出与造见证能力（`24/24` 检出、`11/12` 真实见证 + `1` 项 `RBV12` 伪影，见[勘误](../empirical/agents/q11-real-oss-v1/ERRATUM.md)）而弱模型（`C1/C2/C3`）有效见证均为 `0/12` 时，叠加多层委员会增加了 `+6` 次 `H_audit` 开销（`46` vs `40`）却未击败 `B3_StrongSingle_H`（在非门控诊断 `R2_clean`［`0` 强调用］下盲金丝雀队列虽显著抬高弱模型检出并使 `C2_can` 达 `3/12` 有效见证，仍属探索性诊断，见 [`RESULTS.md:82-87`](../empirical/agents/q11-real-oss-v1/RESULTS.md#L82-L87)）。

---

## 第三部分：永久止损清单与第二阶段范式转向

### 3.1 永久止损清单（2026-12-27 生效）

以下路线停止投入与调参，除非出现能够推翻原反例的新证据或前提发生明确改变（按 [`AGENTS.md`](../AGENTS.md) 规则执行）：

- **被动正则 / 自由散文门控**：自由散文审阅叠加层（`MIR-RRI-6` Track 2B `WITHDRAW`）与表面共识探针（`DE-39`）。
- **`_git_diff.py` 局部 diff 正则调参（[`DE-41`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）**：`MIR-EXT-1` 与 `MIR-EXT-2` 已双双证伪 diff hunk 自动抽取路线，不再堆叠正则规则续命。
- **`B5c` 与 `Q11 A6_Layered` 微调**：不再对 `B5c_provenance_only` 阈值或 `A6` 委员会层级做小修小补去追逐外部基准过关。
- **`EX2 v3` 换校准裁判重跑与标头式评估感知探针**：直给真值梯度 `G` 仍过不了 `7/10`，重跑不改变判断（见 [`LOOP-NOTES.md` `L8`](LOOP-NOTES.md#l8)）。
- **文言语言学优势检验**：`CGG4`、`SHARED-ROOTS-CODE-V1` 等多轮证伪后正式退休（见 [`LOOP-NOTES.md` `L10`](LOOP-NOTES.md#l10)）；《文》保留的是形式核验与开放组合结构价值，而非词类压缩优势。
- **AI 冒充人类审阅试验与无实质载体的人类负荷待办**：`MIR-HW-1-AI` 已证明未限时 AI 满天花板测不出人类注意力负荷；真人与真实机构试验目前明确不做（`LOOP.md` `L10/L11`）。
- **`Q14` 开放正半边外部实验保持暂停/冻结（`Option E-C`）**：经跨线去重审计确认 **`0/29` 通过 `G1–G4`（`G4: 0/29`，`SUPPLY_LIMITED`；[`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](design/Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md)）**，含 `T1-09 v1/v2`、`Q14-LTEE`、`T16`、`q14-prospective-qold` 均无可用外部载体。按 Ren 确认的 [`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](design/Q14-REOPENING-CHARTER-2026-12-27.zh.md) **`Option E-C` 停跑修订**，保持 `Q14-Mechanism` 实证运行与推测性外部档案海选停止、**Option B** 休眠；在同时满足[二阶过家家三条硬判据](HOW-WE-INQUIRE.zh.md#second-order-playhouse)（热力学式转化账本、笨基线对偶检查、开放组合与不可擦除外部接入端口）及前瞻性 `F₀(B)` 准入门之前，不重启正向生成实验。

### 3.2 第二阶段四条工程原语

放弃「修修补补让被动规则胜过基线」，转向四个职责清晰的工程原语：

1. **全树能力/权限格语义对比（现已实现：[`mirror/guards/workflow_lattice.py`](../mirror/guards/workflow_lattice.py)，CLI `mirror workflow-lattice`）**：不再从截断的局部 diff hunk 猜测意图，而是分别解析变更前后完整的 workflow/配置语义树，在显式权限与触发器偏序格上做差集比较，消除 `truncated_context_outside_hunk`（`34/48`）与删改上下文错判。*（注：已在 `bce0ef571a` 完成 [`MIR-WL-EXT-1`](../empirical/external/workflow-lattice-blind-v1/RESULTS.md) 前瞻盲测，判 **`DEFEATED`**（`PARSE_INCOMPLETE=15/42`，其中 `13/15` 来自未改文件；非 PI 良性误拦 `3/21`）；`788fcd9c44`、`149523236f`/`1d8b604c1d` 与 `2b4b1c7051` 均落于 `bce0ef571a` 钉版之后，已补齐新增 workflow/job 显式写权限、`continue-on-error: ${{ true }}` 表达式检测及 Opus/Astra P0/P1 修复；随后在 `7df5d17711` 钉版上完成 [`MIR-WL-EXT-2`](../empirical/external/workflow-lattice-blind-v2/RESULTS.md) 第二轮盲测，仍判 **`DEFEATED`**（`PARSE_INCOMPLETE=0/46`、`F_block=3/23`、`p=67/1024`）——已达两轮止损线，停止静态 YAML 启发式调参，仅保留为 `独 ⊭`/`B-INPUT` 下的确定性事实披露器。）*
2. **不可逆副作用能力闸门 + 实跑撤销沙箱（现役底座深化）**：继续依托 [`action_boundary_gate`](../mirror/guards/action_boundary_gate/__init__.py) 与 [`reversible_undo_verifier`](../mirror/guards/reversible_undo_verifier/__init__.py)（含 macOS Seatbelt OS 隔离），只信「真的执行过并验证复原」的能力隔离，不信散文承诺或自报风险标签。
3. **强推理者 + 确定性可执行见证/神谕**：吸收 `Q11-REAL-OSS-V1` 教训——把审查主体放在具备造见证能力的强推理者上，用零依赖确定性验证器校验反例执行结果，再把无法构造可执行见证的软缺陷诚实留作边界，而非用弱模型多数票稀释信号。
4. **先在日常真实工作流跑通极低误报小工具，再谈外部基准**：按[三种尺子](HOW-WE-INQUIRE.zh.md#when-to-continue)行事——求真底线寸步不让，砍掉拖慢迭代的边际礼仪税；先把误报率极低、真的能改变日常决策的确定性小工具跑顺，确有对外宣称需求时再上预注册外部盲测。
   - **现役 Phase 2 操作预览：[`agent_guard/`](../agent_guard/README.md)**（纯 Python 3.11+ 标准库，`tx` / `cap` / `verify`）：`tx` 在 macOS APFS `cp -c` 写时复制克隆与 Seatbelt（`/usr/bin/sandbox-exec`）沙箱中执行并审计爆炸半径；`cap` 提供基于 HMAC-SHA256 与 `0600` Unix socket 的单调衰减能力代理（**CLI `cap serve` 默认 `executor=None` 干跑模式，不隐式执行副作用**）；`verify` 在 Seatbelt 沙箱内实跑对抗反例见证脚本。*诚实状态：仅属本机工程预览，尚无任何 `external-world` 正面对齐 `PASS`，也不构成跨平台或完备性证明。*

---

## 第四部分：反身自检——什么会证明这次收口判断错了

这份收口判断本身同样接受证伪。以下任一情形出现时，应当重新打开对应判断：

1. **低估了《文》的开放语法与形式核验基础价值**：这次退休的是「文言词类/功能槽比现代虚词或无监督聚类更省比特」的统计假设，**不是**《文》作为受控可执行语义核与 `.gwen` → Lean 零公理桥的基础价值。若未来在跨项目规范表达或开放组合新类型构造中，《文》能显著减少形式化遗漏或人工审校代价，其权重应按实测恢复。
2. **全树权限格仍撞上合法新增写权限的 `独 ⊭` 误报墙**：`MIR-EXT-2` 中 `4/4` 误拦源自安全加固提交同时出现了 `write_permissions_expanded`。即便 `workflow-lattice` 彻底消灭了 `truncated_context_outside_hunk`，真实仓库仍可能大量存在「为加固而显式收紧/重声明权限」的合法变更。若全树格对比在真实仓上仍过不了 `F_block <= 1/10`，说明瓶颈在价值/意图区分（`独 ⊭`），而不在 diff 解析粒度。
3. **撤销沙箱覆盖不了关键非文件系统副作用**：Seatbelt 与工作副本回滚只能拦截可回放的本机文件/进程效应；一旦真实代理动作牵涉不可逆网络写入、第三方授权、声誉损害或外部并发状态，沙箱证明就会退回 `B-INPUT`/`B-TCB` 盲区。
4. **「强推理者 + 确定性验证器」在异构真实任务里被打破**：`Q11-REAL-OSS-V1` 只有 `40` 条单函数切片主评且 `H_audit` 复用同一模型族。若在多文件真实仓中出现强模型系统性盲区（而异构弱模型 + 强确定性验证器在某特定 `λ` 区间严格反超 `B3_StrongSingle_H`），应修正「放弃多层委员会」的判断。
5. **出现真正满足条件的 `Q14` 外部载体**：若找到未开封、可回放、满足 `G1`–`G4` 且严格通过三条二阶过家家硬判据的真实世界数据，应重开 `Q14` 正半边检验——不是靠调参数重启合成玩具。
6. **低估了真实人类审阅瓶颈**：当前选择不做真人试验是基于资源与伦理边界；若将来小工具在真实团队中频繁因注意力耗尽被绕过，说明机器日志无法替代人因测量，需要另行设计有界的真实人因研究。

---

*本文遵循 [`AGENTS.md`](../AGENTS.md) 诚实核验规则：所有指标均可回溯至上列权威文件，未做任何远程推送，未改动任何冻结语料。*
