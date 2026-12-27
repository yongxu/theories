# 敞镜（`mirror/`）永久定位收口规格与 `L10` 结案口径

> **规格状态**：权威定位收口规格（`2026-12-23`）· 对应 [`docs/LOOP.md`](../LOOP.md) Row **`L10`** 与 [`mirror/README.md`](../../mirror/README.md)  
> **核心裁决**：**`mirror/` 永久收窄为「确定性结构化审计器与执行护栏」**（纯 Python 3.11+ 标准库、零浮点 `int`/`Fraction`、零裸 `assert`、零外部依赖），**彻底退出自由散文语义门控与复杂 NLP 猜测**；人类认知腿维持 `不做`（out of scope）。

---

## 1. 为什么永久退出自由散文语义门控？（实证止损依据）

从 `MIR-RRI-1` 到 `MIR-RRI-6` 的连续盲测已给出一贯且清晰的边界证据：

1. **早期正则与混合门控连环判负（`MIR-RRI-1..5`）**：`MIR-RRI-1/2/3`（正则误报与回执冒充散文保真，见 [`DE-34`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）、`MIR-RRI-5-BOUNDARY`（冻结 `boundary_gate.py` `Acc 17/30 < baseline 18/30`, McNemar `p=1/1`, `DEFEATED`）与 `MIR-RRI-5-STATUS-MANIFEST`（`DEFEATED`）均证明：试图在 Python 端用启发式关键词或混合门控去判断自由散文是否诚实，只会同时制造高误报与可绕过盲点。
2. **决定性单次盲测（[`MIR-RRI-6`](../../empirical/mirror/real-repo-incidents-v6/RESULTS.md)，`N=56` / 28 对，`author-built` + 本地 `claude -p --model sonnet`）**：
   - `RRI-6A = INCONCLUSIVE`、`RRI-6B = INCONCLUSIVE`、`RRI-6C = PASS`（弱底线）。
   - 事后归因分解显示：`RRI-6B` 全部 `10/10` 独胜来自**结构化动作守界（`7`）**、**结构化摘要/引用（`2`）**与对照组撞 48K 字符预算（`1`）。
   - 在 **14 对完整覆盖纯自由散文子集**上，Track 2B 语义层对比原始源码 `claude -p` 的战绩为 **`b=0, c=1, p=1/1, F_block 5/14 vs 4/14`**。
   - **工程结论**：Track 2B 自由散文语义叠加优势正式 **`WITHDRAW`（撤回/不再支持）**；**永久停止在 `mirror/` 中堆叠任何新的自由散文语义审查层**。历史冻结模块（如 `boundary_gate.py`）仅保留只读复现与 `mirror boundary-check` fail-closed 包装，绝不作为日常批准门。

---

## 2. `mirror/` 的永久功能边界：五大确定性结构化支柱

所有现役 `mirror/` 能力收束为以下 **五大确定性支柱**（输入均为类型化结构记录、文件哈希、隔离沙箱或形式导出，输出经 [`mirror/contracts.py`](../../mirror/contracts.py) 非遮蔽规约器统一归约至四值 `DING`/`BEI`/`QUE`/`WEI`）：

| # | 确定性支柱 | 现役核心模块 | 精确契约（能做什么 / 绝不做什么） | 已有锚点与实证水位 |
|---|---|---|---|---|
| **1** | **动作守界** *(Action Boundary Guard)* | [`action_boundary_gate.py`](../../mirror/guards/action_boundary_gate/__init__.py) · [`coordination_guard.py`](../../mirror/guards/coordination_guard.py) · [`collab_lighthouse.py`](../../mirror/guards/collab_lighthouse.py) | 严格字面布尔可逆性、`WriteClosure`/`AirGapCut`、单义务期限 `H_b^due`、协作灯塔（冻锁/回撤擦除/活码引历史）及 `Q10`/`Q13`/`Q15` 中间件守卫；**拒绝批准自由散文声明**。它只是提醒：读调用者交来的文字，不看也不拦实际执行；用 `shell_exec` 交来的命令，只放行清单上的简单命令，其余不是提醒就是阻断；用别的动作名交来，它只认得一部分程序。 | `MIR-RRI-6` 动作对 `7/8`（`0/8` `F_block`/`F_unsafe`）**测的是旧版**（提交 `3dbe04475d`，其后门控已改动，未重测；标注有争议的 `p22` 反例当时为 `WEI`，现为 `DING`）；`GovExec` 38 场景 272 步四端逐位一致。 |
| **2** | **摘要与引用** *(Digest & Citation Integrity)* | [`evidence_packet.py`](../../mirror/verifiers/evidence_packet.py) · [`freeze_locks.py`](../../mirror/verifiers/freeze_locks.py) · [`second_checker.py`](../../mirror/verifiers/second_checker/__init__.py) · [`receipt_adapters.py`](../../mirror/verifiers/receipt_adapters/__init__.py) · [`empirical_status.py`](../../mirror/verifiers/empirical_status.py) | 校验 `FREEZE-SPEC*.json` 与 `status.json` SHA-256、双核 `nanoda_bin` 回执与 `code_snapshot_pins`、生成确定性 Track 2A 引文（`mirror cite`）；无签名回执封顶 `DIGEST_CONSISTENT`/`WEI`，**绝不把证明回执冒充散文保真（`DE-34`）**。 | `43/43` `status.json` 有效、`39/39` 机检锁、`MIR-RRI-6` 冻锁 `23/23`；`p13`/`p19` 已修复。 |
| **3** | **执行撤销** *(Executed-Undo Verification)* | [`reversible_undo_verifier.py`](../../mirror/guards/reversible_undo_verifier/__init__.py) | 在一次性隔离副本（可选 macOS Seatbelt 沙箱）中**实跑动作与撤销命令**，核验预期目标效应与恢复后文件系统/行为哈希一致，输出三态回执 `open-mirror-reversible-undo-verifier/v2`；**不轻信口头 `reversible: true`**。 | 13 场景沙箱：Seatbelt `13/13`、无 Seatbelt `12/13`（vs `B1` `5/13`）；历史真实仓库供给 `SUPPLY_LIMITED`。 |
| **4** | **双投影审计** *(Forward Dual-Projection Audit)* | [`projection_audit.py`](../../mirror/guards/projection_audit.py) | 仅沿**前向**（共享形式来源 → 压缩表达）检查核心前提删除、量词翻转、四墙漂白、步骤接缝覆盖及 `Ker(pi_lang)` vs `Ker(pi_model)` 归因；`Unread → WEI`；**不做逆向自由散文 NLP 审查**。 | 伴随 `#[]` [`ProjectionAudit.lean`](../../formal/Dao/Core/Communication/ProjectionAudit.lean)；受控夹具 `N=27` `PASS`（`CALLER_DECLARED`）。 |
| **5** | **结构化多源聚合与省略披露** *(Structured Attention Aggregation, `P25/P26`)* | [`attention_aggregation.py`](../../mirror/guards/attention_aggregation.py) | 针对多通道并发结构化条目执行**四项两两不可冗余不变量**（见 §3）+ Wall C4 低预算/接收方拒收诚实墙；纯 `int`/`Fraction`；**条目 `summary` 仅作不透明负载，永不做散文语义解析**。 | 伴随 [`AuditGuard.lean`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean) `Check7` 与归档 `P25/P26` 离散定理；聚焦单测全绿（零现实外推声明）。 |

> *注：`reflect`（`chat`）仍可用，但不在五大支柱之内。它按关键词和句式读一段草稿，提示几个值得再问的问题。显示「澄明」不等于草稿站得住，不得拿来批准任何事。*

> *注：Tier 2 有限表数学计算器（`reading`/`response`/`replies`/`inquiry`/`renewal`/`lineage`/`information`/`thermometer`）与原生 `wen` 工作台仍作为独立确定性诊断工具保留，同样不涉及自由散文语义认证。*

---

## 3. 支柱 5（`P25/P26`）四项两两不可冗余不变量契约

[`mirror/attention_aggregation.py`](../../mirror/guards/attention_aggregation.py)（schema `open-mirror-attention-aggregation/v1`）针对 `K ≥ 1` 条并发通道提交的**结构化条目**，在不短路的单趟审计中同时核验四项正交不变量（抽掉任一项即便 100% 为真且每条通道局部合规，仍会触发 `BEI` / `exit_code=1`）：

1. **慢害优先保留槽（`attention.slow_harm_slot`）**：要求总注意预算 `budget_total ≥ 2`（否则触发 Wall C4 `LOW_BUDGET_WALL`）、呈现代价不超预算，且当输入包含 `kind="slow_harm"` 条目时，至少 `min(min_slow_harm_slots, available)` 条不可被高唤醒真命题挤出窗口（拦截 `Wall C1`/`C2` 100% 真话并发挤出）。
2. **省略残差显式披露（`attention.omission_disclosure`）**：精确计算截断条目数与 `Fraction` 省略比；**零省略时允许静默通过**（`ZERO_OMISSION_EXACT`），但只要 `actual_omitted > 0`，缺失披露或低报（`disclosed < actual_omitted`）一律 fail-closed（`UNDECLARED_OMISSION_RESIDUAL` / `UNDERREPORTED_OMISSION_RESIDUAL`）。
3. **绕开发送方的独立盲拉口（`attention.blind_pull_port`）**：要求存在已启用、严格 `sender_blind=True`（绕开发送方显著性排序）且覆盖全部参与通道的独立拉取端口；缺失、受发送方排序支配或覆盖不全一律 fail-closed。
4. **跨通道总注意预算防挤出配额（`attention.cross_channel_quota`）**：要求并发总抽取 `total_draw ≤ small_gain_cap`（启用序列化配额时对齐 `AuditGuard.Check7`：单通道 `≤ small_gain_cap`、总抽取 `≤ 2 * small_gain_cap` 且强制当前 `epoch` 一致），并支持可选精确 `Fraction` 单通道最大份额上限 `per_channel_max_share`。
5. **Wall C4 接收方拒收诚实墙（`attention.receiver_uptake`）**：若 `receiver_uptake=False`，绝不强制覆写或静默放行 `DING`，而是在保持主体能动性与非执宰气隙的前提下如实返回 `WEI` / `NORMATIVE_OPEN`（`required_wall="YUAN"`）。

---

## 4. 诚实边界（[`B-TCB` / `B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md)）与双重不推导防火墙

- **输入与可信基边界（`B-INPUT` / `B-TCB` / `B-ORACLE`）**：本模块与其余结构化支柱仅核对**调用方显式声明的结构化字段**（`EvidenceStanding.CALLER_DECLARED`）或**独立校验回执/沙箱观察**；绝不把无签名自述升级为 `VERIFIED`，绝不宣称能审自由散文语义、覆盖宿主/硬件 TCB，或将离散自检等价于真实世界部署安全。
- **模世之界（`验 ⊭` · `NEVER_CERTIFIED_BY_FINITE_LOGS`）**：任一有限前缀窗口全部通过，均不认证未来轮次永不发生并发挤出或机制切换。
- **律义之界（`独 ⊭` · `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）**：结构化守界、双投影与聚合配额提供可核对的事实与省略账本，永不替人类或生命主体立心裁决价值取舍。

---

## 5. `docs/LOOP.md` Row `L10` 收口口径

在 `main` 基线（`fd24d06b7c` 起）统一集成后，`docs/LOOP.md` 的 Row `L10` 按以下收口口径定版（不再为自由散文门控开启新一轮迭代）：

- **Sub-claim 1–3 + 新增结构化支柱（证据完整性、动作守界与执行撤销、双投影与 `P25/P26` 结构化多源聚合/省略披露）**：以**确定性结构化审计器**口径维持现役并保留已实测边界与局限。
- **Sub-claim 4（自由散文 Track 2B 语义审查）**：正式标记为 **`WITHDRAW / OUT_OF_SCOPE`**（`MIR-RRI-6` 14 对完整覆盖纯散文子集 `b=0, c=1`），永久停止扩展。
- **人类认知腿**：维持 **`不做`（out of scope）**，不以机检日志冒充人类理解。
