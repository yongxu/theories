# 同一形式来源的双投影表达损失审计（`T1-20` / `PRC3`）

> **定位与边界**：本文收口 `T1-20`（源起 `archive/v1-final:sources/15-codex-theory-conversations/2026-12-03-projection-loss-turn-seam-and-situationality.md:L5-L9`）的现役最小骨架。它只处理从**共享形式来源**（Lean 声明或 `daoli-wen-dong` JSON）出发的**前向双投影**（`World —π_model→ Full —π_lang→ Verbal`），**不**尝试反向自由散文核验（`DE-34` / `MIR-RRI-7` 撤回维持有效），也**不**替代人类理解实验。

## 1. 现役落点与三层接通

| 层 | 现役文件 / 入口 | 职责与硬约束 |
|---|---|---|
| **形式内核 (`formal/`)** | [`ProjectionAudit.lean`](../../formal/Dao/Core/Communication/ProjectionAudit.lean) | 纯 `Init`、零公理 `#[]`、`extension` 层（不改 `88/88` `nanoda-v3` `spine`）。含 `verbalFiberSplitRefutesCert`、`verbalCertImpliesInvariant`（前向方向；不变性本身构造性地足以给出精确证书，见 `FiniteLog.exactCertIffFibers`，双重否定稳定性仅用于无分裂→不变性的逆向，见 `FiniteLog.exactRange`）、`seamLeakRefutesAlignment`、`structuralTurnInducesVerbalSplit`、`unscopedContradictoryTurnRefuted`、`twoProjectionAttributionDichotomy`、`modelFiberSplitRefutesEveryVerbalRefinement`（7/7 `#[]`）。 |
| **桥锚点修复 (`wen/bridge/`)** | [`online_monitor.py`](../../history/wen-legacy-archive-20261226/bridge/online_monitor.py#L60) · [`FRONTDOOR.md`](../../history/wen-legacy-archive-20261226/bridge/FRONTDOOR.md#L21) | 将原悬空 `MODEL_FIBER_LEAN_ANCHOR` 修复为现役 `Dao.Core.Communication.ProjectionAudit.modelFiberSplitRefutesEveryVerbalRefinement`。 |
| **纯 Python 审计器 (`mirror/`)** | [`projection_audit.py`](../../mirror/guards/projection_audit.py) · [`test_projection_audit.py`](../../mirror/tests/test_projection_audit.py) | 零浮点、零 `assert`、零 LLM。导出 `ModelTwinWitness`、`FormalClaimSource`、`VerbalProjection`、`ProjectionAuditReport`、`emit_full_projection`、`audit_dual_projection`、`audit_checklist_baseline`（`B0_checklist`）及 `from_wen_dong_json`。硬语义约束：`Unread` 映射到 `Verdict.WEI`（不放行），仅已证 `Eliminable` 且 `used_in_proof=False` 才记良性省略；`EvidenceStanding` 恒为 `CALLER_DECLARED`；仅在提供结构化 `ModelTwinWitness` 时才置 `KER_PI_MODEL_FIBER_COLLAPSE` 与 `halt_verbal_refinement=True`；无孪生见证的模型败绩记 `KER_PI_MODEL_DEFEAT_NO_TWIN`（`halt_verbal_refinement=False`）。 |
| **受控夹具对照 (`empirical/`)** | [`PROTOCOL.md`](../../empirical/mirror/projection-loss-audit-v1/PROTOCOL.md) · [`RESULTS.md`](../../empirical/mirror/projection-loss-audit-v1/RESULTS.md) · [`FREEZE-SPEC.json`](../../empirical/mirror/projection-loss-audit-v1/FREEZE-SPEC.json) · [`status.json`](../../empirical/mirror/projection-loss-audit-v1/status.json) | `author-built-controlled`（`N=27`：`A=8, B=8, C=6, D=5`，同会话编写，无外部预注册时间戳）。`locked_sha256` 仅锁实验本地文件；实现代码在 Commit 1 后通过 `code_snapshot_pins`（`git_show_sha256`）固化。 |

## 2. 受控基线对照结果（`PROJECTION-LOSS-AUDIT-V1`）

总评 **`PASS`**（`4/4` 门限通过；**`B0_checklist` 不支持 B、C06、D，按能力/护栏夹具记 `N/A`，不充作竞争性胜负**）：

| 组别 | 指标 | `T1-20`（`audit_dual_projection`） | `B0_checklist`（平表对照基线） | 门限 |
|---|---|---:|---:|---|
| **A**（单定理承重省略 / 量词反转 / 墙位漂白） | 召回率 | **`8/8`** | `7/8` | `G1`: `True` |
| **B**（两步**句法**前提名覆盖：6 漏 + 2 对齐负控） | 精确匹配缺失集合 | **`8/8`** | `N/A`（能力夹具） | `G3`: `True` |
| **C**（`C01..C05` 良性 `Eliminable` 省略） | 误报率 | **`0/5`** | `5/5` | `G2`: `True` |
| **C06**（`Unread` 安全护栏） | 返回 `WEI`（`UNREAD_PREMISE_OMITTED`） | **`1/1`** | `N/A`（安全护栏） | `G2`: `True` |
| **D**（4 类归因状态，含孪生 vs 无孪生） | 精确 `(attribution, halt)` | **`5/5`** | `N/A`（能力夹具） | `G4`: `True` |

## 3. 与其他主线及协作流程的衔接

1. **接 `wen/`（《文》懂与说引擎）**：直接消费 `daoli-wen-dong`（`wen_dong_shuo dong --json`）输出的 `ablation_summary` 与墙位掩码（`1=验/2=愿/4=闻/8=运`），通过 `from_wen_dong_json` 区分已证 `Eliminable` 与 `Unread`（`ablate.rs` 表明 `Unread` 是未读通/封存失败，必须落入 `WEI` 而非放行）。
2. **接 `T1-11`（知何时读法丢了承重前提）**：`ProjectionAuditReport` 显式列出缺失承重项与 `NEVER_CERTIFIED_BY_FINITE_LOGS` 标签，防止把有限前缀一致误读为永久成立。
3. **接 `T1-16`（败绩先归因再重建模）**：借助 `twoProjectionAttributionDichotomy`，经验失败时区分三类去向：`VISIBLE_PREMISE_MISMATCH`（已明言前提本身失效，如 `ebs-snow-crab-v1`）、`KER_PI_LANG_HIDDEN_PREMISE`（定位到被省略的形式前提；仅提示补查表达，不保证补齐后模型就成立）、`KER_PI_MODEL_DEFEAT_NO_TWIN`（形式前提皆成立但现实失败、无孪生见证，`halt_verbal_refinement=False`，需审模型可靠性），以及仅在给出结构化 `ModelTwinWitness` 时才触发的 `KER_PI_MODEL_FIBER_COLLAPSE`（`halt_verbal_refinement=True`）。
4. **接 `N1-05`（多步链条接缝审计）**：`_evaluate_seams` 现只做**句法前提名覆盖**（`s2.pre ⊆ s1.post`），不证明逻辑不可推导出，也不构造 Lean 存在性 `SeamLeak` 见证；一旦外部另行给出见证，`seamLeakRefutesAlignment` 保证 `¬ SeamAligned s₁ s₂`。
5. **接跨模型审阅（Opus 5.6 / Astra）**：交付前先过结构化前向检查，排除已知承重省略、墙位漂白与句法缺口，再把跨模型审阅精力留给**前向双投影本身看不见的**模型外假设与共漏风险。

## 4. 诚实限制与未覆盖项

- **共同遗漏天花板（Astra ceiling）**：若 `π_model` 与 `π_lang` **同时**遗漏某个真实世界变量，前向双投影看不到任何内部损失，也**不能**自动发现该变量缺失；只有在经验对抗失败后才能落入 `KER_PI_MODEL_DEFEAT_NO_TWIN`（或具备孪生见证时落入 `KER_PI_MODEL_FIBER_COLLAPSE`）。
- **自由散文边界**：`mirror/boundary_gate.py` 的 Track 2B 撤回与 `DE-34` 保持不变；本模块要求显式结构化输入，不宣称能直接审计未结构化的自然语言。
- **既有切仓遗留缺口**：`wen/bridge/test_frontdoor_and_monitor.py` 依赖切仓前归档的 `daoli.wasm_client`（`wen/bridge/wasm_backend.py:12`），现役 `main` 无法直接运行该旧测试；本次对 `online_monitor.py` 的改动已用 `py_compile` 与 AST 常量检查单独核验。
- **账本克制**：本轮不改动 `docs/LOOP.md` 与任何冻结模块，也不把 `author-built` 受控夹具结果登记为外部现实突破。
