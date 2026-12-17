# 39 · 原生 `M1` 活闭环实现：`daoli-wen-m0` 演化回路、`wen_m0` CLI 与 `mirror/` 不可信草稿桥

> **定位：** 在 [38 · 原生 `M0` 最小动态心核实现](38-native-m0-implementation.zh.md) 的纯 `#![no_std]` 四器官（`stream` / `genesis` / `focusing` / `reality`）基础上，继续遵守 **Route A（零第 5 判型器、`STOP-5`、不修改已有稳定 crate 任何源码）**，落地 `M1` 活演化闭环：真实经验回执解析与反证重开 `ReopenedQue` → `解字`（从 `ScopedCharts` 找回被商压丢弃维）→ MDL 门禁 → `.wenz` 开维与双核校验（`daoli-wen-dong` + `daoli-wen-referee` `daoli-kernel-v2`）→ `Delta::Tui` 单调退役 → `daoli-wen-skin` 中英文往返 → `(C3)` `CutPermit` 落刀与不可信 `S2` 草稿桥 [`mirror/m0_draft_bridge.py`](../../../mirror/m0_draft_bridge.py)。

---

## 一、新增架构与边界守卫

1. **纯净 `#![no_std]` 核层延续：**
   - [`daoli-wen-m0`](../../../wen/crates/daoli-wen-m0/src/lib.rs) 库主体保持 `#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零 `std::`、零 `f32`/`f64`；[`Cargo.toml`](../../../wen/crates/daoli-wen-m0/Cargo.toml) 仅新增同样 `#![no_std]` 的 [`daoli-wen-referee`](../../../wen/crates/daoli-wen-referee/src/lib.rs) 依赖，对冻结文件（`empirical/*`、`mirror/mirror_core.py`、`mirror/action_gate.py`、`daoli-wen-{ti,li,dong,skin,referee}/*`）零修改。
   - **纯 `no_std` JSON 与四元组准入（[`receipt_io.rs`](../../../wen/crates/daoli-wen-m0/src/receipt_io.rs)）：** 实现零浮点扁平对象/字串数组解析器，拒绝畸形 JSON、重复键、科学计数法/浮点（`FloatNotAllowed`）、零分母有理数（`ZeroDenominator`）、未知 Schema（`UnknownSchema`）与状态冲突（`InconsistentStatus`）；支持 `"EBS-SNOW-CRAB-V1-BALANCE-REJECTION"`（精确抽取 `(u64, u64)` 有理数比值及 `Sha256` 原文摘要）、`"m0-receipt/v1"`（`verified` / `stale` / `refuted`）与 `"m0-quad-draft/v1"`（`QuadDraft::into_serial_turn` / `into_cover_patch`，缺任一键或 `!ready_for_s1` 或 `untrusted_source != true` 一律 fail-closed）。
   - **内层演化闭环（[`evolve.rs`](../../../wen/crates/daoli-wen-m0/src/evolve.rs)）：** `evolve_on_collision` 依次落实：
     1. 强制验证输入裁决为 `GroundedVerdict::ReopenedQue` 且 `failed_items` 非空（否则返回 `EvolutionOutcome::RejectedNoCollision`）；
     2. **`解字`：** 读取 `ScopedCharts::dropped_keys()`，要求 `EvolutionProposal::recovered_keys` 完整覆盖已丢弃维（若无丢弃维则要求非空 `explicit_collision_reason`，否则 `RejectedUnsealedOrMdl`）；
     3. **`earns_coalescence`：** 校验整数 MDL 压缩条件（`mdl_after > 0` 且跨越 `reuse_count` 获益）；
     4. **`开维`与重新定证：** 检验旧律 `old_face` 为 `EpochState::Active` 后通过 `admit_wenz` 引入新 `.wenz`，附加已验回执后调用 `daoli_wen_dong::{telescope, situation::{ask, support}, Verdict::recheck}` 及锥内全墙/回执审查（唯一 `定` 且通过则得 `Witness` 与 `sup.posits`/`sup.cone`）；
     5. **`Delta::Tui` 单调退役：** 提交 `Delta::Tui { face: old_face, heir: Some(new_face) }` 并核对 `EpochState::Retired { heir: Some(new_face) }`；
     6. **双语皮层回印：** 调用 `daoli_wen_skin::unit_to_wenz` 同时输出 `Skin::Zh` 与 `Skin::En` `.wenz`；
     7. **纯理抽象与独立双核裁判：** 调用 `daoli_wen_dong::situation::abstract_posits` 将 `验` 前提抽成纯 `理` 条件律（`wall.is_pure_li()`）经 `Delta::Ning` 入库，再经 `daoli_wen_referee::verify_unit_cone`（`daoli-kernel-v2`）独立校验。

2. **`std` CLI 外壳（[`wen_m0.rs`](../../../wen/crates/daoli-wen-m0/src/bin/wen_m0.rs)）：**
   - 编译为独立可执行目标 `wen_m0`，维持 `#![forbid(unsafe_code)]`、零浮点、零外部 CLI 依赖，不污染 `#![no_std]` 库主体；
   - 提供四个子命令：`check-receipt <path.json|->`、`ingest-draft <path.json|->`、`live-evolve <receipt.json>`、`cut-gate --prior-match <true|false> --dims <n> --vocab <n> --turns <n> --sb <none|bijective>`。

3. **`mirror/` 不可信 `S2` 草稿桥（[`m0_draft_bridge.py`](../../../mirror/m0_draft_bridge.py)）：**
   - 纯 Python 标准库、零浮点（`json.loads(..., parse_float=_reject_float_token, parse_constant=_reject_constant_token)`）、零裸 `assert`；
   - 严格守卫反过家家红线：**不猜测、不补全缺失的 `cover` / `prior0` / `alt` / `token`**；无标签自由散文仅映射至 `token`，缺失字段一律置 `null` 并按序记入 `missing_keys`、置 `ready_for_s1: false`、`untrusted_source: true`；附 `inspect_receipt_json` 严格抽取精确有理数串（如 `"28000/2477"`）。

---

## 二、聚焦实测证据（精确命令与观测输出）

> 以下聚焦检验均在 `/Users/ren/theories` 运行，全仓全量 Lean/Cargo 门禁按协作规约留待阶段末统一运行。

1. **`export PATH="$HOME/.cargo/bin:$PATH" && cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0`**
   - [`m0_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m0_gates.rs)：**`26 passed; 0 failed`**（含 `source_hygiene_no_std_no_unsafe_no_floats`、`0.22s`）；
   - [`m1_evolve_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m1_evolve_gates.rs)：**`5 passed; 0 failed`**（`0.43s`）：
     - 读入真实 [`balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json)（`28000/2477`、`1400`、`PREMISE_REJECTED_VERIFIED`）触发 `ReopenedQue` → `解字` 恢复 `non_harvest_mortality` → `evolve_on_collision` → `Delta::Tui`（反测再次引用 `old_face` 报 `CommitError::DepRetired`）→ 中英文 `unit_to_wenz` 分别重新 `parse_wenz` 并发入库解析到同 `new_face` → `daoli_wen_referee::verify_unit_cone` 通过；
     - 负向门禁覆盖：`GroundedDing` 拒演（`RejectedNoCollision`）、低 MDL（`reuse_count = 1`）与漏恢复键拒演（`RejectedUnsealedOrMdl`）、畸形/重复键/浮点/`1e3`/零分母/状态矛盾 JSON 拒收、`QuadDraft::into_serial_turn` 拦截缺失键及伪造 `ready_for_s1: true` / `untrusted_source: false`；
   - [`m1_cli_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m1_cli_gates.rs)：**`5 passed; 0 failed`**（`0.82s`）：
     - `wen_m0 check-receipt` / `live-evolve` 实测真实雪蟹报告及对浮点/`Verified` 无碰撞回执 fail-closed；
     - 通过子进程管道将真实 `python3 -B mirror/m0_draft_bridge.py` 输出接入 `wen_m0 ingest-draft -`：未标四键自由文本（`"ready_for_s1": false`）被 `wen_m0` 拒收并返回非零退出码（`NonEmptyMissingKeys`）；中/英文四键完备草稿均准入 `WorldCell`（`status=ADMITTED`、`stream_verdict=Ding`、`alt_count=2`）并退出 `0`；
     - `wen_m0 cut-gate` 实测验证 `--prior-match false`（`PriorDivergence`）、`--dims 4 --turns 3 --vocab 2`（`BandwidthInsufficient`）、`--sb none`（`SurfaceOnlyUngrounded`）均拒签退出非零，完备参数（`dims=3, vocab=2, turns=3, sb=bijective`）签发 `CutPermit` 退出 `0`；
     - CLI 源码卫生检查确认 `wen_m0.rs` 含 `#![forbid(unsafe_code)]` 且零 `unsafe` / 零 `f32`/`f64`。
2. **CLI 端到端活跑（`live-evolve` 实测关键输出摘要）：**
   - 命令：`cargo run --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0 -- live-evolve empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json`
   - 实测打印：`status=EVOLVED_AND_VERIFIED`、`receipt_schema=EBS-SNOW-CRAB-V1-BALANCE-REJECTION`、`ratio_exact=28000/2477`、`prior_verdict=ReopenedQue(failed=1, RefutedReceipt(28000/2477 > 1/1))`、`jiezi_recovered_keys=non_harvest_mortality`、`retire_seq=8`、`referee_kernel=daoli-kernel-v2`（`referee_root_id=66`、`referee_goals_count=1`、`referee_cert_len=8209`）、`skin_zh_bytes=924` / `skin_en_bytes=1010`、`c3_cut_permit=dims:3,turns:3,vocab:2,...`、`world_cell_cut_verdict=Ding`、`world_cell_alive=false`。
   - 另实测管道：`python3 -B mirror/m0_draft_bridge.py --text "Closed bay balance failed." | cargo run -q --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0 -- ingest-draft -` → 退出码 `2`（`NonEmptyMissingKeys(["cover", "prior0", "alt"])`）；四键完备英文稿管道 → `status=ADMITTED`、`stream_verdict=Ding`。
3. **Python 桥单测（`python3 -B -m unittest discover -s mirror/tests -p "test_m0_draft_bridge.py" -v`）：**
   - [`test_m0_draft_bridge.py`](../../../mirror/tests/test_m0_draft_bridge.py)：**`Ran 10 tests in 0.234s` — `OK`**（涵盖 AST 零裸 `assert`/零浮点/零真除法扫描、自由文本不猜测、空输入缺 `token`、中英四键、CLI `--text`/`--file`/`-`/`--strict` 及真实雪蟹报告 `"28000/2477"` 抽取与浮点 JSON 抛 `ValueError`）。
4. **静态切面校验（`python3 -B -O wen/scripts/cutover_verify.py --static-only`）：**
   - **`13 / 14` 项通过**：`relative_links`（`canonical_files_checked: 234`、`links_checked: 9140`、`broken_count: 0`）、`frozen_kernel_sha256`、`secrets`、`lean_location_firewall`、`front_door_isolation`、`loop_ledger`、`history_integrity`、`formal_sitop_wire_parity`、`anchor_registry`、`wen_bridges_ledger` 等 `13` 项均 `ok: true`；
   - 唯一未过项为 `formal_check_architecture`（报错来自本轮未改动的既有文件 `formal/Dao/Core/NondetSerialSync.lean:603: banned session-style declaration prefix in 'nat_add_succ_right'`）。

---

## 三、诚实不宣称范围（Non-Claims）与 `M2` 下一步

1. **非自然语言自动演化器：** `live-evolve` 当前在遇到 `ReopenedQue` 碰撞时，驱动的是显式结构化的 `EvolutionProposal`（例如雪蟹闭湾模型向开湾模型 `OPEN_BAY_EVOLVED_WENZ` 演化），**并不宣称**从原始自然语言或任意未知外部 CSV 自动综合出全新归纳类型与证明项。
2. **仅覆盖单机单进程 CLI：** `wen_m0` 负责验证本地单次回执检验、不可信草稿准入与单碰撞演化闭环；跨进程分布式竞争协调、自动外部观测器调度器（定期抓取新鲜实证文件刷新 `EmpiricalReceipt`）以及自动将多份外部碰撞提议交由人类或更深层搜索筛选的机制，留作 **`M2` 阶段范围**：
   - 将 `M2` 对接真实外部观测刷新任务与结构化提议生成器（仍受 `QuadDraft` + `evolve_on_collision` + `(C3)` `CutPermit` 硬门约束）；
   - 保持 [`m0_draft_bridge.py`](../../../mirror/m0_draft_bridge.py) 严格处于不可信 `S2` 草稿位阶，绝不绕过四元组准入门直接落刀 `WorldCell::irrev_cut`。
