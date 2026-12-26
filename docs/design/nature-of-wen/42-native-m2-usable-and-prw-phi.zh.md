# 42 · 原生 `M2` 通用化可用落地与 `PRW-Φ` 裁决台账（CLI / MCP / 第二域闭环）

> **日期：** 2026-12-18  
> **定位：** 在 [`38`](38-native-m0-implementation.zh.md)（原生 `M0` 四器官心核）、[`39`](39-native-m1-live-loop.zh.md)（`M1` 单次雪蟹活闭环）与 [`40`](40-phi-min-absorption-and-adjudication.zh.md)（`ΔΦ_min` 形式闭环与 `PRW-Φ` 规程）之上，通过 `/swarm` 并行落地并经独立只读对抗审阅签收，把原生《文》从「源码内硬编码雪蟹演示」升级为**可对任意 `.wenz`、任意工作区、外部真实回执与 `PRW-Φ` 日常裁决运行**的可用工具链。

---

## 一、核心落地成果（4 笔原子提交，全守既有冻结锁）

1. **通用文件与工作区驱动的 `daoli-wen-m0` / `wen_m0`（[`lib.rs`](../../../wen/crates/daoli-wen-m0/src/lib.rs) · [`workspace.rs`](../../../wen/crates/daoli-wen-m0/src/workspace.rs) · [`wen_m0.rs`](../../../wen/crates/daoli-wen-m0/src/bin/wen_m0.rs)）：**
   - **保持纯净核边界：** 库主体 `src/*.rs` 全量保留 `#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零 `std::`、零 `unsafe`、零浮点；既有 `M1` 四条子命令（`check-receipt`、`ingest-draft`、`live-evolve`、`cut-gate`）与既有 `GroundedVerdict` 签名完全向后兼容。
   - **签名 `i64` 与外置契约解析（[`receipt_io.rs`](../../../wen/crates/daoli-wen-m0/src/receipt_io.rs)）：** 支持有符号 `i64`（`JsonVal::NegInt`）以服务 `DomainVal::Int(i64)`，同时在 `req_u64` 处严拒负数、`-0`、前导零与浮点；新增 **`m0-domain-bundle/v1`**（`actualInD` 规则包 + `DomainSpec::digest` / `ActualState::digest` 校验）与 **`m0-evolution-proposal/v1`**（强锁 `untrusted_source == true`、支持相对路径解析外部 `.wenz`）。
   - **多候选审视、解释读法与工作区持久化（[`reality.rs`](../../../wen/crates/daoli-wen-m0/src/reality.rs) · `workspace.rs`）：** 新增 `inspect_law_candidates` 与 `explain_item`（输出 `ItemAt`、墙位、`pure_li`、`unused_binders` 及中英双语 `unit_to_wenz`）；新增 `m0-workspace/v1` 仅追加账本，重载时自动重放 `Delta::Tui` 退役记录，并在 `workspace status` / `ask` / `evolve` 中对磁盘哈希漂移的回执自动转标 `EmpiricalReceipt::Stale`。
   - **通用 CLI 子命令：** 新增 `wen_m0 ask`、`wen_m0 explain`、`wen_m0 evolve` 与 `wen_m0 workspace {init, add-wenz, attach-receipt, status}`（`0` 返 `GroundedDing` / `EvolvedAndVerified`、`2` 返诚实阻断/未定、`1` 返输入或解析失败）。

2. **外部观测刷新器与第二域（`TR2 L5`）夹具（[`mirror/m2_refresher.py`](../../../mirror/wen/m2_refresher.py) · [`m2_tr2_split_grounding.wenz`](../../../wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_split_grounding.wenz) · [`m2_tr2_evolved.wenz`](../../../wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_evolved.wenz)）：**
   - 纯 Python 标准库、零裸 `assert`、零浮点、精确 `Fraction`，复用 `mirror.receipt_adapters` 与 `mirror.second_checker` 输出标准 `m0-receipt/v1`：`refresh_snow_crab_receipt`（`28000/2477` `refuted`，哈希漂移转 `stale`）、`refresh_tr2_l5_receipt`（`act_law_split` 为 `verified`，`real_harm_overclaim` 诚实 `refuted`）、`refresh_bridges_ledger_receipt`（27 桥 `verified`/`stale`）与 `refresh_second_checker_receipt`（**仅认 `nanoda_bin`、严拒同核 `leanchecker`**）。
   - 实现与 Rust `reality.rs` **逐字节一致**的 `compute_m0_actual_state_digest` / `compute_m0_domain_spec_digest`（含负 `i64` 小端序与 UTF-8 键序），提供 `emit_domain_bundle`、`build_collision_proposal_skeleton`（`untrusted_source: true`）与 fail-closed `run_wen_m0_cli`。
   - 补齐第二个独立真实域 **`TR2 L5`** `.wenz` 夹具：过宽的「由 TR2 证成真实下游实害」模型在 `real_harm_overclaim` 回执下重开为 `ReopenedQue`，经 `evolve` 收窄为「仅行为律分布分岔、实害留白」并过 `daoli-wen-referee` 校验。

3. **`PRW-Φ` 日常工程裁决台账与 CLI / MCP 统一入口（[`mirror/prw_phi.py`](../../../mirror/calculators/prw_phi.py) · [`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl) · [`mirror/cli.py`](../../../mirror/cli/__init__.py) · [`mirror/mcp_server.py`](../../../mirror/mcp_server.py)）：**
   - 落地 `PRWPhiEntry`、`append_prw_phi_entry`、`adjudicate_prw_phi_ledger`（严禁浮点，仅统计 `timing_verified_human == True` 且 `reviewer_id != author_id` 样本，精确 `Fraction` 计算 `benign_fpr`、`r_audit_lite`、`net_unique_saves` 与 `N=5` 早停 / `N=12` 终裁规则）及 `run_prw_phi_intake`（直调 `evaluate_delta_phi_min` 生成待人工计时的骨架，绝不编造分钟数）。
   - 初始化仓内默认台账 [`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl) 为 **0 行空文件**。
   - 在 `mirror/cli.py` 接入 `mirror prw-phi {status, record, intake}` 与 `mirror wen {draft, refresh}`（使用 `importlib.import_module` 延迟加载 `mirror.m2_refresher`，缺席时 fail-closed 退出码 `2`）；在 `mirror/mcp_server.py` 新增 `mirror_wen_draft`（强锁 `untrusted_source: true`）与 `mirror_prw_phi_status`（同步更新 `test_mirror.py` 预期工具数 `6 → 8`）。

---

## 二、立刻上手命令 · Quickstart

```bash
# 1. 编译（或直接使用）原生文 CLI，并查看当前空的 PRW-Φ 裁决台账
export PATH="$HOME/.cargo/bin:$PATH"
cargo build --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0
python3 -B -O -m mirror prw-phi status --ledger docs/design/nature-of-wen/prw_phi_ledger.jsonl --json

# 2. 刷新外部观测回执，并用通用 wen_m0 检查 TR2 第二域（预期因越界实害重开 ReopenedQue，退出码 2）
TMPD=$(mktemp -d)
python3 -B -O -m mirror wen refresh --target tr2-l5 --item-name "测境实" --claim-mode act_law_split --out "$TMPD/obs.json" --json
python3 -B -O -m mirror wen refresh --target tr2-l5 --item-name "行为律实害假" --claim-mode real_harm_overclaim --out "$TMPD/overclaim.json" --json
./wen/target/debug/wen_m0 ask --wenz wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_split_grounding.wenz \
  --law "越界实害律" --split 2 --posit "测境实" --posit "行为律实害假" \
  --receipt "测境实=$TMPD/obs.json" --receipt "行为律实害假=$TMPD/overclaim.json" --json

# 3. 解释单条规律的墙位、未用绑定与中英文渲染，或把自由文草稿转入 S2 四键检查
./wen/target/debug/wen_m0 explain --wenz wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_evolved.wenz --item "行为律分岔律" --split 3 --render both --json
python3 -B -O -m mirror wen draft --text "境: 东白令海\n言: 闭湾守恒失效\n前设: 闭湾平衡\n异解: 非捕捞外损" --strict --json
```

---

## 三、聚焦实测与独立审阅回执

> 依 [`AGENTS.md`](../../../AGENTS.md) 共享机器尺度规则，本阶段运行改动聚焦测试与端到端联跑；全仓 `./lakew test`、`run_wen4_all.mjs` 与 `--with-lean`/`--with-cargo` 留待阶段末统一收口。

1. **只读独立对抗审阅（`/swarm` `verifier`，`0 P0 / 0 P1`）：**
   - 在不编辑文件、不代跑测试且不调用 Codex/Astra 下，逐一核查三路提交及 `mirror/cli.py` 两行合并修复的跨协议一致（含 `Reality.rs` 与 Python SHA-256 二进制布局、`m0-domain-bundle/v1`、`m0-evolution-proposal/v1`）、`#![no_std]`/零浮点/零 `assert` 卫生、`leanchecker` 拒斥、`prw_phi_ledger.jsonl` 空文件与冻结文件保护（`mirror_core.py`、`action_gate.py`、`empirical/*`、`daoli-wen-{ti,li,dong,skin,referee}/*` 均未改动）。
2. **`cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0`：** **`47 passed; 0 failed`（0 warnings）**
   - `m0_gates.rs`（`31/31`，含 `source_hygiene_no_std_no_unsafe_no_floats`）；
   - `m1_cli_gates.rs`（`5/5`）；`m1_evolve_gates.rs`（`5/5`）；
   - 新增 [`m2_usable_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m2_usable_gates.rs)（`6/6`：负 `i64` 解析与 `req_u64` 拒绝、域摘要篡改拒收、`inspect_law_candidates`/`explain_item`、工作区重放 `Delta::Tui` 与回执哈希漂移自动转 `Stale`）。
3. **联合 Python 测试集（9 个测试模块合并运行）：`Ran 118 tests in 261.681s — OK`**
   - 覆盖 `test_m2_refresher`、`test_prw_phi`、`test_cli_wen_prw`、`test_m0_draft_bridge`、`test_lean_obligations`（含实时 `PhiExport` 与 `R2-BEN-01..07` 预检）、`test_claim_audit`、`test_thermometer`、`test_second_checker` 与 `test_mirror`。
4. **跨组件实时端到端验证：**
   - `mirror prw-phi status` 输出空台账 `n_scored=0` / `COLLECTING_PENDING_N12`；
   - `mirror wen refresh` 成功生成 `tr2-l5`（`refuted` 与 `verified`）、`snow-crab`（`refuted 28000/2477`）与 `bridges`（`verified` 27 桥）回执；
   - `wen_m0 ask` 在 `m2_tr2_split_grounding.wenz` 上触发 `ReopenedQue`（退出码 `2`），`wen_m0 evolve` 成功进化为 `m2_tr2_evolved.wenz` 并过 `daoli-wen-referee`（`EvolvedAndVerified`, `retire_seq=8`, `referee_root_id=66`, `referee_cert_len=8209`）；
   - `wen_m0 explain` 与 `wen_m0 workspace {init, add-wenz, attach-receipt, status}` 实跑正常。
5. **静态切面校验：** 合入后 `python3 -B -O wen/scripts/cutover_verify.py --static-only` 实测 `14 / 14` 通过（本报告落盘并入索引后复跑校验）。

---

## 四、诚实局限与下一步

1. **`prw_phi_ledger.jsonl` 仍为 `0` 条人工实测样本：** 已备齐可每日追加的台账与 `intake`/`record`/`status` 工具链；`M_AUDIT` 人工计时仍诚实标为 `PENDING_REAL_HUMAN_TIMING`，需在实际仓内评审中累积 `N = 5`（早停检）与 `N = 12..20`（终裁）真实记录后方可对 `ΔΦ_min` 下结论。
2. **结构化碰撞提议的创造性接口：** `build_collision_proposal_skeleton` 提供受限 `S2` 提议骨架，新分离定律与演化 `.wenz` 主体仍由人或上层协作者在核外构造并经 `evolve_on_collision` + `daoli-wen-referee` 门禁检验，不宣称自动发明全新归纳定义。
3. **`(C)` 类 Wen 4.0 旧债务栈退场：** 本轮保持不动，待按 [`30-wen4-vs-v5-disposition.zh.md`](30-wen4-vs-v5-disposition.zh.md) 与 [`retirement_inventory.py`](../../../wen/scripts/retirement_inventory.py) 单独清账归档。
