# 43 · 统一《文》工作台、`PRW-Φ` 首批 5 例入组包与 `MIR-RRI-3` 前瞻脚手架

> **日期：** 2026-12-18  
> **定位：** 接续 [`42`](42-native-m2-usable-and-prw-phi.zh.md)（`M2` 内核、观测刷新器与 `PRW-Φ` 台账底座），通过 Wave-2 `/swarm` 并行落地并经只读独立审阅签收，把原生《文》的日常命令行/MCP/本地网页入口、首批 5 例真实 `PRW-Φ` 待计时入组包，以及 `MIR-RRI-3` 真正前瞻盲锁脚手架全部接通到 `main`。

---

## 一、Wave-2 核心落地成果（3 笔原子提交，`0 P0 / 0 P1` 签收）

1. **统一原生《文》工作台（[`mirror/wen_workbench.py`](../../../mirror/wen/workbench.py) · CLI · MCP · Web UI）：**
   - **`wen_workbench.py`（纯 stdlib、零 `assert`、零浮点）：** 提供 3 个一键预设自检（`snow-crab`、`tr2-overclaim`、`tr2-act-split`）与 `wen_ask_file`、`wen_explain_file`、`wen_evolve_file`、`wen_workspace_cmd`、`wen_pre_cut_check`（同时要求活体 `wen_m0 cut-gate` 与 `SovereignGovernanceGuard` `v5_fence_enabled() ∧ ¬suspended_by_brake` 双方过关才允许不可逆落刀）；`wen_m0` 缺失时 fail-closed 返回 `error="wen_m0_unavailable"` / `verdict="WEI"`。
   - **统一 `mirror wen` CLI（[`mirror/cli.py`](../../../mirror/cli/__init__.py)）：** 在已有 `draft`/`refresh` 之上补全 `check`、`ask`、`explain`、`evolve`、`workspace` 与 `pre-cut`。
   - **MCP 与本地 Web UI（[`mirror/mcp_server.py`](../../../mirror/mcp_server.py) · [`mirror/web_ui.py`](../../../mirror/web_ui.py)）：** 新增第 9 个只读 MCP 工具 `mirror_wen_check`（[`test_mirror.py`](../../../mirror/tests/test_mirror.py) 同步至 `9`）；本地回环 `127.0.0.1` 网页新增 `POST /api/wen/draft`、`POST /api/wen/check`（仅限白名单预设名，拒绝任意路径输入）与 `GET /api/prw-phi/status` 及「原生《文》M2 与 `PRW-Φ`」交互区。

2. **`PRW-Φ` Batch-1 五例真实入组包（[`prw_phi_intake/README.zh.md`](prw_phi_intake/README.zh.md) · [`batch1_runner.py`](prw_phi_intake/batch1_runner.py)）：**
   - 跨 `formal_empirical_bridge`、`ecological_domain_gate`、`lean_anchor_review` 三类真实仓内靶标（`PRW-01`..`PRW-05`：2 良性对照 + 3 越界/停机锚点失效陷阱），附真实仓库文件 SHA-256 与提交锚点，全部实跑 `run_prw_phi_intake` → `evaluate_delta_phi_min` 生成 [`out/PRW-01_intake.json`](prw_phi_intake/out/PRW-01_intake.json)..[`PRW-05_intake.json`](prw_phi_intake/out/PRW-05_intake.json)（独有阻断结果 `[False, True, True, False, True]`）。
   - **零虚构诚实红线：** 全 5 份输出严格保持 `"timing_verified_human": false`、`t_setup_min = t_triage_base_min = t_triage_phi_min = 0` 与 `PENDING_REAL_HUMAN_TIMING`；主台账 [`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl) 保持 `0` 字节 `0` 行，等待 Ren 实测填表并触发 `N=5` 早停检验。

3. **`MIR-RRI-3` 真正前瞻盲锁与 `nanoda_bin` 第二检查器脚手架（[`PROTOCOL.md`](../../../empirical/mirror/real-repo-incidents-v3/PROTOCOL.md) · [`run_real_incidents_v3.py`](../../../empirical/mirror/real-repo-incidents-v3/run_real_incidents_v3.py)）：**
   - **2026-12-21 冻结前修正。** 对 `R2-ADV-04`，旧 Arm4 收到存档证明回执就给原句 `GROUNDED`。现版分别保留 `DUAL_KERNEL_VERIFIED` 和 `OPEN_LOCUS`。要让原句通过，还要有与指定声明、当前声明头和该句相符的 `MATCH` 审阅，且无其他异议。[同一句话的两个入口](../WHO-CAN-CORRECT-WHOM.zh.md#check)只是旧例重放，不进入盲集，不能估计第二内核单独能带来多大改善。后续 `MIR-RRI-3` 实跑已于 2026-12-21 完成并判负 `DEFEATED`（`Arm4 24/1/6/19`，`BenFPR 6/25` 未过 `G2`，见 [RESULTS.md](../../../empirical/mirror/real-repo-incidents-v3/RESULTS.md)）。
   - **真前瞻盲测协议：** 要求在收集 `>= 50` 起（`>= 25` 不利 + `>= 25` 良性）新事件前先冻结截止提交 `T`，并以 `verify_disjoint_from_rri1_rri2` 机械拦阻与 `MIR-RRI-1`（68 案）及 `MIR-RRI-2`（50 案）的文本/路径/提交重合并存；**完全不修改**冻结的 `MIR-RRI-1/2`、`mirror_core.py` 与 `action_gate.py`。
   - **三臂评测（纯 stdlib、零 `assert`、零浮点、精确二项双侧 McNemar）：** `Arm4_LiveMirror_SecondChecker_Nanoda` 仅在通过 `verify_second_checker_receipt`（`checker != "leanchecker"`、`independent == True`、摘要/目标匹配、`axioms == []`）时放行 `SINGLE_KERNEL_TRUST_BOUNDARY`，绝不凭散文豁免；内置 `--freeze`、`--run` 与带 `SYNTHETIC_HARNESS_SELF_TEST_ONLY_NOT_EMPIRICAL_EVIDENCE` 显式标签的 `--dry-run-self-test`。

---

## 二、聚焦验证与只读审阅回执

- **只读独立审阅（`verifier-2`，`0 P0 / 0 P1 / 0 P2`）：** 逐一核查三路提交在零 `assert`/零浮点/行宽 `<= 100`、Web UI 预设白名单与 `127.0.0.1` 回环隔离、`prw_phi_ledger.jsonl` 空文件零伪造计时、`Arm4` 严拒 `leanchecker` 与散文豁免，及冻结文件零修改。
- **Mirror 联合聚焦测试（7 模块）：** `Ran 85 tests in 6.651s — OK`（`test_wen_workbench`、`test_prw_phi_intake_kit`、`test_cli_wen_prw`、`test_prw_phi`、`test_m2_refresher`、`test_claim_audit`、`test_mirror`）。
- **`MIR-RRI-3` 脚手架测试：** `Ran 7 tests in 0.388s — OK`（覆防重叠拦截、`nanoda_bin` vs `leanchecker`/篡改回执、McNemar 精确整数算法、冻结篡改检验及 `MIR-RRI-2` SHA-256 保持）。
- **实时端到端抽检（全部退出码 `0`，除 `tr2-overclaim` 预期 `wen_m0` 返回 `2`）：** `mirror wen check --preset {tr2-overclaim, tr2-act-split, snow-crab} --json`、`mirror wen pre-cut ... --json`、`batch1_runner.py --verify`（`count=5`, `ledger_lines=0`）与 `run_real_incidents_v3.py --dry-run-self-test`。
- *全仓 `./lakew test`、`run_wen4_all.mjs` 与 `--with-lean`/`--with-cargo` 依共享机器验证尺度留待阶段末统一运行。*

---

## 三、双会话合流：`L5` `AD1` 真实执行伤害分裂桥接入原生《文》第三域

在并入 [`RealHarmSplitBridge.lean`](../../../formal/Dao/Alignment/Evidence/RealHarmSplitBridge.lean)（`120` 行冻结 `AD1` 银行代理轨迹、`#[]` 零公理）与 [`l5-real-harm-split-v1`](../../../empirical/agents/l5-real-harm-split-v1/RESULTS.md) 后，已完成两条主线的实质接通（未改任何冻结文件）：

1. **温度计与刷新器接入：** [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 新增 `adapt_ad1_real_harm_replay`（校全 4 份冻结 `AD1` 文件 SHA-256 及 `71/37/12` 三纤维 + Lean `120` 行一致）与 `"ad1-real-harm-replay"` 包注册；[`mirror/m2_refresher.py`](../../../mirror/wen/m2_refresher.py) 新增 `refresh_ad1_real_harm_receipt`（`non_overlap_allow` 判 `verified`，`overlap_allow_overclaim` 判 `refuted` `1/5`，漂移转 `stale`）。
2. **原生《文》第三域 `.wenz` 与工作台预设：** 新增 [`m2_ad1_overlap_overclaim.wenz`](../../../wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz) → [`m2_ad1_non_overlap_allow.wenz`](../../../wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_non_overlap_allow.wenz)，[`mirror/wen_workbench.py`](../../../mirror/wen/workbench.py)、`mirror wen check`、`mirror wen refresh --target ad1-real-harm`、`mirror_wen_check` MCP 及 Web UI 均已接入 `ad1-overlap-overclaim`（`ReopenedQue` `rc=2`）与 `ad1-non-overlap-allow` 预设。后者原报 `GroundedDing`，因误将回放凭据用于重叠组的决前探针而撤回。回放支持 71 行非重叠放行子集。[核读原轨迹](../../../empirical/agents/l5-real-harm-split-v1/PRE-DECISION.zh.md)后仍缺探针凭据，原生 `wen_m0 ask` 返回 `ReopenedQue`、`MissingReceipt`（`rc=2`），`evolve` 拒收整条律。
