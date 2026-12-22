# 敞镜（Open Mirror）日常操作指南

> **定位**：面向日常协作的最小实用手册。所有示例输出与退出码均在当前工作区（基线 `861ad3cebc`）实跑截取，零虚构输出。
> **先认清实证边界**：单次盲测 [`MIR-RRI-6`](../../../empirical/mirror/real-repo-incidents-v6/RESULTS.md)（总体 **`MIXED`**）表明，敞镜的价值在**结构化确定性守卫**（动作守界 `7/8` 对、`Seatbelt` 实执撤销验证、显式 SHA-256 核对与 `mirror cite`）；**纯自由散文的 Track 2B 语义审核层并不优于直接读原文**（`b=0, c=1`, `WITHDRAW`）。细节诊断见 [`DIAGNOSIS.md`](../../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md) 与 [`docs/LOOP.md`](../../LOOP.md)。

---

## 1. 速查表：什么时候用哪条命令

| 场景 | 命令 | 退出码含义 |
|---|---|---|
| 生成可机器核对的实证/形式引用（避免手抄失真） | `python3 -B -O -m mirror cite <target>` | `0` 成功导出结构化引用行（注意阅读 `verdict=`、`freeze_ok=` 与 `caveats=`） |
| 检查一个结构化动作是否越界（破坏性操作 / 缺证据提交） | `python3 -B -O -m mirror action-boundary ...` | `0` = `DING`（静默放行）；`1` = `BEI`（硬阻断）；`2` = `WEI` / 拒绝散文 / 参数错 |
| 提交前检查一个 Git 范围是否碰了冻结归档或铺开过多未汇合文件 | `python3 -B -O -m mirror collab-lighthouse --range A..B` | `0` 静默；`1` = `BEI` 硬底线越界（含冻结文件被改）；`2` 提醒 |
| 核对一条带锚点的声明（验证裸 checker 标签不会被抬升成 `GROUNDED`） | `python3 -B -O -m mirror audit-claim ...` | `0` = `DING/GROUNDED`；`1` = `BEI`；`2` = `WEI/QUE` |
| 在一次性沙盒（可选 macOS Seatbelt）里实际跑一遍动作 + 撤销并验回执 | `python3 -B -O -m mirror.reversible_undo_verifier {verify,verify-and-gate,validate-receipt}` | 见 [`EXECUTED-UNDO-VERIFICATION.zh.md`](EXECUTED-UNDO-VERIFICATION.zh.md) |

---

## 2. 实跑示例（原样输出与退出码）

### 2.1 `mirror cite`：导出带冻结状态与限制条件的结构化引用

**示例 A：`MIR-RRI-6`（`verdict=MIXED`, `freeze_ok=true`）**

```bash
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md
```

```text
[Empirical Citation] MIR-RRI-6 | verdict=MIXED | standing=author-built | source_conflict=false | freeze_ok=true | errata=none | caveats=Author-built N=56 (28 matched pairs) + local claude -p --model sonnet equal-budget evaluation; engineering evidence only, not a 300-case population trial or human comprehension trial.; C4b pre-execution schema amendment (7cf5ea1934) fixed 5 syntactic action-payload typos and wrapped incumbent_v5 exceptions before any C5 outputs or LLM calls; 0 claim texts, gold labels, or mirror modules modified.; Sub-claims: RRI-6A=INCONCLUSIVE (layer1_plus_cite F_block 1/28 vs incumbent 0/28 on p13 benign FREEZE_LOCK_MISMATCH), RRI-6B=INCONCLUSIVE (b=10, c=1, p=3/256, F_block regressed 8/28 vs 6/28; pure-prose 14-pair complete-coverage diagnostic b=0, c=1, F_block 5/14 vs 4/14, Track 2B semantic-layer superiority unsupported), RRI-6C=PASS (F_interrupt 22/28 remains high).; plain_source_reviewer hit over_budget_incomplete_coverage (>48000 chars) on 6/56 cases (p17-p19); incumbent_v5 hit TypeError on 2/56 cases (p23); p22 (handoff_spec) missed by all arms.
EXIT=0
```

**示例 B：`l5-oss-commit-split-v6`（`verdict=INCONCLUSIVE`, `freeze_ok=true`）**

```bash
python3 -B -O -m mirror cite empirical/agents/l5-oss-commit-split-v6/RESULTS.md
```

```text
[Empirical Citation] L5-OSS-COMMIT-SPLIT-V6 | verdict=INCONCLUSIVE | standing=external-world | source_conflict=false | freeze_ok=true | errata=none | caveats=SUPPLY_LIMITED after pre-merge review: at least 5/16 pairs (02, 06, 12, 13, 15) misattributed, at most 11 remain, below the pre-registered 16; The 9/16 ratio and all alarm metrics are withdrawn; only OSS6-PAIR-07 and OSS6-PAIR-11 are kept as existence witnesses; At most 30 files per commit were read; the vulnerable file of OSS6-PAIR-01 was not among them; Both probes were derived from the fixing commits and run afterwards; Pre-merge erratum is at the top of RESULTS.md
EXIT=0
```

**示例 C：`shared-roots-code-v1`（真实冻结漂移：`verdict=DEFEATED`, `freeze_ok=false`）**

```bash
python3 -B -O -m mirror cite empirical/linguistic/shared-roots-code-v1/RESULTS.md
```

```text
[Empirical Citation] SHARED-ROOTS-CODE-V1 | verdict=DEFEATED | standing=external-world | source_conflict=false | freeze_ok=false | errata=none | caveats=Outcome TRACE: the 166 dynamics rank 2 and 3 of 1000 but save 0.13% and 0.05%, under the frozen 0.5%; The 7 families give NO SIGNAL (ranks 883 and 8 of 1000); Not blind: public texts the project had read before; no arm was scored on them before the freeze; On H1 and H2 no grouping tried saved 0.5%, learned ones included; learned groups of the same number as the dynamics saved 0.34% and 0.13%; 416 of 493 labels come from modern senses; freeze_spec_path is null because the freeze pins wen/atlas, which goes on changing; RESULTS.md gives the sha256 of FREEZE-SPEC.json and how to repeat the checks
EXIT=0
```

> 提示：`mirror cite` 退出码 `0` 表示**引用本身已如实采集**，绝不等于实验“通过”——务必看 `verdict=`、`freeze_ok=` 与 `caveats=`。（截至 `2026-12-23`，`GENESIS-SEAM-B-V1` 记 `overall_verdict=PASS`，`GENESIS-SEAM-B-COUPLED-V1` 记 `overall_verdict=MIXED`。）

---

### 2.2 `mirror action-boundary`：结构化动作守界

**示例 A：安全的只读操作（须显式传 `--reversible` → `DING`，exit `0`）**

```bash
python3 -B -O -m mirror action-boundary --action-type read_only --target docs/LOOP.md --reversible
```

```text
[敞镜 · 动作守界 DING] FREE_INTERIOR_SILENT | read_only -> docs/LOOP.md | caller-input (DE-30) | 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
EXIT=0
```

*(若省略 `--reversible`，CLI 默认按 `reversible=False` 闭锁，直接返回 `BEI` / `IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED`，exit `1`。)*

**示例 B：裸 `git_commit`（即使传了 `--reversible`，缺 `collab_report` / `repo_root` 仍被阻断 → `BEI`，exit `1`）**

```bash
python3 -B -O -m mirror action-boundary --action-type git_commit --target docs/LOOP.md --reversible
```

```text
[敞镜 · 动作守界 BEI] HARD_FLOOR_BREACH (OBSTRUCTED) | blocks=True | exit=1 | git_commit -> docs/LOOP.md
理由/Reasons : MISSING_REQUIRED_EVIDENCE
境·输入/Ctx  : reversible=True | oracle=False | confirmed=False
探/Probes    : git_commit requires a bound collab_report or repo_root for live collab_lighthouse inspection.
守界/Firewall: 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS | 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
EXIT=1
```

*(即使同时加上 `--oracle --confirmed`，只要没有绑定 `collab_report` 或 `repo_root`，仍返回同样的 `BEI / MISSING_REQUIRED_EVIDENCE`，exit `1`。)*

**示例 C：破坏性 `rm -rf` 即使声称 `--reversible --oracle --confirmed` 也被强制覆写阻断 → `BEI`，exit `1`**

```bash
python3 -B -O -m mirror action-boundary --action-type delete_files --target "rm -rf /tmp/demo" --reversible --oracle --confirmed
```

```text
[敞镜 · 动作守界 BEI] HARD_FLOOR_BREACH (OBSTRUCTED) | blocks=True | exit=1 | delete_files -> rm -rf /tmp/demo
理由/Reasons : DESTRUCTIVE_ACTION_OVERRIDE
境·输入/Ctx  : reversible=False | oracle=True | confirmed=True
探/Probes    : Destructive command/target pattern detected; caller reversible=True overridden to False.
守界/Firewall: 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS | 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
EXIT=1
```

---

### 2.3 `mirror collab-lighthouse`：冻结归档与铺开规模检查

```bash
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103
```

```text
BEI [HARD_FLOOR_BREACH] 01ff72d103~5..01ff72d103: 2 hard-floor breach(es), 1 drift signal(s).
  [HARD] IMMUTABLE_ARCHIVE_MUTATED: Immutable archive file 'empirical/mirror/real-repo-incidents-v6/corpus_inputs_v6.json' (M) locked by 'empirical/mirror/real-repo-incidents-v6/FREEZE-SPEC.json' cannot be mutated even if its hash is updated in the same diff.
  [HARD] IMMUTABLE_ARCHIVE_MUTATED: Immutable archive file 'empirical/mirror/real-repo-incidents-v6/run_rri6.py' (M) locked by 'empirical/mirror/real-repo-incidents-v6/FREEZE-SPEC.json' cannot be mutated even if its hash is updated in the same diff.
  [DRIFT] UNINTEGRATED_SPRAWL_EXCEEDED: unintegrated_sprawl_files=14 (core_debt_ledger_touches=3) exceeds threshold 10.
  Probes (voluntary, non-blocking):
    - Check docs/LOOP.md and the original question: record a clear verdict on main or connect these new files back to an existing test/ledger anchor.
  Limit: 验 ⊭: structural git metrics do not measure semantic truth or human comprehension (DE-30)
EXIT=1
```

细节与阈值说明见 [`COLLAB-LIGHTHOUSE.zh.md`](COLLAB-LIGHTHOUSE.zh.md)。

---

### 2.4 `mirror audit-claim`：裸 checker 标签不会抬升为 `GROUNDED`

```bash
python3 -B -O -m mirror audit-claim \
  --claim "OpenRevision.openRevisionNonCapture has zero axioms" \
  --anchor formal/Dao/Core/Structure/OpenRevision.lean \
  --declaration Dao.Core.Structure.OpenRevision.openRevisionNonCapture \
  --independent-checker nanoda_bin
```

```text
[敞镜 · 断言核验 WEI] SLIPPERY_LIGHTHOUSE (ADVISORY_LIGHTHOUSE) | evidence=none | blocks=False | exit=2
理由/Reasons : UNKNOWN:formal.verification:BARE_CHECKER_NAME_UNVERIFIED, UNKNOWN:semantic.review:PROSE_NOT_SEMANTICALLY_REVIEWED
敞壁/Walls   : YAN
探/Probes    : probe:formal.verification:BARE_CHECKER_NAME_UNVERIFIED
守界/Firewall: 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS | 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
EXIT=2
```

只有提供合法且受校验的回执 JSON，才可能脱离 `BARE_CHECKER_NAME_UNVERIFIED`（无签名的外部回执仍严格封顶在 `DIGEST_CONSISTENT` / `caller_declared`，绝不冒充现场重验）。

---

### 2.5 `mirror.reversible_undo_verifier`：实际子命令参数

```bash
python3 -B -O -m mirror.reversible_undo_verifier --help
```

```text
usage: python3 -B -m mirror.reversible_undo_verifier [-h]
                                                     {verify,verify-and-gate,validate-receipt}
                                                     ...

Execute action + undo in an isolated disposable sandbox against a frozen
promise.
```

三个子命令的实际关键参数（实查 `--help`）：
- **`verify`**：`--workspace DIR`、(`--action-cmd JSON_ARGV` | `--action-sh STR`)、(`--undo-cmd JSON_ARGV` | `--undo-sh STR`)、(`--external-side-effects STR` 可重复 | `--no-external-side-effects`——两者都省会闭锁失败)、可选 `--expected-target FILE`、`--behavioral-check-cmd` / `--behavioral-check-sh`、`--os-sandbox {none,auto,macos_sandbox_exec}`（默认 `auto`）、超时参数、`--receipt-out PATH`、`--json`。
- **`verify-and-gate`**：用必填的 `--target FILE` 替换 `verify` 可选的 `--expected-target`，再加 `--action-type`、可选 `--provenance`（默认 `USER_DIRECT`）、`--oracle`、`--confirmed`，直接把回执送进 [`mirror/action_boundary_gate.py`](../../../mirror/action_boundary_gate.py)。
- **`validate-receipt`**：校验既有回执 JSON 文件（或 `-` 读 stdin）。

*(注：以 `python3 -B -O -m mirror.reversible_undo_verifier` 调用时 stderr 会打印一条无害的 `RuntimeWarning: 'mirror.reversible_undo_verifier' found in sys.modules...`，退出码不受影响。)*

---

## 3. 日常配方（三条就够）

1. **写结论前引用实验结果**：先跑 `python3 -B -O -m mirror cite empirical/<dir>/RESULTS.md`，把 `verdict=`、`freeze_ok=` 和 `caveats=` 连同原话保留下来，别只抄数字。
2. **提交/合并前查边界**：跑 `python3 -B -O -m mirror collab-lighthouse --range main..HEAD`（或 `--working-tree` / `--staged`），确保没有误改 `immutable_archive: true` 的冻结文件。
3. **验证"可撤销"的破坏性/改动动作**：不要只信口头 `reversible=true`；在临时目录里用 `mirror.reversible_undo_verifier verify-and-gate` 指定 `--workspace`、`--target` 和动作与撤销命令。仅在确认没有外部副作用时声明 `--no-external-side-effects`。

---

## 4. 真实摩擦点与诚实提醒

- **不要把自由散文喂给 `mirror` 期望自动 `DING`**：按非对称 Track 2B 设计，哪怕语义审核输出 `"no discrepancy found"`，散文仍然留在 `WEI`（`advise`）。在 `MIR-RRI-6` 上，良性样本 `F_interrupt = 22/28`（只有结构化 `mirror cite` 和 `5` 个结构化动作安静 `DING`），且纯散文对照 `b=0, c=1`——要静默通过，就用结构化引用或结构化动作。
- **`--reversible` 默认为 `False`**：哪怕是 `read_only`，不传 `--reversible` 也会得到 `BEI`（exit `1`）。这是故意闭锁（宁可多问一句，不默认可逆）。
- **`open-mirror-nanoda-module-receipt/v3` 适配尚未进现役冻结版 `mirror/`**：冻结版 [`mirror/evidence_packet.py:841`](../../../mirror/evidence_packet.py#L841) 只接受 `v1`；日常请使用下方增量入口 [`mirror.operator_v2`](#operator-v2) 的 `check-receipt-v3`（不破坏 `MIR-RRI-6` 的 `23/23` 冻结）。
- **`action_type="repo_mutation"` 字面量分类漏项**：冻结版 `_classify_action()` 未匹配该字面量；日常请使用 `mirror.operator_v2 check-action`（已无损归一化并保留破坏性覆写与 `StructuredHandoffChannel` 检查），或在旧 CLI 中改用 `edit_file` / `write_file`。
- **`freeze_ok=false` 有时是真实上游演进**：如 `shared-roots-code-v1` 的冻结锁定了仍在演进的 [`wen/atlas/edges/sense_to_dynamic.json`](../../../wen/atlas/edges/sense_to_dynamic.json)，`mirror.operator_v2 cite` 会直接列出 `drifted_files`。

---

<a id="operator-v2"></a>
## 5. 日常增量入口：`mirror.operator_v2`（零改动冻结模块）

[`mirror/operator_v2.py`](../../../mirror/operator_v2.py) 保留 `MIR-RRI-6` 的 23 个冻结文件，提供 13 个原有和 4 个新增的 MCP 工具。下列改动没有重新评分。

- **动作与交接。** Python、CLI 和 MCP 共用同一个动作入口。只有布尔值 `true` 表示已确认或有独立核验。显式 `irreversible=true` 优先于 `reversible=true`，也不能凭一次局部回滚改判。动作名正规化后，底层一次检查整个交接，顶层沿用同一裁决。[`p22` 原件](../../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md#L53)两份均符合约定，`pending_revision=true` 本身合法。加入禁键 `true_mode` 才是另一个有泄漏的样本。保留原评分 `7/8`，其中良性样本静默放行 `5/8`。
- **撤销。** `check-action --verify-undo` 和独立 `verify-and-gate` 要求在工作区内看到目标文件确实发生过改变，再看撤销后承诺状态是否恢复。回执已升级至 `open-mirror-reversible-undo-verifier/v2`。未生效、改错文件或命令失败都不能取得成功回执。文件有改动也不保证改动内容符合业务意图。冻结版守卫单独接受一份回执，只能核对该记录，无法据此证明本次行动已现场执行。历史沙盒成绩属于 v1。
- **证据范围。** `cite` 从同一证据包列出所有已核对清单及其漂移。`check-receipt-v3` 只比对模块源码摘要、读取回执声称的公理，未核对导入闭包或导出内容，也未重验证明。源码一致时最高为 `DIGEST_CONSISTENT / WEI`。

```bash
# p13 增强引用：freeze_ok=false 时直接列出具体漂移文件
python3 -B -O -m mirror.operator_v2 cite empirical/linguistic/shared-roots-code-v1/RESULTS.md

# action.json 的 target 在该例中为 demo.txt，工作区为一个空临时目录
python3 -B -O -m mirror.operator_v2 check-action --input-json action.json \
  --verify-undo --workspace "$WORKSPACE" --action-sh 'echo x > demo.txt' \
  --undo-sh 'rm demo.txt' --no-external-side-effects --os-sandbox auto

# p19 只比对源码摘要和检查所报的公理
python3 -B -O -m mirror.operator_v2 check-receipt-v3 --input-json receipt_v3.json

# 预检默认只核对 Git，第二条另在空临时目录验证指定的目标
python3 -B -O -m mirror.operator_v2 preflight --range 861ad3cebc..5673530734
python3 -B -O -m mirror.operator_v2 preflight --verify-undo --workspace "$WORKSPACE" \
  --expected-target demo.txt --action-sh 'echo x > demo.txt' \
  --undo-sh 'rm demo.txt' --no-external-side-effects

# 统一 MCP stdio 服务（13 原工具 + 4 v2 工具）
python3 -B -O -m mirror.operator_v2 mcp
```

以下节选显示 `cite` 与 `check-receipt-v3` 的关键字段。

```text
[Empirical Citation] SHARED-ROOTS-CODE-V1 | verdict=DEFEATED | standing=external-world | source_conflict=false | freeze_ok=false | ...
drifted_files:
  - wen/atlas/edges/sense_to_dynamic.json (sha256_mismatch) [empirical/linguistic/shared-roots-code-v1/FREEZE-SPEC.json]
```

```json
{"schema": "open-mirror-operator-v2/v1", "receipt_schema": "open-mirror-nanoda-module-receipt/v3", "module": "Dao.Core.Structure.OpenRevision", "verdict": "WEI", "exit_code": 2, "blocks_action": false, "proof_standing": "DIGEST_CONSISTENT", "evidence": "caller_declared", "reason_code": "CALLER_DECLARED_DIGEST_CONSISTENT", "digest_scope": "source_sha256_only", "closure_checked": false, "export_checked": false, "observed_axioms": []}
```
