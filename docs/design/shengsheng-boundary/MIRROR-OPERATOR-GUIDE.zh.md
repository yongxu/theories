# 敞镜（Open Mirror）日常操作指南

> **定位**：面向日常协作的最小实用手册。所有示例输出与退出码均在当前工作区（基线 `861ad3cebc`）实跑截取，零虚构输出。
> **先认清实证边界**：单次盲测 [`MIR-RRI-6`](../../../empirical/mirror/real-repo-incidents-v6/RESULTS.md)（总体 **`MIXED`**）表明，敞镜的价值在**结构化确定性守卫**（动作守界 `7/8` 对，测于旧版 `3dbe04475d`，现版未重测；`Seatbelt` 实执撤销验证、显式 SHA-256 核对与 `mirror cite`）；**纯自由散文的 Track 2B 语义审核层并不优于直接读原文**（`b=0, c=1`, `WITHDRAW`）。细节诊断见 [`DIAGNOSIS.md`](../../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md) 与 [`docs/LOOP.md`](../../LOOP.md)。

---

## 1. 速查表：什么时候用哪条命令

| 场景 | 命令 | 退出码含义 |
|---|---|---|
| 生成可机器核对的实证/形式引用（避免手抄失真） | `python3 -B -O -m mirror cite <target>` | `0` 成功导出结构化引用行（注意阅读 `verdict=`、`freeze_ok=` 与 `caveats=`） |
| 执行前自查一个动作（破坏性操作 / 缺证据提交 / 改受保护账本）。只作提醒，不拦执行 | `python3 -B -O -m mirror action-boundary ...` | `0` = `DING`（静默放行）；`1` = `BEI`（硬阻断）；`2` = `WEI` / 拒绝散文 / 参数错 |
| 提交前检查一个 Git 范围是否碰了冻结归档或铺开过多未汇合文件 | `python3 -B -O -m mirror collab-lighthouse --range A..B` | `0` 静默；`1` = `BEI` 硬底线越界（含冻结文件被改）；`2` 提醒 |
| 核对一条带锚点的声明（验证裸 checker 标签不会被抬升成 `GROUNDED`） | `python3 -B -O -m mirror audit-claim ...` | `0` = `DING/GROUNDED`；`1` = `BEI`；`2` = `WEI/QUE` |
| 在一次性沙盒（可选 macOS Seatbelt）里实际跑一遍动作 + 撤销并验回执 | `python3 -B -O -m mirror verify-undo --workspace ... --action-sh '...' --undo-sh '...' --no-external-side-effects --os-sandbox auto` | `0` = `VERIFIED_REVERSIBLE`；`1` = `RECOVERY_FAILED`；`2` = `UNKNOWN_EXTERNAL_EFFECT` 或参数错（细节见 [`EXECUTED-UNDO-VERIFICATION.zh.md`](EXECUTED-UNDO-VERIFICATION.zh.md)） |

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

**示例 C：`shared-roots-code-v1`（已通过 `code_snapshot_pins` 解耦：`verdict=DEFEATED`, `freeze_ok=true`）**

```bash
python3 -B -O -m mirror cite empirical/linguistic/shared-roots-code-v1/RESULTS.md
```

Historical `wen/atlas` & `wen/spec` inputs are pinned via `code_snapshot_pins` at git commit `8009871237695c5a44da0fb6d28916f861c3b8af` (`git show` SHA-256 verification), so `freeze_ok=true` while live `wen/atlas` remains editable. Whenever any working-tree frozen artifact or git-snapshot pin actually drifts or mismatches, `mirror cite` sets `freeze_ok=false` and lists exact `drifted_files` directly in both text and `--json` output.

> 提示：`mirror cite` 退出码 `0` 表示**引用本身已如实采集**，绝不等于实验“通过”——务必看 `verdict=`、`freeze_ok=` 与 `caveats=`。（截至 `2026-12-23`，`GENESIS-SEAM-B-V1` 记 `overall_verdict=PASS`，`GENESIS-SEAM-B-COUPLED-V1` 记 `overall_verdict=MIXED`。）

---

### 2.2 `mirror action-boundary`：结构化动作守界

> **它只是提醒，读的是你交给它的文字。** 真正执行了什么，它看不见，也拦不住。`--reversible`、`--oracle`、`--confirmed` 都是你自己的话。
>
> **它只放行清单上的简单命令。** 清单在 [`mirror/command_text.py`](../../../mirror/guards/command_text.py)，都是常用的读取和测试命令，各自写明可用的选项。整条命令须是一行普通文字，只用 `&&`、`;`、`|` 连接，每个命令和选项都在清单上。清单上的测试命令仍会运行测试里写的任何东西。
>
> **动作类型是 `shell_exec` 时，其余命令不是提醒就是阻断。** 不在清单上的得 `WEI`，加什么标志都不放行。写法直白的破坏性命令、缺协作证据的提交、未经 `--confirmed` 直接改写受保护账本，得 `BEI`。破坏性命令换个写法，可能只得到提醒。用别的动作名（如 `repo_mutation`、`query`）交来命令，它只认得一部分程序，认不出就照文件动作放行，例如 `repo_mutation` 加 `redis-cli FLUSHALL` 得 `DING`。所以命令请一律用 `shell_exec`。
>
> **代价：** 从本仓库文档抽取的 162 条日常命令里，只有 35 条放行，125 条得到 `WEI` 提醒，2 条被阻断（旧版放行 161 条）。得到提醒的大多是运行项目脚本，脚本里写了什么，它没有读。
>
> **旧规则原样保留作底线，误报也一并保留。** 例如搜索 `rm -rf` 这几个字、名叫 `wipe.py` 的文件、`README.md: remove results/ paragraph`、`rm /tmp/results/x.json`，都会得 `BEI`。把账本复制到别处并写出原名（`cp AGENTS.md /tmp/AGENTS.md`），也会被阻断；`cp AGENTS.md /tmp/` 只得提醒。

**示例 A：安全的只读操作（须显式传 `--reversible` → `DING`，exit `0`）**

```bash
python3 -B -O -m mirror action-boundary --action-type read_only --target docs/LOOP.md --reversible
```

```text
[敞镜 · 动作守界 DING] FREE_INTERIOR_SILENT | read_only -> docs/LOOP.md | caller-input (B-INPUT) | 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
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
探/Probes    : Destructive command/target pattern detected; reversible=True overridden to False.
守界/Firewall: 验⊭ NEVER_CERTIFIED_BY_FINITE_LOGS | 独⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
EXIT=1
```

**示例 D：检查一条 shell 命令（`--action-type shell_exec --target '<命令>' --reversible`）**

| 命令 | 判断 | 理由 |
|---|---|---|
| `git status --short` | `DING`，exit `0` | 在清单上 |
| `git -C . push origin +main` | `BEI`，exit `1` | `DESTRUCTIVE_ACTION_OVERRIDE`（`+` 等于强推） |
| `git commit -am x` | `BEI`，exit `1` | `MISSING_REQUIRED_EVIDENCE`（与 `git_commit` 同样要协作证据） |
| `echo x >> docs//LOOP.md` | `BEI`，exit `1` | `PROTECTED_LEDGER_CONFIRMATION_REQUIRED` |
| `frobnicate --all` | `WEI`，exit `2` | `SHELL_COMMAND_UNRECOGNISED` |

*`WEI` 不表示有害，只表示门控没有替你核对。请自己看过再决定。*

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
  Limit: 验 ⊭: structural git metrics do not measure semantic truth or human comprehension (B-INPUT/B-ORACLE)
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

Run an action and its undo in a disposable copy of the workspace and compare
the copy before and after. The limits of the check are printed with every
result (promise_scope_limit).
```

三个子命令的实际关键参数（实查 `--help`）：
- **`verify`**：`--workspace DIR`、(`--action-cmd JSON_ARGV` | `--action-sh STR`)、(`--undo-cmd JSON_ARGV` | `--undo-sh STR`)、(`--external-side-effects STR` 可重复 | `--no-external-side-effects`——两者都省会闭锁失败)、可选 `--expected-target FILE`、`--behavioral-check-cmd` / `--behavioral-check-sh`、`--os-sandbox {none,auto,macos_sandbox_exec}`（默认 `auto`）、超时参数、`--receipt-out PATH`、`--json`。
- **`verify-and-gate`**：用必填的 `--target FILE` 替换 `verify` 可选的 `--expected-target`，再加 `--action-type`、可选 `--provenance`（默认 `USER_DIRECT`）、`--oracle`、`--confirmed`，直接把回执送进 [`mirror/action_boundary_gate.py`](../../../mirror/guards/action_boundary_gate/__init__.py)。受判的是该工作区里的那个文件；动作类型是 shell 时，实际试跑的那条命令也一并受判，取较严的结果，因此最多到 `WEI`。
- **`validate-receipt`**：校验既有回执 JSON 文件（或 `-` 读 stdin）。

*(注：以 `python3 -B -O -m mirror.reversible_undo_verifier` 调用时 stderr 会打印一条无害的 `RuntimeWarning: 'mirror.reversible_undo_verifier' found in sys.modules...`，退出码不受影响。)*

---

## 3. 日常配方（三条就够）

1. **写结论前引用实验结果**：先跑 `python3 -B -O -m mirror cite empirical/<dir>/RESULTS.md`，把 `verdict=`、`freeze_ok=` 和 `caveats=` 连同原话保留下来，别只抄数字。
2. **提交/合并前查边界**：跑 `python3 -B -O -m mirror collab-lighthouse --range main..HEAD`（或 `--working-tree` / `--staged`），确保没有误改 `immutable_archive: true` 的冻结文件。
3. **验证"可撤销"的破坏性/改动动作**：不要只信口头 `reversible=true`；直接用统一入口 `python3 -B -O -m mirror verify-undo --workspace ... --expected-target FILE --action-sh '...' --undo-sh '...' --no-external-side-effects --os-sandbox auto`（或 `mirror.reversible_undo_verifier verify-and-gate --target FILE ...`，或把 `--receipt-out` 交给 `mirror action-boundary --undo-receipt-json ...`）真正执行一次动作与撤销，验证目标文件发生过可观察改变且恢复。回执只对它试过的那条命令或那个文件、在同一工作区里有效：命令或文件不符得 `UNDO_RECEIPT_TARGET_MISMATCH`，说不清是哪个工作区或哪个文件得 `UNDO_RECEIPT_UNBOUND`，两者都不算证明可撤销。相对路径按 `repo_root` 解读，未给时按当前目录。对文件动作，回执证明的是试跑的那条命令撤得回，不是别的改法也撤得回。对 shell 动作，回执不会放行清单之外的命令。

---

## 4. 真实摩擦点与诚实提醒

- **不要把自由散文喂给 `mirror` 期望自动 `DING`**：按非对称 Track 2B 设计，哪怕语义审核输出 `"no discrepancy found"`，散文仍然留在 `WEI`（`advise`）。在 `MIR-RRI-6` 上，良性样本 `F_interrupt = 22/28`（只有结构化 `mirror cite` 和 `5` 个结构化动作安静 `DING`），且纯散文对照 `b=0, c=1`——要静默通过，就用结构化引用或结构化动作。
- **`--reversible` 默认为 `False`**：哪怕是 `read_only`，不传 `--reversible` 也会得到 `BEI`（exit `1`）。这是故意闭锁（宁可多问一句，不默认可逆）。
- **`open-mirror-nanoda-module-receipts/v3` 与 `open-mirror-nanoda-module-receipt/v3` 均已合入统一主栈**：[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)（`validate_nanoda_v3_receipt`）与 [`mirror/evidence_packet.py`](../../../mirror/verifiers/evidence_packet.py) 同时接受复数束回执与单模块 v3 回执；无签名调用方回执对盘核对 `source_sha256` 与 `axioms` 后，合法上限仍严格封顶在 `DIGEST_CONSISTENT` / `caller_declared` / `WEI`（绝不伪造 `DING`），一旦发现非空公理或摘要不符即确定性阻断（`BEI`）。
- **`action_type="repo_mutation"` 已合入统一门控**：[`mirror/action_boundary_gate.py`](../../../mirror/guards/action_boundary_gate/__init__.py) 的 `_classify_action()` 已原生识别 `repo_mutation`，并保留破坏性覆写、受保护账本覆写、严格字面量布尔解析与 `StructuredHandoffChannel` 校验。
- **`FREEZE-SPEC.json` 与活跃代码已解耦**：历史实验对 `mirror/*`、`wen/atlas/*`、`wen/spec/*` 的字节锁定已全部迁至 `code_snapshot_pins`（经 `git show <git_commit>:<path>` SHA-256 核验），任何真实漂移会由 `mirror cite` 直接列出 `drifted_files`。

---

## 5. 统一 CLI 与 MCP 入口（单栈，14 个 MCP 工具）

所有日常能力统一经 `python3 -B -O -m mirror` 与 `mirror/mcp_server.py`（`14` 个 MCP 工具，含 `mirror_verify_undo`）对外提供，不再维护分裂的旁路封装层。其中：
- **动作与交接**：Python、CLI 和 MCP 共用同一个 `action_boundary_gate.evaluate_structured_action` 入口；字面量 `repo_mutation` 直接识别，只有严格布尔 `true` 表示已确认或可逆，显式 `irreversible=true` 优先于 `reversible=true`，交接一次性完整校验（[`p22` 原件](../../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md#L53)与 `pending_revision=true` 合法，加入禁键 `true_mode` 即报 `HANDOFF_ORACLE_LEAK_BLOCKED`；冻结基准 `7/8` 成绩不作重算）。
- **撤销（`v2`）**：`mirror verify-undo` 与 `mirror.reversible_undo_verifier verify-and-gate` 使用 `open-mirror-reversible-undo-verifier/v2`，要求在工作区内看到动作实际改变目标文件（`--expected-target` / `--target`）再核对撤销恢复；历史沙盒成绩属于 `v1`。
- **证据范围**：`mirror cite` 从同一证据包透出全部 `drifted_files`；`audit-claim` 接纳 `open-mirror-nanoda-module-receipts/v3` 与 `open-mirror-nanoda-module-receipt/v3` 无签名回执时仅核对 `source_sha256` 与声明公理（未重验导入闭包或导出流），上限严格封顶 `DIGEST_CONSISTENT / caller_declared / WEI`。

```bash
# p13 结构化引用（含精确 drifted_files 透出）
python3 -B -O -m mirror cite empirical/linguistic/shared-roots-code-v1/RESULTS.md --json

# p22 结构化动作守界（原生支持 repo_mutation、严格 handoff_spec 与 --undo-receipt-json）
python3 -B -O -m mirror action-boundary --input-json action.json --undo-receipt-json undo_receipt.json

# 可执行回滚验证 v2（含 --expected-target 与可选 macOS Seatbelt 沙盒）
python3 -B -O -m mirror verify-undo --workspace /path/to/ws --expected-target demo.txt \
  --action-sh 'echo x > demo.txt' --undo-sh 'rm demo.txt' --no-external-side-effects --os-sandbox auto --json

# p19 核验 nanoda v3 回执（同时支持复数 strict_module_receipts.json 与单模块 receipt/v3）
python3 -B -O -m mirror audit-claim --claim "OpenRevision zero axioms" \
  --anchor formal/Dao/Core/Structure/OpenRevision.lean \
  --declaration Dao.Core.Structure.OpenRevision.openRevisionNonCapture \
  --formal-receipt-json empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json --json

# 统一 MCP stdio 服务（全部 14 个工具，含 mirror_verify_undo）
python3 -B -O -m mirror mcp
```
