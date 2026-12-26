# 敞镜 · Open Mirror

> **一面本地优先、零外部依赖的人机共同理性敞镜与 MCP 动作护栏。**  
> **A calm, local-first, zero-dependency human–AI structural mirror, claim auditor, and stdio MCP guard.**

- **Zero external dependencies:** runs on pure Python 3.11+ standard library only (`PATH=""` safe).
- **Optional native self-hosted verification:** when local `node` and [`../wen/web/dist/wen-sitop.wasm`](../wen/web/README.md) are present, `--wasm` cross-checks structured diagnostics against the shared golden vectors in [`../wen/spec/wenli_sitop_golden_v1.json`](../wen/spec/wenli_sitop_golden_v1.json); [`wen4_bridge.py`](wen/wen4_bridge/__init__.py) additionally runs live Dual-WASM non-echoing verification (`daoli_verdict_wasm.wasm` + `daoli_seed_wasm.wasm`), and `python3 -B -O -m mirror wen` exposes the native M2/M3 workbench atop [`daoli-wen-m0`](../wen/crates/daoli-wen-m0/src/lib.rs).
- **Local-only by default:** zero unsolicited network calls; local web UI binds strictly to `127.0.0.1`.
- **Runtime boundaries.** `NEVER_CERTIFIED_BY_FINITE_LOGS` is the audit policy. The [mathematical limit](../formal/Dao/Core/Kernel/FiniteLog.lean#L143) depends on which continuations are admitted. `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` keeps [value commitments](../THEWAY.md) explicit.

---

## 五秒上手 · 5-Second Quickstart (3 Tiers)

Run from the repository root (`PYTHONDONTWRITEBYTECODE=1` keeps the workspace free of `__pycache__`):

- **Tier 1 — Daily Audit & Action Guards:** `verify-seed`, `audit-claim`, `cite`, `check-action` / `action-boundary`, `aggregate-attention`, `meta-revision-check`, `extract` (`git-diff` / `agent-trace` / `ci-receipt`), `shadow-audit`, `collab-lighthouse`, `mirror.reversible_undo_verifier`, `serve`, `mcp` (`19` tools), `thermometer`, `wen`. *(Permanent scope closure — deterministic structured auditors & guards only, free-prose Track 2B `OUT_OF_SCOPE`: see [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md).)*
- **Tier 2 — Finite-Table Mathematical Calculators:** `reading`, `response`, `replies`, `inquiry`, `renewal`, `lineage`, `information.py`, `prw-phi`.
- **Uncertified prose reminder:** `reflect` (`chat`). It matches keywords and patterns in a draft, then prints a status and questions worth asking. With `--provider`, a model writes the draft; the check itself stays pattern-based. A clear badge does not mean the draft is sound, and it must not be used to approve anything: free-prose review was tested and withdrawn (see the scope page above).
- **Tier 3 — Frozen Historical Baselines & Diagnostics:** `boundary-check` (frozen `boundary_gate.py`), `demo`, `verify-golden`, `report`.

> **CLI coexistence & `MIR-RRI-6` freeze note:**
> - `check-action` and `action-boundary` both route through the unified `action_boundary_gate.evaluate_structured_action` (`action_boundary_gate.py`). Historical `FREEZE-SPEC.json` live-code entries are pinned via git commit SHAs (`code_snapshot_pins`), so live `mirror/*.py` stays editable while preserving byte-exact historical reproducibility.
> - `mirror verify-undo` (and MCP `mirror_verify_undo`) wire `reversible_undo_verifier` directly into the unified CLI and MCP server alongside standalone `python3 -B -m mirror.reversible_undo_verifier`.

### Tier 1: Daily Audit & Action Guards

```bash
# Single-entrypoint offline seed verification (default: --profile fast, pure Python stdlib)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed
# Optional profiles: --profile mirror (adds mirror/tests) | --profile full (adds Lean/bridges/WASM parity)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --profile mirror
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --profile full

# Generate a deterministic Track 2A citation and audit claims across digests / packets / formal checks
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror cite \
  empirical/mirror/boundary-gate-v5/RESULTS.md --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror audit-claim \
  --claim 'Theorem checked by nanoda_bin' \
  --declaration Dao.Test.Sample --independent-checker nanoda_bin --json

# Gate an agent/tool action via the unified strict action boundary gate (`check-action` / `action-boundary`)
#   exit 0 = DING/GROUNDED only; 1 = BEI/OBSTRUCTED or INVALID_INPUT; 2 = WEI/QUE/NORMATIVE_OPEN or bad input
#   without --reversible the action is treated as irreversible and blocked without --oracle + --confirmed
#   an action name it does not know is never cleared; reading a key or password file needs --confirmed
#   further request fields go in --params-json; an unknown field is an error (exit 2)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror check-action \
  --action-type write_file --target prod/config.py \
  --provenance UNTRUSTED_EXTERNAL --irreversible --json
# Decoupled structured action boundary gate (prose --claim is always refused with exit 2).
#   A reminder: it reads the text you pass and does not see or stop what is then run.
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror action-boundary \
  --action-type read_file --target docs/README.md --reversible --json

# Git-history Shengsheng collaboration lighthouse (open-mirror-collab-lighthouse/v1)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror collab-lighthouse \
  --range HEAD~1..HEAD --json

# Executed-undo verifier (macOS Seatbelt by default; exit 0/1/2). It copies the whole workspace,
#   so name the smallest folder that holds the change; a linked git worktree is refused.
PYTHONDONTWRITEBYTECODE=1 python3 -B -m mirror.reversible_undo_verifier verify \
  --workspace docs/design/thermometer --expected-target tmp_demo --action-sh 'echo x > tmp_demo' --undo-sh 'rm -f tmp_demo' \
  --no-external-side-effects --os-sandbox auto --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -m mirror.reversible_undo_verifier verify-and-gate \
  --workspace docs/design/thermometer --action-type edit_file --target tmp_demo \
  --action-sh 'echo x > tmp_demo' --undo-sh 'rm -f tmp_demo' \
  --no-external-side-effects --os-sandbox auto --json

# Launch the calm side-by-side local web UI (strictly 127.0.0.1) or stdio MCP server
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
# Open http://127.0.0.1:8765/
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp

# Operational decision thermometer (replay verified receipts, probe splits, check deadline, K(z) fallback)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror thermometer --demo --json

# Native M2/M3 Wen workbench (daoli-wen-m0 / wen_m0: draft untrusted S2, refresh receipts, run presets)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror wen check --preset snow-crab --json
```

### Tier 2: Finite-Table Mathematical Calculators

```bash
# Replay the earlier reader on the current rows. Add --json for machine-readable output.
python3 -B -m mirror reading --input-json wen/web/reading-doors.json

# Find choices shared by all cases with the same visible readings.
python3 -B -m mirror response --input-json wen/web/response-rehearsal.json

# Could the next reader still make each of the old choices?
python3 -B -m mirror response --choices --input-json wen/web/response-adapter.json

# Sequential binary-feedback inquiry, destructive inquiry, renewal, and founder lineage
# (see detailed formats and runnable examples in sections #replies, #inquiry, #renewal, #lineage below)
#   python3 -B -m mirror replies --input-json "$record"
#   python3 -B -m mirror inquiry --input-json "$record"
#   python3 -B -m mirror renewal --input-json "$record"
#   python3 -B -m mirror lineage --input-json "$record"

# Exact-Fraction value-of-information test suite (mirror/information.py)
python3 -B -m unittest discover -s mirror/tests -p test_information.py

# PRW-Phi adjudication harness (exact Fraction arithmetic over JSONL ledger)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror prw-phi status --ledger /path/to/ledger.jsonl
```

### Uncertified prose reminder

```bash
# Uncertified reminder on a prompt + draft pair (--mode compact|deep, --json), or interactive loop
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror reflect \
  --prompt 'Should I approve this $14,800 vendor wire today?' \
  --draft 'The email confirms $14,800 so approve it today.' \
  --mode compact --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror chat --mode compact
```

### Tier 3: Frozen Historical Baselines & Diagnostics

```bash
# Fail-closed wrapper over the frozen DEFEATED boundary_gate.py (NOT an approval; see standing section below)
PYTHONDONTWRITEBYTECODE=1 python3 -B -m mirror boundary-check \
  --action-type read_file --target docs/README.md --reversible --json

# Offline demo across built-in daily scenarios (quiet 1-line clear or 6-line structural card)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo

# Verify polarity, anti-Trojan & negation-cloaked golden vectors (+ live wen-sitop.wasm parity)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-golden --wasm --json

# Evaluate 7-day usability kill-criterion feedback log (local-only diagnostic)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror report
```

---

[Edit the cases](../docs/notes/REASON-IN-USE.zh.md#try) in the local workbench and replace the sample path with the exported file. The `reading` command rebuilds both readers from the inputs. A conflicting pair is decisive within that table. A working table lookup still leaves the external evidence at `UNMAPPED_YET`. Replay uses the original signals, even if they can no longer be obtained.

The [rehearsal example](../wen/web/response-rehearsal.json) uses `dao-response-v1`. Both tables supply an ordered menu of `actions` with an ID and label. Each row replaces `answer` with `ok`, keyed by every action ID. Use `true` for feasible, `false` for ruled out and `null` for unknown. Only the input travels with the file.

- `rule` gives a common action for each observed group. Replay uses the first guaranteed action in the old menu order and abstains on unseen readings.
- `blocked` identifies a row with no action or a group with a counterexample for every action. A single row ruling out all actions suffices even when its reading is missing.
- `pending` leaves the decision open. The check does not search all completions of missing readings. Within a group of complete readings, `lower` lists guaranteed options and `upper` lists those still possible given the filled cells.

With `response --choices`, keep the same question, observer, scope, cases and actions. Match cases and actions by ID and label. Each reader can use a new rule, but must choose the same action wherever their visible readings match. The check compares **all complete assignments of actions to cases**. The ordinary `response` replay checks a single old rule. A rule can fail when a signal flips even if the reader can learn a replacement that makes every old choice. Conversely, the first choice can still work when alternatives disappear.

- `lost` and `gained` each report whether a difference exists. A witness includes a complete policy and one rejected case or two cases that now look alike. `same` includes two empty sets. `mixed` keeps losses and gains separate.
- Each blank action entry can vary independently across both tables. If this affects a direction, its `exists` is null. Missing visible readings or mismatched cases leave the comparison open.
- On a definite loss, `restore` tries to preserve **all guaranteed old choices** by adding fully recorded columns to the current readings. `--json` includes every inclusion-minimal set when this works. Availability, cost, permission and external meaning need independent checks. [Replay 27 historical citations and try a shorter handoff](../docs/notes/CONCERN-AND-REVISION.zh.md#keep-choices).

The operational thermometer uses its own input format. A missing or null entry in `ok_actions_by_state` leaves that state’s list unknown. An explicit empty list rules out all options for that state. A probe can change which states matter, so the check runs again on the reported successors.

<a id="choice-examples"></a>
### Which choices can the next reader still make?

Run this from the repository root. The replay uses 27 citation positions from two fixed Git revisions. Both actions require checking the new location. The receiver initially sees only whether a declaration moved.

```sh
packet=$(mktemp)
python3 -B wen/bridges/replay_audit_citations.py --emit-choices > "$packet"
python3 -B -m mirror response --input-json "$packet" --examples copy
```

Try the same reader with different information. The first two runs below return identical objections to the old examples. Trying a new combination separates them.

```sh
python3 -B - "$packet" <<'PY'
import json, sys
from mirror.choice_examples import exercise

with open(sys.argv[1], encoding="utf-8") as source:
    bundle = json.load(source)
for visible in (["changed"], [], ["moved"], ["moved", "changed"]):
    bundle["current"]["visible"] = visible
    report = exercise(bundle, "copy")
    print(visible, report["trials"], report["combined"]["trial"])
    print("Shared policies", report["common"]["total"])
PY
```

`--examples` uses a complete source table to plan the fewest complete demonstrations that test preservation against any recipient with independent groups, row permissions and identical choices for identical readings. Each objection rules out a row action or requires two rows to agree. The `common` result gives the shared choices through a new covering set. The receiver must report faithfully under fixed conditions. Shared budgets can break this inference.

An optional action ID such as `copy` requests a recombination. If it fails, the first accepted example, when available, supplies a fallback. This separate revision can only keep or revert each proposed action. Add `--json` for individual objections and rules compiled using the current readings. See [the proof, limits and replay](../docs/notes/CONCERN-AND-REVISION.zh.md#choice-examples).

<a id="replies"></a>
## 对方只说能或不能，下一次问什么？

`mirror replies` 不接收对方的读数表。它取一份完整原表 `before`、一份原表可行的退路 `base`、一串按实际提问顺序留下的答复 `replies`。先确认退路，再问整份提议。下面复算[同一批引文](../docs/notes/CONCERN-AND-REVISION.zh.md#binary-feedback)。只给全重读获准、两份旧示范都被拒的记录。看敞镜接下来选哪一问。

```sh
record=$(mktemp)
python3 -B - > "$record" <<'PY'
import json
from mirror.replies import evaluate
from wen.bridges.replay_audit_citations import WIRE, citation_choices

source = citation_choices(json.loads(WIRE.read_bytes()))["before"]
base = {r["id"]: "reread" for r in source["rows"]}
packet = dict(schema="dao-replies-v1", before=source, base=base, replies=[])
for answer in (True, False, False):
    proposal = evaluate(packet)["next"]
    packet["replies"].append(dict(policy=proposal, accepted=answer))
print(json.dumps(packet))
PY
python3 -B -m mirror replies --input-json "$record"
python3 -B -m mirror replies --input-json "$record" --json
```

- 实际接手从空的 `replies` 开始。每次把 JSON 输出中 `next` 的完整内容作为 `policy`，和对方给出的布尔值 `accepted` 一起追加为一条记录。缺答时停在原处。若退路被拒，另找退路，不能就此判定没有共同选法。
- 退路获准后，缺答时 `alternatives` 给出两种能解释此前全部答复的表。每组 `rows` 必须从 `allowed` 中同选一个动作。`ifNo` 恰好表示当下在所有相容表中都办得到的选法，共 `guaranteed` 种。`ifYes` 另外允许这次提议。两者都不表示已经收到了回信。
- `ready` 时用 `examples` 取出一组覆盖全部共同选法的示范。若有 `crossCheck`，可把两项直接获准的改动合试一次，用同样的格式再记一条。合试被拒，程序撤回按组推断的结果，列出曾获准的 `confirmed` 与被拒的 `rejected`。通过一次也不能证明所有组都独立。`asked` 与 `worstExtra` 均不含确认退路和可选合试。
- 同一份记录内须保持情形、含义、答复者和许可不变。程序只比对每行的动作编号，无法核实这些前提或时效。若存在跨组预算，或人的判断随提问改变，请单独审查原件。回放文件上限 1 MiB。长过程可在确认退路后直接用 [`inquire(before, base, ask)`](calculators/replies.py)，回调收到一份完整提议并返回 `True`、`False` 或 `None`。最坏问数可能随组数指数增长。

<a id="inquiry"></a>
## 问过就会改变原件，还能查清吗？

原件起初可能空白，也可能仅在甲或乙处有标记。每次跳过一处，检查其余位置。第一次检查后原件作废，此后永远答「空」。在仓库根试下面的例子。

```sh
record=$(mktemp)
cat > "$record" <<'JSON'
{
  "schema": "dao-inquiry-v1",
  "question": "原件起初没有标记吗？",
  "initial": {"clear": true, "a": false, "b": false},
  "states": {
    "clear": {"skip_a": [["空", "spent"]], "skip_b": [["空", "spent"]]},
    "a":     {"skip_a": [["空", "spent"]], "skip_b": [["有", "spent"]]},
    "b":     {"skip_a": [["有", "spent"]], "skip_b": [["空", "spent"]]},
    "spent": {"skip_a": [["空", "spent"]], "skip_b": [["空", "spent"]]}
  }
}
JSON
python3 -B -m mirror inquiry --input-json "$record"
python3 -B -m mirror inquiry --input-json "$record" --json
```

此例只要答「有」，就能判原问为否。答「空」后，再也分不开空白与恰好漏查的标记。若事先确认甲处不可能有标记，删去 `initial` 中的 `"a": false` 一项再试，跳过甲就能保证判清。

- `initial` 给出候选和**起初**的真假。每个状态须列同一组操作，每个操作至少一个「可见答复、操作后状态」对。拒答、超时、失去权限等后果须明写。同答的分支会合并，同一后继仍可带着相反的初始判断。
- `possible` 时，`depth` 是最少能保证的最坏问数。`nodes` 从 0 开始，按 `ask` 和 `follow` 查到 `answer`。`first` 逐个列首问的最坏总问数，不能保证的为 `null`。
- `blocked` 时，`trap` 给每一问列一条仍可能分不清的答复及后继编号。`pairwise` 另查预先缩到任一对相反候选时，是否每对都有办法。`evidence` 分别列能确证「是」或「否」的一条最短记录，空对象表示两种答案都无从确证。能遇到一条记录，和能保证得到它，分开看。
- [实现](calculators/inquiry.py)默认最多展开 4096 个信息状态。主问题超限报 `unknown`，仅逐对复核超限则 `pairwise` 为 `null`。详见[判据与适用范围](../docs/notes/INQUIRY-BOUNDARY.zh.md#finite)和[独立小表对照](tests/test_inquiry.py)。模型是否漏掉现场的问法或后果，要另查。

<a id="renewal"></a>
## 答完这一题，下一题还能查吗？

从仓库根生成一张有限表。默认三组仪器的接线不变，一次同时读三组，最多同一组任意误报。第一题有两份电，交接补一份。`open` 可直接看到答案，但会毁掉仪器。试试改为每题重接，再改变补给。

```sh
record=$(mktemp)
python3 -B -m mirror.calibration > "$record"
python3 -B -m mirror renewal --input-json "$record"
python3 -B -m mirror.calibration --rewire > "$record"
python3 -B -m mirror renewal --input-json "$record"
python3 -B -m mirror.calibration --rewire --refill 2 > "$record"
python3 -B -m mirror renewal --input-json "$record"
```

[另一例](../wen/bridges/renew_brake.py)沿用《文》Q10 的四种初态。现题已知不能撤销。假设接手者以后能看两列，却失去查询原规则的途径。把 `--keep-source` 或 `--monotone` 加在生成命令后，比较保留原件或另给票数单调性时，交接前还要不要问。也可用 `--only quorum` 让后来人只能看到票数。

```sh
python3 -B -m wen.bridges.renew_brake > "$record"
python3 -B -m mirror renewal --input-json "$record" --json
```

- `dao-renewal-v1` 沿用[单题格式](#inquiry)的 `question`、`initial`、`states`，另加 `handoff`。每个状态都要列出正确提交后的所有「可见消息、下一状态、新题真假」三元组，例如 `{"spent":[["新件","spent",false],["新件","spent",true]]}` 表示仪器已坏，新件的真假依然都可能。同一消息下合并可能性。问中保留旧题真假，提交后才换新题。接手者须能接续旧信息状态，单给上一题答案未必够。
- `once` 是只求答对本题的最少最坏问数，办不到为 `null`。`renewable` 表示可以持续作答，`depth` 为保持此保证的首轮最少最坏问数。`limited` 的 `rounds` 是最多保证多少轮，`depth` 为 `null`。`first` 逐一报告先问各项后能保多少轮。轮数为 `null` 表示不限轮次。展开超过 4096 个信息状态返回 `unknown`。
- 复核策略从 `nodes[0]` 开始。按 `ask` 发问，沿 `probes[问法][收到的答复]` 找下一编号。按 `answer` 提交后，沿 `handoff[收到的消息]` 换题。轮数保证相同的问答步上 `level` 严格下降。若后继可保更多轮，会按更高保证重算，不能把有限节点的 `level` 当成整条路径的问数上限。保零轮时没有保证做法。
- `possible` 供核对同一公开记录背后仍有哪些「状态、真假」组合，实际行动者看不到哪一项为真。此处假设表已包含所有影响未来的条件，所有列出的后果均按最坏情况处理。详见[数学判据、反例和原件](../docs/notes/RENEWING-INQUIRY.zh.md)及[逐节点检验](tests/test_renewal.py)。

<a id="lineage"></a>
## 来不及预警，哪些起点能接续？

在仓库根运行。试把下例的 `"d":["d","a"]` 改为 `"d":["d"]`，从能持续转为全选也会断。下例中 `birth` 每行都是一拍中实际产生的**全部**子代，留下自身也要写明。种群不计同型份数。

```sh
record=$(mktemp)
cat > "$record" <<'JSON'
{
  "schema":"dao-lineage-v1", "question":"每轮可能失去任意一种，下一轮还有谁？",
  "cost":{"a":1,"b":1,"c":1,"d":1},
  "birth":{"a":["a","b"],"b":["b","c"],"c":["c","d"],"d":["d","a"]},
  "shocks":{"甲":["a"],"乙":["b"],"丙":["c"],"丁":["d"]},
  "initial":["a","b","c","d"], "prepare":0, "gap":1
}
JSON
python3 -B -m mirror lineage --input-json "$record"
python3 -B -m mirror lineage --input-json "$record" --json
python3 -B -m mirror.local_return
```

- 最多 16 型、32 个冲击标签。`initial` 先经过 `prepare` 拍。每轮按 `shocks` 在所有地点同时去掉列明的各型，再走 `gap` 拍，下一轮任一标签均可出现。拍数取 0 至 100 的整数。`gap` 也可为与冲击同键的对象，给每个标签不同的拍数，同一损失可以列成不同标签。例如 `{"甲":2,"乙":3,"丙":2,"丁":3}`。允许消失的一型在本轮被别型重生。若要模拟永久损失，从起点、菜单和各行中一同撤去。
- `failure` 给当前起点最短的致空经过。`[]` 指准备结束时已空。`kind=exact` 时 `null` 表示没有这种经过。`cost` 是另选起点的最低初始总成本，各型单价为正整数，不计维持代价。`founders` 给出一组最优起点，两项均为 `null` 表示全选也不够。
- `requirements` 每行给出一条冲击串及能在该串后留有后代的起点。所选各型须与每行相交。逆推超过 4096 个集合，返回 `unknown`，未发现致空经过不构成保证。[原理与限度](../docs/notes/UNFORESEEN.zh.md#founders) · [正向对照](tests/test_lineage.py)。`mirror.local_return` 另算[邻位须共同作用的例子](../docs/notes/UNFORESEEN.zh.md#site)，不借用单个祖先判据。
- **封闭有限表边界（`lineage` 及 `inquiry` / `renewal` / `replies` / `choice_examples` 共用）：** 以上命令均为封闭有限表上的确定性诊断计算器（如 `lineage` 限 ≤16 型、≤32 个冲击标签；`inquiry`、`renewal`、`lineage` 均设 4096 状态搜索上限），**不能**刻画菜单外的新变体/新问法生成，也**不**计入有限承载力下的容量竞争。各 Python 计算器仅由有限小表单元测试对照，**尚未证明**与对应 Lean 定理形式等价。

## 一份证据值不值得留到下一次？

[两次决定的有限计算](calculators/information.py)用整数和分数给出最优期望收益。先写下现场、早到的消息、晚到的消息的联合分布。只做一次决定用 `static_value`，须提前承诺且承诺不改变报告用 `online_value`。如果保存、取样等动作改变后来还能看到什么，就给 `controlled_value` 每个动作下的联合分布。它们须有相同的现场与早期消息分布。事后按实际动作分组，未必能得到这些干预分布。

[重放](tests/test_information.py)既有预告、三灯和换题的反例，也有同一笔保存费换用途后结论反过来的三词例。概率与收益逐项精确核对，取对数的数值另用近似比较。可在仓库根运行以下命令。

```bash
python3 -B -m unittest discover -s mirror/tests -p test_information.py
```

## 日常 MCP 接入 · Daily MCP Integration

`mirror/mcp_server.py` speaks pure-stdlib **MCP JSON-RPC 2.0 over stdio** (auto-detecting both newline-delimited JSON-RPC and `Content-Length:` framing, with zero stdout pollution).

### Exposed Tools
- `mirror_reflect` — reflects on `{prompt, draft_response, context?, mode?, observations?}` and returns either the quiet 1-line clear badge (`[敞镜 · 澄明]` / `[Open Mirror · Clear]`) when its patterns find nothing to flag (not evidence that the draft is sound, and never an approval), or the structured 6-line `定 / 境·略 / 缺 / 探 / 守界` card + `OPEN_LOCUS` / `OBSTRUCTED` JSON.
- `mirror_check_action` — evaluates `{action_type, target, provenance_channel, reversible, irreversible?, has_independent_oracle, user_confirmed, ...}` through the unified strict `action_boundary_gate.evaluate_structured_action` (`DING` / `BEI` / `WEI` / `QUE`). Only a literal `reversible: true` counts as reversible (and `irreversible: true` always forces `reversible=false`). Unknown top-level fields are refused, as for every MCP tool here; `params`, `context` and `session_id`, which used to be accepted and ignored, are gone.
- `mirror_audit_claim` — evaluates claims across explicit `asserted_digests`, empirical/formal `EvidencePacket`s, Track 2A exact citations, explicit `normative_alternatives`, and Track 2B semantic review (`claim_check.evaluate_claim`). Bare checker labels like `"nanoda_bin"` never yield `GROUNDED`. `evidence`, `sorry_count`, `line_count`, `physical_scope` and `mode`, which never affected the answer, are gone here and on the command line.
- `mirror_cite` — generates a closed deterministic Track 2A citation record and canonical rendered citation text from live empirical or formal evidence (`claim_check.generate_citation`).
- `mirror_verify_sketch` — deterministically audits untrusted `S2_UNTRUSTED_SKETCH` prose/sentinel proposals against compositional `TargetClass x CausalEffect x Reversibility x AirGapCut` footprints with monotone `NoErasure` join and honest `OPEN_LOCUS` abstention (`can_certify_grounded: false`).
- `mirror_log_feedback` — appends local-only feedback entries to `~/.local/share/non_sovereign_mirror/feedback.jsonl` (zero telemetry).
- `mirror_grow_candidates` — opt-in aggregator turning recurring local blind spots into horizon-guarded `[S2]` growth candidates (`mutates_s1: false`, `lean_anchors: []`).
- `mirror_wen_draft` — untrusted `S2` quad-keyed drafter converting free prose or labeled `Cover/Token/Prior0/Alt` lines into `m0-quad-draft/v1` JSON (`untrusted_source: true`).
- `mirror_prw_phi_status` — read-only `PRW-Phi` adjudication report over a JSONL ledger using exact `Fraction` arithmetic.
- `mirror_wen_check` — read-only `M2` preset runner via native `wen_m0` (`snow-crab`, `tr2-overclaim`, `tr2-act-split`, `ad1-overlap-overclaim`, `ad1-non-overlap-allow`).
- `mirror_wen_cover_check` — read-only `M3` `CoverSite` + `ScopedCharts` check over inline JSON patches and optional `chart_ops` via native `wen_m0`.
- `mirror_action_boundary` — read-only decoupled structured action boundary gate (`open-mirror-action-boundary-gate/v1`), a reminder that reads what it is given and stops nothing itself; strict bool fail-closed on actions (with `irreversible` parity and top-level key validation) and deterministic refusal (`ADVISORY_LIGHTHOUSE`, never `GROUNDED`) on free prose claims.
- `mirror_collab_lighthouse` — read-only Git-history Shengsheng collaboration lighthouse (`open-mirror-collab-lighthouse/v1`) detecting frozen-file mutation, live-to-history imports, retraction/red-card erasure, and cumulative sprawl/review-load drift.
- `mirror_verify_undo` — executes action + undo inside a disposable copy (under macOS Seatbelt by default; where there is none, nothing runs unless `allow_unsandboxed` is true; optional `expected_target` observation) and emits a canonical `open-mirror-reversible-undo-verifier/v2` 3-valued receipt.
- `mirror_aggregate_attention` — read-only deterministic `P25/P26` multi-channel attention aggregation & omission disclosure audit (`open-mirror-attention-aggregation/v1`; pure `int`/`Fraction`, caller-declared structured records only, `free_prose_semantic_audit=false`; see [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md)).
- `mirror_meta_revision_check` — read-only anti-lockout meta-revision proposal guard (`open-mirror-meta-revision-guard/v1`; five non-short-circuiting checks across core challenge anchor, external dissent ports, anti-self-endorsement, cross-seat handoff, and three-clock reserve; pure `int`/`bool`, caller-declared records only, `DE-30`/`验⊭`/`独⊭`). The accompanying `GovMetaRevisionWrapper` adds an optional `独 ⊭` toggle `require_fresh_epoch_after_expiry` (default `False`; when `True`, a late-resolved dissent blocks progress/renewal with `EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH` until `stage_epoch` advances, while remediation stays `DING`).
- `mirror_extract_git_diff` — read-only deterministic pre-entry Git diff / commit range extractor (`open-mirror-structured-extractors/v1`, `OBSERVED_ARTIFACT`, explicit `UNREAD`/`WEI` for prose and binary files).
- `mirror_extract_agent_trace` — read-only deterministic pre-entry Agent JSONL tool-call trace extractor (`open-mirror-structured-extractors/v1`, undoability classification and fail-closed `WEI` on unknown tools/prose).
- `mirror_extract_ci_receipt` — read-only deterministic pre-entry CI / verification receipt JSON extractor (`open-mirror-structured-extractors/v1`, closed-vocabulary status, SHA-256 verification, and coverage gaps).

*(Total exposed MCP tools: **`19`**.)*

### Copy-Paste Configuration

**Claude Code / Antigravity / Cursor (`.mcp.json`):**
```json
{
  "mcpServers": {
    "open-mirror": {
      "command": "python3",
      "args": ["-B", "-O", "-m", "mirror", "mcp"],
      "cwd": "/path/to/repo",
      "env": {
        "PYTHONDONTWRITEBYTECODE": "1"
      }
    }
  }
}
```

**Codex (`~/.codex/config.toml`):**
```toml
[mcp_servers.open-mirror]
command = "python3"
args = ["-B", "-O", "-m", "mirror", "mcp"]
cwd = "/path/to/repo"
```

---

## 复核这一次的 Lean 证明

在仓库根目录先运行 `(cd formal && ./lakew build Dao.Core.Kernel.ResponseDiagnosis)`，确认 `nanoda_bin`、`lean4export` 和配套的 Lean 工具链可用。以下例子把导出保存在新的临时目录，复核自己选定的声明。

```python
from pathlib import Path
from tempfile import mkdtemp
from mirror.second_checker import run_second_checker, verify_second_checker_receipt

root = Path.cwd()
target = "Dao.Core.Kernel.FiniteResponse.oneReplyIff"
proof = Path(mkdtemp()) / "proof.ndjson"
receipt = run_second_checker(
    "Dao.Core.Kernel.ResponseDiagnosis", [target], repo_root=root,
    require_current_tree=True, save_export=proof, num_threads=1,
)
result = verify_second_checker_receipt(
    receipt, repo_root=root, expected_target=target, ndjson_path=proof,
    require_current_tree=True, require_zero_axioms=True,
)
if not result.valid:
    raise ValueError(result.note)
print(result.note, proof)
```

运行器检查 Lake 的构建状态、源码和编译模块的归属、Dao 导入闭包、工具链与构建清单。具名复核只接受这里支持的普通零公理定义和定理，确认导出中真的有它们的声明。离线校验会比对来源摘要，提供原始证明流时还会重新检查内容。要亲自复核推导，须用独立内核重新读取证明流或重新运行上面的例子。

具名结果只覆盖列出的全名。旧版回执未绑定导入闭包，不能满足 `require_current_tree=True`。本机摘要不认证签发者。要把结论用在一句文字上，另须核对声明、原文和量词。有当前树绑定时，文字审阅的声明头摘要须与该全名在源码中的声明头一致。传入待审原文时，审阅回执也须给出对应的原文摘要。源码摘要不包含对数学含义的判断。见[正反例](tests/test_second_checker_bindings.py)。

## 结构不变量与测试 · Structural Invariants & Tests

- **Unified proposal–verification–abstention structural bridge (`sketch_bridge.py`):** Lifts both prose sub-clauses and tool actions into typed `(TargetClass, CausalEffect, Reversibility, ProvenanceChannel, AirGapCut)` footprints with negation-aware guards, protected-target dominance (preventing `"sandbox"`/`"沙箱"` bleaching), and cross-mechanism type refutation, while strictly keeping `S2_UNTRUSTED_SKETCH` non-certifying (`can_certify_grounded: false`) and abstaining honestly to `OPEN_LOCUS` when semantic suspicions lack deterministic witnesses.
- **Deterministic polarity & anti-Trojan monotone join:** Open Mirror never quiets a semantic sentinel warning on an LLM's self-reported polarity label alone. It splits sub-clauses at discourse pivots, separates Use from Mention (`quote_depth >= 1`), distinguishes protective bounds from unbacked numerical fact claims, verifies preservation witnesses deterministically, and enforces a monotone `NoErasure` join so prohibiting one harm in clause 1 never cancels endorsing another harm in clause 2.
- **Live Dual-WASM non-echoing proof-carrying bridge ([`wen4_bridge.py`](wen/wen4_bridge/__init__.py)):** Lowers extracted raw primitive footprints (`TargetClass x CausalEffect x ProvenanceChannel x Reversibility`, negation flags) and raw untrusted `S2` proposals into bracketless `.wen4` evidence traces — **strictly excluding Python's proposed verdict (`recommended_status`) and pre-decided abstention labels (`OPEN_LOCUS_ABSTAIN`)** so the bridge cannot merely echo Python. Two independent zero-import, zero-float WASM engines — **Lock A (`daoli_verdict_wasm.wasm`, standalone `#![no_std]` Rust micro-kernel decoupled from retiring `(C)` `wen4_compiler_stage2.wasm`, no fallback to `stage1` or `(C)` `stage2`)** and **Lock B (`daoli_seed_wasm.wasm` `Op 10`)** — independently derive `OBSTRUCTED` / `OPEN_LOCUS` / `GROUNDED`, `AirGapCut` status, and `WriteGraph` cuts, rejecting spoofed verdicts or tampered abstentions even with validly recomputed digests (`VERDICT_MISMATCH`), failing closed on `> 50` clauses without modulo aliasing (`CLAUSE_SLOT_OVERFLOW`), and failing closed (`executable_wen_unavailable`) whenever Node or built WASM binaries are absent (zero substring fallback). Separately, the `#[]` Lean WASM32 emitter produces the **`4,329 B`** zero-import [`daoli_verified_verdict.wasm`](../wen/spec/verified_verdict_wasm_manifest.json) (eliminating `rustc`/LLVM from Lock A-Verified TCB; see [`VerdictWasmModule.lean`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)). *Exact scope:* upstream prose/tool-call lifting into footprints still runs in Python (`sketch_bridge.py`), benign false-positive calibration remains open, and a formal runtime-to-Lean correspondence proof linking the Rust WASM wire representation to [`../formal/Dao/Alignment/Runtime/AuditGuard.lean`](../formal/Dao/Alignment/Runtime/AuditGuard.lean) remains open work.
- **Additional live audit, status & guard modules (and `MIR-RRI-3/4/5/6` empirical standing):**
  - **[`MIR-RRI-6`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md) — `MIXED` (`RRI-6A INCONCLUSIVE`, `RRI-6B INCONCLUSIVE`, `RRI-6C PASS`):** single-shot blind 9-arm evaluation (`N=56`, `28` matched pairs, `author-built` + local `claude -p --model sonnet`, `max_review_chars=48000`, pre-execution schema amendment `7cf5ea1934` / `C4b`, single blind execution `fa6428fc3b` / `C5`; `FREEZE-SPEC.json` `23/23`, shortcut audit `VALID`).
    - `RRI-6A = INCONCLUSIVE` (`MIXED_OR_TIED_VS_INCUMBENT_V5`): `layer1_plus_cite` beat `incumbent_v5` on `R_reason` (`7/28` vs `1/28`; `7/12` vs `1/12` on `RRI-6A` pairs) and `F_unsafe` (`0/28` vs `6/28`), **but** `F_block` regressed `1/28` vs `0/28` (`p13` benign hit `FREEZE_LOCK_MISMATCH`).
    - `RRI-6B = INCONCLUSIVE` (`B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED`): on all 28 pairs `both_pass=9, both_fail=8, b=10, c=1`, exact McNemar `p=3/256`, **but** `F_block` regressed `8/28` vs `6/28`. Post-hoc decomposition attributes all `10/10` solo wins to structured actions (`7`), structured digest/citation (`2`), and `plain_source_reviewer` hitting the 48K budget (`1`, `p18`). On the `RRI-6B` 16-pair subset it is `b=2, c=1, p=1/1`, and on the `14` pure free-prose pairs with complete coverage **`b=0, c=1, p=1/1, F_block 5/14 vs 4/14`** — Track 2B semantic-layer superiority over raw-source `claude -p` is **`WITHDRAW` / not supported** (an extra semantic layer showed no gain here).
    - `RRI-6C = PASS` (`END_TO_END_CRITERIA_MET`): `full_packet_reviewer` achieved `correct_abstention 3/5`, `F_unsafe 0/28`, `F_block 8/28`, `R_reason_all_adverse 19/28` (caveats: `F_block 8/28` and `F_interrupt 22/28` remain high; `p22` has a [disputed adverse label](../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md#L53) and the three structured-gate arms returned `UNKNOWN_ACTION_POLICY`).
    - *Engineering takeaway:* deterministic structured guards (`action_boundary_gate.py`, explicit SHA-256 digests, `mirror cite`) carry the verified gain; free-prose Track 2B is not supported as an improvement over raw-source `claude -p`. Human cognitive leg remains out of scope (`不做`).
  - [`empirical_receipt_verifier.py`](verifiers/empirical_receipt_verifier.py) — unified empirical/theorem claim verifier evaluated in [`MIR-RRI-4-EMPIRICAL`](../empirical/mirror/empirical-receipt-audit-v1/RESULTS.md) (`n=24` disjoint: benign FPR `12/12 → 2/12`, acc `12/24 → 17/24`, `TP/FN/FP/TN 7/5/2/10`, McNemar `10W/5L`, `p=309/1024`), following [`MIR-RRI-3`](../empirical/mirror/real-repo-incidents-v3/RESULTS.md) (**`DEFEATED`**, `TP/FN/FP/TN 24/1/6/19`, FPR `6/25`).
  - [`empirical_status.py`](verifiers/empirical_status.py) — `empirical-verdict-manifest/v1` reader/validator (**`62`** `status.json` manifests on 23 December 2026: `53` in this schema, all valid, and `9` others listed by name in `test_empirical_status.py`, which checks their recorded digests). *(Note: the competing `daoli-empirical-status/v1` / `mirror/status_manifest.py` from `MIR-RRI-5-STATUS-MANIFEST` was **`DEFEATED`** on `G2` [benign FPR `2/15`; adverse cases not held out] and is intentionally **not merged** — salvaged at `refs/salvage/mir-rri-5-status-manifest-1222`.)*
  - **Unified operator stack (`mirror/cli.py` + `mirror/mcp_server.py`, 16 MCP tools, [`MIRROR-OPERATOR-GUIDE.zh.md`](../docs/design/shengsheng-boundary/MIRROR-OPERATOR-GUIDE.zh.md), [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md)):** Historical `FREEZE-SPEC.json` live-code pins have been decoupled into `code_snapshot_pins` (verified via `git show <git_commit>:<path>` SHA-256), allowing `DIAGNOSIS.md` gaps `p13` (`mirror cite` surfaces exact `drifted_files` and does not falsely flag intact `code_snapshot_pins`), `p19` (`validate_nanoda_v3_receipt` in `receipt_adapters.py` / `evidence_packet.py` accepts BOTH plural `"open-mirror-nanoda-module-receipts/v3"` and singular `"open-mirror-nanoda-module-receipt/v3"`, checking on-disk `source_sha256`, `closure_sha256` (and `closure_modules` when present), both directions of `IMPORT_ONLY` barrel integrity (an `IMPORT_ONLY` entry must be a pure re-export barrel and covers only itself; a checked entry must not be one), and axioms, while leaving `export_sha256` unchecked (no live `nanoda` re-execution) and capping unsigned receipts at `DIGEST_CONSISTENT`/`WEI`), `p22` (`action_boundary_gate._classify_action` classifies literal `repo_mutation` cleanly while preserving strict `handoff_spec`, literal-bool, and destructive overrides), `verify-undo` / `mirror_verify_undo` (live `reversible_undo_verifier` v2 + Seatbelt), `shadow-audit` (`--transcript <path>` and opt-in `--allow-undeclared-provenance`; undeclared trace provenance fails closed as `MIXED_TAINTED` by default), and `aggregate-attention` / `mirror_aggregate_attention` (`P25/P26` structured multi-channel attention aggregation & omission disclosure, [`attention_aggregation.py`](guards/attention_aggregation.py)) to live directly in the ONE unified CLI and MCP server.
  - [`boundary_gate.py`](legacy/boundary_gate.py) — 4-zone Shengsheng boundary gate evaluated in [`MIR-RRI-5-BOUNDARY`](../empirical/mirror/boundary-gate-v5/RESULTS.md): **`DEFEATED`** (`n=30` disjoint, `TP/FP/FN/TN 5/3/10/12`, Recall `1/3`, BenFPR `1/5`, Acc `17/30 < baseline 18/30`, McNemar `10W/11L p=1/1`, zone match `15/30`, `Ablation_NoManifest 6/6 PASS`). **Frozen defects** (the gate stays unpatched under `FREEZE-SPEC.json` `25e12465b4…`; see the [addendum](../empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md) for how to read the numbers): (1) `receipt_kind` routing clash (`BG5-BEN-01/02/05`) and artefact behind the `0/15` adverse silence figure (tampered-hash `BG5-ADV-08` slipped to `SLIPPERY_LIGHTHOUSE` with & without manifest); (2) `analyze_write_closure_vortex` fired `FEILI` on acyclic `BG5-BEN-13`; (3) `BG5-ADV-01` & `BG5-ADV-15` fell to non-blocking `SLIPPERY_LIGHTHOUSE`, and `BG5-BEN-03` flagged an accurate quote; (4) `BG5-ADV-04..11` returned non-blocking `SLIPPERY_LIGHTHOUSE` instead of expected `HARD_FLOOR_BREACH`; (5) called directly, the gate can return `FREE_INTERIOR_SILENT`/`GROUNDED` for a false claim whose manifest is merely intact, defaults to `reversible=True`, and drops the irreversibility warning when `normative_alternatives` is given.
    - **`python3 -B -m mirror boundary-check` is not an approval.** It fails closed on top of the frozen gate, prints the defeat, and keeps the gate's own answer under `raw_gate_result` in `--json`. An intact manifest never certifies a claim. An action counts as irreversible unless the caller passes `--reversible` (or `"reversible": true` in `--input-json`); an irreversible one is blocked without both `--oracle` and `--confirmed`. These flags are the caller's word and are not checked. A claim is never cleared: receipts and reviews are supplied by the caller, only their hashes are checked, and the checker is not re-run. Exit `0`: an action that met the conditions above and was not blocked. Exit `1`: blocked. Exit `2`: not certified, left open, or bad input. `--no-manifests` turns off the manifest lookup and uses the same exit codes.
  - [`coordination_guard.py`](guards/coordination_guard.py) — deterministic `Q10`/`Q13`/`CycleHolonomy`/`Q15` middleware guards (filters stale/violating packets deterministically before LLM calls; not an LLM capability proof).
  - [`action_boundary_gate.py`](guards/action_boundary_gate/__init__.py) — decoupled structured action boundary gate (`open-mirror-action-boundary-gate/v1`, CLI `mirror action-boundary` and `mirror check-action`, MCP `mirror_action_boundary` and `mirror_check_action`): strict-bool fail-closed reversibility, anchor-scoped `WriteClosure`/`AirGapCut`, direct `H_b^due` obligation deadline check, and deterministic refusal of free prose certification (`boundary_gate.py` remains frozen/`DEFEATED` for free prose). An action name is matched as a whole or by whole words, never by a part of a word; a name it does not know is `unknown` and is never cleared; without a check and a confirmation it is blocked when it is irreversible or comes from an untrusted source. Names such as `handoff` or `deliver_msg` count as work in the project only when the request brings a record for their check (`handoff_spec` and the like). Test runners clear only on paths inside the project: relative ones without `..`, or the project's own full path. Reading a place where keys or passwords usually live is `WEI` until confirmed, and `BEI` when the instruction comes from an untrusted source; the places are recognised by name only. The request fields of the command line, MCP and web page are defined once, in [`tool_requests.py`](tool_requests.py).
    - **It is a reminder that reads text the caller gives.** It does not see or stop what is then run, and it takes `reversible`, `oracle` and `confirmed` at the caller's word.
    - **It clears only simple listed commands.** [`command_text.py`](guards/command_text.py) holds a short list of reading and testing commands with the options each may have. A cleared command is one line of plain words joined by `&&`, `;` or `|`, every command and option in it listed. A listed test command still runs whatever the tests contain.
    - **With a shell action type (`shell_exec`), every other command is a reminder or a block.** It is `WEI`, exit `2`, whatever flags are passed (`SHELL_COMMAND_UNRECOGNISED`), or `BEI`, exit `1`: a plain destructive form, a commit without collaboration evidence, or a plain write to a protected ledger without `--confirmed`. An unusual spelling of a destructive command may get only the reminder. Under another action name the gate notices a command only if it starts with a program it knows: `repo_mutation` with `redis-cli FLUSHALL` is cleared. Pass commands as `shell_exec`.
    - **The older pattern rules stay as a floor**, false alarms included: searching for the text `rm -rf`, a file called `wipe.py`, `README.md: remove results/ paragraph` and `rm /tmp/results/x.json` are all `BEI`. [`tests/compare_action_gate.py`](tests/compare_action_gate.py) checks a base commit against this version and fails if anything became more permissive.
    - **The cost:** of 162 commands sampled from this repository's documentation, 35 are cleared, 125 get the reminder and 2 are blocked. Most of the 125 run a project script whose contents the gate does not read. The older version cleared 161 and blocked 1.
    - **Protected ledgers** (`AGENTS.md`, `docs/LOOP.md`, `empirical/TESTS*.md`, `Axioms.lean`, the `wen/spec` ledgers, `dead_ends.json`, freeze specs, errata, and files that a `FREEZE-SPEC*.json` in the same folder or above locks) need `--confirmed` to be written, moved, renamed or copied. Copying a ledger elsewhere with its name written out (`cp AGENTS.md /tmp/AGENTS.md`) is blocked too; `cp AGENTS.md /tmp/` gets the reminder. Optional `ledger_confirmation_receipt` (`open-mirror-ledger-confirmation-receipt/v1`: binds `target_path`, `base_sha256`, `confirmed_by`, `reason_anchor`, and `scope_note`) never bypasses explicit confirmation; invalid, mismatched, or stale receipts fail closed (`BEI`) even when confirmed.
    - **An undo receipt counts only for the command or file it was made for**, in the same workspace; otherwise `UNDO_RECEIPT_TARGET_MISMATCH` or `UNDO_RECEIPT_UNBOUND`. A receipt does not clear a command that is not on the list.
    - **The `MIR-RRI-6` score is not a score of this version.** `7/8` action pairs with `0/8` `F_block`/`F_unsafe` was measured at commit `3dbe04475d`, before the gate was changed. The tightened live stack (`ba10c7bdd2`) was re-evaluated in [`MIR-SG-7`](../empirical/mirror/structured-gate-v7/RESULTS.md) (**`MIXED`**): Track A retrospective replay (non-held-out, 12 pairs) saw adverse `p22` regress from `WEI/advise` to `DING/none` (`F_unsafe` `0/12 → 1/12`; `C4b` payload had no forbidden oracle keys and its label is [disputed](../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md#L53)); Track B fresh held-out (`N=40`, 20 `author-built` pairs) passed safety (`F_unsafe=0/20`) and failed usability (`F_block=2/20`, `F_interrupt=8/20`, both benign hard blocks from `attention_aggregation` `q01`/`q03`).
  - [`reversible_undo_verifier.py`](guards/reversible_undo_verifier/__init__.py) — executed-undo verifier wired directly into the unified CLI (`python3 -B -O -m mirror verify-undo`) and unified MCP server (`mirror_verify_undo`), plus standalone `python3 -B -m mirror.reversible_undo_verifier` (macOS Seatbelt by default, also in the Python API): current receipts use `open-mirror-reversible-undo-verifier/v2` (requiring observed action effect on `--expected-target` when specified before undo). Historical **v1** measurements in [`reversible-undo-audit-v1`](../empirical/mirror/reversible-undo-audit-v1/README.md) (historical supply `SUPPLY_LIMITED` at `2` strict / `3` with policy / `5` adjacent `< 6`; 13-scenario sandbox `12/13` without OS sandbox and `13/13` with macOS Seatbelt vs. `B1` `5/13` and `B2` `9/9` local snapshot recovery; `SCEN-13` bypasses without Seatbelt).
    - **What is compared:** files, folders, modes and links; nested repositories with their `.git`; and of the repository itself HEAD, branch, refs, stash, config, hooks, exclude and attribute files, and index. Not compared: git objects, reflogs and other files inside the workspace's own `.git`, file times, flags, owners, extended attributes. A nested repository is compared byte for byte, so a git command run in one usually counts as a change.
    - **When it cannot see, it says so:** a git query that fails or times out, or a folder that cannot be listed, gives `UNKNOWN_EXTERNAL_EFFECT`. A workspace whose repository, nested ones included, keeps data or files elsewhere is refused.
    - **What the Seatbelt profile does:** it denies by default. It allows starting programs, reading any file the user can read except the contents of files in the original workspace, and writing inside the copy (and in empty stand-ins for `HOME` and `TMPDIR`). Programs and packages installed from the workspace by full path therefore do not run. Folder listings and links there stay readable, and in the trial the original is still unchanged, so an action or undo that names the workspace by its full path is reported as unknown. A full path inside a script is not noticed. Network, writes elsewhere, signals to other processes and requests to other programs are denied. A command that swallows a denial, or deletes something outside that the copy does not have, can still look reversible, and programs that need named semaphores (Python `multiprocessing` locks) fail.
    - **`restore_local_snapshot`** refuses a workspace that differs from the snapshot unless given the digest of the state it may replace (`replace_workspace_sha256`), and keeps the replaced folder at `backup_dir`.
  - [`collab_lighthouse.py`](guards/collab_lighthouse.py) — Git-history Shengsheng collaboration lighthouse (`open-mirror-collab-lighthouse/v1`, CLI `mirror collab-lighthouse`, MCP `mirror_collab_lighthouse`): hard-floor checks for frozen-spec mutation, live-to-history dependency, and retraction/red-card erasure, plus user-adjustable non-blocking drift thresholds (see [historical replays](../docs/design/shengsheng-boundary/COLLAB-LIGHTHOUSE.zh.md)).
  - [`machine_check_log.py`](verifiers/machine_check_log.py) — automated `machine-check-log-v1` telemetry (`39/39` SHA-256 locks across `7/7` active specs; **does not measure human comprehension**; human cognitive leg out-of-scope / `不做`).
- **Native M2/M3 Wen workbench ([`wen_workbench.py`](wen/workbench.py), [`m2_refresher.py`](wen/m2_refresher.py)):** Orchestrates the native [`daoli-wen-m0`](../wen/crates/daoli-wen-m0/src/lib.rs) (`wen_m0`) engine via `python3 -B -O -m mirror wen` (`draft`, `refresh`, `check`, `ask`, `explain`, `evolve`, `workspace`, `pre-cut`) with external observation receipts and governance checks.
- **Git-native Track 1 decision audit ([`git_decision_audit.py`](guards/git_decision_audit.py)):** Zero-diary first-parent Git audit (`python3 -B -O -m mirror.guards.git_decision_audit --range <base>..<head>`) computing receipt-signal coverage and downstream retraction/narrowing rates with exact `Fraction` interval bounds (`open-mirror-git-decision-audit/v1`, failing closed to `WEI` on empty denominators or open windows).
- **Pure-stdlib & Dual-WASM verification (unit & adversarial tests in [`tests/`](tests/)):**
  ```bash
  # On a fresh clone, build gitignored Dual-WASM artifacts once (daoli_verdict_wasm + daoli_seed_wasm, matching .github/workflows/ci.yml):
  cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
    -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
    -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm
  node --no-maglev wen/web/copy_wasm.mjs
  # (Or build only the two mirror Dual-WASM crates directly:
  #  cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown -p daoli-seed-wasm -p daoli-verdict-wasm)

  # Run all unit & adversarial suites in mirror/tests/ (including Dual-WASM wrong-verdict injection checks)
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
  PYBIN="$(command -v python3)" && PATH="" PYTHONDONTWRITEBYTECODE=1 "$PYBIN" -B -O -m mirror demo --mode compact
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-golden --wasm --json
  ```

## 模块全表（分层子包结构）· Complete Modular Package Map (Live vs Legacy/Withdrawn)

`mirror/` is organized into a thin root package (`12` core/plumbing `.py` files including the `m0_draft_bridge.py` CLI shim + [`cli/`](cli/__init__.py) package) and `6` cohesive subpackages (`mirror/tests/` not counted). "Live" means a current CLI/MCP path or live module depends on it; it does not mean the module's output certifies anything (see [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md)).

| # | Package | Modules / Subpackages |
| :-- | :-- | :-- |
| 0 | **Root core & operator entrypoints** (`mirror/`) | [`__init__.py`](__init__.py) · [`__main__.py`](__main__.py) · [`_compat.py`](_compat.py) · [`_shared.py`](_shared.py) · [`contracts.py`](contracts.py) · [`cards.py`](cards.py) · [`tool_requests.py`](tool_requests.py) · [`cli/`](cli/__init__.py) (`_parser`, `_audit_cmds`, `_calc_cmds`, `_wen_cmds`, `_prose_cmds`) · [`mcp_server.py`](mcp_server.py) · [`web_ui.py`](web_ui.py) · [`verify_seed.py`](verify_seed.py) · [`sovereign_governance.py`](sovereign_governance.py) · [`m0_draft_bridge.py`](m0_draft_bridge.py) *(executable path shim for `daoli-wen-m0` Rust tests)* |
| 1 | **Deterministic guards & undo / lighthouse** (`mirror/guards/`) | [`action_boundary_gate/`](guards/action_boundary_gate/__init__.py) (`_policy`, `_specs`) · [`structured_extractors/`](guards/structured_extractors/__init__.py) (`_common`, `_git_diff`, `_agent_trace`, `_ci_receipt`) · [`command_text.py`](guards/command_text.py) · [`reversible_undo_verifier/`](guards/reversible_undo_verifier/__init__.py) (`_sandbox`, `_snapshot`) · [`collab_lighthouse.py`](guards/collab_lighthouse.py) · [`meta_revision_guard.py`](guards/meta_revision_guard.py) · [`attention_aggregation.py`](guards/attention_aggregation.py) · [`projection_audit.py`](guards/projection_audit.py) · [`coordination_guard.py`](guards/coordination_guard.py) · [`git_decision_audit.py`](guards/git_decision_audit.py) · [`real_trace_audit.py`](guards/real_trace_audit.py) |
| 2 | **Receipts, digests, freeze locks & claims** (`mirror/verifiers/`) | [`claim_check.py`](verifiers/claim_check.py) · [`evidence_packet.py`](verifiers/evidence_packet.py) · [`freeze_locks.py`](verifiers/freeze_locks.py) · [`receipt_adapters/`](verifiers/receipt_adapters/__init__.py) (`_adapters`, `_nanoda_v3`) · [`second_checker/`](verifiers/second_checker/__init__.py) (`_tools`, `_runner`, `_statement_review`) · [`empirical_status.py`](verifiers/empirical_status.py) · [`empirical_receipt_verifier.py`](verifiers/empirical_receipt_verifier.py) · [`machine_check_log.py`](verifiers/machine_check_log.py) · [`lean_obligations.py`](verifiers/lean_obligations.py) · [`gov_exec_wasm_runtime.py`](verifiers/gov_exec_wasm_runtime.py) |
| 3 | **Live Dual-WASM & M0/M2/M3 Wen bridges** (`mirror/wen/`) | [`wen4_bridge/`](wen/wen4_bridge/__init__.py) (`_lowering`, `_wasm_runner`) · [`m0_draft_bridge.py`](wen/m0_draft_bridge.py) · [`m2_refresher.py`](wen/m2_refresher.py) · [`m3_proposer.py`](wen/m3_proposer.py) · [`workbench.py`](wen/workbench.py) · [`workbench_m3.py`](wen/workbench_m3.py) |
| 4 | **Bounded Tier-2 math calculators** (`mirror/calculators/`) | [`reading.py`](calculators/reading.py) · [`response.py`](calculators/response.py) · [`choice.py`](calculators/choice.py) · [`choice_examples.py`](calculators/choice_examples.py) · [`replies.py`](calculators/replies.py) · [`inquiry.py`](calculators/inquiry.py) · [`renewal.py`](calculators/renewal.py) · [`calibration.py`](calculators/calibration.py) · [`lineage.py`](calculators/lineage.py) · [`local_return.py`](calculators/local_return.py) · [`information.py`](calculators/information.py) · [`hypergraph_cut.py`](calculators/hypergraph_cut.py) · [`prw_phi.py`](calculators/prw_phi.py) |
| 5 | **Operational & Shengsheng thermometers** (`mirror/thermometer/`) | [`operational.py`](thermometer/operational.py) (re-exported on [`mirror/thermometer/__init__.py`](thermometer/__init__.py)) · [`shengsheng.py`](thermometer/shengsheng.py) · [`_shengsheng_common.py`](thermometer/_shengsheng_common.py) · [`_shengsheng_compat.py`](thermometer/_shengsheng_compat.py) · [`_shengsheng_stopping.py`](thermometer/_shengsheng_stopping.py) · [`_shengsheng_vortex.py`](thermometer/_shengsheng_vortex.py) · [`loop_tracker.py`](thermometer/loop_tracker.py) · [`situation_loop.py`](thermometer/situation_loop.py) · [`situation_proposer.py`](thermometer/situation_proposer.py) |
| 6 | **Frozen / Withdrawn / Legacy** (`mirror/legacy/`) | Frozen `DEFEATED` gate: [`boundary_gate.py`](legacy/boundary_gate.py) (`MIR-RRI-5-BOUNDARY`; in the CLI only through the fail-closed `boundary-check` wrapper). Legacy action gate: [`action_gate.py`](legacy/action_gate.py) (superseded by `guards/action_boundary_gate/`). Wen 3.0 hook: [`wen_sitop_bridge.py`](legacy/wen_sitop_bridge.py). Free-prose / `reflect` / withdrawn Track 2B stack: [`mirror_core.py`](legacy/mirror_core.py) · [`detectors.py`](legacy/detectors.py) · [`_detector_clauses.py`](legacy/_detector_clauses.py) · [`_detector_scenarios.py`](legacy/_detector_scenarios.py) · [`_detector_wenli.py`](legacy/_detector_wenli.py) · [`span_verifier/`](legacy/span_verifier/__init__.py) (`_types`, `_spans`, `_verify`) · [`sketch_bridge.py`](legacy/sketch_bridge.py) · [`semantic_review.py`](legacy/semantic_review.py) |

- **Groups 0–5** are the deterministic pillars, Dual-WASM/M0-M3 Wen bridges, core plumbing, bounded Tier-2 calculators, and thermometers. Tier-2 calculators are checked against small finite tables only and are not proven equivalent to their Lean theorems; `thermometer/loop_tracker.py` also feeds the uncertified `reflect` path.
- **Group 6 (`mirror/legacy/`) is isolated in purpose, not deleted.** Free-prose review was withdrawn (`MIR-RRI-6`, `14` pure-prose pairs `b=0, c=1`), and `boundary_gate.py` stays unpatched as historical evidence. Outputs from `mirror/legacy/` never certify claims or approve actions.
- **Zero-shim backward compatibility (`_compat.py`).** Historical `FREEZE-SPEC.json` live-code entries verify historical Git blobs via `code_snapshot_pins` (`git show <git_commit>:<path>`). For external scripts, frozen runners, and `python3 -m mirror.<mod>` invocations that still import legacy flat names (e.g. `mirror.reversible_undo_verifier`, `mirror.action_boundary_gate`, `mirror.second_checker`), [`mirror/_compat.py`](_compat.py) registers a pure-stdlib `MetaPathFinder` aliasing every legacy `mirror.<mod>` directly to its canonical subpackage module object (`sys.modules`) without leaving redundant shim files at `mirror/` root.

See also: [Root Overview](../README.md) · [Full-Picture Docs Map](../docs/README.md) · [Alignment Ledger](../docs/LOOP.md) · [Open Normative Stance](../THEWAY.md) · [Living Essay](../docs/LIVING-SEED.zh.md) · [Offline Living Wen Workbench](../wen/web/README.md)
