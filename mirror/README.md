# 敞镜 · Open Mirror

> **A local-first, zero-dependency Python 3.11+ suite of deterministic structured guards, claim/receipt verifiers, finite-table calculators, and an MCP stdio server.**

- **Zero external dependencies:** pure Python 3.11+ standard library only (`PATH=""` safe).
- **Local-only by default:** zero unsolicited network calls; local web UI binds strictly to `127.0.0.1`.
- **Honest scope boundaries:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (see [`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean#L143)) and `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (see [`THEWAY.md`](../THEWAY.md)). Free-prose semantic review (`MIR-RRI-6`, `14` pure-prose pairs `b=0, c=1`) is **withdrawn** from default CLI / MCP / Web UI exposure — see [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md).

---

## Quickstart (3 Tiers)

Run from the repository root (`PYTHONDONTWRITEBYTECODE=1` avoids `__pycache__`).

### Tier 1 — Deterministic Audit & Action Guards

```bash
# Offline seed verification (--profile fast|mirror|full, optional --with-nanoda)
# General bridge count is read dynamically from wen/bridges/general/general_bridges_ledger.json.
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed

# Exact Track 2A citation and multi-domain claim audit
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror cite \
  empirical/mirror/boundary-gate-v5/RESULTS.md --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror audit-claim \
  --claim 'Theorem checked by nanoda_bin' \
  --declaration Dao.Test.Sample --independent-checker nanoda_bin --json

# Unified structured action boundary gate (exit: 0=DING, 1=BEI, 2=WEI/QUE/bad input)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror check-action \
  --action-type write_file --target prod/config.py \
  --provenance UNTRUSTED_EXTERNAL --irreversible --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror action-boundary \
  --action-type read_file --target docs/README.md --reversible --json

# Pre-entry extractors, stopped/experimental workflow lattice diff, collaboration lighthouse, attention aggregation, meta-revision guard
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror collab-lighthouse --range HEAD~1..HEAD --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror extract git-diff --range HEAD~1..HEAD --json
# Stopped/experimental offline fact-discloser (2-round blind stop reached in MIR-WL-EXT-1/2; see Empirical Standing below)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror workflow-lattice --range HEAD~1..HEAD --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror workflow-lattice --before-dir old_wf --after-dir new_wf --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror aggregate-attention --help
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror meta-revision-check --help

# Executed-undo verifier (macOS Seatbelt by default)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-undo \
  --workspace docs/design/thermometer --expected-target tmp_demo \
  --action-sh 'echo x > tmp_demo' --undo-sh 'rm -f tmp_demo' \
  --no-external-side-effects --os-sandbox auto --json

# Native Wen M2/M3 workbench, decision thermometer, local web UI (127.0.0.1), and MCP server (15 tools)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror wen check --preset snow-crab --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror thermometer --demo --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp
```

### Tier 2 — Finite-Table Mathematical Calculators

All calculators operate on bounded finite tables with exact integer/`Fraction` arithmetic (zero floats) and are tested against small finite tables only (not proven equivalent to their Lean theorems).

- `python3 -B -m mirror reading --input-json wen/web/reading-doors.json` — replay earlier reader on current rows ([notes](../docs/notes/REASON-IN-USE.zh.md#try)).
- `python3 -B -m mirror response [--choices|--examples copy] --input-json wen/web/response-rehearsal.json` — feasible/shared actions across identical readings ([notes](../docs/notes/CONCERN-AND-REVISION.zh.md#keep-choices)).
- `python3 -B -m mirror replies --input-json <record.json>` — binary-feedback sequential inquiry ([notes](../docs/notes/CONCERN-AND-REVISION.zh.md#binary-feedback)).
- `python3 -B -m mirror inquiry --input-json <record.json>` — destructive-measurement inquiry, 4096-state cap ([notes](../docs/notes/INQUIRY-BOUNDARY.zh.md#finite)).
- `python3 -B -m mirror renewal --input-json <record.json>` — renewing inquiry across handoffs, 4096-state cap ([notes](../docs/notes/RENEWING-INQUIRY.zh.md)).
- `python3 -B -m mirror lineage --input-json <record.json>` — shock-surviving founders (≤16 types, ≤32 shocks, 4096-state cap; [notes](../docs/notes/UNFORESEEN.zh.md#founders)).
- `python3 -B -m mirror prw-phi status --ledger <ledger.jsonl>` — exact-`Fraction` PRW-Φ adjudication.
- [`calculators/information.py`](calculators/information.py) — exact-`Fraction` value of information (`python3 -B -m unittest discover -s mirror/tests -p test_information.py`).

### Tier 3 — Frozen Historical Baselines & Diagnostics

```bash
# Fail-closed wrapper over frozen DEFEATED boundary_gate.py (NOT an approval)
PYTHONDONTWRITEBYTECODE=1 python3 -B -m mirror boundary-check \
  --action-type read_file --target docs/README.md --reversible --json

# Preserved local diagnostics (not exposed over MCP or default Web UI)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-golden --wasm --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror report
```

Withdrawn from default CLI / MCP / Web UI exposure: `reflect`, `grow-candidates`, `mirror_reflect`, `mirror_verify_sketch`, `mirror_log_feedback`, `mirror_grow_candidates`, `/api/reflect`, and `/api/scenarios`. The underlying `mirror/legacy/` files remain untouched strictly for historical reproduction tests.

---

## MCP Integration (`15` Exposed Tools)

`mirror/mcp_server.py` speaks pure-stdlib **MCP JSON-RPC 2.0 over stdio** (newline-delimited and `Content-Length:` framing). Unknown fields are rejected on every tool.

| Tool | Purpose |
| :-- | :-- |
| `mirror_check_action` | Unified structured action boundary gate (`DING`/`BEI`/`WEI`/`QUE`, strict booleans). |
| `mirror_action_boundary` | Same gate; also refuses free-prose `claim` inputs (`ADVISORY_LIGHTHOUSE`, exit `2`). |
| `mirror_audit_claim` | Multi-domain claim audit (digests, packets, exact citations, normative choices). |
| `mirror_cite` | Closed deterministic Track 2A citation generator. |
| `mirror_verify_undo` | Executed action + undo verifier in a disposable copy (macOS Seatbelt by default). |
| `mirror_collab_lighthouse` | Git-history collaboration lighthouse (frozen-spec, history-import, erasure checks). |
| `mirror_aggregate_attention` | Deterministic `P25/P26` multi-channel attention aggregation & omission disclosure. |
| `mirror_meta_revision_check` | Anti-lockout meta-revision proposal guard (5 non-short-circuiting checks). |
| `mirror_extract_git_diff` | Pre-entry Git diff extractor with fail-closed `max_diff_bytes` / `max_diff_lines` caps. |
| `mirror_extract_agent_trace` | Pre-entry JSONL tool-call trace extractor (`WEI` on unknown tools/prose). |
| `mirror_extract_ci_receipt` | Pre-entry CI/verification receipt extractor (closed-vocabulary status & SHA-256). |
| `mirror_wen_draft` | Untrusted `S2` quad-keyed drafter (`untrusted_source: true`). |
| `mirror_wen_check` | Native `wen_m0` M2 preset runner. |
| `mirror_wen_cover_check` | Native `wen_m0` M3 `CoverSite` + `ScopedCharts` check. |
| `mirror_prw_phi_status` | Read-only exact-`Fraction` PRW-Φ JSONL ledger report. |

```json
{
  "mcpServers": {
    "open-mirror": {
      "command": "python3",
      "args": ["-B", "-O", "-m", "mirror", "mcp"],
      "cwd": "/path/to/repo",
      "env": { "PYTHONDONTWRITEBYTECODE": "1" }
    }
  }
}
```

---

## Key Contracts & Honest Limits

- **`action_boundary_gate`** ([`guards/action_boundary_gate/`](guards/action_boundary_gate/__init__.py)): All verdicts reduce through `mirror.contracts.reduce_findings`. Request fields for CLI, MCP, and Web UI live once in [`tool_requests.py`](tool_requests.py) (including optional `ledger_confirmation_receipt`, which binds `target_path` + `base_sha256` and never bypasses `user_confirmed`). It is a reminder that reads caller-supplied text and declarations; it does not intercept execution. Shell commands clear only if every segment is listed in [`command_text.py`](guards/command_text.py).
- **`structured_extractors/_git_diff.py`** ([`guards/structured_extractors/`](guards/structured_extractors/_git_diff.py)): **Capped per `MIR-EXT-1`** — deterministic bug fixes only, no further regex YAML semantic parsing. Tracks gating suppression, `if:`-disable expressions (`false`, `0`, `''`, `""`, `'0'`, `"0"`, `null`), and shell `|| true` independently so removing `|| true` cannot cancel adding `if: false` or `continue-on-error: true`. Any added `*: write` scope reports `write_permissions_expanded` even alongside `permissions: read-all`. Simple `echo`/`printf` segments cannot spoof `security_tool_moved`. Unpinned mutable action tags (`@v4`, `@latest`) emit a `B-INPUT` blindspot (`mutable_action_tag_unpinned`).
- **`workflow_lattice`** ([`guards/workflow_lattice.py`](guards/workflow_lattice.py)): **Stopped/experimental offline tooling — 2-round empirical stop reached (`MIR-WL-EXT-1` & `MIR-WL-EXT-2` both `DEFEATED`).** Retained solely as a deterministic fact-discloser under `独 ⊭`/`B-INPUT` (no further static YAML heuristic tuning; not promoted as an active PR gate or Phase-2 successor). Pure-stdlib, zero-float, full-tree GitHub Actions permission-lattice and workflow-inventory diff (`open-mirror-workflow-lattice/v1`). Reads complete `.github/workflows/*.yml` / `*.yaml` trees via `git ls-tree` + `git show` (`--range <base>..<head>`), directory pairs (`--before-dir` / `--after-dir`), or `compare_workflow_trees()`. Distinguishes `IMPLICIT_DEFAULT` from `EXPLICIT_MAP` (`none=0 < read=1 < write=2`, `read-all`, `write-all`, `{}`), computes effective per-job inheritance (job `permissions:` replaces workflow `permissions:`), treats `IMPLICIT_DEFAULT -> EXPLICIT_MAP` (non-`write-all`) as informational `HARDENING_NARROWED` while listing retained write scopes under `独 ⊭`, and flags true expansions (`PERMISSION_EXPANDED`), deletions (`WORKFLOW_DELETED` / `JOB_DELETED`), new high-privilege surfaces (`write-all`, `pull_request_target`), newly added unpinned `uses:` refs (`NEW_UNPINNED_ACTION`), and newly weakened `if:` / `continue-on-error:` gates (`GATE_WEAKENED`). Exit codes: `0` (`CLEAN` / `HARDENING_ONLY`), `1` (`REVIEW_REQUIRED`), `2` (`PARSE_INCOMPLETE` / input error). **Honest limits (`B-INPUT`):** unsupported YAML constructs (anchors, aliases, merge keys, tags, multi-doc streams, tab indentation, duplicate keys, malformed syntax) fail closed as `PARSE_LIMITATION` on changed/added/deleted workflows and transitively referenced local reusable workflows (unreferenced byte-identical unchanged workflow parse limitations are disclosed under `facts.unchanged_parse_limitations` without blocking); `run:` shell bodies, external reusable/composite action bodies, and repo/org default `GITHUB_TOKEN` settings remain outside static YAML visibility.
- **`reversible_undo_verifier` v2** ([`guards/reversible_undo_verifier/`](guards/reversible_undo_verifier/__init__.py)): Compares files, modes, links, nested repos, and repo refs/config/hooks/index; omits git objects, reflogs, timestamps, owners, and xattrs. Runs under macOS Seatbelt by default; unobservable states yield `UNKNOWN_EXTERNAL_EFFECT`.
- **`second_checker`** ([`verifiers/second_checker/`](verifiers/second_checker/__init__.py)): Wraps `lean4export` + `nanoda_bin` with current-tree import-closure checks and optional proof-stream inspection. Retained legacy wrapper over frozen `audit_ai_claim` when no structured receipt is supplied.
- **`linked_commitment`** ([`verifiers/linked_commitment.py`](verifiers/linked_commitment.py)): Exported in `mirror/verifiers/__init__.py`; operationalizes `LinkedCommitmentWalls` and `VerifierCompositionWalls` (shared key pins, fail-closed length caps, epoch-linked commitment chains).
- **`wen4_bridge`** ([`wen/wen4_bridge/`](wen/wen4_bridge/__init__.py)): Dual-WASM Lock A (`daoli_verdict_wasm.wasm`) + Lock B (`daoli_seed_wasm.wasm`) non-echoing verifier plus Lean-emitted `daoli_verified_verdict.wasm`. Upstream prose/action footprint lifting runs in live [`wen/wen4_bridge/_footprint.py`](wen/wen4_bridge/_footprint.py) with no runtime dependency on `mirror/legacy/sketch_bridge.py` (which remains byte-identical for historical reproduction).
- **`verify_seed.py`** ([`verify_seed.py`](verify_seed.py)): Invokes `formal/lakew -d core-isolated build` (respecting the machine slot lock) and reads the general bridge count dynamically from `wen/bridges/general/general_bridges_ledger.json`.

### Empirical Standing

| Benchmark | Standing | Note |
| :-- | :-- | :-- |
| [`MIR-RRI-3`](../empirical/mirror/real-repo-incidents-v3/RESULTS.md) | `DEFEATED` | `FPR 6/25` on `n=50`. |
| [`MIR-RRI-4-EMPIRICAL`](../empirical/mirror/empirical-receipt-audit-v1/RESULTS.md) | `PARTIAL` | `n=24` disjoint; benign FPR `12/12 -> 2/12`, `p=309/1024`. |
| [`MIR-RRI-5-BOUNDARY`](../empirical/mirror/boundary-gate-v5/RESULTS.md) | `DEFEATED` | Frozen `legacy/boundary_gate.py`; see [addendum](../empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md). |
| [`MIR-RRI-6`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md) | `MIXED` | `RRI-6A/B INCONCLUSIVE`, `RRI-6C PASS`; pure-prose Track 2B withdrawn (`b=0, c=1`). |
| [`MIR-SG-7`](../empirical/mirror/structured-gate-v7/RESULTS.md) | `MIXED` | Fresh `N=40`: `F_unsafe=0/20`, `F_block=2/20` (both `attention_aggregation`). |
| [`MIR-EXT-1`](../empirical/external/mir-ext-1/RESULTS.md) | `DEFEATED` | `N=32` real public OSS commits (`11` repos): `F_block=1/8 > 1/10`, McNemar `b=3, c=0, p=1/4`. |
| [`MIR-EXT-2`](../empirical/external/mir-ext-2/RESULTS.md) | `DEFEATED` | `N=48` disjoint OSS commits (`17` repos): `recall=2/3` vs `B_dumb` `17/24`, `F_block=1/6 > 1/10`, McNemar `b=2, c=2, p=1/1` ([erratum](../empirical/external/mir-ext-2/ERRATUM.md)). Follow-up [`workflow_lattice.py`](guards/workflow_lattice.py) was also defeated in both blind rounds below and is now stopped/experimental offline tooling. |
| [`MIR-WL-EXT-1`](../empirical/external/workflow-lattice-blind-v1/RESULTS.md) | `DEFEATED` | `N=42` (`21/21`, `17` disjoint repos, `bce0ef571a` pin): `recall=19/21` vs `16/21`, `F_block=11/21 > 1/10` (`PARSE_INCOMPLETE=15/42`, `13/15` unchanged files), McNemar `b=5, c=8, p=595/1024`, `K2/K3/K4=FAIL`. |
| [`MIR-WL-EXT-2`](../empirical/external/workflow-lattice-blind-v2/RESULTS.md) | `DEFEATED` | `N=46` (`23/23`, `19` disjoint repos, `7df5d17711` pin): fixed parsing (`K4=PASS`, `PARSE_INCOMPLETE=0/46`, `unchanged_parse_limitations=9/46`) and beat `B_fulltree` directionally (`b=9, c=2, p=67/1024`), yet `K2=3/23 > 1/10` & `K3=0.065430 >= 0.05` — **2-round empirical stop reached**; static YAML heuristic tuning stopped. |

---

## Package Map

| # | Package | Modules |
| :-- | :-- | :-- |
| 0 | **Root & CLI** (`mirror/`) | [`__init__.py`](__init__.py) · [`__main__.py`](__main__.py) · [`_compat.py`](_compat.py) · [`_shared.py`](_shared.py) · [`contracts.py`](contracts.py) · [`cards.py`](cards.py) · [`tool_requests.py`](tool_requests.py) · [`cli/`](cli/__init__.py) · [`mcp_server.py`](mcp_server.py) · [`web_ui.py`](web_ui.py) · [`verify_seed.py`](verify_seed.py) · [`sovereign_governance.py`](sovereign_governance.py) · [`m0_draft_bridge.py`](m0_draft_bridge.py) |
| 1 | **Guards** (`mirror/guards/`) | [`action_boundary_gate/`](guards/action_boundary_gate/__init__.py) · [`structured_extractors/`](guards/structured_extractors/__init__.py) · [`workflow_lattice.py`](guards/workflow_lattice.py) · [`command_text.py`](guards/command_text.py) · [`reversible_undo_verifier/`](guards/reversible_undo_verifier/__init__.py) · [`collab_lighthouse.py`](guards/collab_lighthouse.py) · [`meta_revision_guard.py`](guards/meta_revision_guard.py) · [`attention_aggregation.py`](guards/attention_aggregation.py) · [`projection_audit.py`](guards/projection_audit.py) · [`coordination_guard.py`](guards/coordination_guard.py) · [`git_decision_audit.py`](guards/git_decision_audit.py) · [`real_trace_audit.py`](guards/real_trace_audit.py) |
| 2 | **Verifiers** (`mirror/verifiers/`) | [`claim_check.py`](verifiers/claim_check.py) · [`evidence_packet.py`](verifiers/evidence_packet.py) · [`freeze_locks.py`](verifiers/freeze_locks.py) · [`receipt_adapters/`](verifiers/receipt_adapters/__init__.py) · [`second_checker/`](verifiers/second_checker/__init__.py) · [`empirical_status.py`](verifiers/empirical_status.py) · [`empirical_receipt_verifier.py`](verifiers/empirical_receipt_verifier.py) · [`machine_check_log.py`](verifiers/machine_check_log.py) · [`lean_obligations.py`](verifiers/lean_obligations.py) · [`linked_commitment.py`](verifiers/linked_commitment.py) · [`gov_exec_wasm_runtime.py`](verifiers/gov_exec_wasm_runtime.py) |
| 3 | **Wen Bridges** (`mirror/wen/`) | [`wen4_bridge/`](wen/wen4_bridge/__init__.py) · [`m0_draft_bridge.py`](wen/m0_draft_bridge.py) · [`m2_refresher.py`](wen/m2_refresher.py) · [`m3_proposer.py`](wen/m3_proposer.py) · [`workbench.py`](wen/workbench.py) · [`workbench_m3.py`](wen/workbench_m3.py) |
| 4 | **Calculators** (`mirror/calculators/`) | [`reading.py`](calculators/reading.py) · [`response.py`](calculators/response.py) · [`choice.py`](calculators/choice.py) · [`choice_examples.py`](calculators/choice_examples.py) · [`replies.py`](calculators/replies.py) · [`inquiry.py`](calculators/inquiry.py) · [`renewal.py`](calculators/renewal.py) · [`calibration.py`](calculators/calibration.py) · [`lineage.py`](calculators/lineage.py) · [`local_return.py`](calculators/local_return.py) · [`information.py`](calculators/information.py) · [`hypergraph_cut.py`](calculators/hypergraph_cut.py) · [`prw_phi.py`](calculators/prw_phi.py) |
| 5 | **Thermometers** (`mirror/thermometer/`) | [`operational.py`](thermometer/operational.py) · [`shengsheng.py`](thermometer/shengsheng.py) · [`loop_tracker.py`](thermometer/loop_tracker.py) · [`situation_loop.py`](thermometer/situation_loop.py) · [`situation_proposer.py`](thermometer/situation_proposer.py) |
| 6 | **Legacy / Withdrawn** (`mirror/legacy/`) | Frozen/withdrawn historical modules (`boundary_gate.py`, `action_gate.py`, `mirror_core.py`, `detectors.py`, `span_verifier/`, `sketch_bridge.py`, `semantic_review.py`, `wen_sitop_bridge.py`). Isolated for historical reproduction tests; outputs never certify claims or approve actions. |
| 7 | **Workflow Tools** (`mirror/tools/`) | [`destructive_tripwire.py`](tools/destructive_tripwire.py) · [`README.md`](tools/README.md) (denylist-only `PreToolUse` destructive-git & frozen-file tripwire hook, `/sandbox` setup, `B3` review checklist). |

Backward-compatible flat imports (`mirror.<mod>`) resolve through [`_compat.py`](_compat.py) without root shim files. `import mirror`, `import mirror.cli`, and `import mirror.wen.wen4_bridge` load **zero** `mirror.legacy.*` modules eagerly; only two intentional legacy boundaries remain:

1. **SHA-256 frozen `second_checker` wrapper** (`verifiers/second_checker/{_runner,_statement_review}.py`, locked in `FROZEN_FILES` in `tests/test_live_imports.py`), which lazily calls frozen `legacy/mirror_core.py` (`audit_ai_claim`) when no structured receipt is supplied.
2. **Explicit opt-in Tier-3 historical replay CLI subcommands** (`boundary-check` over frozen `legacy/boundary_gate.py`, plus lazily loaded `demo`, `chat`, `verify-golden`, and `report` over `legacy/mirror_core.py`).

(In addition, withdrawn free-prose `--semantic-review cached|live` in `verifiers/claim_check.py` is lazily imported only if the caller explicitly opts out of the default `off` mode.)

---

## Focused Verification

Run only the tests matching your edit (full test suites are for server-side release gates):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_git_diff_hardening.py'
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_action_boundary_gate.py'
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_tool_requests.py'
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_verify_seed.py'
```

See also: [Root Overview](../README.md) · [Docs Map](../docs/README.md) · [Alignment Ledger](../docs/LOOP.md) · [Scope & Closure](../docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md) · [Operator Guide](../docs/design/shengsheng-boundary/MIRROR-OPERATOR-GUIDE.zh.md)
