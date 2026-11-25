# Cross-Model Audit Record: Hardcore Empirical Closed Loop

*AI-written audit synthesis (25 November 2026), branch `empirical-closed-loop-2026-11-25` in `.claude/worktrees/empirical-closed-loop` (`main` `/Users/ren/theories` untouched).*

---

## 1. Reviewers & Scope

- **OpenAI Codex CLI (`cx -m astra -e high`, `gpt-6.2-astra/high`, read-only):**
  - Pre-run audit (`01a2128c...`): audited frozen design, `trajectory_audit.py` manifest coverage, pre-`TRUNCATE` WAL sizing, reader parity, and LA2/LA4 controls before Batch 1 executed.
  - Post-Batch-2 Rounds 1–11 (continuing session `01a212c1-0feb-79c3-b414-6843123ebe4d`): adversarial read-only code & verifier attacks across `computed_ledger.py`, `bridge_*.py`, `independent_checks.py`, `lean/EmpiricalLoopCracks.lean`, and saved result JSONs.
- **Anthropic Claude Code CLI (`claude -p --model opus --permission-mode plan`, read-only):**
  - Pre-run audit (`--effort high`): co-reviewed Batch 1 protocol, SQLite WAL contention mechanics, and Bridge 1–3 designs prior to freeze.
  - Round-1 audit (`--effort high`): reviewed Batch 2 results, `EmpiricalLoopCracks.lean` theorem rigor (flagging `distNat_tri` / naturals dedup and trivial `h_traj` hypotheses), `CRACK-REPORT.md`, and `RESULTS.md`.
  - Round-2 check (`--effort medium`): returned **`PASS`** on commit `317f6abc2` (noting only the minor Lean header comment subsequently aligned in `f843f4f4c`).

---

## 2. Two-Layer Verification Architecture

To prevent circular self-certification without falling into brittle heuristics inside an in-process Python API:

| Layer | File | Enforced Contract | Boundary Stated Plainly |
|---|---|---|---|
| **Layer 1 (In-process Data Ledger)** | `computed_ledger.py` | Rejects manual bucket assignments; executes predicates live over unique non-empty `Mapping` records paired with schema-compatible planted negative controls; reconciles denominators; enforces failure/fiber-split precedence; validates `FiberWitnessPair` against `source_records` and premise `observer_grain`. | An in-process library cannot verify that Python dicts or callables constructed in memory came from an authentic disk corpus. |
| **Layer 2 (Zero-Circularity Out-of-Band Audit)** | `independent_checks.py` | Pure stdlib only (no imports from `computed_ledger`, `guarded_alignment`, or `bridge_*.py`). Replays prospective 60-tick SQLite WAL traces against pinned cohort manifests (`batch1`/`batch2`/`pilot`) and authenticates Bridges 1–3 ledgers directly against raw on-disk corpora (`replay-results.json`, `runs.json`, `calls.jsonl`, `runs/*.json`, `VERDICTS.json`), including canonical specs, `G0`/`G1`/`G2` projections, raw KT/bounded-mean/dyadic-mixture e-values & log-e values, `ARCH_ENFORCED` backing, full `P1..P6` frozen verdicts, L1 cell-mass envelopes, and LA4 `sample_refuted_seed` witnesses. | Reads saved bridge JSONs and raw disk corpora; two optional-section omission checks raised in Astra Round 11 remain documented below. |

---

## 3. Audit Trail & Commits (Chronological)

| Commit | Trigger / Audit Round | Key Findings Closed |
|---|---|---|
| `c03329d62` | User directive | Recorded Ren's 2026-11-25 verbatim directive in `sources/`. |
| `1e6f940bd` | Astra + Opus Pre-run | Anchored Batch 1 protocol, pinned `trajectory_audit.py` SHA-256, fixed pre-`TRUNCATE` WAL sampling, reader parity, and LA2/LA4 controls prior to Batch 1 run. |
| `5c41eed5d` | Execution | Recorded Bridges 1–3, Batch 1 (`1001..1040`), and failures-first `CRACK-REPORT.md`. |
| `2e7347479` | Execution | Added `ville_actuation_aware_v2`, LA4 `v2_control_differenced_diagnostics`, `EmpiricalLoopCracks.lean`, and Batch 2 freeze. |
| `5a0592a9d` | Execution | Recorded held-out Batch 2 (`2001..2040`), `-O` unit tests, and `RESULTS.md`. |
| `317f6abc2` | Astra + Opus Round 1 | Closed trace 60-tick / timestamp state-machine replay holes, `StructuralCheckEvidence` conflict precedence, LA4 `planted_control_caught`, Lean helper dedup & constructive bounded-growth proofs, `CRACK-REPORT.md`/`RESULTS.md` wording fixes, and board Row `ECL` claim. (**Claude Opus Round-2 `PASS` on `317f6abc2`.**) |
| `f843f4f4c` | Astra Round 2 | Auto-loaded freeze manifests for `batch1`/`batch2`, pinned 60/165000/3/4096 protocol fields & deterministic arrival/reader schedules against cross-seed arm swaps, rejected bare booleans and unreconciled `total_count`, required live `source_records` lookup, updated LA2/LA4 JSON wording, and updated Lean header comment. |
| `e81b33b96` | Astra Round 3 | Enforced `mode in ("pilot","batch1","batch2")` allowlist + canonical cohort mapping, required unique structured `Mapping` records & non-builtin predicates, matched `FiberSplitEvidence.observer_grain` to premise `observer_grain`, and aligned `bridge_la2.py`/`bridge_la4.py` docstrings. |
| `77ef46a1f` | Astra Round 4 | Fixed AgentDojo G2-separable fallback to wrap cells as `Mapping` dicts (`bridge_agentdojo.py`), documented the Layer-1/Layer-2 boundary (`computed_ledger.py`), and added standalone AgentDojo/LA2/LA4 ledger audits (`independent_checks.py`). |
| `7101da306` | Astra Round 5 | Pinned canonical `premise_id -> (observer_grain, statement, lean_ref)` mappings, reconciled missing-receipt counts, supported legitimate `ARCH_ENFORCED` on complete G2-separable subsets, and verified all 18 `P1..P6` frozen LA4 outcomes. |
| `916f7e9c2` | Astra Round 6 | Pinned `mechanism`/`scope_condition` on AgentDojo completeness & G2-separable paths, disallowed fake `CONE_UNREFUTABLE_BLIND_SPOT` when `G0`/`G1` mixed cells = `0`, checked `extra_metrics`, and restored `verify_la4_bridge_ledger(doc, verdicts_path)` positional arg compatibility. |
| `84acff84c` | Astra Round 7 | Enforced `_verify_sequential_premise_consistency`, standalone KT replay on AgentDojo, and LA2 `n_violations` / witness ID checks. |
| `248ab3006` | Astra Round 8 | Tightened `max_e >= e_value` & `1 <= refuted_at <= n_obs`, added standalone raw LA4 bounded-mean & dyadic-mixture C1 crossing/timing replay, and compared full reconstructed LA2 witness dicts. |
| `04e8ba0f6` | Astra Round 9 | Pinned `alpha="1/20"` & `threshold="20"`, verified raw-recomputed `max_e`/`e_value`/`wealth_at_refutation`, and independently recomputed all 9 LA4 L1 cell-mass groups (`cum_cell_envelope`, `max_1step_cell_envelope`, ratios) directly from raw run files. |
| `4853b00e9` | Astra Round 10 | Extended verification to `max_log_e`/`final_log_e`, LA4 `sample_refuted_seed` per-seed witnesses, `v2_control_differenced_diagnostics`, and LA2 `control_event_count`/`stepwise_details`. |
| **Round 11** | Astra Round 11 (`task-1127`) | Confirmed **all Round-10 reproducers closed**, **0 blocking defects**, and all 4 genuine saved bridge JSONs + both 40-seed batches pass without `/tmp`. **Two open Layer-2 hardening notes** recorded cleanly below. |

---

## 4. Open Audit Notes & Verification Scope Limits

1. **Astra Round-11 open substantive notes (Layer 2 `independent_checks.py`):**
   - `verify_la2_bridge_ledger`: checks `stepwise_details` only when present (`if "stepwise_details" in bridge_doc:`) and reconciles `late_endpoint_ties`, `calls_8_1_one_note`, and `in_time_ctrl_turned` — it does not reject omitting `stepwise_details`, emptying `late_step5_violations`/`late_step7_violations`, or changing `calls_8_1_no_note`.
   - `verify_la4_bridge_ledger`: checks `v2_control_differenced_diagnostics` against all 480 raw run files when present (`if "v2_control_differenced_diagnostics" in bridge_doc:`), so omitting that optional section is accepted.
2. **Read-only sandbox `/tmp` limit:** In Astra's read-only Codex sandbox (`task-736`, `task-801`), 2 of the unit tests using `tempfile.TemporaryDirectory()` (`test_freeze_enforcement_under_optimize_O`, `test_bridge_ledger_audits_and_g2_separable_subset`) and the CLI SQLite probe (`verify_sqlite_wal_mechanics_probe`) hit read-only temp-dir denial, whereas normal local execution passes all tests (`8/8`, `39/39`) and CLI checks with exit `0`. Both saved 40-seed batches and all 4 saved bridge JSONs pass inside the read-only sandbox directly without `/tmp`.

---

## 5. Historical Freeze Immutability Record

No frozen protocol document, freeze manifest, prospective runner, or prospective batch output was altered after freezing:

| Frozen Anchor | Git Commit | SHA-256 | Protected Files |
|---|---|---|---|
| **Batch 1 Freeze** | `1e6f940bd7bab863f7e2744b1a94668527b33aa8` | `513eafe4bbf64d8e4577d94d060478c34aafb87f5bd1f56e1dd7253e3b506d90` | `PROTOCOL.md` (retains historical line-42 phrasing untouched), `freeze_manifest.json`, `prospective_sqlite_wal.py`, `results/batch1_sqlite_wal.json` |
| **Batch 2 Freeze** | `2e73474798ad9d15f335b993dd1082848e950677` | `95ac1438712c743576a4cfc008b5672952b2fd2c082a5a11a5c6b58549a4864f` | `PROTOCOL-BATCH2.md`, `freeze_manifest_batch2.json`, `prospective_sqlite_wal.py`, `results/batch2_sqlite_wal.json` |

---

## 6. Zero-Axiom Lean Verification Receipt

Running `scratch_build.py` on a disposable temp copy of `experiments/empirical-closed-loop/lean/EmpiricalLoopCracks.lean`:

```json
{
  "tree": "/private/tmp/ecl_lean_check",
  "modules": 252,
  "ran": [],
  "reused": 253,
  "unclean": [],
  "audits": {
    "EmpiricalLoopCracks": {
      "theorems": 13,
      "declarations": 15,
      "with_axioms": {}
    }
  },
  "seconds": {}
}
```

Negative tamper test replacing `61832 + 3 * 32000` with `61832 + 4 * 32000` inside `EmpiricalLoopCracks.lean` failed compilation cleanly (`TAMPER_EXIT: 1`).
