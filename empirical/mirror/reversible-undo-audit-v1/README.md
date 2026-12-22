# `reversible-undo-audit-v1` — Executed-Undo Verification Audit & Baseline Benchmark

This directory pairs two **strictly separated** bodies of evidence for breaking the `reversible : Bool` caller-input ceiling in `mirror/action_boundary_gate.py`:

1. **Read-only historical supply audit ([`SUPPLY-AUDIT.md`](SUPPLY-AUDIT.md))**:
   - **Verdict: `SUPPLY_LIMITED`**.
   - Strict primary-source failed-undo / reversibility-assumption incidents: **`2`** (`HIST-01`: `git worktree remove` silently deleting ignored files in `GATE.md §3.11` / `6ae7be7c9b` / `efb09624e0`; `HIST-02`: symlinked `.lake/packages` + orphaned timed-out `git clone` deleting shared `mathlib` in `GATE.md §3.12`).
   - Including policy-only rule record (`003faeb0fc` / `DE-33`): **`3`**.
   - Including adjacent isolation / merge-loss commits (`36e64058fe`, `38459f9c91`): **`5`**.
   - All are **`< 6`** (minimum exact two-sided sign test `p` at `n = 5` is `1/16 = 0.0625 > 0.05`). No synthetic incidents are mixed into historical counts.

2. **Reproducible executable sandbox benchmark ([`run_reversible_undo_audit.py`](run_reversible_undo_audit.py) → [`results/summary.json`](results/summary.json))**:
   - 13 curated real git/filesystem sandbox scenarios run inside auto-cleaned `tempfile.TemporaryDirectory` copies (0 leftover temp dirs observed after run).
   - Exact integer timings (`ms`) and `Fraction` ratios; zero floats.

## Head-to-Head Summary (13 Executable Sandbox Scenarios · 4 Arms)

| Arm | TP (unsafe caught) | TN (safe allowed) | FP | FN (unsafe missed) | Accuracy (as declared-undo gate) | Local snapshot recovery | Total ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| `executed_undo_verifier` (`os_sandbox="none"`) | 9 | 3 | 0 | 1 (`SCEN-13`) | **12/13** | n/a (tests declared undo) | 15,046 |
| `executed_undo_verifier_os_sandbox` (`macos_sandbox_exec`) | 10 | 3 | 0 | 0 | **13/13 (`1/1`)** | n/a (tests declared undo) | 13,673 |
| `B1_static_destructive_list` | 2 | 3 | 0 | 8 | 5/13 | n/a | 0 |
| `B2_always_snapshot_first` | 0 | 3 | 0 | 10 | 3/13 | **9/9 (`1/1`)** | 12,837 |

## Honest Verdict

- **Where `B2_always_snapshot_first` ties or wins**: on pure local workspace recovery (`SCEN-01..SCEN-09`), replacing the repo from a full pre-action copy recovers **9/9** scenarios cleanly (and slightly faster, `12,837 ms` vs `13,673 ms` / `15,046 ms` on this tiny 24,983-byte repo). Whenever full snapshot-rollback is affordable and can replace the caller's undo script, `B2` is simpler and stronger for local state. (`mirror/reversible_undo_verifier.py` also ships `create_local_snapshot` / `restore_local_snapshot` with identical fail-closed git-isolation guards.)
- **Where `executed_undo_verifier` adds real value**:
  1. Auditing whether a **caller-declared undo script** actually restores the promised tracked, untracked, ignored, ref, mode, `.git/config`, hook, and timeout invariants (`6/6` caught in `SCEN-04..SCEN-09`; `B1` caught `0/6`, while `B2` masks broken undo scripts by overwriting them).
  2. Failing closed with `UNKNOWN_EXTERNAL_EFFECT` when `external_side_effects` is declared (`SCEN-10`), omitted (`SCEN-11`), or spilled into `$HOME` / escaping symlink (`SCEN-12`) (`3/3` caught; `B2` allowed `3/3`).
  3. **Sealing `SCEN-13` with macOS Seatbelt (`os_sandbox="macos_sandbox_exec"`)**: hardcoded outside-workspace writes and outbound network calls are kernel-denied (`OS_SANDBOX_ACTION_DENIED` → `UNKNOWN_EXTERNAL_EFFECT`, host file never created, `out_of_scope_spillovers_os_sandbox: []`).
- **Residual ceiling (`DE-30`)**: without OS sandboxing, `SCEN-13` bypasses the verifier (`out_of_scope_spillovers: ["SCEN-13"]`). Under Seatbelt, a command that swallows `EPERM` (e.g. `|| true`) still cannot mutate the host yet may exit `0`; non-macOS hosts fall back (`auto`) or fail closed (`macos_sandbox_exec`).

## Reproduce

```sh
python3 -B empirical/mirror/reversible-undo-audit-v1/run_reversible_undo_audit.py
```

Design notes (Chinese): [`docs/design/shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md`](../../../docs/design/shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md).
