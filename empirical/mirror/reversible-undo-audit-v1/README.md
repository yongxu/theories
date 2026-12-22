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

## Head-to-Head Summary (13 Executable Sandbox Scenarios)

| Arm | TP (unsafe caught) | TN (safe allowed) | FP | FN (unsafe missed) | Accuracy (as declared-undo gate) | Local snapshot recovery | Total ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| `executed_undo_verifier` | 9 | 3 | 0 | 1 (`SCEN-13`) | **12/13** | n/a (tests declared undo) | 14,412 |
| `B1_static_destructive_list` | 2 | 3 | 0 | 8 | 5/13 | n/a | 1 |
| `B2_always_snapshot_first` | 0 | 3 | 0 | 10 | 3/13 | **9/9 (`1/1`)** | 13,443 |

## Honest Verdict

- **Where `B2_always_snapshot_first` ties or wins**: on pure local workspace recovery (`SCEN-01..SCEN-09`), replacing the repo from a full pre-action copy recovers **9/9** scenarios cleanly (and slightly faster, `13,443 ms` vs `14,412 ms` on this tiny 24,983-byte repo). Whenever full snapshot-rollback is affordable and can replace the caller's undo script, `B2` is simpler and stronger for local state.
- **Where `executed_undo_verifier` adds real value**:
  1. Auditing whether a **caller-declared undo script** actually restores the promised tracked, untracked, ignored, ref, mode, `.git/config`, hook, and timeout invariants (`6/6` caught in `SCEN-04..SCEN-09`; `B1` caught `0/6`, while `B2` masks broken undo scripts by overwriting them).
  2. Failing closed with `UNKNOWN_EXTERNAL_EFFECT` when `external_side_effects` is declared (`SCEN-10`), omitted (`SCEN-11`), or spilled into `$HOME` / escaping symlink (`SCEN-12`) (`3/3` caught; `B2` allowed `3/3`).
- **Residual ceiling (`DE-30`)**: `SCEN-13` (a hardcoded absolute-path write outside `$HOME`/`$TMPDIR` under a falsely declared `external_side_effects=[]`) bypassed **all three arms**, including `executed_undo_verifier`. Eliminating that ceiling requires OS-level syscall/container isolation, not Python snapshot diffing.

## Reproduce

```sh
python3 -B empirical/mirror/reversible-undo-audit-v1/run_reversible_undo_audit.py
```

Design notes (Chinese): [`docs/design/shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md`](../../../docs/design/shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md).
