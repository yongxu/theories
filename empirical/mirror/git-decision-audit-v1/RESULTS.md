# Git Decision Audit v1 (`019b933b95`)

Live read-only run of `mirror/git_decision_audit.py` (`open-mirror-git-decision-audit/v1`) on
two pinned first-parent Git ranges ending at `019b933b958b352107217f6c085f002406c33624`
(`2026-12-21T21:25:26Z`), with `window_days=14`, paired with read-only checks confirming that
both human-study ledgers remain untouched at `0 B`.

Canonical JSON: `results/git_decision_audit_report.json`
Runner / verifier: `run_git_decision_audit_v1.py` (`--verify` replays verbatim)
Tests: `test_git_decision_audit_v1.py`

## 1. Git First-Parent Audit Summary

Core paths defining denominator `N`:
`docs/LOOP.md`, `empirical/TESTS.md`, `empirical/TESTS.zh.md`, `formal/layers.toml`.

| Range | Commits | `N` | Signals | Coverage | Retraction | Verdict |
|---|---:|---:|---:|---|---|---|
| `019b933b95~40..019b933b95` | 40 | 3 | 3/3 | `["1/1","1/1"]` | `["0/1","1/1"]` | `WEI` |
| `019b933b95~20..019b933b95` | 20 | 1 | 1/1 | `["1/1","1/1"]` | `["0/1","1/1"]` | `WEI` |

Exact counts for both windows:
- `019b933b95~40..019b933b95`: `has_receipt_signal_count=3`, `missing_signal_count=0`,
  `retracted_count=0`, `unretracted_within_window_count=0`, `window_open_count=3`,
  `walls=["YAN"]`, `wall_bits=1`.
- `019b933b95~20..019b933b95`: `has_receipt_signal_count=1`, `missing_signal_count=0`,
  `retracted_count=0`, `unretracted_within_window_count=0`, `window_open_count=1`,
  `walls=["YAN"]`, `wall_bits=1`.

Note: the two ranges overlap (`~20..0` is a suffix of `~40..0`). They are nested views of the
same history, not independent samples.

### Denominator Commits (`019b933b95~40..019b933b95`)

1. `e854180460fdfd5553b50825523d2369097486e4` (`2026-12-21T16:48:26Z`)
   - Core paths: `empirical/TESTS.md`, `empirical/TESTS.zh.md`
   - Receipt signals (5): `DE-16`, `DE-17`, `DE-22`, `DE-31`, `cutover_verify`
   - Downstream retractions: `[]` | Status: `WINDOW_OPEN`
2. `15756da1dae9908594a2079c8cca486dead447d1` (`2026-12-21T17:44:03Z`)
   - Subject: `Merge commit '3117af63c2'`
   - Core paths: `docs/LOOP.md`, `formal/layers.toml`
   - Receipt signals (16): `DE-01`, `DE-06`, `DE-25`, `DE-28`, `DE-33`, `DE-34`, `DE-35`,
     `DE-36`, `DE-37`, `DE-38`, `DE-39`, `DE-40`, `ERRATUM`, `StatementReviewReceipt`,
     `bridges_ledger`, `nanoda_bin`
   - Downstream retractions: `[]` | Status: `WINDOW_OPEN`
3. `752cb451dadf1b1f53b9b5a588f8f4ad46091c01` (`2026-12-21T19:05:28Z`, also in `~20..0`)
   - Core paths: `docs/LOOP.md`, `empirical/TESTS.md`, `empirical/TESTS.zh.md`
   - Receipt signals (2): `cutover_verify`, `nanoda_bin`
   - Downstream retractions: `[]` | Status: `WINDOW_OPEN`

## 2. Read-Only Human Kit & Ledger Checks

`python3 -B -O docs/design/nature-of-wen/prw_phi_intake/batch1_runner.py --verify`:
- Exit code: `0` | `count=5` | `ledger_bytes=0` | `ledger_lines=0`
- `PRW-01` (`formal_empirical_bridge`, benign): `base4=PASS | phi=PASS | unique_block=False`
- `PRW-02` (`formal_empirical_bridge`): `base4=PASS | phi=BLOCK | unique_block=True`
- `PRW-03` (`ecological_domain_gate`): `base4=PASS | phi=BLOCK | unique_block=True`
- `PRW-04` (`lean_anchor_review`, benign): `base4=PASS | phi=PASS | unique_block=False`
- `PRW-05` (`lean_anchor_review`): `base4=PASS | phi=BLOCK | unique_block=True`
- All 5 rows remain `PENDING_REAL_HUMAN_TIMING`.

Human ledgers (both untouched, exact `0` bytes / `0` lines, `PENDING_HUMAN_RUNS`):
- `empirical/human/wen-mirror-pilot-v2/pilot_runs_ledger.jsonl`: `0 B`
- `docs/design/nature-of-wen/prw_phi_ledger.jsonl`: `0 B`

## 3. Honest Scope Boundary & Limits

- Real-repo first-parent Git audit only, restricted to the two pinned ranges ending at
  `019b933b95`.
- Syntactic receipt-signal detection (`nanoda_bin`, `StatementReviewReceipt`, `GeneralBundle`,
  `ERRATUM`, `DE-##`, `bridges_ledger`, `cutover_verify`) does not prove semantic correctness
  or causal alignment effect.
- Downstream retraction matching is heuristic over overlapping non-trivial paths, IDs, and
  SHAs; unmentioned retractions may be missed and coincidental token overlaps may flag false
  positives.
- All 3 unique denominator commits are `WINDOW_OPEN` (14-day window unelapsed relative to
  `head_timestamp=2026-12-21T21:25:26Z`), keeping the upper retraction bound at `1/1` and
  `verdict=WEI`.
- This audit does NOT measure causal effect and does NOT substitute for human reading-time
  studies; both human ledgers remain `0 B` (`PENDING_HUMAN_RUNS`).
