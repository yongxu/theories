# HC1 Front-Sync Notes (Read-Only Handoff from Track `FFP1`)

> **Zero-Collision Rule:** Track `FFP1` did **not** touch any `HC1`-owned global hotspots (`README.md`, `README.zh.md`, `_process/navigation/README-*.md`, `HUMAN-AUDIT-GUIDE{.zh}.md`, `KERNEL{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`, `FLAGSHIP-EMPIRICAL-MAP{.zh}.md`, `USES{.zh}.md`, `review/README{.zh}.md`, `MAP.md`). Apply the exact sync edits below in an `HC1` train (`make research-render` after editing `_process/navigation/` templates).

## Summary of Verified Live Ground Truth

- **Alignment Guard Runtime tests:** **`512`** core unit (`tests/test_*.py`) + **`188`** E2E (`tests/e2e_prc/test_*.py`) = **`700`** total `-O` tests (must reconcile `512 + 188 = 700`, never stale `489/490/493/500` or `677/681/688`).
- **`P1.1` `oracle_known_quirk`:** `matrix.json` `P1.1.status == "oracle_known_quirk"` — `The grid is finite. One of 256 additional Lean level identities failed; findings/imax-max-reflexivity.lean is an oracle_known_quirk (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness).`
- **Post-`MW1` Canonical Records:** **`825`** registered results (`792` `recorded-checked`), **`272`** atlas dynamics, **`1,215`** crosswalk readings.
- **Active `experiments/` subdirectories:** **`223`** (matching `experiments/README.md`, excluding `history/`).
- **`TESTS.md` total rows:** **`176`** (`37` thesis-named, `34` ran).

## Exact Actionable Fixes by File

## Post-Edit Verification Commands for `HC1`

```bash
make research-render
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools.research.tests.test_front_consistency -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/final-form-cold-read-audit/audit_final_form.py
```
