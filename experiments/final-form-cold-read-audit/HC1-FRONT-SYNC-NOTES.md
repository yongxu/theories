# HC1 Front-Sync Notes (Read-Only Handoff from Track `FFP1`)

> **Zero-Collision Rule:** Track `FFP1` did **not** touch any `HC1`-owned global hotspots (`README.md`, `README.zh.md`, `_process/navigation/README-*.md`, `HUMAN-AUDIT-GUIDE{.zh}.md`, `KERNEL{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`, `FLAGSHIP-EMPIRICAL-MAP{.zh}.md`, `USES{.zh}.md`, `review/README{.zh}.md`, `MAP.md`). Apply the exact sync edits below in an `HC1` train (`make research-render` after editing `_process/navigation/` templates).

## Summary of Verified Live Ground Truth

- **Alignment Guard Runtime tests:** **`512`** core unit (`tests/test_*.py`) + **`188`** E2E (`tests/e2e_prc/test_*.py`) = **`700`** total `-O` tests (must reconcile `512 + 188 = 700`, never stale `489/490/493/500` or `677/681/688`).
- **`P1.1` `oracle_known_quirk`:** `matrix.json` `P1.1.status == "oracle_known_quirk"` — `The grid is finite. One of 256 additional Lean level identities failed; findings/imax-max-reflexivity.lean is an oracle_known_quirk (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness).`
- **Post-`MW1` Canonical Records:** **`825`** registered results (`792` `recorded-checked`), **`272`** atlas dynamics, **`1,187`** crosswalk readings.
- **Active `experiments/` subdirectories:** **`183`** (matching `experiments/README.md`, excluding `history/`).
- **`TESTS.md` total rows:** **`165`** (`37` thesis-named, `34` ran).

## Exact Actionable Fixes by File

### `README.zh.md`

- **Line 21 (`runtime_test_count`, HIGH):**
  - *Observed:* `512` 项核心单元 + `188` 项端到端（共 `681`
  - *Expected:* 512 core unit + 188 E2E = 700 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `512` core unit + `188` E2E = `700` (and in templates `_process/navigation/README-*.md`, fix stale total to `700`).
- **Line 20 (`p1_1_oracle_quirk_wording`, MEDIUM):**
  - *Observed:* `保留 `1` 项待修的 Lean 预言机兼容发现`
  - *Expected:* matrix.json P1.1 status='oracle_known_quirk' (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness)
  - *Suggested fix:* 将「`1` 项待修的 Lean 预言机兼容发现」改为「`1` 项公开保留的上游 Lean 预言机兼容特性（`oracle_known_quirk`，`Lean v4.30.0-rc2` 精化器特性，与 Rust 内核可靠性无涉）」。
- **Line 35 (`experiments_dir_count`, MEDIUM):**
  - *Observed:* `158 个实验目录`
  - *Expected:* 183 active directories under experiments/ (per experiments/README.md and live disk scan)
  - *Suggested fix:* Update `158` to `183` active directories under `experiments/`.

### `README.md`

- **Line 24 (`runtime_test_count`, HIGH):**
  - *Observed:* `512` core unit + `188` E2E = `681`
  - *Expected:* 512 core unit + 188 E2E = 700 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `512` core unit + `188` E2E = `700` (and in templates `_process/navigation/README-*.md`, fix stale total to `700`).

## Post-Edit Verification Commands for `HC1`

```bash
make research-render
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools.research.tests.test_front_consistency -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/final-form-cold-read-audit/audit_final_form.py
```
