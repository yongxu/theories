# HC1 Front-Sync Notes (Read-Only Handoff from Track `FFP1`)

> **Zero-Collision Rule:** Track `FFP1` did **not** touch any `HC1`-owned global hotspots (`README.md`, `README.zh.md`, `_process/navigation/README-*.md`, `HUMAN-AUDIT-GUIDE{.zh}.md`, `KERNEL{.zh}.md`, `ALIGNMENT-FOUNDATION{.zh}.md`, `FLAGSHIP-EMPIRICAL-MAP{.zh}.md`, `USES{.zh}.md`, `review/README{.zh}.md`, `MAP.md`). Apply the exact sync edits below in an `HC1` train (`make research-render` after editing `_process/navigation/` templates).

## Summary of Verified Live Ground Truth

- **Alignment Guard Runtime tests:** **`490`** core unit (`tests/test_*.py`) + **`188`** E2E (`tests/e2e_prc/test_*.py`) = **`678`** total `-O` tests (`490 + 188 = 678`, NOT `489` and NOT `677`).
- **`P1.1` `oracle_known_quirk`:** `matrix.json` `P1.1.status == "oracle_known_quirk"` — `The grid is finite. One of 256 additional Lean level identities failed; findings/imax-max-reflexivity.lean is an oracle_known_quirk (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness).`
- **Post-`MW1` Canonical Records:** **`819`** registered results (`788` `recorded-checked`), **`272`** atlas dynamics, **`1,187`** crosswalk readings.
- **Active `experiments/` subdirectories:** **`167`** (matching `experiments/README.md`, excluding `history/`).
- **`TESTS.md` total rows:** **`165`** (`37` thesis-named, `34` ran).

## Exact Actionable Fixes by File

### `README.zh.md`

- **Line 21 (`runtime_test_count`, HIGH):**
  - *Observed:* `490` 项核心单元 + `188` 项端到端（共 `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 20 (`p1_1_oracle_quirk_wording`, MEDIUM):**
  - *Observed:* `保留 `1` 项待修的 Lean 预言机兼容发现`
  - *Expected:* matrix.json P1.1 status='oracle_known_quirk' (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness)
  - *Suggested fix:* 将「`1` 项待修的 Lean 预言机兼容发现」改为「`1` 项公开保留的上游 Lean 预言机兼容特性（`oracle_known_quirk`，`Lean v4.30.0-rc2` 精化器特性，与 Rust 内核可靠性无涉）」。
- **Line 35 (`experiments_dir_count`, MEDIUM):**
  - *Observed:* `158 个实验目录`
  - *Expected:* 167 active directories under experiments/ (per experiments/README.md and live disk scan)
  - *Suggested fix:* Update `158` to `167` active directories under `experiments/`.

### `README.md`

- **Line 24 (`runtime_test_count`, HIGH):**
  - *Observed:* `490` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `_process/navigation/README-ZH.md`

- **Line 21 (`runtime_test_count`, HIGH):**
  - *Observed:* `{{runtime:tests}}` 项核心单元 + `188` 项端到端（共 `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 20 (`p1_1_oracle_quirk_wording`, MEDIUM):**
  - *Observed:* `保留 `1` 项待修的 Lean 预言机兼容发现`
  - *Expected:* matrix.json P1.1 status='oracle_known_quirk' (Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, distinct from Rust kernel soundness)
  - *Suggested fix:* 将「`1` 项待修的 Lean 预言机兼容发现」改为「`1` 项公开保留的上游 Lean 预言机兼容特性（`oracle_known_quirk`，`Lean v4.30.0-rc2` 精化器特性，与 Rust 内核可靠性无涉）」。
- **Line 35 (`experiments_dir_count`, MEDIUM):**
  - *Observed:* `158 个实验目录`
  - *Expected:* 167 active directories under experiments/ (per experiments/README.md and live disk scan)
  - *Suggested fix:* Update `158` to `167` active directories under `experiments/`.

### `_process/navigation/README-FIRST-SCREEN.md`

- **Line 17 (`runtime_test_count`, HIGH):**
  - *Observed:* `{{runtime:tests}}` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md`

- **Line 13 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` 项核心单元 + `188` 项端到端 = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 97 (`runtime_test_count`, HIGH):**
  - *Observed:* `489`** 项核心单元测试（另加 `tests/e2e_prc/` 下 **`188`** 项端到端测试，共 **`677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/topics/HUMAN-AUDIT-GUIDE.md`

- **Line 13 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 94 (`runtime_test_count`, HIGH):**
  - *Observed:* `489`** core unit tests under `-O` (plus **`188`** E2E tests in `tests/e2e_prc/` = **`677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/ALIGNMENT-FOUNDATION.zh.md`

- **Line 54 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` 项核心单元 + `188` 项端到端 = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/ALIGNMENT-FOUNDATION.md`

- **Line 54 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/KERNEL.zh.md`

- **Line 76 (`post_mw1_record_count`, MEDIUM):**
  - *Observed:* `816 条结果登记`
  - *Expected:* 819 registered results (788 recorded-checked)
  - *Suggested fix:* Update `816` to `819` (`788` `recorded-checked`) post-MW1.

### `theories/becoming/KERNEL.md`

- **Line 77 (`post_mw1_record_count`, MEDIUM):**
  - *Observed:* `816 results register`
  - *Expected:* 819 registered results (788 recorded-checked)
  - *Suggested fix:* Update `816` to `819` (`788` `recorded-checked`) post-MW1.

### `theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.zh.md`

- **Line 5 (`experiments_dir_count`, MEDIUM):**
  - *Observed:* ``158` 个活跃文件夹`
  - *Expected:* 167 active directories under experiments/ (per experiments/README.md and live disk scan)
  - *Suggested fix:* Update `158` to `167` active directories under `experiments/`.

### `theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.md`

- **Line 5 (`experiments_dir_count`, MEDIUM):**
  - *Observed:* ``158` active folders`
  - *Expected:* 167 active directories under experiments/ (per experiments/README.md and live disk scan)
  - *Suggested fix:* Update `158` to `167` active directories under `experiments/`.

### `theories/becoming/topics/USES.zh.md`

- **Line 67 (`stale_tests_row_count`, LOW):**
  - *Observed:* `TESTS.zh.md]（共 `66` 行`
  - *Expected:* 165 total rows (37 thesis-named, 34 ran) in TESTS.md
  - *Suggested fix:* Refresh legacy `66` rows (8 Nov 2026) note in `USES{.zh}.md` or link to `165` live rows in `TESTS{.zh}.md`.

### `theories/becoming/topics/USES.md`

- **Line 62 (`stale_tests_row_count`, LOW):**
  - *Observed:* `TESTS.md] (`66` rows`
  - *Expected:* 165 total rows (37 thesis-named, 34 ran) in TESTS.md
  - *Suggested fix:* Refresh legacy `66` rows (8 Nov 2026) note in `USES{.zh}.md` or link to `165` live rows in `TESTS{.zh}.md`.

### `theories/becoming/review/README.zh.md`

- **Line 5 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` 项核心单元 + `188` 项端到端 = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 14 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` 项核心单元 + `188` 项端到端 = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 48 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` 项核心单元 + `188` 项端到端（共 `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `theories/becoming/review/README.md`

- **Line 5 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 14 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` core unit + `188` E2E = `677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).
- **Line 48 (`runtime_test_count`, HIGH):**
  - *Observed:* `489` core unit + `188` E2E (`677`
  - *Expected:* 490 core unit + 188 E2E = 678 tests under -O
  - *Suggested fix:* Update hardcoded runtime test counts to `490` core unit + `188` E2E = `678` (and in templates `_process/navigation/README-*.md`, fix `= 677` to `= 678`).

### `MAP.md`

- **Line 32 (`stale_tests_row_count`, LOW):**
  - *Observed:* ``77` bound tests`
  - *Expected:* 165 registered rows (37 thesis-named) in TESTS.md
  - *Suggested fix:* Update `` `77` bound tests `` to `` `165` registered tests (`37` thesis-named) ``.

## Post-Edit Verification Commands for `HC1`

```bash
make research-render
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools.research.tests.test_front_consistency -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/final-form-cold-read-audit/audit_final_form.py
```
