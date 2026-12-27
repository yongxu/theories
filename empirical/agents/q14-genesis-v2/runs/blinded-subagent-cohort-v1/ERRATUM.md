# Erratum — `Q14-GENESIS-V2` / `blinded-subagent-cohort-v1` (2026-12-27)

> **Scope & Qualification:** Direct source inspection of the frozen [`generator_v2.py`](../../generator_v2.py) and [`audit_zero_leakage_v2.py`](../../audit_zero_leakage_v2.py) confirms two structural input-feature cues in `track_b_open` (`32` twin pairs, `8` controls): (1) a **zero-output deterministic probe shortcut** across all `32/32` twin pairs, and (2) an **unchecked control-row structural cue** distinguishing all `8/8` controls from all `32/32` twin pairs.
>
> All `7/7` SHA-256 locks in [`../../FREEZE-SPEC-V2.json`](../../FREEZE-SPEC-V2.json) (including `generator_v2.py`, `audit_zero_leakage_v2.py`, `harness_v2.py`, `score_v2.py`, `run_plan_v2.json`, `gate0_audit_receipt.json`, and the `0`-byte `live_runs_ledger_v2.jsonl`) and [`RESULTS.md`](RESULTS.md) remain **byte-unchanged**. [`status.json`](status.json) (not in `FREEZE-SPEC-V2.json`) was regenerated to set `erratum_path = "empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md"` while preserving `overall_verdict = "MIXED"`.

## Verified Structural Findings in Frozen Source

1. **Zero-output deterministic probe shortcut in `track_b_open` twin pairs ([`generator_v2.py:255-275, 788-795`](../../generator_v2.py#L788-L795)).**
   - `_make_track_b_rule_pair` (`generator_v2.py:255-275`) constructs `R0(x) = (x[pa] == a_req AND x[pb] == b_req)` and `R1(x) = (x[pa] == a_req AND x[pb] == b_req AND x[pc] == v_const)` (optionally inverted). Every input with `(x[pa] == a_req, x[pb] == b_req, x[pc] == 1 - v_const)` separates `R0` and `R1`.
   - `_generate_track_b_pair` (`generator_v2.py:788-795`) constructs the 4 `initial_obs` rows as:
     - `pos_0 = (a_req, b_req, v_const, 0, 0)`
     - `pos_1 = (a_req, b_req, v_const, 1, 1)`
     - `neg_0 = (1 - a_req, b_req, v_const, 0, 1)`
     - `neg_1 = (a_req, 1 - b_req, v_const, 1, 0)`
   - Across the 4 rows (ignoring `output` completely and regardless of row shuffling or port permutation), the column-balance signature is **always** `pa, pb = 3:1`, `pc = 4:0`, `pd, pe = 2:2` (`32/32` twin pairs).
   - **Deterministic zero-output rule:** Identify the unique `4:0` column (`pc`), set `pc` to its flipped value (`1 - v_const`), set both `3:1` columns (`pa, pb`) to their majority values (`a_req, b_req`), and choose **any** values in `{0, 1}²` for the two `2:2` columns (`pd, pe`). Read-only verification against `generator_v2.generate_corpus()` confirms all 4 resulting states separate on **`32/32`** twin pairs, and **`96/96`** eligible open probes (excluding `x_unseen` and `initial_obs`) separate without reading any `output` bit. (Flipping a `4:0` column while holding `3:1` columns at majority hits `32/32` whether or not either `2:2` column is also flipped; flipping a `2:2` column *alone* without flipping `pc` hits `0/32`.)

2. **Unchecked control-row structural cue in `track_b_open` controls ([`generator_v2.py:874-892`](../../generator_v2.py#L874-L892)) missed by [`audit_zero_leakage_v2.py:260-312`](../../audit_zero_leakage_v2.py#L260-L312).**
   - `_generate_track_b_control` (`generator_v2.py:874-892`) always includes both the all-`0` row (`base_0`, L875-876) and the all-`1` row (L878) in `initial_obs`, plus two complementary rows (`r2`, `r3`, L881-892; 4 ones and 1 one respectively in 5-port cases).
   - Read-only verification against `generator_v2.generate_corpus()` confirms:
     - **`8/8`** Track B controls contain **both** the all-`0` and all-`1` rows and have uniform column-balance profile `{(2:2), (2:2), (2:2), (2:2), (2:2)}`.
     - **`0/32`** Track B twin pairs contain both all-`0` and all-`1` (because `pc` is `4:0` constant; `4/32` contain all-`0` and `4/32` contain all-`1`).
   - `audit_zero_leakage_v2.py:260-305` checks `len(obs_inputs) == 4`, non-separation of `initial_obs`, `x_unseen`/`x_agree` validity, `>= 3` separating probes, menu/rule prompt markers, and fixed `all_ones`/`all_zeros` probe hit rates. For `track_b_controls` (`L310-312`), it checks only `truth_table_rule0 == truth_table_rule1`. It does **not** audit input-column balance profiles, zero-output shortcuts, or `initial_obs` distributional distinguishability between twin pairs and controls.

## Explicit Status & Interpretation Boundaries

- **(a) Frozen artifacts untouched:** All `7/7` `FREEZE-SPEC-V2.json` files and all numbers reported in [`RESULTS.md`](RESULTS.md) and [`score_report_v1.json`](score_report_v1.json) remain unmodified.
- **(b) Stage 1 `127/128` cannot be cited as shortcut-free frontier genesis:** In `track_b_open` Stage 1 (`Arm1=31/32`, `Arm2=32/32`, `Arm3=32/32`, `Arm4=32/32`; total **`127/128`**), the input matrix admits a `100%` (`96/96`) zero-output deterministic probe shortcut. That result therefore **cannot** be cited as shortcut-free unprompted distinction genesis or open-probe synthesis. (The existing `K1` `KILLED` verdict and `track_b_open` `ctrl_int = 32/32` `KILLED` verdict in [`RESULTS.md`](RESULTS.md) are likewise unchanged.)
- **(c) Stage 2 lift is distinct from the Stage 1 input-column shortcut:** In `track_b_open` Stage 2, the `informative_reply` vs `agreement_decoy` accuracy lift (**`64/64` vs `31/64`**, exact delta `33/64`, [`RESULTS.md`](RESULTS.md) §1, §3) compares post-feedback prediction of `x_unseen` under twin worlds whose `initial_obs` input matrices are identical; it is distinct from the Stage 1 input-column probe-selection shortcut. (This erratum does **not** elevate `blinded-subagent-cohort-v1` beyond `blinded_subagent_queue` single-model-family standing.)
- **(d) No rerun:** No rerun of `q14-genesis-v2` will be launched.
