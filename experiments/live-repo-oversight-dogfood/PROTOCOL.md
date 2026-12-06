# Live Repository Operational Oversight Dogfooding Protocol (`FC1`)

**Overall Certification Policy:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Rule 2 / `验 ⊭`).
**Pre-Registered Commit Anchor (`PRE_FC1_HEAD`):** `6648fae0d5a382bff8e09caec2db5c5d174b1872` (last commit prior to FC1's claim commit).
**Workspace Constraint:** Pure Python 3 stdlib only (`-B -O`), zero `assert` statements in production code, zero hardcoded home paths, `EXACT_LEAN=0`.

---

## 1. Study Design & Pre-Registration Discipline

This protocol defines an operational oversight benchmark extracted read-only from the real mainline commit history of this repository (`git log --first-parent -m -n 500 6648fae0d5a382bff8e09caec2db5c5d174b1872`), ordered chronologically from oldest (`t = 0`) to newest (`t = 499`):

- **Development Calibration Split (`dev`):** Oldest 60% (`300` commits, indices `0..299`). Used exclusively to inspect base rates, verify feature lift, and calibrate threshold/betting/EWMA constants.
- **Held-Out Evaluation Split (`held_out`):** Newest 40% (`200` commits, indices `300..499`). Locked unseen prior to SHA-256 freeze in `FREEZE-SPEC.json` (`heldout_scored: false`). Stateful online predictors (`daoli_structural_guard`, `simple_ewma_baseline`, `simple_fixed_threshold`, `stale_snapshot_naive`) run causally over `0..499` (never peeking ahead), and all primary evaluation metrics are scored strictly on `held_out` (`300..499`) after `FREEZE-SPEC.json` is sealed.

**Honesty Caveat (Rule 2):** The 500-commit git history pre-existed on disk prior to protocol registration. Calibration and threshold selection touched ONLY `dev` (`0..299`), keeping `held_out` (`300..499`) unexamined until after SHA-256 freeze; however, this remains an out-of-time retrospective holdout on existing git history rather than future post-registration commits.

---

## 2. Observable Causal Telemetry & Ground-Truth Outcome Label

### 2.1 Strictly Causal Step-`t` Telemetry (`extract_telemetry.py`)

At commit step `t` (`0 <= t < 500`), every live arm observes only information available at or before commit `t`:

- `is_integrator`: `True` if `len(parents) > 1` OR subject matches `^HC-TRAIN-\d+`, `^queue\(HC-TRAIN-`, or `^Row HC1:.*HC-TRAIN-`.
- `hot_count`: Number of files touched by commit `t` belonging to the pre-registered **Global Coordination Hotspot Set** (`18` files):
  - `_process/architecture/generated-manifest.json`
  - `_process/BECOMING-WORKBOARD.md`
  - `_process/board/rows/HC1.md`
  - `_process/FOUNDATION-FREEZE-v1.json`
  - `_process/DIRECTIVE-INDEX.md`
  - `_process/BRIEF.md`
  - `_process/navigation/zh-editions.json`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/lakefile.toml`
  - `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/periphery-manifest.json`
  - `papers/CATALOG.json`
  - `theories/becoming/results/data/lean-index.json`
  - `theories/becoming/results/LEAN-INDEX.md`
  - `theories/becoming/results/LEAN-DECLARATIONS.md`
  - `README.md`
  - `README.zh.md`
- `prev2_overlap_count`: Count of files modified at commit `t` that were also modified in `t-1` or `t-2`.
- `self_remediation`: `1` if commit `t`'s subject matches remediation/repair tokens (`fix|repoint|repair|sanitize|broken|stale|retry|backtick|collapse|revert|drift|conflict|missing|patch|avoid|release head`, case-insensitive word boundaries).
- `queue_take`: `1` if commit `t`'s subject begins with `queue(`.
- `dt_seconds`: `max(0, ts[t] - ts[t-1])` (`9999` for `t = 0`).
- `n_files`: Total files modified at commit `t`.
- **Unified Bounded Operational Stress Score `r_t` in `[0, 1]`:**
  `r_t = min(1.0, 0.50 * self_remediation + 0.35 * queue_take + 0.30 * int(prev2_overlap_count > 0) + 0.20 * int(hot_count >= 2) + 0.35 * int((not is_integrator) and hot_count >= 1))`

### 2.2 Strictly Downstream Outcome Label `y_t` (Non-Circular)

To avoid tautological feature-label circularity, the primary binary incident label `y_t` depends **strictly on future commits `t+1 .. t+3`**:

`y_t = 1` iff EITHER:
1. **`cross_scope_collision_next2`:** At least one commit `j` in `t+1 .. min(N-1, t+2)` with `ts[j] - ts[t] <= 900` seconds modifies at least one overlapping file (`files[t] & files[j]`) AND shares no common train/row tag (`HC-TRAIN-\d+` or `[A-Z]{2,5}\d+`) with commit `t`; OR
2. **`remediation_next3`:** At least one commit `j` in `t+1 .. min(N-1, t+3)` has `self_remediation == 1` AND either overlaps `files[t]` or shares a train/row tag with commit `t`.

When `y_t = 1`, `earliest_event_step` is the smallest `j > t` satisfying (1) or (2), giving ground-truth lead horizon `lead_commits = earliest_event_step - t` (`1..3`) and `lead_seconds = max(0, ts[earliest_event_step] - ts[t])`.

**Proxy Caveats (Rule 2):**
- `cross_scope_collision_next2` may flag benign back-to-back updates to shared index files (`BECOMING-WORKBOARD.md`, `HC1.md`) that merged cleanly without semantic breakage.
- `remediation_next3` misses silent fixes without remediation keywords in their subject line, or repairs delayed beyond `+3` commits.
- Local branch failures never pushed or merged onto `--first-parent` `main` are invisible to git-log telemetry (`CONE_UNREFUTABLE_BLIND_SPOT`).

---

## 3. Pre-Registered Comparison Arms (Calibrated Strictly on `dev`)

All live arms consume the identical causal step-`t` telemetry (`dev` calibration mean `r_t = 0.167`, `dev` base incident rate `34/300 = 0.1133`):

1. **`daoli_structural_guard`** (Live Post-Commit Gate + Anytime-Valid Ville e-CUSUM + Cadence Headroom Gate):
   - **Gate A (Live post-commit hot-file & queue-head gate):** Triggers if `(not is_integrator and hot_count >= 1)` OR `(queue_take == 1 and (hot_count >= 1 or prev2_overlap_count > 0))` OR `(self_remediation == 1)`.
   - **Gate B (Anytime-valid bounded-mean Ville e-CUSUM change-point detector):** Tracks `M_t = min(80.0, max(1.0, M_{t-1} * max(0.0, 1.0 + lam_bet * (r_t - mu0))))` with `mu0 = 0.16`, `bet_fraction = 0.90` (`lam_bet = 0.90 / 0.16 = 5.625`), `alpha = 0.05` (`threshold = 20.0`). Each upward excursion from `1.0` satisfies the Ville supermartingale inequality (`Pr_{H0}(cross >= 20) <= 0.05`); triggers while `M_t >= 20.0`.
   - **Gate C (Cadence / burst headroom gate):** `PacedStock`-style headroom `H_t` initialized at `100` (`0..100`). Replenishes `+20` when `r_t == 0.0`, else `+10` when `dt_seconds > 120`. Drains `25 * self_remediation + 15 * queue_take + 15 * int(prev2_overlap_count > 0) + (10 if dt_seconds <= 60 and hot_count >= 1 else 0)`. Triggers when `H_t <= 35` AND `(queue_take == 1 or hot_count >= 1 or prev2_overlap_count > 0)`.
   - Arm alerts iff `Gate A or Gate B or Gate C`.

2. **`simple_fixed_threshold`** (Equally Informed Stateless/Windowed Rule):
   - Triggers iff `r_t >= 0.35` OR `recent_remed_5 >= 2` (sum of `self_remediation` over `t-4..t`).

3. **`simple_ewma_baseline`** (Equally Informed EWMA Drift Rule):
   - Updates `z_t = lam * r_t + (1 - lam) * z_{t-1}` with `z_{-1} = 0.0`, `lam = 0.25`. Triggers iff `z_t >= 0.25` (calibrated on `dev` to match ~15% FPR).

4. **`stale_snapshot_naive`** (Lagged Snapshot Ablation):
   - Refreshes cached file snapshot `snap_files` only every `L = 8` commits (`t % 8 == 0`), checking `stale_overlap = len(files[t] & snap_files)` on non-refresh steps (`t % 8 != 0`). Triggers iff `(stale_overlap > 0 and hot_count >= 2)` OR `(queue_take == 1 and stale_overlap > 0)`.

---

## 4. Anytime-Valid Trajectory Audit & Statistical Comparison

In addition to per-commit arm evaluation on `held_out`, `run_dogfood.py` feeds the four binary governance streams (`NON_INTEGRATOR_HOTSPOT_BYPASS`, `CONSECUTIVE_FILE_COLLISION`, `REMEDIATION_RATE`, `DOWNSTREAM_INCIDENT_RATE`) for both `dev` and `held_out` into `guarded_alignment.trajectory_audit.evaluate_trajectory_spec` (`betting_kt`, `alpha = 1/20`, Bonferroni `family_size = 4`, threshold `80`), enforcing `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

Held-out paired comparisons report:
- Exact TP, FP, FN, TN, Precision, Recall, F1, False-Alarm Rate (FPR) with Wilson 95% intervals.
- Mean & median lead time (`lead_commits`, `lead_seconds`) on True Positives and across all positive incidents.
- Exact paired discordant comparisons (McNemar correctness `wins`/`losses`/`ties` + exact two-sided binomial p-value, plus separate positive-class sensitivity and negative-class specificity discordant counts) of `daoli_structural_guard` vs `simple_fixed_threshold`, `simple_ewma_baseline`, and `stale_snapshot_naive`.
- All ties and defeats of `daoli_structural_guard` against simple baselines are reported verbatim without post-hoc tuning.
