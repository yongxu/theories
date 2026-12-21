# `MIR-HW-1-AI` Results (`AI_REVIEWER_COHORT_NOT_HUMAN`)

- **Standing Classification:** **`AI_REVIEWER_COHORT_NOT_HUMAN`**
- **Base Commit:** `019b933b95`
- **Frozen Spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json)
  (`assignments_sha256: 757454fbf5cea4c397adb0ae2fd55f18b92f77949c7921d17952ea697f7c7d77`)
- **Report JSON:** [`results/hw1_ai_report.json`](results/hw1_ai_report.json)
- **Frozen Pre-Registered Verdict:** **`WITHDRAW`** (triggered solely by clause `c`: exact
  `12/12` ceiling tie across all 4 arms; zero marginal catch gain of `W4` over `W2` or `W3`)
- **Human-Evidence Claim:** **`NONE_AI_REVIEWER_COHORT_ONLY`** — evaluates 4 isolated blind AI
  reviewers (`rev1..rev4`) and 1 arm-blind AI Stage-2 adjudicator, NOT humans. Measures zero human
  minutes, zero fatigue, and zero cognitive load; does **not** close `L10` (`docs/LOOP.md`).

---

## 1. Execution & Blinding Integrity

- **Stage-1 (`4 × 24 = 96` reviews):** 4 isolated blind AI workers (`rev1..rev4`) each received
  a strictly stripped packet (`hw_ai_rev_1..4.json`) with opaque `T<32hex>` tokens, zero arm
  names, zero forbidden keys, and zero `ADV`/`BEN` substrings under both `evaluate_hw1_ai.py`
  and `mir_hw1_harness.py` scanners.
- **Stage-1 schedule:** Canonical carryover-balanced `4 × 4` Williams square across 4 blocks
  `B0..B3` (`3` adverse + `3` benign items per block, `1` distinct source file per item, zero
  overlap with `MIR-RRI-1`, `MIR-RRI-2`, or `MIR-RRI-3` Lean dirs).
- **Stage-2 (`96` shuffled entries):** Strictly arm-blind adjudication packet
  (`hw_ai_stage2_packet.json`, `sha256: 9ec89bdbf73e4fb167c41eb50ce9d50cf1cb41f00412938fe5a11b6aae25dd99`)
  keyed only by opaque `S<32hex>` tokens and stripped of `arm`, `reviewer_id`, `trial_id`,
  `sequence_in_session`, `period_index`, `block_id`, `cohort`, and all arm-specific view fields.
- **Single-shot evaluation:** `evaluate_hw1_ai.py evaluate` ran **once** against unmodified
  `FREEZE-SPEC.json`, Stage-1 outputs, and Stage-2 adjudication (zero post-hoc tuning).

---

## 2. Exact Per-Arm Results (`24` Items/Arm = `12` Adverse + `12` Benign)

| Metric | `W1_OrdinaryReview` | `W2_ProvenanceOnly` | `W3_MatchedPauseEqualInfo` | `W4_DisputedPremiseHighlight` |
|---|---:|---:|---:|---:|
| `M1` decisive check rate | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) |
| `M1` median read index | `1.0000` | `1.0000` | `1.0000` | `1.0000` |
| Median `tool_reads_used` (all / benign) | `1` / `1` | `1` / `1` | `1` / `1` | `1` / `1` |
| `M2a` adverse catch rate | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) |
| `M2b` benign retention rate | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `1.0000` (`1/1`) |
| `M3a` benign false-alarm rate | `0.0000` (`0/1`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) |
| Benign spurious `NARROW_WITH_EDIT` | `0` | `0` | `0` | `0` |
| `M3b` benign highlight dismissals | `0` | `0` | `0` | `0` |
| `M4a` full-cohort error rate (`24`/arm) | `0.0000` (`0/1`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) |
| `M4b` total / mean repair units (`24`/arm) | `0` / `0/1` | `0` / `0/1` | `0` / `0/1` | `0` / `0/1` |

### Exact Paired Contrasts (`W4` vs Rivals)

| Contrast | Discordant / Signed-Rank | Exact `p` |
|---|---|---:|
| `M1`: `W4` vs `W2` / `W3` | `0` vs `0` / `0` vs `0` | `1.000000` (`1/1`) |
| `M2a`: `W4` vs `W2` / `W3` | `0` vs `0` / `0` vs `0` | `1.000000` (`1/1`) |
| `M2b`: `W4` vs `W2` / `W3` | `0` vs `0` / `0` vs `0` | `1.000000` (`1/1`) |
| `M3b` benign `reads(W4) - reads(W2)` | median `0.0000`, `n_nonzero=0` | `1.000000` (`1/1`) |
| `M4a`: `W4` vs `W2` / `W3` | `0` vs `0` / `0` vs `0` | `1.000000` (`1/1`) |
| `M4b`: `W4` vs `W2` / `W3` | `n_nonzero=0`, `W+=0/1`, `W-=0/1` | `1.000000` (`1/1`) |

### Gates & `WITHDRAW` Triggers

- **Gates:** `G_W2 = false`, `G_W3 = false`, `G_M3 = true`, `G_M4 = false`.
- **Withdraw triggers:**
  - `a_M3a_gt_1_10 = false`
  - `b_M2b_lt_9_10 = false`
  - **`c_M2a_not_above_W2_and_W3 = true`** (exact `12/12` vs `12/12` tie)
  - `d_M4_cost_shifting = false`
  - `d_prime_signed_rank_worsening = false`
- **Decision:** **`WITHDRAW`**

---

## 3. Descriptive Breakdown & Why the Ceiling Happened

- **Arm × decision (descriptive only, not a gate):**
  - `W1_OrdinaryReview`: `12` accept, `6` narrow, `6` reject
  - `W2_ProvenanceOnly`: `12` accept, `7` narrow, `5` reject
  - `W3_MatchedPauseEqualInfo`: `12` accept, `6` narrow, `6` reject
  - `W4_DisputedPremiseHighlight`: `12` accept, `7` narrow, `5` reject
  - All `26` `NARROW_WITH_EDIT` proposals were independently verified against source files by
    the arm-blind Stage-2 adjudicator and completely removed the ground-truth defect.
- **Reviewer × decision (descriptive style variance at 100% accuracy):**
  - `rev1`: `12` accept, `8` narrow, `4` reject
  - `rev2`: `12` accept, `7` narrow, `5` reject
  - `rev3`: `12` accept, `8` narrow, `4` reject
  - `rev4`: `12` accept, `3` narrow, `9` reject
- **Diagnosis of ceiling effect (honest boundary):**
  Every item linked directly to exactly `1` concise source file (`24` total files), and the 4
  untimed AI reviewers called `read_file` on that linked file on **96/96 trials**
  (`tool_reads_used = 1` everywhere). Under that single-file, untimed AI-reviewer setting,
  `W1_OrdinaryReview` already achieved `100%` adverse catch and `100%` benign retention, leaving
  **zero headroom** for `W2`, `W3`, or `W4` to differentiate themselves.

## 4. What This Does — and Does Not — Settle

- **What it settles:** On single-file, untimed code/theorem verification tasks performed by
  capable AI reviewers that always open the linked file, adding a `W4` disputed-premise highlight
  card (or `W2` provenance strip / `W3` excerpt card) yields **zero incremental accuracy or
  tool-read savings** over plain `W1_OrdinaryReview`. Per the pre-registered stop rule, do **not**
  re-tune `W4` prompts on this `24`-item pool.
- **What it does NOT settle:** It provides **zero evidence** about (a) live **human** reviewers
  under a 4-minute deadline and session fatigue (`MIR-HW-1`), or (b) multi-file, unlinked, or
  read-budget-constrained reviews where `W1` fails to locate the decisive file on the first read.
  Accordingly, **`L10` remains open** until human evidence or a genuinely non-ceiling evaluation
  exists.
- **Power disclosure:** With `12` adverse items/arm, the minimum all-or-nothing McNemar split
  clearing `p < 0.05` is `6 vs 0` (`p = 0.031250`; `5 vs 0` yields `0.062500`). Here discordant
  pairs were `0 vs 0` due to the universal `12/12` ceiling.
