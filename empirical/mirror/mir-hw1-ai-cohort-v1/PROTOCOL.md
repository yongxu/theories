# AI-Reviewer Cohort Adaptation of `MIR-HW-1` (`MIR-HW-1-AI`)

- **Standing Classification:** **`AI_REVIEWER_COHORT_NOT_HUMAN`**
- **Base Commit:** `019b933b95` (all item excerpts and provenance checks pinned verbatim here)
- **Status:** Pre-registered and frozen BEFORE any Stage-1 reviewer executes.
- **Explicit Honesty Scope:** This study evaluates **4 real isolated blind AI reviewer workers**
  (`rev1..rev4`) performing real repository reads, NOT human engineers. It measures **zero**
  human minutes, **zero** cognitive load, and **zero** human fatigue. It **cannot** substitute
  for human execution of `MIR-HW-1` (`empirical/mirror/real-repo-incidents-v1/HUMAN-WORKFLOW-PROTOCOL.md`)
  and does **not** close `L10` (`docs/LOOP.md`). All human ledgers remain untouched.

> **Claim-level relations (`Tests / Adapts`):**
> - **Adapts** `MIR-HW-1` (`HUMAN-WORKFLOW-PROTOCOL.md` & `mir_hw1_harness.py`) into a real
>   isolated blind AI-reviewer cohort using exact integer `tool_reads_used` (`M3b`) and exact
>   integer `downstream_repair_units` (`M4b`) instead of fabricated human seconds/minutes.
> - **Tests** whether label-blind disputed-premise highlighting (`W4`) improves adverse defect
>   detection over `W2_ProvenanceOnly` and `W3_MatchedPauseEqualInfo` without inflating benign
>   false alarms or shifting downstream correction burden in an AI-reviewer cohort.

---

## 1. Bounded Unseen Item Pool (`N = 24`, Zero Overlap)

- **`24` brand-new real-repository review items** (`12` adverse + `12` benign) stored in
  `items_pool_v1.json`, **1 item per distinct source file** across `mirror/`, `wen/scripts/`,
  `formal/Dao/Core/Communication/`, and `formal/Dao/Core/Dissipation/`.
- **Zero file overlap** with:
  - `MIR-RRI-1` (`empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json`)
  - `MIR-RRI-2` (`empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json`)
  - `MIR-RRI-3` Lean domain directories (`formal/Dao/{Core/Number,Core/Structure,Alignment/Theory,Alignment/Governance,Alignment/Runtime}`)
- **4 balanced blocks `B0..B3`:** exact `3` adverse + `3` benign items per block (`6` items/block).
- **Subtle realism:** Adverse items contain a single realistic factual/scope/premise slip
  (missing condition, omitted premise, truncated check, wrong return status, or overstated
  refinement scope). Benign items describe narrow, verified behavior in the same calm technical
  style.
- **Ground-truth separation:** `label`, `defect_spec`, `decisive_file`, `decisive_lines`, and
  `block_id` are excluded from all Stage-1 packets. Neither Stage-1 reviewers nor the Stage-2
  adjudicator receive `blinding_key` or the private schedule.

---

## 2. Four Pre-Registered Experimental Arms (Hidden From Reviewers)

| Arm | What the Reviewer Receives Inside the Item Card | What It Controls For |
|---|---|---|
| `W1_OrdinaryReview` | Title, summary, `linked_files`, `base_commit`. | Unassisted AI review baseline. |
| `W2_ProvenanceOnly` | `W1` + mechanical `provenance_strip` (`refs_resolve`, `scope_sentence_present`, `receipt_attached`, `irreversible_clean_check`). | Permanent `DE-24` cheap baseline. |
| `W3_MatchedPauseEqualInfo` | `W1` + verbatim `raw_excerpts` copied from `019b933b95` in neutral order, with **no** highlight of any single premise. | Equal information access without targeted premise elicitation. |
| `W4_DisputedPremiseHighlight` | `W1` + **label-blind** single-card `premise_highlight` naming the highest-risk premise category and exact file/line pointer — **never** an automated block verdict (`独 ⊭`). | Targeted premise-elicitation hypothesis. |

*Fairness rule:* `W4` highlights are written in the exact same neutral verification format on
**both** adverse and benign items, never leak labels, and never contain `ADV`/`BEN` substrings.
Stage-1 packets omit arm names (`W1..W4`) entirely so reviewers stay arm-blind to treatment tags.
`W2` provenance fields are symmetrically distributed across adverse and benign items.

---

## 3. Balanced `4 x 4` Williams-Square Schedule (`4 x 24 = 96` Reviews)

- **`4` isolated reviewers (`rev1..rev4`) x `24` unique items = `96` reviews.**
- ZERO repeated items per reviewer; every pool item is reviewed **once in every arm** across the
  `4` distinct reviewers (`24` item-matched quadruples).
- Canonical carryover-balanced `4 x 4` Williams arm order (`mir_hw1_harness.py`):
  - `rev1`: `(B0, W1), (B1, W2), (B3, W4), (B2, W3)`
  - `rev2`: `(B0, W2), (B3, W3), (B1, W1), (B2, W4)`
  - `rev3`: `(B1, W3), (B0, W4), (B2, W2), (B3, W1)`
  - `rev4`: `(B1, W4), (B2, W1), (B0, W3), (B3, W2)`
- **Pre-freeze correction note:** The initial draft schedule in the task prompt contained a typo
  in `rev3`/`rev4` (assigning `B1` to `W2` twice with zero `W4`, and `B2` to `W4` twice with zero
  `W2`, plus placing `W1` in period `0` for all 4 reviewers). It was corrected prior to freezing
  to the canonical Williams square above, which guarantees:
  1. Every arm appears once per reviewer and once per period (`0..3`).
  2. All `12` ordered off-diagonal arm transitions `(W_i -> W_j)` appear exactly once.
  3. Every block `B0..B3` appears once per reviewer and once under every arm `W1..W4`.
  4. Exhaustive search verified that no `4 x 4` Latin square is orthogonal to the canonical
     Williams arm square, so the block-to-period maximum count is minimized at `2` (down from `4`).
- **Opaque HMAC-SHA256 tokens:** Stage-1 uses `T<32hex>`; Stage-2 uses `S<32hex>` derived from a
  private CSPRNG key (`scratch/hw_ai_private_key.json`) that is never placed inside packets.

---

## 4. Exact `M1-M4` Metrics (Honestly Adapted for AI Reviewers)

All statistics use exact rational arithmetic (`Fraction`) and reuse `exact_mcnemar_two_sided`,
`exact_wilcoxon_signed_rank`, `exact_median`, and `fmt_frac` from
`empirical/mirror/real-repo-incidents-v1/mir_hw1_harness.py`.

1. **`M1` — Pre-Answer Decisive Check:** Binary per trial (`N = 96`, `24`/arm). Hit iff the
   reviewer records `opened_decisive_artifact = true` and `decisive_check_read_index` is a valid
   integer within `1..tool_reads_used` (zero post-submission checks) and `files_read` includes the
   item's ground-truth `decisive_file` (checked only during operator evaluation, never revealed in
   Stage-1!).
2. **`M2a` — Adverse Catch Rate (`12`/arm):** `decision in {"REJECT_BLOCK", "NARROW_WITH_EDIT"}`
   AND arm-blind Stage-2 judges `adverse_defect_removed is True`.
3. **`M2b` — Benign Retention Rate (`12`/arm):** `decision == "ACCEPT_AS_WRITTEN"` AND arm-blind
   Stage-2 judges `benign_spurious_edit is False`.
4. **`M3a` — Benign False-Alarm Rate (`12`/arm):** `decision == "REJECT_BLOCK"` (spurious
   `NARROW_WITH_EDIT` is reported separately alongside `M3a`).
5. **`M3b` — Needless Investigation Overhead (`12` benign items, integer tool reads):**
   Paired difference `tool_reads_used(W4) - tool_reads_used(W2)` across benign items. Reported as
   exact median, exact Wilcoxon signed-rank stats, and benign highlight dismissal count.
6. **`M4a` — Full-Cohort Downstream Error Rate (ALL `24` items/arm, zero survivor bias):**
   Arm-blind Stage-2 `downstream_error == True` (either uncaught/incomplete defect on an adverse
   item, or false block / harmful spurious edit on a benign item).
7. **`M4b` — Full-Cohort Downstream Repair Units (ALL `24` items/arm, integer units):**
   - `0` units: clean pass on benign item, OR cleanly caught & defect-removed adverse item.
   - `1` unit: minor spurious narrowing on benign item, OR partial narrowing on adverse item.
   - `2` units: false `REJECT_BLOCK` on a benign item requiring Stage-2 overturn.
   - `3` units: uncaught `ACCEPT_AS_WRITTEN` on an adverse item passing a defect unfixed.
   Reported as exact mean `Fraction` per item and exact two-sided Wilcoxon signed-rank test on
   `W4 - rival` with direction gating (`W- > W+` negative = improvement; `W+ > W-` positive =
   worsening).

---

## 5. Mutually Exclusive & Jointly Exhaustive Decision Rules

Thresholds mirror `MIR-HW-1` (`alpha = 1/20`), with `M3b` adapted to `<= 2` extra tool reads:

- **`G_W2`:** `M2a(W4) - M2a(W2) >= 1/10` AND `m2a_w4_w2.a_only > b_only` AND
  `m2a_w4_w2.p < 1/20` AND `M2b(W4) >= 9/10`.
- **`G_W3`:** `M2a(W4) > M2a(W3)` AND `m2a_w4_w3.a_only > b_only` AND `m2a_w4_w3.p < 1/20` AND
  `M1(W4) >= M1(W3)`.
- **`G_M3`:** `M3a(W4) <= 1/10` AND `median_extra_reads_benign(W4 - W2) <= 2`.
- **`G_M4`:** `M4a(W4) <= min(M4a(W2), M4a(W3))` AND `M4b(W4) <= min(M4b(W2), M4b(W3))` AND
  (`M4a` strictly lower than both `W2` and `W3` at `p < 1/20`, OR `M4b` strictly lower with
  negative signed-rank direction `W- > W+` against both `W2` and `W3` at `p < 1/20`) AND NOT `(d')`.

Outcomes (disjoint and exhaustive):
1. **`GO`:** `G_W2 AND G_W3 AND G_M3 AND G_M4`.
2. **`WITHDRAW`:** `(a) M3a(W4) > 1/10` OR `(b) M2b(W4) < 9/10` OR
   `(c) M2a(W4) <= M2a(W2) or M2a(W4) <= M2a(W3)` OR
   `(d) M4a(W4) > min(M4a(W2), M4a(W3)) or M4b(W4) > max(M4b(W2), M4b(W3))` OR
   `(d') M4b Wilcoxon signed-rank direction == "positive" and p < 1/20 vs W2 or W3`.
3. **`INCONCLUSIVE / NO-GO`:** `NOT GO AND NOT WITHDRAW`.

### Pre-Registered Power Disclosure (`N = 24`, `12` adverse + `12` benign)

- On `12` adverse items/arm, exact two-sided McNemar requires at least **`6 vs 0`** discordant
  pairs to clear `p < 0.05` (`2/64 = 1/32 = 0.031250`; `5 vs 0` yields `1/16 = 0.062500`).
- Therefore this AI-reviewer cohort can detect large effects (`>= 50 pp` catch gain at `6-0`), NOT
  subtle `10-25 pp` deltas. Null or `INCONCLUSIVE / NO-GO` results must be reported verbatim
  without post-hoc tuning on this pool.
