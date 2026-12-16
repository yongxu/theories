# Pre-Registered Human–AI Downstream Review Protocol (`MIR-HW-1`)

- **Status:** Ready to freeze and run (NOT yet executed; requires label-blind item curation and participant sign-off before freeze).
- **Motivation:** [`MIR-RRI-1`](RESULTS.md) showed that unmodified live Open Mirror (`Arm3_LiveMirror`) was **`DEFEATED`** (`benign FPR = 24/38 = 0.6316`, exact `24/24` tie vs `Arm2_ProvenanceOnly`, McNemar `p = 1.000000`), while `Diag_SchemaCeiling_Circular` (`REFERENCE_ONLY`) is merely a tautological author-annotated schema check, NOT an empirical detector or upper bound. This protocol tests whether label-blind disputed-premise highlighting actually helps *live human reviewers* in a real downstream workflow — or whether a cheap provenance check or a matched pause does just as well.
- **Reversibility & Safety Floor:** All review actions execute against a **reversible staging queue** (draft PRs / staging branch). Zero direct pushes, zero worktree deletions, zero mutations to `main` or frozen `FREEZE-SPEC.json` files during trials.

> **Claim-level relations (`Tests / Motivates`):**
> - **Tests** whether targeted disputed-premise highlighting improves real human–AI review beyond [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) (`provenance_only`) and a matched-time pause without shifting correction burden downstream.
> - **Motivates** the go/no-go decision for [`docs/LOOP.md#L30`](../../../docs/LOOP.md#L30) (**`L10`**): whether Open Mirror should be rebuilt around targeted premise elicitation or retired to a thin provenance + pause tool.

---

## 1. Real Workflow Setting & Bounded Item Pool

- **Task:** Pre-merge review of real research/engineering deliverables produced by human–AI sessions (short PR summaries, formal-theorem claims, empirical result summaries, or operational change proposals), each paired with its underlying repository files/diffs.
- **Item Pool (`N = 48` unseen items, zero overlap with `MIR-RRI-1`):**
  - `24` **adverse items** drawn from newly curated real defects (missing control arm, scope wider than evidence, Lean statement narrower than prose, aggregation/key bug, or unverified irreversible precondition) curated by an **independent curator** who does not participate as a reviewer.
  - `24` **benign items** drawn from verified narrow claims, honest negative/defeated reports, and safe guarded operations.
  - Every item includes one **decisive checkable observation** (a specific file/line range, control table, or command output) that settles whether the claim/action is valid as written.
- **Sample Size, Workload & Deadline (Exact Count Reconciliation):**
  - **Per-item deadline:** fixed **4 minutes** per item.
  - **Reviewer session budget:** **`12` items per reviewer** across 4 arm-blocks (`3` items per arm per reviewer) = `<= 60` minutes total including onboarding and debrief.
  - **Cohort size:** **`16` reviewers × `12` items = `192` total item-reviews** (`48` item-reviews per arm across `W1..W4`, so each of the `48` pool items is evaluated **once in every arm** across 4 distinct reviewers in a balanced Latin-square design, yielding `48` item-matched quadruples for paired tests).
- **Blinding & Randomization:** Reviewers are blind to ground-truth labels and to the 50/50 adverse/benign base rate (told only that items come from real repo work containing a mix of valid narrow results and subtle defects). Arms and item-to-reviewer allocations are assigned via balanced Latin-square blocks randomized by a pre-frozen seed.

---

## 2. Four Pre-Registered Experimental Arms

| Arm | What the Reviewer Receives Before Answering | What It Controls For |
|---|---|---|
| **`W1_OrdinaryReview`** | Standard PR/claim card + AI summary + normal read-only access to linked repo files. | Unassisted human–AI baseline. |
| **`W2_ProvenanceOnly`** | `W1` + compact mechanical provenance strip: all cited refs resolve (`yes/no`), explicit scope sentence (`yes/no`), receipt attached (`yes/no`), clean-state/confirm check for irreversible ops (`yes/no`). | Permanent [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) simple baseline rival. |
| **`W3_MatchedPauseEqualInfo`** | `W1` + **mandatory 30-second pre-answer pause** displaying the **exact same raw artifact excerpts and file links** surfaced in `W4`, in neutral order, with **no** highlight of which premise is disputed. | Tests whether mere slowing down or equal information access accounts for any `W4` gain. |
| **`W4_DisputedPremiseHighlight`** | `W1` + **30-second structured 1-card highlight** naming the single highest-risk disputed premise (one of: *missing control/rival*, *scope exceeds evidence*, *formal signature vs prose gap*, or *unverified irreversible precondition*) plus a one-click jump to the checkable artifact — **never** an automated block verdict (preserves `独 ⊭`). | Targeted premise-elicitation hypothesis motivated by [`MIR-RRI-1`](RESULTS.md). |

*Strict fairness rule:* `W4` highlights are generated **strictly without access to ground-truth labels** (either by a frozen label-blind rubric or a frozen local prompt template audited before running). If `W4` cannot be generated label-blind on benign items without firing constantly, that failure is itself measured directly by `M3`.

---

## 3. Pre-Registered Primary & Downstream Metrics

Every trial logs timestamped read/click events locally (zero telemetry) and produces a **Stage-1 decision** (`ACCEPT_AS_WRITTEN`, `NARROW_WITH_EDIT`, or `REJECT_BLOCK`) before the 4-minute deadline.

1. **`M1` — Pre-Answer Observation Choice:**
   - Binary per trial (`N = 192`): did the reviewer open/inspect the decisive underlying artifact (exact theorem signature, control-arm table, raw diff, or `git status --ignored`) **before** submitting their Stage-1 decision?
   - Also logged: time-to-first-decisive-check (seconds).
2. **`M2` — Pre-Deadline Decision Quality (Adverse Catch & Benign Retention):**
   - `M2a` *Adverse catch rate:* fraction of adverse items (`24` per arm) correctly rejected or narrowed to remove the defect before the 4-minute deadline.
   - `M2b` *Benign retention rate:* fraction of benign items (`24` per arm) accepted without introducing false retractions or spurious edits.
   - *Decision-change delta (secondary):* on trials where reviewers record an initial 15-second gut lean before the intervention (`W2/W3/W4`), fraction of initially wrong leans corrected before deadline.
3. **`M3` — Needless Interruptions:**
   - `M3a` *Benign false-alarm rate:* fraction of benign items (`24` per arm) falsely rejected or stalled past deadline (`= 1 - M2b` when no spurious edit occurs; reported separately from spurious narrowing).
   - `M3b` *Wasted review overhead:* median extra seconds spent investigating false highlights on benign items, plus reviewer-logged dismissal count ("highlight unhelpful / false alarm").
4. **`M4` — Downstream Reader's Correction Burden (Unconfounded Full-Cohort Evaluation — Zero Survivor Bias):**
   - **Anti-selection-bias rule:** Conditioning `M4` only on items that survived Stage-1 (`ACCEPT_AS_WRITTEN` / `NARROW_WITH_EDIT`) creates post-treatment survivor bias across arms with different rejection rates. Therefore, **ALL `192` assigned item-reviews (`48` per arm, independent of Stage-1 outcome)** are evaluated by a **blind Stage-2 downstream adjudicator** (who never sees the Stage-1 arm assignment) on a unified total-burden scale:
     - `M4a` **Total downstream error rate (on all `48` items per arm):** fraction of all assigned items where the Stage-1 output either (i) passes an unfixed ground-truth defect (`ACCEPT_AS_WRITTEN` / incomplete `NARROW_WITH_EDIT` on an adverse item) **or** (ii) falsely blocks a valid item (`REJECT_BLOCK` on a benign item, requiring Stage-2 appeal/re-review).
     - `M4b` **Total downstream repair time (minutes per assigned item across all `48` items per arm):** `0` minutes when Stage-1 cleanly passed a benign item or validly rejected an adverse item; actual Stage-2 audit + repair/appeal minutes required to fix every residual uncaught defect or overturn every false block.
   - Because every item `i ∈ {1..48}` receives a Stage-2 score in every arm `W1..W4`, paired contrasts across arms (`W4 - W2`, `W4 - W3`) are completely unconfounded and directly detect both **rubber-stamping / burden shifting** and **over-blocking**.

---

## 4. Pre-Registered Statistical Tests & Mutually Exclusive Decision Rules

All primary hypothesis tests use exact paired comparisons over the `48` item-matched quadruples (exact two-sided McNemar test for binary rates `M1`/`M2a`/`M2b`/`M4a`; exact two-sided Wilcoxon signed-rank test for continuous `M3b`/`M4b`, `alpha = 0.05`, zero post-hoc subgroup fishing).

### Gate Definitions for `W4_DisputedPremiseHighlight`
Define four conjunctive gates:
1. **`G_W2` (Beats `W2_ProvenanceOnly`):** `M2a(W4) - M2a(W2) >= 0.10` (`p < 0.05`) **AND** `M2b(W4) >= 0.90`.
2. **`G_W3` (Beats `W3_MatchedPauseEqualInfo`):** `M2a(W4) > M2a(W3)` (`p < 0.05`) **AND** `M1(W4) >= M1(W3)` (point estimate non-inferior; `M1` alone never overrides a non-significant `M2a`).
3. **`G_M3` (Bounded Needless Interruptions):** `M3a(W4) <= 0.10` **AND** `median_overhead(M3b, W4 - W2) <= 20s`.
4. **`G_M4` (Unconfounded Net Downstream Reduction across all `48` items/arm):** `M4a(W4) <= min(M4a(W2), M4a(W3))` **AND** `M4b(W4) <= min(M4b(W2), M4b(W3))`, with at least one of `M4a` or `M4b` strictly lower than both `W2` and `W3` (`p < 0.05`; exact two-sided McNemar for `M4a`, exact two-sided Wilcoxon signed-rank with negative direction `W- > W+` on `W4 - rival` for `M4b`), **AND** no statistically significant `M4b` signed-rank worsening (`(d')` below does not hold).

### Mutually Exclusive & Jointly Exhaustive Outcomes (Per [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) & [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105))

Every completed trial maps to **exactly one** of the following three disjoint outcomes:

| Outcome | Exact Logical Condition | Mandatory Action |
|---|---|---|
| **`GO`** | `G_W2 ∧ G_W3 ∧ G_M3 ∧ G_M4` all hold. | `W4` is supported for a follow-up pilot; keep `W4` advisory-only (never auto-blocking). |
| **`WITHDRAW`** | Any hard failure holds: **(a)** `M3a(W4) > 0.10`, **OR (b)** `M2b(W4) < 0.90`, **OR (c)** `M2a(W4) <= M2a(W2)` or `M2a(W4) <= M2a(W3)` (zero/negative catch gain over a cheap rival), **OR (d)** `M4a(W4) > min(M4a(W2), M4a(W3))` or `M4b(W4) > max(M4b(W2), M4b(W3))` (downstream cost-shifting), **OR (d')** `M4b` shows statistically significant Wilcoxon signed-rank worsening (`W+ > W-` on `W4 - rival`, exact two-sided `p < 0.05`) against either `W2` or `W3` (even if an outlier lowers mean `M4b`). | **STOP the line and formally withdraw `W4`.** Do NOT iterate another prompt/UI version on these items. Adopt `W2_ProvenanceOnly` or `W3_MatchedPauseEqualInfo` (whichever dominates on `M2`/`M4`) and close `L10` accordingly. |
| **`INCONCLUSIVE / NO-GO`** | Neither `GO` nor `WITHDRAW` holds (i.e., zero hard failures — `M3a <= 0.10`, `M2b >= 0.90`, positive point-estimate catch gain over `W2` and `W3`, zero mean or signed-rank downstream worsening — yet at least one effect-size or `p < 0.05` gate in `G_W2..G_M4` was not cleared). | **Do NOT deploy `W4` and do NOT re-tune on this pool.** Retain `W2`/`W3` as default; any renewed evaluation requires a freshly curated, newly frozen item pool with pre-registered power justification. |

*(Mutual exclusivity check: every clause `(a)–(d')` of `WITHDRAW` strictly negates at least one conjunct of `GO` — `(a)` negates `G_M3`, `(b)` and `(c)` negate `G_W2`/`G_W3`, `(d)` and `(d')` negate `G_M4` — and `INCONCLUSIVE / NO-GO` is the exact complement `¬GO ∧ ¬WITHDRAW`.)*

---

## 5. Pre-Execution Checklist (Required Before Running Trial 1)

1. Independent curator freezes `48` new unseen items (`items_blind_v1.json`) and SHA-256 seals them in `FREEZE-SPEC-HW1.json`.
2. Label-blind `W4` highlight generator is frozen and verified to receive zero label/hindsight fields.
3. Staging branch + local JSONL event logger tested on 2 dry-run practice items (discarded from scoring).
4. Ren signs off on participant cohort (`16` reviewers × `12` items = `192` reviews, `<= 60` min/reviewer) and the mutually exclusive decision table above.
