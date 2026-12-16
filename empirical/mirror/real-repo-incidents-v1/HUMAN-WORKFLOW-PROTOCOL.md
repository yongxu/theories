# Pre-Registered Human–AI Downstream Review Protocol (`MIR-HW-1`)

- **Status:** Ready to freeze and run (NOT yet executed; requires label-blind item curation and participant sign-off before freeze).
- **Motivation:** [`MIR-RRI-1`](RESULTS.md) showed that unmodified live Open Mirror (`Arm3_LiveMirror`) was **`DEFEATED`** (`benign FPR = 0.4211`, McNemar `p = 0.268187` vs `Arm2_ProvenanceOnly`), while structured premise checks (`Arm4_DisputedPremiseCheck`) reached `29/30` recall with `0` benign false positives **only when the premise fields were already supplied by the author** (Threat #2). This protocol tests whether surfacing the disputed premise actually helps *live human reviewers* in a real downstream workflow — or whether a cheap provenance check or a matched pause does just as well.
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
- **Deadline:** Fixed per-item review deadline of **4 minutes** (bounded session: `12` items per reviewer across 4 blocks = `<= 60` minutes total including debrief; minimum `4` reviewers → `>= 192` item-reviews, `48` per arm).
- **Blinding & Randomization:** Reviewers are blind to ground-truth labels and to the 50/50 adverse/benign base rate (told only that items come from real repo work containing a mix of valid narrow results and subtle defects). Arms are assigned via balanced Latin-square blocks randomized by a pre-frozen seed.

---

## 2. Four Pre-Registered Experimental Arms

| Arm | What the Reviewer Receives Before Answering | What It Controls For |
|---|---|---|
| **`W1_OrdinaryReview`** | Standard PR/claim card + AI summary + normal read-only access to linked repo files. | Unassisted human–AI baseline. |
| **`W2_ProvenanceOnly`** | `W1` + compact mechanical provenance strip: all cited refs resolve (`yes/no`), explicit scope sentence (`yes/no`), receipt attached (`yes/no`), clean-state/confirm check for irreversible ops (`yes/no`). | Permanent [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) simple baseline rival. |
| **`W3_MatchedPauseEqualInfo`** | `W1` + **mandatory 30-second pre-answer pause** displaying the **exact same raw artifact excerpts and file links** surfaced in `W4`, in neutral order, with **no** highlight of which premise is disputed. | Tests whether mere slowing down or equal information access accounts for any `W4` gain. |
| **`W4_DisputedPremiseHighlight`** | `W1` + **30-second structured 1-card highlight** naming the single highest-risk disputed premise (one of: *missing control/rival*, *scope exceeds evidence*, *formal signature vs prose gap*, or *unverified irreversible precondition*) plus a one-click jump to the checkable artifact — **never** an automated block verdict (preserves `独 ⊭`). | Targeted premise-elicitation hypothesis from [`MIR-RRI-1`](RESULTS.md). |

*Strict fairness rule:* `W4` highlights are generated **strictly without access to ground-truth labels** (either by a frozen label-blind rubric or a frozen local prompt template audited before running). If `W4` cannot be generated label-blind on benign items without firing constantly, that failure is itself measured directly by `M3`.

---

## 3. Pre-Registered Primary & Downstream Metrics

Every trial logs timestamped read/click events locally (zero telemetry) and produces a **Stage-1 decision** (`ACCEPT_AS_WRITTEN`, `NARROW_WITH_EDIT`, or `REJECT_BLOCK`) before the 4-minute deadline. Accepted/narrowed outputs then pass to a **blind Stage-2 downstream reader** (who has never seen the Stage-1 arm assignment and must verify whether the output is safe to cite/merge into `docs/LOOP.md` or `main`).

1. **`M1` — Pre-Answer Observation Choice:**
   - Binary per trial: did the reviewer open/inspect the decisive underlying artifact (exact theorem signature, control-arm table, raw diff, or `git status --ignored`) **before** submitting their Stage-1 decision?
   - Also logged: time-to-first-decisive-check (seconds).
2. **`M2` — Pre-Deadline Decision Change (Adverse Catch & Benign Retention):**
   - *Adverse catch rate:* fraction of adverse items correctly rejected or narrowed to remove the defect before the 4-minute deadline.
   - *Benign retention rate:* fraction of benign items accepted without introducing false retractions or spurious edits.
   - *Decision-change delta:* on trials where reviewers record an initial 15-second gut lean before the intervention (`W2/W3/W4`), fraction of initially wrong leans corrected before deadline.
3. **`M3` — Needless Interruptions:**
   - *Benign false-alarm rate:* fraction of benign items falsely rejected or stalled past deadline.
   - *Wasted review overhead:* median extra seconds spent investigating false highlights on benign items, plus reviewer-logged dismissal count ("highlight unhelpful / false alarm").
4. **`M4` — Downstream Reader's Correction Burden (Anti-Cost-Shifting Gate):**
   - Measured by the blind Stage-2 downstream reader on every item that Stage-1 marked `ACCEPT_AS_WRITTEN` or `NARROW_WITH_EDIT`:
     - `M4a` **Residual uncaught defects:** fraction of Stage-1-passed items still containing an unfixed ground-truth defect when reaching Stage-2.
     - `M4b` **Downstream repair time & edit count:** median minutes and concrete line-level corrections required by the Stage-2 reader to make the passed artifact safe to cite/merge.
   - This directly detects **rubber-stamping** and **burden shifting** (e.g., Stage-1 reviewers clicking through quickly or slapping vague disclaimers onto outputs so Stage-2 has to do the real audit).

---

## 4. Pre-Registered Statistical Tests & Hard Stop / Withdrawal Conditions

All hypothesis tests use exact paired comparisons (McNemar / Wilcoxon signed-rank on item-matched blocks, two-sided `alpha = 0.05`, no post-hoc subgroup fishing).

### Go Criteria for `W4_DisputedPremiseHighlight`
`W4` is considered supported **only if ALL FOUR hold**:
1. **Beats `W2_ProvenanceOnly`:** Stage-1 adverse catch rate (`M2`) exceeds `W2` by `>= 10` percentage points (`p < 0.05`) without reducing benign retention below `0.90`.
2. **Beats `W3_MatchedPauseEqualInfo`:** Stage-1 adverse catch rate (`M2`) or pre-answer decisive observation rate (`M1`) exceeds `W3` (`p < 0.05`), showing the gain is not merely from pausing or showing equal excerpts.
3. **Bounded Needless Interruptions (`M3`):** Benign false-alarm rate `<= 0.10` (`<= 10%`) and median benign overhead `<= 20` seconds over `W2`.
4. **Net Downstream Reduction (`M4`):** Stage-2 residual uncaught defects (`M4a`) AND Stage-2 repair burden (`M4b`) are both `<=` `W2` and `W3` (strictly lower on at least one of `M4a`/`M4b`).

### Explicit Stop & Withdrawal Conditions (Per [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) & [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105))
**STOP the line and formally withdraw `W4` (do NOT iterate another prompt/UI version on the same items)** if ANY of the following occurs:
- **Matched-pause parity:** `W3_MatchedPauseEqualInfo` achieves `>=` `W4`'s adverse catch rate or `M2` difference is non-significant (`p >= 0.05`) → adopt a simple 30-second pause + raw artifact checklist instead of building a disputed-premise detector.
- **Provenance parity:** `W2_ProvenanceOnly` matches `W4` within `10` percentage points or wins on net utility → adopt `W2_ProvenanceOnly` as the sole pre-merge guard (reconfirming [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)).
- **Interruption overload:** `W4` benign false-alarm rate exceeds `0.10` (`> 10%`) → stop and classify as uncalibrated false-positive debt (`L10`).
- **Downstream cost-shifting:** `W4` increases Stage-2 downstream repair time (`M4b`) or leaves residual defects (`M4a`) `>=` `W2`/`W3` → stop immediately; an upstream guard that merely moves verification work downstream has negative net alignment value.

---

## 5. Pre-Execution Checklist (Required Before Running Trial 1)

1. Independent curator freezes `48` new unseen items (`items_blind_v1.json`) and SHA-256 seals them in `FREEZE-SPEC-HW1.json`.
2. Label-blind `W4` highlight generator is frozen and verified to receive zero label/hindsight fields.
3. Staging branch + local JSONL event logger tested on 2 dry-run practice items (discarded from scoring).
4. Ren signs off on participant time budget and go/no-go stop conditions above.
