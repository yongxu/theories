# Turnkey 30–60 Minute External Human Review Kit (2026-12)

[Review Packet](README.md) · [60-Min Human Audit Guide](../topics/HUMAN-AUDIT-GUIDE.md) · [15-Min Cold-Read Guide](HUMAN-COLD-READ-GUIDE.md) · [Recoding Sheet](recoding/SHEET.xlsx) · [Bonfire Review](BONFIRE-REVIEW-2026-12-06.md) · [Bonfire Remediation Ledger](BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md)

> **STATUS: `AWAITING_EXTERNAL_HUMAN_REVIEW` (`0` external human reviews completed)**
>
> **Honesty & Non-Substitution Rule:** No external human reviewer has signed off on any part of this kit yet. Prior AI-session reviews ([`COLD-READ-2026-12-05.md`](COLD-READ-2026-12-05.md), [`BONFIRE-REVIEW-2026-12-06.md`](BONFIRE-REVIEW-2026-12-06.md), and `AD2` cross-model reviews) are AI diagnostics only and **never** count toward external human verification. Leave every verdict field blank until an external human completes the check independently.

---

## Purpose & 45–60 Minute Schedule

This self-contained packet breaks the "AI-auditing-AI" loop in a single **30–60 minute** external session across the three unreviewed human bottlenecks:

| Track | Time | What the External Human Verifies | Primary Artifacts |
|---|---:|---|---|
| **Track 1 · Formal & Runtime Audit** | ~15–20 min | `0`-axiom core receipt, one connected Lean proof + tamper rejection, guarded runtime `NEVER_CERTIFIED_BY_FINITE_LOGS`, and upfront failure walls (`UE31b`, `B4`/`B5`, `not_entails`) | [`HUMAN-AUDIT-GUIDE.md`](../topics/HUMAN-AUDIT-GUIDE.md) |
| **Track 2 · Blind Classical Recoding Pilot** | ~15–20 min | Independent blind classification of a 20-unit stratified pilot from the frozen `237`-unit spreadsheet (`SHEET.xlsx`) using *only* `CODEBOOK.md` (save before checking `agreement.py`) | [`SHEET.xlsx`](recoding/SHEET.xlsx) · [`CODEBOOK.md`](recoding/CODEBOOK.md) · [`agreement.py`](recoding/agreement.py) |
| **Track 3 · Bonfire Semantic Sign-Off** | ~10–15 min | Human judgment on the repaired glyph definitions (`续/显/解/存/环/锥/异/亡/入/间`), common-word substrate liberations (`间/中/实/随/共/未/先/后`), and unresolved design calls (`类/一/生/核`, `206` `name_checked_only` derived glyphs) | [`BONFIRE-REVIEW-2026-12-06.md`](BONFIRE-REVIEW-2026-12-06.md) · [`BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md`](BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md) |
| **Wrap-up · Score Sheet Sign-Off** | ~5 min | Lock verbatim notes & `Pass / Partial / Fail` verdicts in the Scoring Sheet below | [Scoring Sheet](#scoring-sheet-awaiting_external_human_review) |

**Grounding Rules:**
1. **Do Track 2 blind.** Do *not* open `recoding-key.tsv`, `06-CLASSICAL-TEXTS.md`, or `agreement.py` output until you have saved your 20 pilot codes inside your copy of [`SHEET.xlsx`](recoding/SHEET.xlsx) (or [`SHEET.tsv`](recoding/SHEET.tsv)).
2. **Run with `-B -O` (zero bytecode cache, assertions stripped).**
3. **Rule 2 & Firewall 2 (`⊭`).** Passing deterministic checks never certifies real-world premises (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and dynamics never entail ethical orientation (`ParamIndep.not_entails`).

---

## Track 1 (15–20 min) — `HUMAN-AUDIT-GUIDE` Condensed Verification

Follow [`HUMAN-AUDIT-GUIDE.md`](../topics/HUMAN-AUDIT-GUIDE.md) Steps 1–5 (full details there; quick-run commands below from repo root):

1. **Core `0`-Axiom Receipt & Authored-vs-Generated Separation (4 min):**
   ```sh
   python3 -B -O -c "
   import json
   from pathlib import Path
   v = json.loads(Path('experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json').read_text())
   bad = [(m['module'], k, d) for m in v['modules'] for k, d in m['axiom_dependencies'].items() if d]
   print('status=', v['status'], 'closure=', len(v['core_closure']), 'core=', len(v['core_modules']),
         'thms=', sum(m['theorems'] for m in v['modules']), 'authored_axioms=', len(bad),
         'gen_entries=', len(v.get('generated_axiom_dependencies', {})))
   "
   ```
   Verify `authored_axioms= 0` and inspect `SeamLoop.recognition_backedge_witness` directly in [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L760-L826).
2. **Negative Tamper & Anti-Green-Light Runtime Check (6 min):**
   ```sh
   python3 -B -O -m unittest experiments/hard-unknowns/test_seam_loop_tampers.py -v
   (cd experiments/guarded-alignment-runtime && python3 -B -O -m guarded_alignment audit-demo all --json)
   ```
   Confirm tampered hypotheses fail compilation and every trajectory output reports `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
3. **Failure-Wall & Firewall Inspection (5 min):**
   - Open [`TESTS.md#failed`](../../../TESTS.md#failed) (`UE31b`, `MQ3`) and [`experiments/neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md) (`B4` `25–50%` collapses; `B5` `4/11` failed predictions + `b5_controls.py`).
   - Open [`ScopeDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean#L95-L108) (`not_entails`) and confirm ethical orientation (`生生` in [`THEWAY.md`](../../../THEWAY.md)) is explicitly unentailed.

---

## Track 2 (15–20 min) — Blind Classical Recoding Pilot (`review/recoding/SHEET.xlsx`)

Full `237`-unit recoding takes 5–8 hours; for this 30–60 minute review kit, run a **20-unit stratified pilot** (2 units from each major text group across [`SHEET.xlsx`](recoding/SHEET.xlsx)):

1. Read **only** sections `一` through `六` of [`CODEBOOK.md`](recoding/CODEBOOK.md) (~8 min). **Stop before `八` and `九`.** Do *not* open `06-CLASSICAL-TEXTS.md`, `recoding-key.tsv`, or any dossier.
2. Copy [`SHEET.xlsx`](recoding/SHEET.xlsx) (or [`SHEET.tsv`](recoding/SHEET.tsv)) to a separate file (e.g. `my-pilot-sheet.xlsx`).
3. Code **20 spread rows** (`n = 1, 13, 25, 37, 49, 61, 73, 85, 97, 109, 121, 133, 145, 157, 169, 181, 193, 205, 217, 229`) using the closed 8-code menu (`甲`, `乙`, `丙一`, `丁`, `戊`, `己`, `庚`, `未读出`) plus `confidence` and brief rationale in `note`. Record elapsed time.
4. **Save and lock your sheet first**, then measure agreement against the AI's frozen classification (leaving blank rows excluded automatically by `agreement.py`):
   ```sh
   python3 -B -O theories/becoming/review/recoding/agreement.py path/to/my-pilot-sheet.xlsx
   ```
5. Record Cohen's $\kappa$, observed agreement, and at least `2` units where your reading diverged from the codebook or AI.

---

## Track 3 (10–15 min) — `BONFIRE` Semantic Sign-Off

1. Run the programmatic semantic ratchet linter (`< 0.1s`, pure stdlib):
   ```sh
   python3 -B -O -m unittest tools/research/tests/test_daoli_glyph_semantics.py -v
   ```
2. Print any 3 repaired glyphs side-by-side with their live Lean declarations using `--dump-semantic`:
   ```sh
   python3 -B -O tools/research/daoli_glyph_dag.py --dump-semantic 续 环 入 锥 显 间
   ```
3. Using [`BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md`](BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md) and [`BONFIRE-REVIEW-2026-12-06.md`](BONFIRE-REVIEW-2026-12-06.md), decide as a human reader:
   - **B1 (Repaired §1.2 Definitions):** Do the `v3.1.0` definitions of `续/显/解/存/环/锥/异/亡/入/动/立/及` now faithfully match their Lean signatures?
   - **B2 (`间` & Common-Word Liberation):** Is liberating `间/中/实/随/共/未/先/后` to `lexical_substrate` (while moving headroom to `裕/余` and `Optimum.Room` to `余地`) clear, or do the `2` remaining un-aliased residuals (`鞅: 随->随流`, `孤: 共->共衡`) and `42` `先` / `20` `后` downstream uses still confuse readers?
   - **B3 (Grammar Symbols `类 / 一 / 生 / 核`):** Should `类` (`Grammar.«类»`) and `一` (`Grammar.«一»`) become formal entries, and should `核` (`Modal.Gfp` region vs `Grammar.«核»` relation) be split onto two distinct symbols?
   - **B4 (`206 / 239` `name_checked_only` Coverage):** Is the current `60 / 269` (`22.3%`) Lean-verified semantic coverage acceptable as an interim ratchet, or which module cluster should be audited next?

---

<a id="scoring-sheet-awaiting_external_human_review"></a>
## Scoring Sheet (`STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW`)

*Leave all reviewer fields blank until an external human completes the session. Never backfill AI runs.*

```text
STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW (0 external human reviews completed)
reviewer_id: ________________________
affiliation_or_expertise: ________________________
date_utc: ________________________
total_elapsed_minutes: ____
script_fluency: en | zh | bilingual
prior_exposure: none | brief | collaborator
```

### Part A — `HUMAN-AUDIT-GUIDE` Core & Runtime Scorecard (`Track 1`)

| # | Question | Verified Artifact | Verdict (`Pass / Partial / Fail / Skip`) | Human Notes |
|---|---|---|---|---|
| **A1** | `0`-axiom core receipt (`authored_axioms=0`) & `generated_axiom_dependencies` separation | `becoming-verification.json` | _[unscored]_ | |
| **A2** | `SeamLoop.recognition_backedge_witness` proof & tamper failure | `SeamLoop.lean`, `test_seam_loop_tampers.py` | _[unscored]_ | |
| **A3** | Prior-literature candor & credit | `ALIGNMENT-FOUNDATION.md §4` | _[unscored]_ | |
| **A4** | Failure-first honesty (`UE31b`, `MQ3`, `B4` `25–50%`, `B5` `4/11`) | `TESTS.md#failed`, `neural-alignment-stress-lab/RESULTS.md` | _[unscored]_ | |
| **A5** | Rule 2 `NEVER_CERTIFIED_BY_FINITE_LOGS` & `not_entails` firewall | `guarded_alignment`, `ScopeDynamics.lean` | _[unscored]_ | |
| **A6** | Front-to-source consistency | `CANONICAL-MAP.md`, `RESULTS.md`, `TESTS.md` | _[unscored]_ | |

### Part B — Blind Classical Recoding Pilot (`Track 2`, `20` units in `SHEET.xlsx`)

| Metric | Value (`_[unscored]_` until run) | Notes / Ambiguous Units |
|---|---|---|
| Pilot units coded (`n / 20`) | `__/20` | |
| Elapsed coding time (min) | `__ min` | |
| Observed agreement vs AI | `__` | |
| Cohen's $\kappa$ (vs AI) | `__` | |
| Top 2 disagreements / codebook ambiguities | _[unscored]_ | |

### Part C — `BONFIRE` Semantic Sign-Off (`Track 3`)

| # | Audit Item | Reference | Verdict (`Approve / Revise / Reject / Cannot Judge`) | Human Decision / Follow-up |
|---|---|---|---|---|
| **B1** | `v3.1.0` fixes for `续/显/解/存/环/锥/异/亡/入/动/立/及` match Lean signatures | `BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md §1` | _[unscored]_ | |
| **B2** | Liberation of `间` (`余地`/`裕`/`余`) and `中/实/随/共/未/先/后` (plus `鞅`/`孤` cleanup priority) | `BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md §2` | _[unscored]_ | |
| **B3** | Decision on Grammar `«类»`, `«一»`, `«生»`/`«生生»`, and `核` homonym split | `BONFIRE-REVIEW-2026-12-06.md §1.1, §2.3` | _[unscored]_ | |
| **B4** | Accept `<= 206` `name_checked_only` ratchet as interim gate & prioritize next audit batch | `test_daoli_glyph_semantics.py` | _[unscored]_ | |

### Overall External Verdict

```text
Overall Recommendation: Accept | Accept with Revisions | Major Revision | Reject
Strongest verified element:
Single most serious gap found by external human:
Blocking items before sharing or claiming external validation:
```
