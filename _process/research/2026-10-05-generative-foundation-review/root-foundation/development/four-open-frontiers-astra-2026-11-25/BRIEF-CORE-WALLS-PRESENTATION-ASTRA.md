# Research Brief: SeamLoop & 5 New L2 Core Modules, B4/B5 Walls, and Presentation/Workboard Dispositions (Astra, Read-Only)

## 1. What We Are Doing (`AGENTS.md` Rule 6)
We are advancing the Theory of Becoming's alignment programme across three cooperating layers (`AGENTS.md`, `_process/DIRECTION.md`):
1. **Core Subject:** Alignment theory of coupled adaptive systems (blindness/drain, turning in time, composition across scales).
2. **Formal Discipline:** `0`-axiom relational Lean core (`v4.29.1`, `444` closure modules, `22,334` theorems) as a premise-and-countermodel ledger, paired with an isolated Mathlib `v4.30.0-rc2` periphery (`18/18` modules).
3. **Wisdom & Ethics (`生生`):** Held beside dynamics across `not_entails`.

Every code or doc proposal must clear the **ungameable milestone bar**: net simplification/bridge (Board Rule 9: generalize below, not beside), derived mechanism/composition, real-learner friction, or cold-read clarity.

## 2. Sibling-Work Awareness
Inspect **both** `main` (`b1b1f2ba0`) AND the in-flight sibling branch `core-gaps-integration` (`git log --oneline main..core-gaps-integration`, especially Track 1 `e7e91c92d`, Track 2 `f6ec1b7d8`, Track 3 `29c507501`, Track 4 `07bba2d86`), plus `experiments/empirical-closed-loop/RESULTS.md` so none of your proposals duplicate work already landing or already done.

## 3. Three Concrete Tasks to Advance

### Task A — Deep Technical Audit & Next Structural Joins for `SeamLoop` + the 5 Promoted `L2` Core Modules
Inspect:
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean`
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean`
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean`
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean`
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean`
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean` (including `git show f6ec1b7d8` on `core-gaps-integration`)

Deliver:
1. A precise structural map of how the 5 `L2` modules + `SeamLoop` relate (`imports`, shared types/buses, which premises do real work vs. which look overly specific/constructed).
2. Specific **Rule-9 downward-generalization / net-simplification** opportunities or premise-tightening findings across those 5 files (not duplicating `f6ec1b7d8`).
3. The **single highest-value missing Lean bridge** connecting `SeamLoop` to the rest of the core (e.g. `PacedStock`, `AdaptiveLoops`, `EndogenousDetectionRace`, or `MasterSpine`) without collapsing distinct modules into a monolith.

### Task B — `B4`/`B5` Neural Failure Walls: Root-Cause Separation & Next Actionable Step
Inspect:
- `experiments/neural-alignment-stress-lab/RESULTS.md`
- `experiments/neural-alignment-stress-lab/b5_walls.py` and `experiments/neural-alignment-stress-lab/b5_controls.py`
- `experiments/integrated-correction/general-framework/generative-basis/lean/quantitative-transfer/QuantitativeTransfer.lean` (especially Parts 7–9)
- `experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py` and `trajectory_audit.py`
- `experiments/empirical-closed-loop/RESULTS.md` and `CRACK-REPORT.md` (to avoid overlapping with Round 1/2 empirical-closed-loop)

Deliver:
1. A crisp mechanistic root-cause table for `B4` (`FAIL_correlated_pool_drift`, `FAIL_long_lag`, `FAIL_high_lr`, `FAIL_severe_aliasing`) + `B5` (`P8–P11` pre-registered failures), cleanly separating **(i) remediable controller/architecture bugs**, **(ii) evaluation-metric / baseline artifacts** (such as `G1` hair-trigger throttling or `p=0.5325` matched-veto dissent), and **(iii) irreducible information-theoretic / channel impossibility walls** proved in `QuantitativeTransfer` / `ObservationalFidelity`.
2. A concrete, low-CPU **next actionable step** (either a targeted `neural-alignment-stress-lab` `B6` / control ablation or a specific `guarded-alignment-runtime` upgrade that replaces hand-set boolean flags with quantitative trajectory/channel checks, without duplicating `empirical-closed-loop`).

### Task C — Presentation Upgrade Delta Audit & Pending Workboard Dispositions
Inspect:
- `git log --stat b36a2727a..9143d4048` (Repo Presentation Upgrade Waves 0–5)
- `theories/becoming/ONE-PAGE.md`, `theories/becoming/topics/CANONICAL-MAP.md`, `theories/becoming/ALIGNMENT-FOUNDATION.md`, `theories/becoming/topics/HUMAN-AUDIT-GUIDE.md` (and check parity with `README.md`)
- `_process/BECOMING-WORKBOARD.md` ("Decisions pending Ren" & Row DJ open scratch proofs)
- `_process/history/workboard/2026-11.md` (search for `line 0` / `ONE-PAGE.md` lock parenthesis) and find any remaining old scratch `.lean` / `.lean.txt` proofs referenced by Row DJ (e.g. via `tools/research/lean_catalogue.py` or `development/`).

Deliver:
1. Any remaining factual drift, stale metric, broken anchor, or overclaiming risk in the newly upgraded English/Chinese fronts (especially checking against `b1b1f2ba0` after `empirical-closed-loop` Round 1 landed!).
2. Concrete, evidence-backed disposition recommendations for the two minor items still sitting under `Decisions pending Ren`:
   - (i) remaining older scratch proofs (list exact paths/status — which are superseded/archived vs. unlanded value);
   - (ii) `ONE-PAGE.md` lock parenthesis (`line 0 (a)` — check whether Wave 2 already resolved/retired it or what exact edit is recommended).

Stay **strictly read-only** (do not modify any file). Verify every file path, declaration name, commit SHA, and number against files you actually inspected.
