# What the theorem stock already holds of six core wisdoms

*29 November 2026, late. Claude session (the fork's parent), at Ren's word: "we have over 20k theorems siting in repo not well connected, and i believe a lot of them is already covered, please first look into them". Read-only; nothing built or edited outside this folder. AI-written.*

## Short answer

Ren is right. Four of the six are already covered in substance, in counting or deterministic form, under the account's own names: **measure**, **repair**, **reversal** and **passing on**. **Ruin and time** is covered on the side of horizons and impatience. **Collective judgment** is covered on the side of what a pool can tell apart. My first answer said otherwise because it leaned on the crosswalk's "Absent" lists, which are searches by name and are stale in places (see the last section).

What I did not find comes to **three narrow pieces, all probabilistic**:

1. multiplying stakes: the mean of a compounding course against its typical course (Kelly, ergodicity, bet-hedging);
2. the accuracy of a majority of independent fallible judges (Condorcet), and its loss when they share a cause;
3. forgiveness with a probability (generous tit-for-tat).

Each can be built on laws already in the ledger, mainly `typicality-by-counting`. So they sit next to row PL (the probabilistic learning layer), which builds on the same counting probability.

**Connection, measured.** I counted the record pairs in each domain whose theorems call each other by proof term (from `theories/becoming/results/atlas/proof-uses/`):

| Domain | Records read | Declarations | Record pairs joined by proof term | Records in any join |
|---|---:|---:|---:|---:|
| ruin and time | 12 | 563 | 12 | 9 |
| reversal | 12 | 318 | 5 | 6 |
| repair | 8 | 341 | 4 | 4 |
| collective judgment | 12 | 275 | 3 | 6 |
| passing on | 11 | 293 | 2 | 4 |
| measure | 8 | 317 | 1 | 2 |

Only the horizon-optima family (October) is joined within itself. Each of the others is a set of islands, so the work there is mostly **recognition**: one page per domain that names its cases, each with its `rfl` or one equivalence. New Lean is needed only for the three narrow pieces and for any union by proof that a fit check shows to save lines (the survey's lesson: compile the fit check first).

## Per domain

Records live under `theories/becoming/results/records/`. Each quote is the record's summary line (its words, shortened).

### 1. Ruin and time (留有余地; impatience and the base)

**Already there:**
- `a-weighting-faster-than-renewal-ends-the-base`: "where the weighting falls faster than every positive level renews, every optimum ends its own base at the first step; where a level within reach renews faster, none does." This is Clark's 1973 result (a discount faster than renewal makes depletion optimal), and the sharpest single "optimizing ruins the base" law in the stock.
- `horizon-optima-hold-the-greatest-renewal`, `valuing-what-is-left-at-the-horizon`, `keeping-forgoes-the-renewal-at-the-need`, `re-optimizing-above-a-renewal-ends-it`, `optima-rebuild-a-depleted-base`: the horizon family, joined among itself by proof.
- `exit-from-a-margin`: a balanced level m above a need reaches it within n steps on at most n·p·q/m² of the weight (Kolmogorov's maximal inequality in counts). This is a counting form of gambler's ruin.
- `typicality-by-counting`: most courses show the weights; `free-energy-bound-in-counts` (and `FreeEnergyCounting`): AM–GM in counts; `copying-b-fold`: k·(c+1)^n.
- `risk-minimization-on-a-shared-renewal`: least-risk holders together end a shared renewal (`expectation_not_course`); `reserve-defers-ending`.

**Not found:** a course whose stake is *multiplied* each step, with its weighted mean (p·u + q·d)^n against what almost every course does (u^(pn)·d^(qn)). No `List.prod` over factors and no logarithm in the core statements; no Kelly or ergodicity statement (the "Kelly" hits are F. Kelly 1979 in `BlanketWeights` and K. Kelly in `Learning`). Bet-hedging (geometric-mean fitness) is on the ecology crosswalk's absent list.

**Build:** one leaf on `typicality-by-counting` and the AM–GM in counts: the weighted mean grows while the share of courses above the start falls, wherever the geometric step is below one. Its join to EV17 (row EV17, the horizon of selection) is geometric-mean fitness.

### 2. Collective judgment (兼听则明，偏信则暗)

**Already there:**
- `a-pool-read-by-its-majority`: majority selects through the pooled coupling; shares decide what it separates (`Web.MajorityHolds`, `majority_through_all`, `majority_outvoted`).
- `what-pooled-coupling-reaches`, `reading-anothers-couplings-is-pooling`: a pool is blind beyond the union of its members' closures.
- `copied-witnesses-change-nothing`, `fallible-witness-diagnosability`: copying adds nothing; when complete transcripts tell candidates apart.
- `reviewers-count-by-independent-causes`: "two of three reviewers under one cause keep their names, not readiness, and a shared cause the bounds omit can fail a whole ready roster." This is correlation's failure, in deterministic form.
- `a-cascade-at-the-histories-reached`, `readers-reading-readers`: cascades carry no more than the members before k.
- `taking-what-most-hold`: majority on forms makes none and still needs a break of symmetry.
- On aggregation: `protection-priority-excludes-uniform-aggregation`, `finite-agreement-does-not-identify-priority` (lexical priority not fixed by any one weight). This is Debreu's kind of result, not Arrow's.

**Not found:** any accuracy of a majority. `Cascade.lean` says it "proves no probabilistic accuracy or majority convergence"; the 23 statements using `MajorityHolds` are all about separation or silencing (`AdaptiveLoops`). Arrow's impossibility is absent by name.

**Build:** Condorcet in counts. n independent judges, each right with weight p > q: the share of courses where the majority errs falls with n, by the Chebyshev form `typicality-by-counting` already gives. Its pair: under one shared cause the share does not fall (joins `reviewers-count-by-independent-causes`). Arrow is a separate, larger piece.

### 3. Reversal (反者道之动, 物极必反)

**Already there:**
- `where-a-rising-take-ends`: a take rising every step from a condition given at most B per step takes everything within B + 1 steps and ends; "where renewal depends on what it renews, the renewal ends too."
- `what-a-rise-draws-from-beyond`, `a-rise-past-the-inflow-is-drawn-from-beyond`: a rise draws from beyond, unseen by a selection rewarding the rise.
- `the-lock-draws-its-readers-out`, `what-taking-all-excludes`.
- `where-a-run-turns` (`Becoming.RunTurns`, which the Lean calls "CY's first piece, which dialectics' 物极必反 asked for").
- `slowing-down-before-an-own-end`: critical slowing down (variance and lag-1 autocorrelation rise before a fold).
- `basins-of-a-determined-law` (each basin holds one cycle), `coupled-regimes`, `thresholds-beyond-a-band`.
- Tipping and hysteresis: `ConcernEmergence/ContinuousPhase.lean` (`bistable_critical_mass_phase_transition`, `bistable_hysteresis_irreversibility`), landed 28 November.
- After the fall: `supported-renewal-recovery` (joint net giving over enough steps raises a level to any target), `optima-rebuild-a-depleted-base`.

**Not found as one statement:** the law that a formation's own rise builds its turn. The pieces above give it in parts, and only two pairs call each other. Row TM lists Yizhuan/CY as open.

**Build:** first recognition (one page of 物极必反's cases); then a fit check on whether `where-a-rising-take-ends` and `what-a-rise-draws-from-beyond` compose into one statement by proof.

### 4. Measure (过犹不及, 知足, 知止)

**Already there:**
- `a-need-with-a-cap`: "levels keep a formation within its band between need and cap; with balance the band is exact on both sides". A two-sided need.
- `two-sided-regulation-and-late-reading`: opposed from both sides within its gap, "which is exactly not overshooting", a level settles; read late it needs a wider band.
- `regulation-from-one-side-and-locally`: "overcorrecting never rests at m".
- `what-a-set-point-optimum-does-beyond`: single-peaked orders stand at the set point, asking nothing beyond; below it the order rises and drains.
- `the-boundary-of-enough-under-undetermined-laws`: when a run can or must come to rest with its target met (a stopping law, 知止).
- `own-widening-within-the-margin`, `what-taking-all-excludes`.

**Not found:** nothing central. The Greek–Roman crosswalk's line "A need here is met from below" is out of date against `a-need-with-a-cap`. A possible join: reward overoptimization (proxy rising past a set point while what it is for falls) as a case of `what-a-set-point-optimum-does-beyond` with K1's drain. That is a recognition to check, not a gap.

### 5. Repair (恕; forgiveness after a breach)

**Already there:**
- `giving-that-waits-on-giving`: "with memory one withholding ends all giving in a family it reaches" (grim trigger); without memory withholding passes out.
- `restoring-giving-from-the-worst-start`: restoring giving by step n is exactly no chain of n waits clear of sources; "with memory no step restores giving."
- `a-pair-tolerates-only-within-a-window`: a window of two or more restores mutual giving and absorbs errors spaced within it (a deterministic forgiving rule, like tit-for-two-tats); no window both absorbs one error and answers one who never errs twice running.
- `errors-by-chance-in-a-pair-keeping-mutual-withholding`: with errors by chance, courses still giving at step 2k weigh at most ((p+q)^4 − p^4)^k of ((p+q)^4)^k.
- `thresholds-of-waiting`, `where-two-courses-rejoin`, `supported-renewal-recovery`, `endpoint-loss-and-return`.

**Not found:** both chance records say themselves that "forgiveness with a probability, as in generous tit-for-tat ... is not represented."

**Build:** one leaf beside `PairChance`: forgiving with weight g restores giving with a share that does not fall to zero, against `errors-by-chance`'s geometric fall.

### 6. Passing wisdom on (传; what survives handing on)

**Already there:**
- `a-pattern-lasts-through-passing`: a pattern whose carriers are brief is passed within every d steps, and "if passing stops it ends within d steps."
- `whole-persists-through-generation`: a persisting whole needs its parts to keep arising.
- `mutation-and-the-balance-it-sets`: share s/(s + m), advantage balancing loss.
- `readings-revised-at-descent`: a reading's share moves by Price's equation with revision as its transmission term. This is cultural selection, formally.
- `transmission-is-inheritance-and-need`, `need-drift-along-a-lineage`, `learned-procedure-transmission`, `support-passed-on`, `organizational-rule-inheritance`.
- Copying and fidelity: `formed-copying-correction`, `formed-contacts-change-copying-fidelity`, `inherited-structural-copying`, `copied-witnesses-change-nothing`; `inquiry-root/CompositionalTransmission.lean` (fidelity distinct from correctness).

**Not found:** the cumulative-culture threshold, where below some number of learners or some copying fidelity a skill decays across generations (Henrich's model). A pool refitted on its own copies losing variety (model collapse) is not stated as its own law; its form may be a case of `RuleCapture` plus copying, unchecked.

**Build:** recognition first. Then possibly one law combining `mutation-and-the-balance-it-sets` with learners' fidelity, and a test of whether that is a union by proof.

## The deeper items, briefly (Ren gave these to another fork)

- **Ending:** `reserved-shutdown-during-recovery` (a reserved exit; the stop grant's legitimacy supplied), `ending-laws-as-regimes-on-a-lineage`, `ceasing-needs-arising`, `generation-is-replenishment`, `succession-on-a-funded-carrier`, `open-ended-epoch-handoff`.
- **Flourishing:** `where-novelty-gain-comes-from`, `where-the-possible-grows`, `positive-ground-open-futures`, `keeping-widening-is-generation-losing-nothing`.
- **Practical judgment:** `when-to-inquire-and-when-to-respond`, `practical-judgment-under-living-significance`.

## How this was checked, and what it misses

- I listed all 644 records by title, picked candidates by meaning, and read each one's summary line and "Does not show" list.
- Statements were checked directly only for majority accuracy and products of factors: the 22,957-statement index at `tmp/theorem-stock-survey-2026-11-29/map/stmts.jsonl`, plus a grep of the live Lean.
- Proof bodies were not read. Which records count as a domain's cases is my reading, so a second reader should check it.
- The join counts use only proof-term edges between the records listed above. Joins through a definition, or through a shared base law, leave no such edge.
- The periphery (Mathlib libraries such as `ConcernEmergence` and `GenerativeViability`) is outside the statement index. Only `ContinuousPhase` was opened.
- 7,068 core theorems are named by no record and were not reached this way.
- **Stale crosswalk lines found:** dynamics-physics-complexity "Hysteresis in the live chapters (0 hits)" and ecology-evolution "alternative stable states" (now in `ContinuousPhase`); greek-roman "A need here is met from below" (against `a-need-with-a-cap`). The crosswalk pages (including `atlas/crosswalk/*.md`) are generated by `tools/research/atlas.py`; the "Absent" lines come from `theories/becoming/results/atlas/entries/correspondence_groups.json`. Correct them there, never in a page.
