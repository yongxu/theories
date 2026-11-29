# Row WD: six core wisdoms onto the map — the shared brief

Every agent in this round reads this file first, then its own lane file. It is the only context you get.

## What we are doing

The repository maps 道理 / wisdom: the structural invariants of how things persist or drain what sustains them, where bounded selections go blind, why self-reinforcing races lock, when turning arrives too late, and how open systems compose. We prove them in Lean 4 so that humans and AI share one checkable ground. Read `AGENTS.md` (the seven rules) before anything else; rules 1, 4 and 6 bind this round most. Rule 1: get the Lean right, so that statements say what we mean, join across layers, and show either a constructive principle or a sharp obstruction. Rule 4: say each thing once. Prefer a proof that makes an old result a case of a new one, and the page that points over the page that repeats.

On 29 November 2026 Ren asked which core wisdoms the map has not explored. A session answered with six domains, below. He said: "for all that you mentioned, yes, claim them, use astra ultra to spawn parallel agent teams to fully add them to our map". In a sibling session he also said: "we have over 20k theorems siting in repo not well connected, and i believe a lot of them is already covered, please first look into them". Take both seriously. **First find what the stock already proves; build only the missing law or the join.** If a domain turns out to be covered, say so plainly and propose the join or the telling instead of new Lean. "Withdraw" and "already covered" are good answers when they are true.

## The six domains (the session's answer, to be checked, not trusted)

1. **Ruin and time.** 留有余地: never stake what you cannot lose; bet-hedging. Under multiplied stakes, a policy that maximizes expected wealth is ruined on almost every course while the mean still grows, because a vanishing few courses carry the average. The policy that maximizes growth per step (the geometric mean, Kelly) survives. On the map: reserves, survival floors, the barrier bound (`ConstructiveSynthesis.DiscreteMetastability`), AM–GM in counts (`Becoming.FreeEnergyCounting`), counting probability (`Becoming.Typicality`, `TypicalRuns`, `ConditionalWeights`). Not found: Kelly or ergodicity (the "Kelly" hits are F. Kelly 1979 on reversibility and K. Kelly on induction). Bet-hedging is on the ecology crosswalk's absent list.
2. **When many minds are wiser than one, and when not.** 兼听则明，偏信则暗. Condorcet's jury theorem says independent judges each better than chance give a majority that is almost surely right. It collapses when the judges are correlated. Arrow's theorem says no rule turns plural rankings into one while meeting a few mild conditions. On the map: `Becoming.Cascade` (copying adds no distinction; its header says it "proves no probabilistic accuracy or majority convergence"), `WitnessRefinementRuns.copied_witnesses_same`, complementary witnesses as a design principle, and the kernel's crossed-context anti-ranking (`Becoming.Kernel.Enriched.total_refutes_crossed_relations`, `monotone_scalar_collapse`, `monotone_aggregator_clone_dominates`). Arrow is absent by name.
3. **Reversal: 反者道之动, 物极必反, 否极泰来.** Pieces stand. `Becoming.RunTurns` says where a run turns, and its account calls it "CY's first piece". `ConcernEmergence.ContinuousPhase` has tipping and hysteresis (`bistable_hysteresis_irreversibility`). Success eroding its own conditions appears in separate forms (`RuleCapture`, `LockedReserve`). Not found: the law joining them, that a formation's own success, through what it draws on and stops reading, builds its turn, and that the turn also opens (release, then renewal). The economics crosswalk says "the cycle is not carried". Also wanted: the asymmetry of falling and rising, 由俭入奢易，由奢入俭难, and why prevention beats cure (不治已病治未病).
4. **Measure: 过犹不及, 知足, 知止.** The viability cone has two walls on resolution (too coarse, too fine), not on intake. The Greek–Roman crosswalk records that "a need here is met from below": no law has too much of a thing as what ends a formation, and there is no stopping law. For AI this is reward overoptimization: past a point, pushing the proxy higher lowers the thing it was for. Check `Becoming.BandRest`, `RegimeMargin`, the optimum laws of chapter 05 and the K1 optimization drain.
5. **Repair after a breach.** 恕; forgiveness. Under noise, unforgiving reciprocity falls into mutual defection, and forgiving with some probability restores cooperation (Molander 1985; Nowak and Sigmund 1992). On the map: `Becoming.PairChance` (`burst_absorbs`, `absorbed_share`; its account says "forgiveness with a probability is not represented"), APS self-generation in `ConstructiveSynthesis`, revocable handoffs, and correction or repair of a formation. The relational half is missing: returning to cooperation after a defection, under noise.
6. **Passing wisdom on.** Cumulative culture has a threshold: below some population size or copying fidelity, skill decays (Henrich 2004). Training on one's own outputs loses diversity that cannot return without outside entry. This is model collapse, the lock acting on culture. On the map: `Becoming.Copying`, `Generative.CompositionalTransmission` (fidelity is distinct from correctness), `RuleCapture`, chapter 04's drift in counting form, and D65's "a share of none stays none". Cultural evolution is on the ecology crosswalk's absent list.

## Neighbouring rows: do not reprove what they hold

Read their rows on `_process/BECOMING-WORKBOARD.md`. Cite them, or propose a join to their owner; do not reprove.
- **PL** (probabilistic learning: `Becoming.SurvivingDraws`, `UnseenOnAverage`, `FreeMass`, `SeekingOffSupport`, `VotedElimination`, and the Mathlib lib `ProbabilisticLearning`). Its worktree is `.claude/worktrees/probabilistic-learning-20261129`. It touches WD2 and WD6.
- **EV17** (`Becoming.SelectionHorizon`: what selection favours depends on the horizon and the system one is in). It touches WD1, since geometric-mean fitness is a horizon result, and WD6.
- **SY** (symmetry ladder on branch `claude/symmetry-ladder-20261129`: `RecurrentCore`, `ReturnInReadings`, `LocksAndSpread`). It touches WD3.
- **KJ/RA** (kernel folds; `RuleCapture` gains `turn_locked_above` on their joint branch). **LG** (legitimacy of an evaluation). **CE** (`ConcernEmergence`).
- **WT** (another fork reads whole traditions and may append passages to `tmp/wisdom-domains-2026-11-29/FROM-WT.md`).

## Where to look before saying anything is absent

- The chapters `theories/becoming/chapters/0*.md` (each result has a home section, anchor `r-<record id>`), and the records `theories/becoming/results/records/*.md`.
- The crosswalk group files `theories/becoming/results/atlas/crosswalk/*.md`, with their "Absent" lists. They are generated from `theories/becoming/results/atlas/`; never edit a generated page.
- The listing of places: `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dj-a-line-on-a-stock/places-2026-11-21/`.
- The theorem-stock survey `tmp/theorem-stock-survey-2026-11-29/MAP.md` (73 law families) and `_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY.json`.
- What each proof calls: `theories/becoming/results/atlas/proof-uses/*.jsonl` ("by proof term"; uses through a definition leave no edge).
- The live Lean: `experiments/integrated-correction/general-framework/generative-basis/lean/`. The core is `becoming/Becoming/*.lean`: 0 axioms, `Init` only, natural numbers and lists, no `Classical`, no `funext` where it would add an axiom. The Mathlib periphery holds the folders beside it (`constructive-synthesis`, `concern-emergence`, `operational-space` …). Its account is the header of `becoming/Becoming.lean`, about 5,000 lines of module summaries; grep it first.
- Sweep before saying absent. Say "not found in what was read", and name what you read.

## Craft

- **By proof or by recognition.** A union is by proof when an old proof body goes and becomes a call of the new law; give the lines. It is by recognition when it is one notion under two names (an `rfl` or one iff), and nothing is saved. Say which, every time.
- **Generalize below, not beside** (board rule 9). A law that generalizes an existing one lands below it and proves it. A new module is a leaf only with a stated reason.
- **Core first.** Prefer a 0-axiom `Init`-only statement in counts, with courses weighed by `p`, `q` as in `Typicality`, so that a share is a count over a count. Use the Mathlib periphery only where reals, limits or measure are truly needed, and say why.
- **Every guarantee comes with its wall.** State the Lean counterexample that shows each premise is needed, built at a concrete configuration.
- **What would count against it.** Before building, write the test that could fail: a premise the law might need beyond those stated, or a configuration that would break the telling. Keep it if it fails.
- A sentence about a proof says what is proved and its premises. Any other sentence says how far it has been seen (tested, argued, a reading).

## Machine and safety rules (binding)

- This Mac has 12 cores shared by many sessions, and load averages of 30–80 are normal. Run only focused compiles of your own modules. Never run the full suite, `make gate`, `gate.py run`, `lake build` of a whole package, or `research.py render`.
- Every Lean run goes through the shared queue: `bash /Users/ren/theories/tmp/round-a-1129/leanq.sh <command>`. It admits 3 runs machine-wide. If it reports `ON HOLD`, wait and run the same command again; never work around the hold.
- Core module scratch build: `cd experiments/integrated-correction/general-framework/generative-basis/lean/becoming && BECOMING_JOBS=1 bash /Users/ren/theories/tmp/round-a-1129/leanq.sh python3 -B scratch_build.py <overlay-dir> Becoming.Foo`. It prints `unclean` and `with_axioms`, which must be `{}`.
- Mathlib-side file: `cd experiments/integrated-correction/general-framework/generative-basis/lean && bash /Users/ren/theories/tmp/round-a-1129/leanq.sh lake env lean <file>`. Mathlib-side packages refuse `private`.
- **Write only inside your lane folder** `tmp/wisdom-domains-2026-11-29/<lane>/`. Put a module at its package path inside the overlay (`<lane>/overlay/Becoming/Foo.lean`). Never edit a tracked file. Never run git commands that change state (no commit, checkout, stash, reset, clean, branch, merge). Never push or send anything outside this machine.
- Do not fan out your own subagents.
