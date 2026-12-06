# Where everything is

[Home](README.md) · [中文](README.zh.md) · **Read** · [One page](theories/becoming/ONE-PAGE.md) · [The theory](theories/becoming/topics/THE-THEORY-OF-BECOMING.md) · [Chapters](theories/becoming/chapters/README.md) · [Uses](theories/becoming/topics/USES.md) · **Check** · [Tests](TESTS.md) · [Results](RESULTS.md) · [Proofs](MAP.md#check-the-proofs-yourself) · [Open questions](OPEN-QUESTIONS.md) · [Reviewers](theories/becoming/review/README.md) · **See** · [Atlas](theories/becoming/results/atlas/ATLAS.md) · [Graph](theories/becoming/results/THEORY-GRAPH.md) · [Connections](theories/becoming/results/atlas/CROSSWALK.md) · [How it grew](theories/LINEAGE.md) · [Glossary](GLOSSARY.md) · [Where everything is](MAP.md)

Use this guide to find a result, check its proof or follow a question through the history of the project. It extends the map of 17 October 2026. The [September map](_process/history/2026-09-consolidation/MAP.md) preserves the original reading of the fifteen folders and the 2 October discussion of “why and meaning.”

## What this is

This repository maps **道理 / wisdom**. It asks how things persist, what they draw on and when separate actions change what a whole system can sustain. The Theory of Becoming gives these questions a formal language. The [crosswalk](theories/becoming/results/atlas/CROSSWALK.md) compares the results with what particular sciences, philosophies and traditions say, including where their accounts differ.

Take a reward, a judge or a vote. Which changes in the world can change its choice? If it ranks an outcome higher whenever it improves what it sees without worsening anything it sees, every optimum leaves a hidden stock as low as the eligible outcomes permit, provided there is room for the trade. Whenever an eligible outcome leaves more of the hidden stock than another does, some eligible outcome matches or improves it on everything that counts and improves it on at least one thing. A second question arises when the rule itself is reset from the share it already favours. Under what conditions does that rule lock? Self-sealing capture (formerly *meta-attractor*) and instrumental convergence are proposed readings of these mechanisms. We [want to design](GOALS.md#generative-alignment) an alignment in which what sustains humans and AI keeps making a difference, early enough, to how they select together, and in which shaping how they select does not become what they select for.

The ethical question concerns who bears a loss that never reaches the decision-maker. Every evaluation is with respect to something that formed: there is no should beyond becoming and no good and evil set over it; right and wrong form within it, in people and AI; how what an evaluation answers to is built and what relations it opens and closes belong to the map, when it is legitimate for what it is for belongs there too and is open, and the represented dynamics alone fix no significance ([07 §1](theories/becoming/chapters/07-SIGNIFICANCE.md#with-respect-to)); and its ethics emerges from continuation, from a life going on through what sustains it. The ethics of 生生 asks what a course draws on, which futures it opens or closes and who bears the cost. The [argument](theories/becoming/chapters/07-SIGNIFICANCE.md#scope-and-order) distinguishes its premises from the dynamics. [T8](theories/becoming/chapters/07-SIGNIFICANCE.md#t8) states the way of seeing offered for life.

Each claim says how far it has been seen: a **theorem**, with where it is proved (for every relation; for every process; on the World model, its premises named; or with Mathlib, its axioms reported); a **conditional** result, its premises named; a **calibration**, where a theorem needs an omniscience principle; a **thesis**, an empirical claim with what would refute it; an **assessment**; a **reading**, labelled as an interpretation; or **open**. The core's source declarations have empty axiom reports, so each theorem holds constructively; that is not an absence of premises, and the real assumptions lie in the modelling, stated where a theorem depends on them. A limited survey of prior work finds each central result [near-definitional or a known result restated](theories/becoming/chapters/08-METHOD.md#known-results), here proved together in one Lean package; four results known in substance are [each claimed as one law across the fields that state them apart](theories/becoming/chapters/08-METHOD.md#what-the-unifications-claim), each theorem proved and its reach across fields conjectured (T3, T5) or read as a correspondence.

Where a result ranks courses, its theorem takes as hypotheses what it ranks under: the continuation condition (from every standpoint, for anything, its continuation into the future has significance), which fixes whose losses count and alone ranks nothing; self-concern, an order ranking above what it widens every widening that adds to its own continuation, read as what lies within its reach; C, a requirement on an order, which with every claim counted as living is the requirement that an order rank each course above every course it widens, widening being one course keeping all another keeps and letting more form; or another order it names, such as the direction's J1/J2, whose theorems compare moves by what their outcomes admit and do not use the condition ([07 §7](theories/becoming/chapters/07-SIGNIFICANCE.md#direction)). The hinge of the ethics is proved on models, on a finite listing, and is near-definitional: where relations of being affected close, a self-concerned order already ranks every widening above ([07 §4](theories/becoming/chapters/07-SIGNIFICANCE.md#scope-and-order)). That a life forms such an order is not shown: in the proofs it is a hypothesis, and how scope and order form is the work's open target ([08 §12](theories/becoming/chapters/08-METHOD.md#open-items-ranked), item 12).

The footnotes of [the opening essay](theories/becoming/topics/OPENING.md) say, sentence by sentence, which kind each claim in that essay is. Original words are kept verbatim with their source in [`sources/`](sources/README.md), byte for byte; corrections and readings of them live in the studies and chapters that cite them.

Anyone can read, use, fork and extend the map. The [commons statement](COMMONS.md) explains how the material can be shared, and the [contribution guide](_process/RESULT-WORKFLOW.md) shows how to record a finding.

## Where to start

The theory is written in four layers, each of which can be read through on its own; the same pages, with search, are on [the reader's site](https://yongxu.github.io/theories/):

1. [One page](theories/becoming/ONE-PAGE.md) ([中文](theories/becoming/ONE-PAGE.zh.md)): one case, the root, the whole at a glance, with how each part stands and what would show it wrong, then the ethics, emerging from continuation, and the way of seeing offered for life, the open question, the evidence and what is not yet done.
2. [The Theory of Becoming](theories/becoming/topics/THE-THEORY-OF-BECOMING.md) ([中文](theories/becoming/topics/THE-THEORY-OF-BECOMING.zh.md)): the overview, the whole argument in one account, with one case start to finish, each paragraph linking to the chapter that states it.
3. Eight chapters, in order: [the root](theories/becoming/chapters/01-ROOT.md) (continuation relative to a class), [the map](theories/becoming/chapters/02-MAP.md) (generation, keeping and degeneration), [knowing](theories/becoming/chapters/03-KNOWING.md), [life](theories/becoming/chapters/04-LIFE.md), [collectives](theories/becoming/chapters/05-COLLECTIVES.md), [the classical texts](theories/becoming/chapters/06-CLASSICAL-TEXTS.md) (in Chinese), [significance](theories/becoming/chapters/07-SIGNIFICANCE.md) (ethics and alignment) and [method](theories/becoming/chapters/08-METHOD.md). Each result is stated once, in its home section.
4. The evidence, not for reading through: [the theory graph](theories/becoming/results/THEORY-GRAPH.md) (the grammar's concepts, the results, the Lean modules, the corpus texts, the chapter sections that state results and the review dossiers, with the edges between them: a dependence, a citation or a registered reading, not an agreement in meaning), [the results](RESULTS.md) with their records, [the atlas of dynamics](theories/becoming/results/atlas/ATLAS.md) (the attractors, locks, drains, absorptions, cycles, closures and kept regions, each with the records that state it), [the crosswalk](theories/becoming/results/atlas/CROSSWALK.md) (interpretations comparing claims from the earlier folders and other fields with particular results), [open questions](OPEN-QUESTIONS.md), the Lean package, the studies.

For a single Lean-first fresh-read synthesis joining the `0`-axiom formal spine (`16`-module closed `L0-kernel` Relational Core), the [`130`-module Extended Domains](theories/becoming/topics/CANONICAL-MAP.md#pl-tier-b) (`114` Mathlib incl. `QuantumOperatorLayer` `#19`, `UniversalKernel` `#20`, `GenerativeViability` `#21`, `ScaleIrreducibility` `#22`, `OpenOntology` `#23`, `OperationalSpace` `#24` Operational Core, `ConstructiveSynthesis` `#25`, `OpenConcern` `#26`, `ProbabilityCore`, `ObservationalChannels`, `RealDynamics`, `PassThrough`, `OverlappingBoundaries`, `MultiLevelCodes`, `UmegakiDPI`, `QuantumMultiBody`, `OpenFrontier`, `SymbolicFlow`, `AffectiveAttractors`, `CognitiveAttractors`, [`InterconnectedBecoming`](theories/becoming/topics/INTERCONNECTED-BECOMING.md), [`SocietalAllostasis`](theories/becoming/topics/SOCIETAL-ALLOSTASIS.md), [`EvolutionaryWay`](papers/evolution-selecting-the-way-and-conscience/README.md), `ImmanentChain`, `DaoliL2`, `FrontierB`, `CompilerTarget`, `ComplexityBarriers`, `CompositionalDepth`, `InfoTheoryClosure`, `ProbabilityClosure`, `CryptoClosure`, `EndogenousDiscovery`, `TransitionEscape`, `CharacterPolymorphism`, [`HarmonyAesthetics`](papers/harmony-aesthetics-and-six-word-boundaries/README.md), [`NeuralCognitiveDynamics`](theories/becoming/topics/DL-NEUROSCIENCE-BRIDGE.zh.md), [`ScaleRenormalization`](theories/becoming/topics/SCALE-RENORMALIZATION.md), `KRWComposition`, [`QuantumShallowAdvantage`](theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.md), [`OverlapGapGluing`](theories/becoming/topics/OVERLAP-GAP-GLUING.md), [`AestheticCognitionMirror`](papers/aesthetic-mirror-frustration-and-cognitive-learning/README.md), `QuantumAC0Advantage`, [`PnPFrontierBridge`](theories/becoming/topics/PNP-FRONTIER-BRIDGE.md), [`PolyTimeOversight`](theories/becoming/topics/POLYTIME-OVERSIGHT.md), [`AlignmentFrontiers`](theories/becoming/topics/ALIGNMENT-FRONTIERS.md), `LivingCoexistence`, `FaultTolerantShallowQuantum`, `CausalFlowPhysics`, [`AlgebraicCancellation`](theories/becoming/topics/ALGEBRAIC-CANCELLATION.md), [`CausalSpaceProjection`](theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.md), [`InevitableLaws`](theories/becoming/topics/INEVITABLE-LAWS-AND-LOSS.md), [`MultiObserverNoGo`](theories/becoming/topics/MULTI-OBSERVER-NOGO.md), [`QuantumUniqueness`](theories/becoming/topics/QUANTUM-UNIQUENESS.md), [`QuantumOnticFoundations`](theories/becoming/topics/BEYOND-COPENHAGEN-FOUNDATIONS.md), `ComputationalArrow`, `RobustInternalModelStability`, `StatisticalLearningBounds`, `InfiniteDimOperational`, `CrossScaleUnification`, `AestheticMirrorDeepening`, `QuantumDeepFoundations`, `AestheticMirrorHA4`, `Tier1UnifiedSpine` + `14` non-Mathlib incl. `SeeingTheWay`, `HumanAICoLearning`, `ProjectionAudit`, [`BoundaryCalculus`](theories/becoming/topics/BOUNDARY-CALCULUS-AND-WORDS.md), `DaoliGrammar`, `DaoliUCIC`, `LightweightRuntimeTheory`, `CatClosure`, `ScopeOrderFormation`, `StructuralBasis`, `OpenCarrierEmergence`, and `StructuralRecurrence`), the `77` bound tests, checked situations, CPU boundary trials, and Common Ground / Normative Orientation boundaries (`TERMINOLOGY.md`), start with [the formal kernel](theories/becoming/KERNEL.md) ([中文](theories/becoming/KERNEL.zh.md)), [the canonical map](theories/becoming/topics/CANONICAL-MAP.md) ([中文](theories/becoming/topics/CANONICAL-MAP.zh.md)), [the alignment foundation](theories/becoming/ALIGNMENT-FOUNDATION.md) ([中文](theories/becoming/ALIGNMENT-FOUNDATION.zh.md)), and [the 1-hour human audit guide](theories/becoming/topics/HUMAN-AUDIT-GUIDE.md) ([中文](theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md)) alongside [the atlas of dynamics](theories/becoming/results/atlas/ATLAS.md), [guarded-alignment-runtime](experiments/guarded-alignment-runtime/README.md), [neural-alignment-stress-lab](experiments/neural-alignment-stress-lab/RESULTS.md), [generative-viability-lab](experiments/generative-viability-lab/RESULTS.md), [real-pipeline-audit](experiments/real-pipeline-audit/RESULTS.md), and [evidence-replay](experiments/evidence-replay/README.md). The earlier one-sheet map and role/tie ledger snapshot (frozen at 186 dynamics and 66 tests) is archived in [history](theories/becoming/history/results-map-2026-11-23/README.md) (see [the redirect note](theories/becoming/results/map/README.md)).

For a worked case on what an optimum can drain, follow [one argument, end to end](theories/becoming/topics/ONE-ARGUMENT.md), about thirty-two to forty-two minutes. Other entry points follow [the free-energy principle](theories/becoming/topics/FREE-ENERGY-PRINCIPLE.md), [a collective’s course](theories/becoming/topics/COLLECTIVE-DIRECTION.md), [the Map of Wisdom](theories/becoming/daoli/THE-MAP-OF-WISDOM.md), and [questions from the sciences](theories/becoming/review/SCIENCES.md). The [uses page](theories/becoming/topics/USES.md) gives applications and their limits by field. The [tests](TESTS.md) give the outcomes, starting with the failures.

Reviewers start with [the review packet](theories/becoming/review/README.md) ([中文](theories/becoming/review/README.zh.md)): a dossier for scholars of classical Chinese texts, one for scholars of Buddhist thought, one for logicians, one for philosophers on the ethics, one for researchers in AI alignment (with the [23–25 November addendum](theories/becoming/review/ALIGNMENT-ADDENDUM-2026-11.md)), one for scientists, and a blind re-coding of a sample of the corpus classification.

The question that motivated the project opens [the opening essay](theories/becoming/topics/OPENING.md) ([中文](theories/becoming/topics/OPENING.zh.md)). [The direction page](_process/DIRECTION.md), [Goals](GOALS.md), and the [directive register](_process/RESEARCH-DIRECTIVES.md) give scope and the directions behind it; the [2D terminology standard](TERMINOLOGY.md) fixes the 18-term canonical vocabulary and 2D coordinate skeleton (`Three Registers · Two Non-Entailments ⊭ · One Common Ground ⇄`), and the [glossary](GLOSSARY.md) gives each word of Becoming its one sense.

## How it got here

[How the account grew](theories/LINEAGE.md) ([中文](theories/LINEAGE.zh.md)) follows three threads from the writings of 2021 to the current map. Trace how the selection mechanism, the formal root and the ethics each changed, and read the source for each turning point. The page states its own reading times.

The ideas began in writing from 2021 on: the sixteen earlier theory folders below, with their originals in `sources/` but for the chat logs, memory exports and recorded conversations, with a conversation's transcript in `drafts/`, which the repository has not tracked since 19 October 2026. The repository's first commit is from 6 September 2026, and it holds more than 6,000 commits by 7 November 2026; the formal theory has been built since October 2026. The history is part of the work, and nothing is deleted:

- **Commits.** `git log` shows each step. Where an instruction governed a step, the commit message quotes it.
- **`history/` folders.** Only the latest version of a document stays live. What it replaces moves byte for byte to a sibling `history/` folder, recorded in a manifest under [`_process/architecture/`](_process/architecture/), so earlier versions stay readable and linked.
- **Studies and records.** [`_process/research/`](_process/research/README.md) records each step of the work, failed candidates and counterexamples included; each result's record in `theories/becoming/results/records/` names its premises, evidence and boundary.
- **The work board.** [`_process/BECOMING-WORKBOARD.md`](_process/BECOMING-WORKBOARD.md) shows what each session has claimed and the order in which work lands.

Personal and third-party material (private chats, memories and conversations with friends) is not tracked from 19 October 2026.

## Check the proofs yourself

The Lean package `Becoming` is in [`experiments/integrated-correction/general-framework/generative-basis/lean/becoming/`](experiments/integrated-correction/general-framework/generative-basis/lean/becoming/README.md). Its core imports nothing outside itself, and every source declaration of the core has an empty axiom report: no `propext`, `Quot.sound` or `Classical.choice` (the only generated constants that depend on an axiom are constructor injectivity lemmas, on `propext`, which no source declaration uses). The core check needs Lean and Python 3 (standard library only), not Mathlib.

1. Install [elan](https://github.com/leanprover/elan), then the unified toolchain: `elan toolchain install leanprover/lean4:v4.30.0-rc2`.
2. From the repository root, with no cache and the receipt written outside the repository:

   ```bash
   BECOMING_FRESH=1 BECOMING_OUT=/tmp/becoming-run python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py
   ```

3. `"status": "passed"` on the last line means that, on your machine, every module compiled, the core's purity held and every audited declaration's axiom report was as recorded.

A fresh run compiles more than a thousand Lean steps and takes a while; `BECOMING_JOBS` sets how many run at once. Without `BECOMING_OUT` the checker writes its receipt into the repository.

To check the `0`-axiom core + Extended Domains (`lean-architecture.json` + `periphery-manifest.json`, all unified on Lean `4.30.0-rc2` via `experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml` and `lake-manifest.json`, with local package cache seeded from `periphery-mathlib-pin/`):

```bash
make lean-check            # pure core + ring (check_becoming.py)
make lean-check-periphery  # all 128 verified Extended Domain modules (1 L0-universal + 52 L1-L3-constructive + 18 L2-continuous + 20 L3-operator + 35 bridges-domain + 2 bridges-legacy; check_periphery.py --all)
make lean-check-all        # both core and Extended Domains
make lean-check-stale      # read-only staleness audit of Extended Domain records
make lean-lake-kernel      # idiomatic Lake build of the closed 16-module L0-kernel
```

[Verify it yourself](experiments/integrated-correction/general-framework/generative-basis/lean/becoming/README.md#自行验证--verify-it-yourself) gives the details, and what a passing run does not show (whether the premises hold, whether the readings fit, whether the representation fits the world).

## Top-level layout

| Path | What it holds |
|---|---|
| `theories/becoming/` | The current theory: core entrypoints (`ONE-PAGE`, `KERNEL`, `ALIGNMENT-FOUNDATION`, plus [`THEWAY.md`](THEWAY.md) at root), `topics/` (overview, opening, domain & frontier essays), `daoli/` (Common Ground wisdom & bilingual specs), eight chapters (`chapters/`), `review/`, `results/` (`records/`, `wisdom/`, `data/`, `atlas/`), `history/` |
| `theories/<folder>/` | The earlier theory folders (below, and [their index](theories/README.md)), not live; what each claimed and what became of it is in [the crosswalk](theories/becoming/results/atlas/CROSSWALK.md) |
| `experiments/` | Executable research; the Lean package Becoming is under `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/` |
| `_process/` | Studies (`research/`), the work board, directives, workflow, architecture receipts, `history/` |
| `sources/` | Imported originals and directive records, byte-preserved |
| `drafts/` | Papers and long drafts by date |
| `worldbuilding/` | The constructive half: worlds, atlas, causal engine |
| `tools/research/` | Rendering, checking, moves, evidence store |
| `tools/publishing/` | PDF builders for the exports in `output/`, and the builder of the reader's site, from the allow-list `site.pages` in `_process/research-config.json` |
| `output/` | Exported PDFs and images |

[REPOSITORY-LAYOUT](_process/REPOSITORY-LAYOUT.md) gives the rules for where new material goes.

## The earlier theory folders

The live account does not gather them whole. What each claimed in its own terms, and whether the account states it, takes it up and says otherwise, or does not state it, is in [the crosswalk](theories/becoming/results/atlas/CROSSWALK.md), claim by claim, with the twelve domains of thought read the same way; [the index of the folders](theories/README.md) counts what became of each, and [the connection map](theories/becoming/results/atlas/map.html) draws it (interactive: open it on [the reader's site](https://yongxu.github.io/theories/connections.html), or from a clone of the repository, since GitHub shows only its source; [its picture](theories/becoming/results/atlas/CROSSWALK.md) heads the crosswalk).

| Folder | In one line |
|---|---|
| [alignment-selection-on-cognition](theories/alignment-selection-on-cognition/README.md) | Selection on axes where winning buys capacity to win remakes the minds it scores |
| [architecture-for-a-living-earth](theories/architecture-for-a-living-earth/README.md) | Working exploration of building and settlement for a living Earth (opened 2026-09-13) |
| [context-as-existence-runtimes](theories/context-as-existence-runtimes/README.md) | "llm is operator, context is existence": the context runtimes and ember |
| [drives-narrative-attractors-and-mind](theories/drives-narrative-attractors-and-mind/README.md) | A mind is what an environment makes of ancient drive systems |
| [evolving-community-swarms](theories/evolving-community-swarms/README.md) | Exploratory design for communities that evolve (opened 2026-09-05) |
| [human-solutions-museum](theories/human-solutions-museum/README.md) | Civilization as an accumulated stock of methods that turn problems into mechanisms |
| [jian-and-wenyan-as-formal-language](theories/jian-and-wenyan-as-formal-language/README.md) | 简 and 文言 as a formal language for theory |
| [keep-the-possibility-space-open](theories/keep-the-possibility-space-open/README.md) | 保持可能性空间打开: that the generating go on |
| [memories-and-working-style](theories/memories-and-working-style/README.md) | The person making the claims, and the salvage yard |
| [meta-attractor](theories/meta-attractor/README.md) | The meta-attractor of winning and common organization |
| [relational-self-and-datong](theories/relational-self-and-datong/README.md) | The self as what a knot of relations is doing; 大同 |
| [selfishness-spiral-and-narrative-value-frames](theories/selfishness-spiral-and-narrative-value-frames/README.md) | Actors act from narrative-value frames, and the spiral they select |
| [spirit-space-token-and-yi-substrate](theories/spirit-space-token-and-yi-substrate/README.md) | Spirits, tokens and spaces; the Yi substrate |
| [the-fork-and-cooperative-infrastructure](theories/the-fork-and-cooperative-infrastructure/README.md) | Cooperative infrastructure (the two-outcome "fork" framing was later rejected) |
| [wamotopia-and-the-wamo-protocol](theories/wamotopia-and-the-wamo-protocol/README.md) | Technology amplifies the operating logic it runs under; the Wamo Protocol |
| [zhishan-intelligence-must-be-good](theories/zhishan-intelligence-must-be-good/README.md) | 智善: competition that selects survivors hands winners the rule |

The [theory map](theories/becoming/history/THEORY-MAP-2026-10-08.md) gives the longer branch-by-branch reading of these folders (a dated reading catalogue).
