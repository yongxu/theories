# Using the Lean proofs

This page is for someone who wants to call the proofs: solve a small case, depend on them from another project, or find a theorem for a problem they have. For the theory itself, start with [the formal README](../formal/README.md) or [the mathematical guide](KERNEL.md).

**There is no release yet.** Nothing here is published to a package registry, no version is promised to stay compatible, and the `0.1.0` in the package files is a placeholder. Git tags such as `v1.0` mark internal milestones. If you depend on this code, pin an exact commit and expect names to change between commits. Nobody's permission is needed to use what we wrote: it is under [CC0 1.0](../LICENSE), and [the commons](COMMONS.md) says why. Mathlib and [other people's material](THIRD-PARTY.md) keep their own terms.

[What each package gives you](#packages) · [Without Lean](#surfaces) · [Try the editable example](notes/REASON-IN-USE.zh.md#try) · [One import](#one-import) · [From another Lake project](#from-another-project) · [Which guarantee do you need?](#guarantees) · [A worked example](#projected-report)

<a id="packages"></a>
## What each package gives you

There are two Lean packages, built from the same source files. Use one or the other in a project, not both.

| Package | Folder | What it provides | Mathlib | Axioms |
|---|---|---|---|---|
| `daoCoreIsolated` | `formal/core-isolated` | `Dao.Core.*`, `Dao.Learning.Discrete.*`, and the `Theory`, `Governance`, `Runtime` and `Evidence` parts of `Dao.Alignment` | not needed | none |
| `dao` | `formal` | all of the above, plus `Dao.Analysis.*`, the rest of `Dao.Learning` and `Dao.Alignment` (`Quantitative`, `Bridges`) | needed, pinned in [the package file](../formal/lakefile.toml) | none in the parts above; at most Lean's three usual ones elsewhere |

Start with `daoCoreIsolated`. You need `dao` only for a theorem marked `3-ax` in [the table below](#guarantees), or for the [worked example](#projected-report) at the end. Modules under `Dao.Alignment.Quarantined` are kept as a record of claims that did not hold; do not build on them.

<a id="surfaces"></a>
## What you can use without Lean

All of these run from a checkout. None is installable as a package.

| Surface | How to start | What it does | Where it stands |
|---|---|---|---|
| Mirror, command line | `python3 -B -O -m mirror --help` from the repository root | Checks a claim or a proposed action against a stated rule. It also works small decision tables: you list the cases, what can be seen in each and the right answer, and it says whether any rule using only what is seen can be right in all of them (`mirror reading`) | Works offline with Python 3.11 or later and nothing else. Its answers are only as good as the facts you supply. The checks on claims and actions are still being tightened, so read [its limits](../mirror/README.md) before letting it decide anything |
| Mirror, MCP server | `python3 -B -O -m mirror mcp` from the repository root | The same readings, offered to an AI client over standard input and output | Experimental. Tool names and arguments may change; ask the server for its current list |
| Mirror, local HTTP | `python3 -B -O -m mirror serve` | A page and a small JSON interface at `http://127.0.0.1:8765` | Experimental, for one person on one machine. It has no login, so do not expose it to a network |
| Wen engine, WebAssembly | build `daoli-wen-native-wasm` ([command](../wen/README.md#build-workbench)), copy it into `wen/web/dist/`, run `node --no-maglev wen/web/serve_local.mjs` and open `http://127.0.0.1:8787/workbench.html` | Compiles `.gwen` text, compares two texts, and answers questions about the checked result | Used by the [workbench](../wen/web/README.md). The module is not in the repository, so you must build it. Its [operation numbers](../wen/crates/daoli-wen-native-wasm/src/lib.rs) are not a stable interface |
| Python wrapper for the Seed engine | [`wen/bridge/seed_bridge.py`](../wen/bridge/seed_bridge.py) | Calls the older Seed engine from Python | Kept working for old tests. It needs Node 23 or later and a built Seed module |
| Python wrapper for the first-generation modules | `import wen.bridge` ([calls](../wen/README.md#legacy-python)) | Checks an old certificate and prints its Lean source; with more modules built, the older compiler and auditors | Kept for replaying old results. Do not start new work on it |

<a id="one-import"></a>
## Try one import

Can a parent with a stroller get in? The west door is open and the ramp is clear. Then the parent points out a high sill. Both signals still say yes. Can any sign using only those signals answer correctly in both situations?

Save this block as `DoorReader.lean` outside the checkout. From the repository root, run `./formal/lakew build Dao.Core.Kernel.FiniteReading` and then `./formal/lakew env lean /path/to/DoorReader.lean`.

```lean
import Dao.Core.Kernel.FiniteReading

open Dao.Core.Kernel.FiniteReading (solve)
abbrev Signals := Bool × Bool  -- west door open, ramp available
abbrev Case := Signals × Bool  -- signals, can enter with a stroller

def ask (rows : List Case) (now : Signals) : (Case × Case) ⊕ Option Bool :=
  match solve rows Prod.fst Prod.snd with
  | .rule read _ _ => .inr (read now)
  | .split a b _ _ _ => .inl (a.val, b.val)

def clear : Case := ((true, true), true)
def blocked : Case := ((true, true), false)
def known := [clear, ((false, true), false), ((true, false), false)]

#guard ask known (true, true) == .inr (some true)
#guard ask known (false, true) == .inr (some false)
#guard ask known (false, false) == .inr none
#guard ask (blocked :: known) (true, true) == .inl (clear, blocked)
```

The first three checks use one lookup table. The third gets no answer because that combination never appeared. The fourth adds the high sill case. The old lookup still answers yes. Now the two listed cases rule out **every** lookup using only these signals.

[`solve`](../formal/Dao/Core/Kernel/FiniteReading.lean) also returns the proof fields elided by `_` above. Both witnesses belong to the supplied list. A reader is correct on every listed row and abstains on unseen records. The [Wen consumer](../wen/proofs/ReadingFromWen.lean) turns the conflict into a proof that even a proposition-valued reader would fail. Try changing one signal of `blocked` to make the last check fail.

### When several actions could work

Two print rooms each have two slots. Where should the one extra slot go? At loads `(3, 2)` and `(2, 3)`, even the sum **and** the peak agree, but the extra slot must go to opposite rooms. On the [five rows in this example](../formal/Dao/Test/ResponseClient.lean), knowing the northern count alone suffices. Try adding `(3, 3)`. Now even the whole record cannot make five slots enough.

Import [`Dao.Core.Kernel.FiniteResponse`](../formal/Dao/Core/Kernel/FiniteResponse.lean) for this problem. The calls below share the first four arguments, `states menu ok see`. `states` lists the rows, `menu` the actions, `ok s a` says that action `a` is acceptable in row `s`, and `see s` is what the chooser reads there. An *obstruction* is a short list of rows that together rule out every action on the menu, and `SplitsAll` says that `see` separates two rows in every obstruction. Supply decidable acceptability and equality of readings.

If acceptability uses list membership, `by decide` can introduce `propext` and `Quot.sound` through the default instance. In a zero-axiom section, use `attribute [local instance high] Dao.Core.Kernel.FiniteResponse.decideMember` as in the [ticket example](../formal/Dao/Test/ResponseClient.lean). This search inherits the dependencies of your equality test. It leaves instance selection elsewhere unchanged.

| What you need | Entry point | What the caller receives |
|---|---|---|
| Decide at one reading | `ask states menu ok see z` | `pick` with membership and a guarantee for every matching row, `blocked` with a checkable obstruction, or `unseen` |
| Test a proposed signal on all rows | `solve states menu ok see` | A blocked report or a reusable partial reader with a proof of `CorrectAt` for every input |
| Already proved `SplitsAll` | `rule states menu ok see proof z` | The answer at `z` and its proof, without checking unrelated reports |
| Find out what could fix a failure | [`diagnose states menu ok see`](../formal/Dao/Core/Kernel/ResponseDiagnosis.lean) | Import `Dao.Core.Kernel.ResponseDiagnosis`. Get a rule, a row rejecting every action, or an inclusion-minimal conflict and evidence that each row has an action |

Use `reply.obstruction?` to carry the failing rows to another proposed signal. Keep the table, menu and acceptance test fixed. A replacement signal must separate at least one pair in **each** obstruction across the whole table. An extra message that keeps the original reading need only split the remaining conflicts. A blocked menu can omit a useful action.

On failure, `diagnose` checks the entire table for an impossible row before recommending a change of information. Each row retained by `Obstruction.shrink` rules out an action acceptable to all the other retained rows. Another conflict may be shorter. Use `supplementIff` to test all remaining conflicts. For a yes/no question, `yesNoIff` reduces the test to pairs.

Who knows enough to send the message? With access to a whole row, `repairableIff` bounds the number of messages by the menu length when every row is feasible. With partial access, use [`oneReplyIff`](notes/ONE-REPLY.zh.md#one-reply). Fix how the receiver acts on a message and a local reading, then run `solve` with messages as the menu and the sender's own observation as `see`. [`twoMessagesFail`](../formal/Dao/Test/ResponseClient.lean) shows why a yes/no decision can require three messages.

For decisions with a deadline, pass `TimelyOK ok probe` as the acceptance test. On rows with one fixed old reading, use `probe.probeOut` as the signal. Across different old readings, use `fun s => (read s, probe.probeOut s)` if the decision maker retains both. Otherwise a constant extra message could erase an already useful distinction. The test checks delay and cost. You still need permission to make the observation. See [the three-door example](../formal/Dao/Test/ResponseClient.lean) and [the timing criterion](../formal/Dao/Alignment/Theory/TimelyObservation.lean).

<a id="from-another-project"></a>
## From another Lake project

Choose [`Dao.Core.Kernel`](../formal/Dao/Core/Kernel.lean) for the basic constructions, [`Dao.Core.Spine`](../formal/Dao/Core/Spine.lean) to include dissipation, structure and communication, or [`Dao.Core`](../formal/Dao/Core.lean) for the complete rank including models and language semantics. The [architecture check](../formal/scripts/check_architecture.py) checks both smaller import closures against [the layer policy](../formal/layers.toml). Importing [`Dao.Core.Kernel.OneOperator`](../formal/Dao/Core/Kernel/OneOperator.lean) or [`Dao.Core.Kernel.Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) directly avoids `Dao.Core.Meta` (`Lean`) and full `Init` (keeping only 15 `Init` modules via `Init.Data.List.Basic`). The `Dao.Core.Kernel` and `Dao.Core.Spine` barrels still load Lean via the attribute provider `Dao.Core.Meta` (through `Openness` and other tagged modules); its axiom exception covers only that file.

Copy [`formal/lean-toolchain`](../formal/lean-toolchain) into your project: the version must match exactly. Then choose one of these.

**From a local checkout**, with your project beside `theories`:

```toml
[[require]]
name = "daoCoreIsolated"
path = "../theories/formal/core-isolated"
```

**From git, pinned to a commit.** Put the address you clone this repository from in `git`, and any commit already pushed there in `rev`. The commit shown below (`207f1d9935`) is the one checked on 24 December 2026 for the `FiniteReading` and `ResponseDiagnosis` example above; newer modules listed on this page (`Link`, `Differences`, and the four restored `Dao.Core.Structure` modules `StandardSoundness`, `ReserveDuration`, `RecordedFeeding`, and `OpenInterfaceContracts`) require a later commit (such as `ba3773430a` or current `main`).

```toml
[[require]]
name = "daoCoreIsolated"
git = "https://…/theories.git"
subDir = "formal/core-isolated"
rev = "207f1d993588e2c80e9b42629c1f3866372d791f"
```

Run `lake build`. Lake warns about a missing manifest in the package; that is harmless, because the package has no dependencies of its own. We checked this recipe on 24 December 2026 with a project that imports `FiniteReading` and `ResponseDiagnosis` and contains the door example above. It fetched from a local copy of `formal/` at that commit, not over the network.

**With Mathlib**, for the `3-ax` theorems, change the name to `dao` and the folder to `formal` (pinning a later commit when you need modules added after `207f1d9935`):

```toml
[[require]]
name = "dao"
git = "https://…/theories.git"
subDir = "formal"
rev = "207f1d993588e2c80e9b42629c1f3866372d791f"
```

Before building, run `lake exe cache get` to download Mathlib's compiled files; without it Lake compiles Mathlib from source. If your project requires Mathlib itself, use the same `rev` as [our package file](../formal/lakefile.toml). We have not tried this third recipe from an outside project.

The [reading client](../formal/Dao/Test/ReadingClient.lean) and [action client](../formal/Dao/Test/ResponseClient.lean) exercise the import paths, proof types and behavior we intend to preserve. The [booking client](../formal/Dao/Test/BookingClient.lean) shows how to use the same solver when some action entries are unknown. Its `inspect` function is an example, outside the stable API.

If readings are fixed and each blank can be filled independently, solve first with every blank denied. Success gives a rule for every completion. If that fails, try granting all blanks. Failure even then rules out every completion. Otherwise the two tables disagree, and the example identifies one entry to check before solving again. When a **reading** is missing, both ways to fill it can fail even though the resolved rows are consistent. See `unknownReading`.

With the matching Lean toolchain installed, run the clients without Mathlib from the repository root.

```bash
(cd formal/core-isolated && lake --offline test)
```

For the new finite action API, clients may rely on the guarantees above. Search order, tie-breaking and which valid obstruction is returned may change.

<a id="guarantees"></a>
## Which guarantee do you need?

Import the module you use directly. [`Segments`](../formal/Dao/Core/Communication/Segments.lean) contains the general handoff theory under the original `Completion` namespace. [`Completion`](../formal/Dao/Core/Communication/Completion.lean) also loads the pool example. [`Carrier`](../formal/Dao/Core/Structure/Carrier.lean) keeps the old `WenSemantics.SituationOperator` names. For other language operators, import [`SituationOperator`](../formal/Dao/Core/WenSemantics/SituationOperator.lean) explicitly. If you rely on [`MacroUnit`](../formal/Dao/Core/Structure/MacroUnit.lean) or [`AttentionAndCompression`](../formal/Dao/Core/Extensions/AttentionAndCompression.lean), import that module too.

[`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) now defines `streamPrefix T x` without importing the deadline model. For `tracePrefix x T`, import [`Dao.Core.Dissipation.Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) directly. Both expressions reduce to the same list. If you use [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean), import that module directly as well.

Find your problem in the table. To search by theme instead, use the [appendix of the guide](KERNEL.md#appendix-pillars). In the third column, `0-ax` means no axioms, and `3-ax` means at most `propext`, `Classical.choice` and `Quot.sound`, through Mathlib.

| Theme | Symbol & Module | Axiom tier | What the theorem gives you |
|---|---|---|---|
| **Exact projection** | [`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean) | `0-ax` | For every start `s` and finite action list, the reachable readings equal the endpoints reachable from `q s` under that list iff every step projects and every displayed step lifts from each representative. |
| **Reading a live unit** | [`Triple.bodyLargest` and `outerExactIff`](../formal/Dao/Core/Kernel/Unit.lean) · [pool](../formal/Dao/Core/Models/LosableUnit.lean) | `0-ax` | The body is the largest region inside the live guard closed under steps and equal readings. For a readable guard the outer live kernel recovers it exactly iff every underlying state at an accepted reading can take some step. |
| **Extending an interface** | [`extensionIff`](../formal/Dao/Core/Kernel/Continuation.lean) | `0-ax` | Agreement after all finite continuations survives an extension iff every old equivalent pair agrees on each new question and stays equivalent under each new operation. |
| **Texts and readers** | [`alikeIffReplaceable`, `agreeIff`, `settledByParts`](../formal/Dao/Core/Kernel/Expression.lean) · [`tracesToRoots`, `sharedVocabulary`](../formal/Dao/Core/Structure/Vocabulary.lean) | `0-ax` | Two texts give the same answers from every situation and after every later text iff each can replace the other in every longer text. If following the definitions always comes to an end, every word has a spelling in roots, and readers who keep the definitions and agree on the roots agree on every text. Texts are read one sign after another. |
| **How signs are shared** | [`shareableIffInUse`, `separableIff`, `talkCarriesTexts`, `evenSplitStays`](../formal/Dao/Core/Communication/SharedSigns.lean) | `0-ax` | Talk spreads only signs in use. It can part two meanings iff someone's sign for the one differs from someone's sign for the other. It can bring a finite group to where each follows every text of every other, for hearers who can take their own signs for what they mean by them. A one-outcome rule that favours no party and no sign never settles an even split when the renaming changes every sign, for example when there are only two. |
| **What a listener gets wrong** | [`threeParts`, `cannotTellApart`](../formal/Dao/Analysis/Decision/ListenerLoss.lean) · [`misreadingBecomesBelief`, `shortRulesCostLittle`](../formal/Dao/Analysis/Decision/LearningCost.lean) · [`believableIff`](../formal/Dao/Analysis/Decision/BelievableWords.lean) | `3-ax` | Average surprise is exactly what was undecided, plus what the message left out, plus what was misread. The record of messages and outcomes does not separate the first two. If the speaker's fixed rule is in the listener's finite family, there are starting weights, set from the spellings alone, under which a listener who re-weighs by Bayes misreads at most `k log (2R)` in all, on average, for a spelling `k` roots long over `R` roots. In Crawford and Sobel's game with a uniform amount and words that stand for intervals, `N` words can be believed iff `g N(N-1) < d`, for `d > 0`, `g ≥ 0`, `N ≥ 1`. |
| **Blindness split** | [`agreeRefutesClosedCert`](../formal/Dao/Core/Kernel/Observation.lean) | `0-ax` | Any indistinguishable pair `x ∼ y` with `P x ∧ ¬ P y` refutes soundness-plus-completeness for every `∼`-closed certificate. |
| **Finite Boolean reading** | [`solve` and `extendIff`](../formal/Dao/Core/Kernel/FiniteReading.lean) | `0-ax` | Return two listed cases with equal readings and opposite answers, or a correct lookup that abstains on unseen readings. If a correct reader fails on one added case and all prior cases remain, another reader can work exactly when the added reading is new. |
| **Dialogue and deadlines** | [`replaySpec`](../formal/Dao/Alignment/Theory/DialogueAndAttention.lean) · [`scheduleIff`](../formal/Dao/Alignment/Theory/DialogueAndAttention.lean) · [`checkIff`](../formal/Dao/Alignment/Theory/DialogueAndAttention.lean) | `0-ax` | For a consistent prior, a given question tree and service before each question, decide whether one rule for the remaining slots meets all listed duties on every possible transcript. See the [four-slot example](notes/MIND-COMPLETENESS.zh.md#time). |
| **Learning and relearning** | [`capacity`, `fourWithoutAddress`](../formal/Dao/Alignment/Theory/SwitchCapacity.lean) | `0-ax` | In a noise-free model with two trays, where every cell runs the same local rule, learns by the fixed script 010 and can change its visible output only when it was used in a failure (its private state may change every round), four states per cell are necessary and sufficient to keep some way back after a wiring reversal. This is not a general result about learning. See [assumptions and counterexamples](papers/learning-to-change/paper-zh.md#capacity). |
| **Mutual knowledge and representation** | [`depthIffRadius`](../formal/Dao/Alignment/Theory/InquiryReading.lean) · [`regroupIff`](../formal/Dao/Alignment/Theory/ResponseAndService.lean) | `0-ax` | Find when a finite depth suffices for every fact. Separately, with two reports, determine when a returning participant can be included by regrouping. |
| **Reciprocal response** | [`unstableIff`](../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean) | `3-ax` | Classify eventual constancy for bounded responses with positive thresholds and gains when both parties update once per round in any order. |
| **Vote handoff** | [`sameAfterMail` and `reauthorizeIff`](../formal/Dao/Alignment/Governance/VoteHandoff.lean) | `0-ax` | For one fixed session and runtime snapshot, the tally and prior vote status of every future sender suffice for identical final release and reauthorization queries after the same ballots. Authentication is external. |
| **Generational handoff** | [`harmonyTraceForShifts` and `harmonyArtifactHidesRevision`](../formal/Dao/Alignment/Theory/GenerationalHandoff.lean) · [`uniformIff`](../formal/Dao/Alignment/Theory/OnlineHandoff.lean) | `0-ax` | From a recoverable state under `FollowableHarmony`, each bounded finite schedule has a recovering trace. When each request waits for the last response to finish, the given fixed response works uniformly iff `slack ≤ gain × n` for its `n` operations. The public report can hide whether revision is due. |
| **Replacement** | [`recoversIff`, `binaryIff`, `restartFromMessage`](../formal/Dao/Alignment/Theory/HandoffReading.lean) | `0-ax` | Under `FollowableHarmony`, with uninterrupted recovery in the same generation, keep a fixed message from the prior public report alongside the full current report. For decidable message equality, a single plan per reading works across reachable histories iff the fixed gap is one action and every handoff changes the message. One bit suffices, uniquely up to relabeling on reachable reports. |
| **One operator** | [`oneOperator`, `bodyIffNoChoice`, `canKeepIff`](../formal/Dao/Core/Kernel/OneOperator.lean) | `0-ax` | `ViabilityKernel`, `KnowsAlways`, `JointKernel` and `Triple.body` are each the largest part of a guard closed under a relation. `CanKeep` is the largest region where the reading is always enough to choose safely; with all actions merged into one it is the body. |
| **Looking back** | [`originOfEnds`, `lateOrRound`](../formal/Dao/Core/Kernel/Link.lean) · [`comesFrom`, `settledBy`, `cutIff`, `mustBeInTime`](../formal/Dao/Core/Communication/Differences.lean) | `0-ax` | For a fact that never holds at a place without arising there or holding at something read from: where looking back comes to an end, find where it arose; where only finitely many kinds of place are met, find that it arose fewer links back than there are kinds, or that a way back meets one kind twice. For two histories: trace a difference back to the beginning, or to a place your drawing leaves unexplained. If what is shown next is settled by the drawing and the acts: find which starting places and acts settle a later reading, say what a cut in the drawing keeps out, and, when no one course of acts serves both cases and what serves in the one can be done in the other, rule out acting in time where the ways are missing. That the ways are there does not show that it can be done. |
| **Finite logs (`验 ⊭`)** | [`splitPassesBad` and `exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean) | `0-ax` | A sound prefix alarm misses a bad twin when safety splits. For safety stable under double negation, an exact prefix predicate exists iff there is no split among the admitted trajectories. |
| **Values (`独 ⊭`)** | [`ParamIndep.notEntailsDep`](../formal/Dao/Core/Kernel/Boundaries.lean) | `0-ax` | If a law holds and is invariant under a change of values, a target that fails at the same dynamics under other values cannot follow from the law. |
| **Gluing local views** | [`twistHolonomyRefutesGlobalSection`](../formal/Dao/Core/Structure/HorizonAtlas.lean) | `0-ax` | A loop without a fixed point rules out a global section. |
| **Several units as one** | [`webMacroKernel`](../formal/Dao/Core/Structure/MacroUnit.lean) · [`macroScaleUnitKernelIff`](../formal/Dao/Core/Structure/RecursiveUnit.lean) | `0-ax` | Tells when the shared reading alone settles where the whole lasts, whichever offered moves are taken. You must supply three things: states with one reading offer the same moves, with the same next reading and the same standing above the floor; each offered move draws no more than the pool supplies; and local moves fit together, so that above the floor the whole always has a step. The last means that whether a part admits a move depends only on what that part covers, that agreeing local moves combine into one allowed move, and that above the floor there are always such moves. The second theorem also asks the ledgers of the two scales to agree. See [the limits](KERNEL.md#ch6-larger-units). |
| **Reserves & dormancy** | [`Web.Carries.lastsWithin`, `Web.lateReturnFindsNone`, `Web.lpoOfEnding`](../formal/Dao/Core/Structure/ReserveDuration.lean) | `0-ax` | An unsupported formation with decidable activity and a carried reserve bounded by `k` is active at most `k` times over any later stretch. With `Decays` (drops even while dormant) and an explicit finality premise, later return of support finds it inactive forever (`chainEnds` extends this along an `Embodied` dependence chain). Without `Decays`, asserting a finite quiet-after step for every never-supported carried formation implies `LPO`. |
| **Recorded feeding & escalating draw** | [`lastingCompositionPluralLoop`, `loopInTimeWithinCapacity`, `liveAsOneIffCrossings`, `halfStands`](../formal/Dao/Core/Structure/RecordedFeeding.lean) | `0-ax` | Over recorded balanced stretches on `Web`/`Flow`: feeding-closed positive individual consumption beyond starting stock without self-return reaches every member from an internal loop between distinct formations; for an inhabited list (`f ∈ members`) with positive individual draw at every step and consumed stocks capped at `cap` over a stretch of length `N ≥ members.length * (cap + 1)`, a strictly time-ordered loop closes within `members.length * (cap + 1)` steps (attained by `Rotation`). An inhabited feeding-closed roster of parts depending across lives as one iff every inhabited proper side receives an in-window feeding from outside. Under global balance with no replenishment and strictly super-cumulative draws, more than half the starting stock stands before each draw (`halfStands`, which neither assumes nor proves depletion). |
| **Open interface contracts & live swap** | [`closeContractKernel`, `replaceContractViable`, `rewriteStepViable`, `widenInterfaceHealsBlindness`](../formal/Dao/Core/Structure/OpenInterfaceContracts.lean) | `0-ax` | Closing an `OpenComponent` with an `InterfaceContract` onto a monotone coupled substrate yields `ViabilityKernel`, preserved by horizontal composition (`composeCloseInterchange`), heterogeneous `ContractRefines` replacement (`replaceContractViable`, sufficient only, no tolerance preservation), and at most one admissible mid-run swap (`rewriteStepViable`, without proving an eligible target state exists). `ViabilityKernel` is safety without progress, so narrowing `tol` to deadlock still satisfies it; `widenInterfaceHealsBlindness` changes draw permissions alongside observation and does not isolate observation widening alone. |
| **Gated change & re-revisable standards** | [`ReRevisableBy.notOfSilenced`, `ReRevisableBy.repairsInTime`, `selfEndorsementCannotAuthorizeOfReads`](../formal/Dao/Core/Structure/StandardSoundness.lean) | `0-ax` | In a step-closed region where no enabled move is allowed, a recoverable failing state refutes `ReRevisableBy` (needing `KeptByAt`, `silencedNeedsOnly`; `reRevisableNeverSettles` shows repairability need not settle). On `courseProcess`, re-revisable repair exists iff started before `NoReturnAt`. View-bound self-endorsement cannot authorize a target failing at a same-view formation (`selfEndorsementSoundWitness` shows it can still be exact when the target reads the standard itself); legitimacy stays external. |
| **Open unfolding** | [`gapUnsaid` and `openLocusNotSilentUpgrade`](../formal/Dao/Core/Kernel/Openness.lean) | `0-ax` | With the same index set for questions and inputs, a fixed-point-free change of answer yields a diagonal gap. A sound rule must separate an open case from its unsafe twin before allowing it. |
| **Two-path records** | [`countDuality`](../formal/Dao/Analysis/Quantum/PathDuality.lean) · [`best` and `phaseEcho`](../formal/Dao/Analysis/Quantum/ContactControl.lean) · [`ludersGap`](../formal/Dao/Analysis/Quantum/RecordedOutcome.lean) | `3-ax` | Bound every binary path test, compare detector preparations under a rotation budget, and separate an unread output from a conditional one. See the [assumptions and counterexamples](notes/QUANTUM-AND-RECONTACT.zh.md#lean). |
| **Correlated preparation** | [`nCopyBound`](../formal/Dao/Analysis/Probability/PreparationOverlap.lean) · [`sharp` and `binarySharp`](../formal/Dao/Analysis/Probability/CorrelatedPreparation.lean) | `3-ax` | Bound the cost of deviating from a product. For one two-copy exclusion table, optimizing finite source laws and fixing the binary laws yield different minima at the same overlap. |
| **Base norm & total variation** | [`baseSeminormDpi`](../formal/Dao/Analysis/Geometry/BaseNorm.lean) · [`tvDistEqSimplexBaseDist`](../formal/Dao/Analysis/Probability/Divergences.lean) | `3-ax` | Positive unit-preserving maps contract the base seminorm. On finite simplexes total variation equals base distance. [Sequential testing](../formal/Dao/Analysis/Decision/SequentialDetection.lean) requires additional distributional and error hypotheses. |
| **Belief synthesis** | [`winningBeliefIffSafePolicy` and `winningBeliefJointKernelBridge`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean) | `3-ax` | Winning is equivalent to existence of a guard-preserving policy on observation histories. Its runs connect to the joint kernel. |
| **Sunset brake scope** | [`constitutionalBrakePreservation`](../formal/Dao/Alignment/Theory/CoAlignment.lean) · [`constitutionalBrakeBoundarySummary`](../formal/Dao/Alignment/Theory/BrakeReview.lean) | `0-ax` | After invocation with a positive threshold, release requires a tick and quorum revocation stays disabled. One example admits both release by a tick and a run that stays active forever. |
| **Voluntary release (`松开`)** | [`causalVoluntaryReleaseIff` and `threeClockCausalReleaseImpossibility`](../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) | `0-ax` | In a deterministic two-regime model where `.shifted` holds from `t = 0` and `.released` is absorbing, under `0 < floor ≤ initReserve`, `0 < holdDrain`, and `0 < prematureDrain`, a causal policy preserves `floor` in both regimes iff `detectLag * holdDrain + shiftCost ≤ initReserve - floor`. Premature-release drain in `.unshifted` is assumed in `stepState`, not derived. |
| **WASM and runtime safety** | [`verifiedVerdictWasm_zero_imports` and `verifiedVerdictWasm_refines_evalVerdict`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) · [`runtimePassRefinesKernelViability`](../formal/Dao/Alignment/Runtime/AuditGuard.lean) | `0-ax` | The emitted bytes have no import section. Lean’s `execModule` agrees with `evalVerdict` under the stated request, memory and fuel bounds. Host engines are outside this proof. To infer `AuditSafe` throughout a process, prove `stepVerdict (obs s) = .allow` initially and preserve it at every step. |

For the [information and communication results](notes/INFORMATION-AND-TIME.zh.md#integration), start with [Coding](../formal/Dao/Analysis/Probability/Coding.lean) for joint laws and the chain rule. [Recovery](../formal/Dao/Analysis/Probability/Recovery.lean) measures what survives a fixed channel. [InformationGap](../formal/Dao/Analysis/Decision/InformationGap.lean) relates zero loss to downstream decisions and exact summaries. [FutureEvidence](../formal/Dao/Analysis/Decision/FutureEvidence.lean) lets the first decision change the next experiment. Its `sameDelivery` theorem explains why only observing the recipient may not identify where the loss occurred. These are finite models with explicit support conditions.

To trace a program verdict back to Lean, start with [Mirror](../mirror/README.md) and the [WASM module](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean). To look up an older proof or retraction, use [history](../history/README.md) and `python3 -B -O history/query.py --red-cards`.

Some theorems carry `@[refines X]`, which says that their proof uses `X`. [The audit](../formal/Dao/Test/Audit.lean) follows declaration bodies for `@[refines]`, including constructors and private helpers. This checks syntactic use after reducing local lets and direct lambda applications. A signature alone does not count. Logical necessity needs a separate argument. A deferred `@[analogous_to]` names a comparison outside the import closure. The [full audit](../formal/Dao/Test/Axioms.lean) checks that it resolves.

<a id="projected-report"></a>
## A worked example: one report beside a partial view

On the unit disk, estimate `3x + 4y` knowing only `x`. The points `(0, 1)` and `(0, −1)` already force worst-case error at least `4`. Returning `3x` attains it. In [`ProjectedReport`](../formal/Dao/Alignment/Quantitative/ProjectedReport.lean), the reader independently sees an orthogonal projection `Px` and one register after any finite sequence of unreported writes and copies allowed by the model. How much does the register help?

- **Fixed records.** `fixedIff` bounds disagreement between indistinguishable cases. For linear records with a common coefficient on the shielded sources of a cut, `fixedLinearIff` gives the error left after using the register.
- **Labels.** For linear initial records, a tag identifies the original source up to a label. If the projection already determines the target, `taggedExactIff` needs no cut. Otherwise exact recovery requires a cut with calibrated shielded sources, and those sharing a label must have equal coefficients. In `twoConventions`, try merging the labels for `v` and `−v` when `Pv ≠ v`. All threshold questions can be recovered exactly iff the labels differ.
- **Choosing the records.** For a nonnegative tolerance, `designIff` allows zero error with a cut. Without one, the best possible error is `‖v − Pv‖₂`. [`recoverAfterProjectionIffCut`](../formal/Dao/Alignment/Bridges/Mechanistic.lean) supplies a sufficient condition for the requested tolerance to be below that bound.

Which paths exist in practice, and whose error matters? See the [empirical record](../empirical/TESTS.md) and [our commitments](../THEWAY.md).
