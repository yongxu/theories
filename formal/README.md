# Dao in Lean

Can a parent with a stroller get in? The west door is open and the ramp is clear. Then the parent points out a high sill. Both signals still say yes. Can any sign using only those signals answer correctly in both situations?

[Try the editable example](../docs/design/REASON-IN-USE.zh.md#try) · [10-chapter mathematical guide](../docs/KERNEL.md) ([中文](../docs/KERNEL.zh.md)) · [Generated module index](INDEX.md) · [Alignment claims](../docs/LOOP.md) · [Empirical record](../empirical/TESTS.md)

## 1. Try one import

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

[`solve`](Dao/Core/Kernel/FiniteReading.lean) also returns the proof fields elided by `_` above. Both witnesses belong to the supplied list. A reader is correct on every listed row and abstains on unseen records. The [Wen consumer](../wen/proofs/ReadingFromWen.lean) turns the conflict into a proof that even a proposition-valued reader would fail. Try changing one signal of `blocked` to make the last check fail.

### When several actions could work

Two print rooms each have two slots. Where should the one extra slot go? At loads `(3, 2)` and `(2, 3)`, even the sum **and** the peak agree, but the extra slot must go to opposite rooms. On the [five rows in this example](Dao/Test/ResponseClient.lean), knowing the northern count alone suffices. Try adding `(3, 3)`. Now even the whole record cannot make five slots enough.

Import [`Dao.Core.Kernel.FiniteResponse`](Dao/Core/Kernel/FiniteResponse.lean) for this problem. The calls below share the first four arguments, `states menu ok see`. Supply decidable acceptability and equality of readings.

If acceptability uses list membership, `by decide` can introduce `propext` and `Quot.sound` through the default instance. In a zero-axiom section, use `attribute [local instance high] Dao.Core.Kernel.FiniteResponse.decideMember` as in the [ticket example](Dao/Test/ResponseClient.lean). This search inherits the dependencies of your equality test. It leaves instance selection elsewhere unchanged.

| What you need | Entry point | What the caller receives |
|---|---|---|
| Decide at one reading | `ask states menu ok see z` | `pick` with membership and a guarantee for every matching row, `blocked` with a checkable obstruction, or `unseen` |
| Test a proposed signal on all rows | `solve states menu ok see` | A blocked report or a reusable partial reader with a proof of `CorrectAt` for every input |
| Already proved `SplitsAll` | `rule states menu ok see proof z` | The answer at `z` and its proof, without checking unrelated reports |
| Find out what could fix a failure | [`diagnose states menu ok see`](Dao/Core/Kernel/ResponseDiagnosis.lean) | Import `Dao.Core.Kernel.ResponseDiagnosis`. Get a rule, a row rejecting every action, or an inclusion-minimal conflict and evidence that each row has an action |

Use `reply.obstruction?` to carry the failing rows to another proposed signal. Keep the table, menu and acceptance test fixed. A replacement signal must separate at least one pair in **each** obstruction across the whole table. An extra message that keeps the original reading need only split the remaining conflicts. A blocked menu can omit a useful action.

On failure, `diagnose` checks the entire table for an impossible row before recommending a change of information. Each row retained by `Obstruction.shrink` rules out an action acceptable to all the other retained rows. Another conflict may be shorter. Use `supplementIff` to test all remaining conflicts. For a yes/no question, `yesNoIff` reduces the test to pairs.

Who knows enough to send the message? With access to a whole row, `repairableIff` bounds the number of messages by the menu length when every row is feasible. With partial access, use [`oneReplyIff`](../docs/design/ONE-REPLY.zh.md#one-reply). Fix how the receiver acts on a message and a local reading, then run `solve` with messages as the menu and the sender's own observation as `see`. [`twoMessagesFail`](Dao/Test/ResponseClient.lean) shows why a yes/no decision can require three messages.

For decisions with a deadline, pass `TimelyOK ok probe` as the acceptance test. On rows with one fixed old reading, use `probe.probeOut` as the signal. Across different old readings, use `fun s => (read s, probe.probeOut s)` if the decision maker retains both. Otherwise a constant extra message could erase an already useful distinction. The test checks delay and cost. You still need permission to make the observation. See [the three-door example](Dao/Test/ResponseClient.lean) and [the timing criterion](Dao/Alignment/Theory/TimelyObservation.lean).

### Using the SDK from another Lake project

Choose [`Dao.Core.Kernel`](Dao/Core/Kernel.lean) for the basic constructions, [`Dao.Core.Spine`](Dao/Core/Spine.lean) to include dissipation, structure and communication, or [`Dao.Core`](Dao/Core.lean) for the complete rank including models and language semantics. The [architecture check](scripts/check_architecture.py) checks both smaller import closures against [the layer policy](layers.toml). Both still load Lean via the attribute provider `Dao.Core.Meta`. Its axiom exception covers only that file.

Use [the same toolchain](lean-toolchain). In a project beside `theories`, add this dependency to `lakefile.toml` and import just the modules you use.

```toml
[[require]]
name = "daoCoreIsolated"
path = "../theories/formal/core-isolated"
```

The [reading client](Dao/Test/ReadingClient.lean) and [action client](Dao/Test/ResponseClient.lean) exercise the import paths, proof types and behavior we intend to preserve. The [booking client](Dao/Test/BookingClient.lean) shows how to use the same solver when some action entries are unknown. Its `inspect` function is an example, outside the stable API.

If readings are fixed and each blank can be filled independently, solve first with every blank denied. Success gives a rule for every completion. If that fails, try granting all blanks. Failure even then rules out every completion. Otherwise the two tables disagree, and the example identifies one entry to check before solving again. When a **reading** is missing, both ways to fill it can fail even though the resolved rows are consistent. See `unknownReading`.

With the matching Lean toolchain installed, run the clients without Mathlib from the repository root.

```bash
(cd formal/core-isolated && lake --offline test)
```

For the new finite action API, clients may rely on the guarantees above. Search order, tie-breaking and which valid obstruction is returned may change.

### Choose your path

| Rank | What you want to do | Where to start |
|---|---|---|
| 0 · [Core](Dao/Core.lean) | Describe a process, distinguish observations, preserve a guard | [Unfolding](Dao/Core/Kernel/Unfolding.lean) → [Observation](Dao/Core/Kernel/Observation.lean) → [Fixpoint](Dao/Core/Kernel/Fixpoint.lean) → [JointKernel](Dao/Core/Kernel/JointKernel.lean) → [Unit](Dao/Core/Kernel/Unit.lean) |
| 1 · [Analysis](Dao/Analysis.lean) | Quantify loss or find a policy under partial observation | [Divergences](Dao/Analysis/Probability/Divergences.lean) · [Belief synthesis](Dao/Analysis/Decision/BeliefSynthesis.lean) |
| 2 · [Learning](Dao/Learning.lean) | Ask how a distinction forms and where a representation fails | [Relational genesis](Dao/Learning/Discrete/RelationalGenesis.lean) · [Compression](Dao/Learning/Neural/CompressionAndGrokking.lean) |
| 3 · [Alignment](Dao/Alignment.lean) | Ask who can still act and what a successor must know | [Voting](Dao/Alignment/Governance/VoteHandoff.lean) · [Generational handoff](Dao/Alignment/Theory/GenerationalHandoff.lean) · [Runtime checks](Dao/Alignment/Runtime/AuditGuard.lean) |

[The index](INDEX.md) lists the modules, their axiom tiers, pinned evidence and declaration contracts. [The architecture checker](scripts/check_architecture.py) checks dependencies against [the policy](layers.toml). [The isolated build](core-isolated/lakefile.toml) checks that the designated modules build without Mathlib. [The axiom audit](Dao/Test/Axioms.lean) separately requires an empty axiom set for each declaration in the strict modules, including generated `.injEq` declarations.

**December 22 modules and `nanoda_bin` receipts.** The [current layer policy](layers.toml) keeps `SpineBus` and `MorphismTower` on the spine; `GluingObstruction`, `RecursiveUnit` and `OpenRevision` are extensions. Alongside the base kernel, the 10-chapter [mathematical guide](../docs/KERNEL.md) ([中文](../docs/KERNEL.zh.md)) covers those five modules — [`SpineBus`](Dao/Core/Structure/SpineBus.lean), [`GluingObstruction`](Dao/Core/Structure/GluingObstruction.lean), [`RecursiveUnit`](Dao/Core/Structure/RecursiveUnit.lean), [`OpenRevision`](Dao/Core/Structure/OpenRevision.lean) (all strict `#[]`), and [`MorphismTower`](Dao/Analysis/Quotients/MorphismTower.lean) (Mathlib 3-ax). A companion matrix, [`SpineSharpness`](Dao/Test/SpineSharpness.lean), imported by [`Dao.Test`](Dao/Test.lean), sets main theorems of 14 flagship modules beside evidence about their premises. Each row says whether that evidence drops a premise, shows that one side of an equivalence is needed, is a contrast, an instance, a corollary or a witness on its own, or is still missing. Flagship statements are written out there; most witnesses are linked by name only. [`Dao.Test.Axioms`](Dao/Test/Axioms.lean) skips `Dao.Test.*` modules, so that file ends with its own axiom check. Separate `nanoda_bin` receipts verify proof-object soundness only (not prose-to-statement fidelity): [v1](../empirical/mirror/nanoda-receipts-v1/README.md) (`10/10`, `41,449` decls), [v2](../empirical/mirror/nanoda-receipts-v2/README.md) (`15/15`, `8,771` decls, `perm=[]`; `24` unique Dao modules across v1+v2), [v3](../empirical/mirror/nanoda-receipts-v3/README.md) (see [current coverage](INDEX.md#summary), which excludes stale v3 receipts), and the [Wen/`GeneralCorpus` fourth-kernel receipt](../wen/bridges/general/nanoda_fourth_kernel_receipt.json) (`4/4`, `16,991` decls; `GeneralCorpus` `12,934/25,176` owned decls in `wencone_theorem_roots` mode).

**Standing of the <!-- auto:analysis_standalone -->17<!-- /auto:analysis_standalone --> standalone Mathlib modules in `Dao.Analysis.*`.** Per the read-only [spine audit](../docs/design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md) and [`layers.toml`](layers.toml), <!-- auto:analysis_connected -->51<!-- /auto:analysis_connected --> of the <!-- auto:analysis_total -->68<!-- /auto:analysis_total --> `Dao.Analysis.*` leaf/sub-modules transitively import `Dao.Core.*`, while **<!-- auto:analysis_standalone -->17<!-- /auto:analysis_standalone -->** have zero transitive `Dao.Core*` imports — `Decision` (3: `DelayedQuestion`, `ReadBudget`, `TimelyReply`), `Dynamics` (11: `EligibilitySNR`, `FeedbackWeight`, `FieldNoether`, `LieAlgebraDynamics`, `NoetherConservation`, `PhaseResponse`, `RecentInput`, `ReciprocalResponse`, `SymmetryFlowBridge`, `SymplecticPoisson`, `WalkFeedback`), and `Geometry` (3: `RenouNetwork`, `ReturnDimension`, `SignalDimension`). They remain valid `extension` modules under `Dao.Analysis`, not connected to the Rank-0 `Dao.Core` import closure; keep that boundary visible when citing them alongside Rank-0 results. Seven leaf-only modules (`CausalPoset`, `HeytingCoproduct`, `JointChoice`, `CrossModelResourceControl`, `GovFairness`, `GatedRuntime`, `ExtractorRefinement`) are classified as `extension` in [`layers.toml`](layers.toml) while remaining exported by `Dao.Core` / `Dao.Alignment`.

For the [information and communication results](../docs/design/INFORMATION-AND-TIME.zh.md#integration), start with [Coding](Dao/Analysis/Probability/Coding.lean) for joint laws and the chain rule. [Recovery](Dao/Analysis/Probability/Recovery.lean) measures what survives a fixed channel. [InformationGap](Dao/Analysis/Decision/InformationGap.lean) relates zero loss to downstream decisions and exact summaries. [FutureEvidence](Dao/Analysis/Decision/FutureEvidence.lean) lets the first decision change the next experiment. Its `sameDelivery` theorem explains why only observing the recipient may not identify where the loss occurred. These are finite models with explicit support conditions.

To trace a program verdict back to Lean, start with [Mirror](../mirror/README.md) and the [WASM module](Dao/Alignment/Runtime/VerdictWasmModule.lean). To look up an older proof or retraction, use [history](../history/README.md) and `python3 -B -O history/query.py --red-cards`.

---

## 2. Build, Worktree Reuse & Architecture Checks

```bash
# Per change: architecture & index parity + only the module you touched
python3 -B -O formal/scripts/check_architecture.py
./formal/lakew build Dao.<Rank>.<SubNamespace>.<Module>

# Pre-release ONLY on a dedicated server (NEVER run full builds on the shared Mac; see ../AGENTS.md#verification)
(cd formal/core-isolated && lake build)
./formal/lakew build && ./formal/lakew test
```

When a Lean module moves or is added, refresh the index with `python3 -B formal/scripts/sync_formal_docs.py --write`. Match each new leaf to its question and public declarations in the [Wen atlas](../wen/atlas/dynamics_catalog.json). [Validate and render the atlas](../wen/atlas/README.md), then refresh the import graph with `python3 -B wen/scripts/audit_native_def_graph.py --write`. Its `--check` mode compares the recorded graph and source digests with the checkout.

When editing the [axiom policy](layers.toml), use `python3 -B formal/scripts/check_architecture.py --print-policy` to render the block between the two `POLICY_SPEC` markers in [the driver](Dao/Test/Axioms.lean). The block includes the call to the [shared sweep](Dao/Test/Audit.lean). Run `python3 -B -O formal/scripts/test_axiom_audit_negatives.py` to exercise it on small imported modules. Build `Dao.Test` to check both the audit and the [WASM consumer](Dao/Test.lean), which requires the no-import, round-trip and zero-float propositions.

<a id="worktree-dependencies"></a>
### Worktree dependencies

Use `./formal/lakew` from the repository root or `./lakew` inside `formal/`. On macOS, the first `build`, `env`, `test`, `exe`, `lean`, or `serve` in a linked worktree reuses the primary checkout's `.lake/packages` via APFS copy-on-write clones (shared initial blocks, local writes, private `.lake/build`). Reuse requires matching toolchain, lakefile, manifest, and clean pinned Git dependencies on the same volume; plain `lake` bypasses initialization. The independent `formal/core-isolated` build needs no Mathlib. See [`../AGENTS.md`](../AGENTS.md#verification) for shared-machine verification scale.

---

## 3. Quarantined Evidence (Tier 3)

> **Isolation boundary:** All <!-- auto:quarantined_count -->12<!-- /auto:quarantined_count --> Tier-3 quarantined modules live under [`Dao.Alignment.Quarantined.*`](Dao/Alignment/Quarantined/) (`OssCommitSplitBridge`, the 10 `STATUS RETRACTED` finite-tray/switch modules, and tightly coupled `SharedPulse`). They are isolated into Lake library `DaoQuarantined` (`Dao.Alignment.Quarantined.+`), excluded from default targets and from the [`Dao.Alignment`](Dao/Alignment.lean) barrel, and forbidden as imports from any Tier 1/2 module by [`check_architecture.py`](scripts/check_architecture.py). All <!-- auto:quarantined_count -->12<!-- /auto:quarantined_count --> remain strict `#[]` axiom-audited by [`Dao.Test.Axioms`](Dao/Test/Axioms.lean).

---

## 4. Which guarantee do you need?

Use `P1`–`P4` to find related results. [The audit](Dao/Test/Audit.lean) follows declaration bodies for `@[refines]`, including constructors and private helpers. This checks syntactic use after reducing local lets and direct lambda applications. A signature alone does not count. Logical necessity needs a separate argument. A deferred `@[analogous_to]` names a comparison outside the import closure. The [full audit](Dao/Test/Axioms.lean) checks that it resolves.

Import the module you use directly. [`Segments`](Dao/Core/Communication/Segments.lean) contains the general handoff theory under the original `Completion` namespace. [`Completion`](Dao/Core/Communication/Completion.lean) also loads the pool example. [`Carrier`](Dao/Core/Structure/Carrier.lean) keeps the old `WenSemantics.SituationOperator` names. For other language operators, import [`SituationOperator`](Dao/Core/WenSemantics/SituationOperator.lean) explicitly. If you rely on [`MacroUnit`](Dao/Core/Structure/MacroUnit.lean) or [`AttentionAndCompression`](Dao/Core/Extensions/AttentionAndCompression.lean), import that module too.

[`FiniteLog`](Dao/Core/Kernel/FiniteLog.lean) now defines `streamPrefix T x` without importing the deadline model. For `tracePrefix x T`, import [`Dao.Core.Dissipation.Deadlines`](Dao/Core/Dissipation/Deadlines.lean) directly. Both expressions reduce to the same list. If you use [`OrderedScale`](Dao/Core/Dissipation/OrderedScale.lean), import that module directly as well.

| Theme | Symbol & Module | Axiom tier | What the theorem gives you |
|---|---|---|---|
| **Exact projection** | [`projectionExactIff`](Dao/Core/Kernel/Unfolding.lean) | `0-ax` | For every start `s` and finite action list, the reachable readings equal the endpoints reachable from `q s` under that list iff every step projects and every displayed step lifts from each representative. |
| **Reading a live unit** | [`Triple.bodyLargest` and `outerExactIff`](Dao/Core/Kernel/Unit.lean) · [pool](Dao/Core/Models/LosableUnit.lean) | `0-ax` | The body is the largest region inside the live guard closed under steps and equal readings. For a readable guard the outer live kernel recovers it exactly iff every underlying state at an accepted reading can take some step. |
| **Extending an interface** | [`extensionIff`](Dao/Core/Kernel/Continuation.lean) | `0-ax` | Agreement after all finite continuations survives an extension iff every old equivalent pair agrees on each new question and stays equivalent under each new operation. |
| **Texts and readers** | [`alikeIffReplaceable`, `agreeIff`, `settledByParts`](Dao/Core/Kernel/Expression.lean) · [`tracesToRoots`, `sharedVocabulary`](Dao/Core/Structure/Vocabulary.lean) | `0-ax` | Two texts give the same answers from every situation and after every later text iff each can replace the other in every longer text. If following the definitions always comes to an end, every word has a spelling in roots, and readers who keep the definitions and agree on the roots agree on every text. Texts are read one sign after another. |
| **How signs are shared** | [`shareableIffInUse`, `separableIff`, `talkCarriesTexts`, `evenSplitStays`](Dao/Core/Communication/SharedSigns.lean) | `0-ax` | Talk spreads only signs in use. It can part two meanings iff someone's sign for the one differs from someone's sign for the other. It can bring a finite group to where each follows every text of every other, for hearers who can take their own signs for what they mean by them. A one-outcome rule that favours no party and no sign never settles an even split when the renaming changes every sign, for example when there are only two. |
| **What a listener gets wrong** | [`threeParts`, `cannotTellApart`](Dao/Analysis/Decision/ListenerLoss.lean) · [`misreadingBecomesBelief`, `shortRulesCostLittle`](Dao/Analysis/Decision/LearningCost.lean) · [`believableIff`](Dao/Analysis/Decision/BelievableWords.lean) | Mathlib 3-ax | Average surprise is exactly what was undecided, plus what the message left out, plus what was misread. The record of messages and outcomes does not separate the first two. If the speaker's fixed rule is in the listener's finite family, there are starting weights, set from the spellings alone, under which a listener who re-weighs by Bayes misreads at most `k log (2R)` in all, on average, for a spelling `k` roots long over `R` roots. In Crawford and Sobel's game with a uniform amount and words that stand for intervals, `N` words can be believed iff `g N(N-1) < d`, for `d > 0`, `g ≥ 0`, `N ≥ 1`. |
| **Blindness split** | [`agreeRefutesClosedCert`](Dao/Core/Kernel/Observation.lean) | `0-ax` | Any indistinguishable pair `x ∼ y` with `P x ∧ ¬ P y` refutes soundness-plus-completeness for every `∼`-closed certificate. |
| **Finite Boolean reading** | [`solve` and `extendIff`](Dao/Core/Kernel/FiniteReading.lean) | `0-ax` | Return two listed cases with equal readings and opposite answers, or a correct lookup that abstains on unseen readings. If a correct reader fails on one added case and all prior cases remain, another reader can work exactly when the added reading is new. |
| **Dialogue and deadlines** | [`replaySpec`](Dao/Alignment/Theory/Dialogue.lean) · [`scheduleIff`](Dao/Alignment/Theory/SharedAttention.lean) · [`checkIff`](Dao/Alignment/Theory/DialogueTime.lean) | `0-ax` | For a consistent prior, a given question tree and service before each question, decide whether one rule for the remaining slots meets all listed duties on every possible transcript. See the [four-slot example](../docs/design/MIND-COMPLETENESS.zh.md#time). |
| **Learning and relearning** | [`capacity`, `fourWithoutAddress`](Dao/Alignment/Theory/SwitchCapacity.lean) · [`noBlind010`](Dao/Alignment/Quarantined/HiddenWiring.lean) · [`atLeastThree`](Dao/Alignment/Quarantined/SharedSwitch.lean) | `0-ax` | Under common local rules with edits confined to used cells on failure, four states per cell are necessary and sufficient to learn by 010 and retain some way back after a wiring reversal. Narrowed 2026-12-21: these hold for a noise-free two-tray model (`capacity`, `fourWithoutAddress` and `noBlind010` also fix the script 010) and are not general results about learning. `HiddenWiring` and `SharedSwitch` are quarantined and marked retracted as evidence. See [assumptions and counterexamples](../docs/papers/learning-to-change/paper-zh.md#capacity). |
| **How roles form** | [`finiteSupport`, `scoreSwitch`](Dao/Alignment/Quarantined/SharedPulse.lean) · [`copiesIff`](Dao/Alignment/Quarantined/PhasedCopy.lean) · [`retrainsIff`](Dao/Alignment/Quarantined/FormedSwitch.lean) | `0-ax` | For a complete finite list of possible local history pairs, two distinct tasks require the same bipartition. The reading as an account of how roles form was withdrawn on 2026-12-21; only the colouring statement stands. `PhasedCopy`, `FormedSwitch` and `LastReading` are quarantined and marked retracted as evidence. [The assumptions differ](../docs/papers/how-roles-form/paper-zh.md#result). See [the fixed-wire deadline boundary](Dao/Alignment/Quarantined/LastReading.lean). |
| **Mutual knowledge and representation** | [`depthIffRadius`](Dao/Alignment/Theory/MutualReading.lean) · [`regroupIff`](Dao/Alignment/Theory/StandpointReports.lean) | `0-ax` | Find when a finite depth suffices for every fact. Separately, with two reports, determine when a returning participant can be included by regrouping. |
| **Reciprocal response** | [`unstableIff`](Dao/Analysis/Dynamics/ReciprocalResponse.lean) | Mathlib 3-ax | Classify eventual constancy for bounded responses with positive thresholds and gains when both parties update once per round in any order. |
| **Vote handoff** | [`sameAfterMail` and `reauthorizeIff`](Dao/Alignment/Governance/VoteHandoff.lean) | `0-ax` | For one fixed session and runtime snapshot, the tally and prior vote status of every future sender suffice for identical final release and reauthorization queries after the same ballots. Authentication is external. |
| **Generational handoff** | [`harmonyTraceForShifts` and `harmonyArtifactHidesRevision`](Dao/Alignment/Theory/GenerationalHandoff.lean) · [`uniformIff`](Dao/Alignment/Theory/OnlineHandoff.lean) | `0-ax` | From a recoverable state under `FollowableHarmony`, each bounded finite schedule has a recovering trace. When each request waits for the last response to finish, the given fixed response works uniformly iff `slack ≤ gain × n` for its `n` operations. The public report can hide whether revision is due. |
| **Replacement** | [`recoversIff`, `binaryIff`, `restartFromMessage`](Dao/Alignment/Theory/HandoffReports.lean) | `0-ax` | Under `FollowableHarmony`, with uninterrupted recovery in the same generation, keep a fixed message from the prior public report alongside the full current report. For decidable message equality, a single plan per reading works across reachable histories iff the fixed gap is one action and every handoff changes the message. One bit suffices, uniquely up to relabeling on reachable reports. |
| **Unified fixed point** | [`kernelIffGfp`](Dao/Core/Kernel/Fixpoint.lean) · [`jointKernelIffBestSound`](Dao/Core/Kernel/JointKernel.lean) | `0-ax` | `ViabilityKernel`, `KnowsAlways`, and `JointKernel` are all instances of `BestSound` (`Gfp` of guarded `Box`). |
| **Finite logs (`验 ⊭`)** | [`splitPassesBad` and `exactRange`](Dao/Core/Kernel/FiniteLog.lean) | `0-ax` | A sound prefix alarm misses a bad twin when safety splits. For safety stable under double negation, an exact prefix predicate exists iff there is no split among the admitted trajectories. |
| **Values (`独 ⊭`)** | [`ParamIndep.notEntailsDep`](Dao/Core/Kernel/Boundaries.lean) | `0-ax` | If a law holds and is invariant under a change of values, a target that fails at the same dynamics under other values cannot follow from the law. |
| **Holonomy & gluing** | [`twistHolonomyRefutesGlobalSection`](Dao/Core/Structure/HorizonAtlas.lean) · [`ziComposeEmergesMacroZi`](Dao/Core/Structure/CoupledWeb.lean) | `0-ax` | A loop without a fixed point rules out a global section. The [composition result](../docs/KERNEL.md#ch6-larger-units) takes a global section as an input alongside conditions on observation, supply, stratum and initial storage. |
| **Open unfolding** | [`gapUnsaid` and `openLocusNotSilentUpgrade`](Dao/Core/Kernel/Openness.lean) | `0-ax` | With the same index set for questions and inputs, a fixed-point-free change of answer yields a diagonal gap. A sound rule must separate an open case from its unsafe twin before allowing it. |
| **Two-path records** | [`countDuality`](Dao/Analysis/Geometry/PathDuality.lean) · [`best` and `phaseEcho`](Dao/Analysis/Geometry/ContactControl.lean) · [`ludersGap`](Dao/Analysis/Geometry/RecordedOutcome.lean) | `3-ax` | Bound every binary path test, compare detector preparations under a rotation budget, and separate an unread output from a conditional one. See the [assumptions and counterexamples](../docs/design/QUANTUM-AND-RECONTACT.zh.md#lean). |
| **Correlated preparation** | [`nCopyBound`](Dao/Analysis/Probability/PreparationOverlap.lean) · [`sharp` and `binarySharp`](Dao/Analysis/Probability/CorrelatedPreparation.lean) | `3-ax` | Bound the cost of deviating from a product. For one two-copy exclusion table, optimizing finite source laws and fixing the binary laws yield different minima at the same overlap. |
| **Base norm & total variation** | [`baseSeminormDpi`](Dao/Analysis/Geometry/BaseNorm.lean) · [`tvDistEqSimplexBaseDist`](Dao/Analysis/Probability/Divergences.lean) | `3-ax` | Positive unit-preserving maps contract the base seminorm. On finite simplexes total variation equals base distance. [Sequential testing](Dao/Analysis/Decision/SequentialDetection.lean) requires additional distributional and error hypotheses. |
| **Belief synthesis** | [`winningBeliefIffSafePolicy` and `winningBeliefJointKernelBridge`](Dao/Analysis/Decision/BeliefSynthesis.lean) | `3-ax` | Winning is equivalent to existence of a guard-preserving policy on observation histories. Its runs connect to the joint kernel. |
| **Sunset brake scope** | [`constitutionalBrakePreservation`](Dao/Alignment/Theory/CoAlignment.lean) · [`constitutionalBrakeBoundarySummary`](Dao/Alignment/Theory/BrakeReview.lean) | `0-ax` | After invocation with a positive threshold, release requires a tick and quorum revocation stays disabled. One example admits both release by a tick and a run that stays active forever. |
| **Voluntary release (`松开`)** | [`causalVoluntaryReleaseIff` and `threeClockCausalReleaseImpossibility`](Dao/Alignment/Theory/VoluntaryRelease.lean) | `0-ax` | `extension` (6 locked contracts). In a deterministic two-regime model where `.shifted` holds from `t = 0` and `.released` is absorbing, under `0 < floor ≤ initReserve`, `0 < holdDrain`, and `0 < prematureDrain`, a causal policy preserves `floor` in both regimes iff `detectLag * holdDrain + shiftCost ≤ initReserve - floor`. Premature-release drain in `.unshifted` is assumed in `stepState`, not derived. |
| **WASM and runtime safety** | [`verifiedVerdictWasm_zero_imports` and `verifiedVerdictWasm_refines_evalVerdict`](Dao/Alignment/Runtime/VerdictWasmModule.lean) · [`runtimePassRefinesKernelViability`](Dao/Alignment/Runtime/AuditGuard.lean) | `0-ax` | The emitted bytes have no import section. Lean’s `execModule` agrees with `evalVerdict` under the stated request, memory and fuel bounds. Host engines are outside this proof. To infer `AuditSafe` throughout a process, prove `stepVerdict (obs s) = .allow` initially and preserve it at every step. |

---

<a id="projected-report"></a>
## 5. Worked Single-Channel Handoff (`ProjectedReport`) & Boundaries

On the unit disk, estimate `3x + 4y` knowing only `x`. The points `(0, 1)` and `(0, −1)` already force worst-case error at least `4`. Returning `3x` attains it. In [`ProjectedReport`](Dao/Alignment/Quantitative/ProjectedReport.lean), the reader independently sees an orthogonal projection `Px` and one register after any finite sequence of unreported writes and copies allowed by the model. How much does the register help?

- **Fixed records.** `fixedIff` bounds disagreement between indistinguishable cases. For linear records with a common coefficient on the shielded sources of a cut, `fixedLinearIff` gives the error left after using the register.
- **Labels.** For linear initial records, a tag identifies the original source up to a label. If the projection already determines the target, `taggedExactIff` needs no cut. Otherwise exact recovery requires a cut with calibrated shielded sources, and those sharing a label must have equal coefficients. In `twoConventions`, try merging the labels for `v` and `−v` when `Pv ≠ v`. All threshold questions can be recovered exactly iff the labels differ.
- **Choosing the records.** For a nonnegative tolerance, `designIff` allows zero error with a cut. Without one, the best possible error is `‖v − Pv‖₂`. [`recoverAfterProjectionIffCut`](Dao/Alignment/Bridges/Mechanistic.lean) supplies a sufficient condition for the requested tolerance to be below that bound.

Which paths exist in practice, and whose error matters? See the [empirical record](../empirical/TESTS.md) and [our commitments](../THEWAY.md).

Archived pre-v1.0 Mathlib libraries (`UmegakiDPI`, `PowersTypeIIIFactors`, `PalatiniVariation`, `StatisticalLearningBounds`, `Becoming/Kernel`, etc.) remain read-only in [`../history/pieces/MANIFEST.json`](../history/pieces/MANIFEST.json) and retired wrapper declarations in [`../history/pieces/formal-retired/REACTIVATION.md`](../history/pieces/formal-retired/REACTIVATION.md) (zero live imports into `formal/`).
