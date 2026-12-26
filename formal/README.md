# Dao in Lean

**The theory in five sentences.** A **unit** is a process, a window through which it is seen, and a guard, which is a condition it must keep. One operator (`Fixpoint.BestSound`, gathered into a unifying summary in [`OneOperator`](Dao/Core/Kernel/OneOperator.lean)) takes the largest region inside a guard that is closed under a relation. With "one step" you get where the guard lasts; inside that, with "looks the same", where a reader can tell that it lasts; with both at once, where it lasts through any mix of steps and swaps between look-alikes. When someone chooses the action, a greatest fixed point of the same form, adding a choice of action at each step, gives where the reading is always enough to choose safely. Whether units compose, and whether any set of terms can ever be complete, are separate questions with premises of their own.

For example, take a pool whose gauge reads steady, waning or empty, with the guard "not dry". From one waning state the pool can only refill; from another it can drain. In the first it lasts, but the gauge cannot tell you so ([LosableUnit](Dao/Core/Models/LosableUnit.lean)).

**What is given.** The process, the window, the guard and the actions are put in by hand. The centre says what follows from them. It does not say how a way of seeing, a thing to keep, or a way to act came to be, and that question is largely open here. Three files take a small step towards it, each from premises of its own: [SignalOrigin](Dao/Core/Communication/SignalOrigin.lean), [TrayLearning](Dao/Alignment/Theory/TrayLearning.lean) and [SymmetrySplitting](Dao/Learning/Neural/SymmetrySplitting.lean).

[Mathematical guide](../docs/KERNEL.md) ([中文](../docs/KERNEL.zh.md)) · [Using the proofs](../docs/SDK.md) · [Every module and its main theorem](INDEX.md) · [Alignment claims](../docs/LOOP.md) · [Empirical record](../empirical/TESTS.md)

## The centre

[`oneOperator`](Dao/Core/Kernel/OneOperator.lean) gathers into one unifying summary theorem that four notions come from `Fixpoint.BestSound`, the largest part of a guard closed under a relation (most of the rest of `Dao` imports the underlying kernel modules directly rather than `OneOperator`):

| Closed under | Inside | Question | Name |
|---|---|---|---|
| one step | the guard | Where does it last? | `ViabilityKernel` |
| same reading | the row above | Where can a reader tell that it lasts? | `KnowsAlways` |
| both | the guard | Where does it last through any mix of steps and swaps between look-alikes? | `JointKernel` |
| both | the guard, and able to step | Where does the unit live? | `Triple.body` |

In Lean the unit is `Triple`; a `ZiCore` is a unit together with one state in its body. Nobody chooses in these four rows: the guard must hold whatever action is taken and whatever comes of it. So `ViabilityKernel` is what the literature calls an invariance kernel, not Aubin's viability kernel. The third row asks more than being able to tell at every later step; `sixSeparates` in JointKernel shows the difference.

[`bodyIffNoChoice`](Dao/Core/Kernel/OneOperator.lean) adds the chooser, who sees the present reading and remembers nothing. `CanKeep` is the largest region where the reading is always enough to choose safely: one action can be taken at every state that looks the same, and each of its outcomes stays in the region. Merge all actions into one, so that nothing is left to choose, and `CanKeep` is exactly the body. With a real choice, neither contains the other (`choiceMatters`, `safeWithoutChoice`).

Outside `CanKeep` the guard may still be kept: by someone who remembers more, by a rule that happens to be right, or because every available move is safe (`safeWithoutChoice`). Being outside means only that choosing by the present reading cannot be relied on at every step for every state that looks the same.

Read the files in this order. Each builds on the ones before it.

1. [Unfolding](Dao/Core/Kernel/Unfolding.lean): processes, paths, and what a window shows of them.
2. [Observation](Dao/Core/Kernel/Observation.lean): what a reader cannot tell apart, and what that rules out. Sections 1 and 2 are enough for the centre.
3. [Fixpoint](Dao/Core/Kernel/Fixpoint.lean): the operator.
4. [JointKernel](Dao/Core/Kernel/JointKernel.lean): lasting, knowing, and both together.
5. [Unit](Dao/Core/Kernel/Unit.lean): the unit and its body.
6. [OneOperator](Dao/Core/Kernel/OneOperator.lean): a unifying summary of `BestSound` across the four unit notions in one statement, and what a choice adds (`CanKeep`, `bodyIffNoChoice`); downstream modules mostly import files 1–5 directly.
7. [Link](Dao/Core/Kernel/Link.lean): looking back instead of ahead. What holds here either arose here or was carried here. The places where it holds with no origin are given by the same operator, turned to look back (`noOriginIff`). It needs only the first three files. [The guide](../docs/KERNEL.md#looking-back) says what rests on it.

## What is assumed, and what is not claimed

Everything in the centre is proved without axioms and without Mathlib. The seven-module centre ([Unfolding](Dao/Core/Kernel/Unfolding.lean), [Observation](Dao/Core/Kernel/Observation.lean), [Fixpoint](Dao/Core/Kernel/Fixpoint.lean), [JointKernel](Dao/Core/Kernel/JointKernel.lean), [Unit](Dao/Core/Kernel/Unit.lean), [OneOperator](Dao/Core/Kernel/OneOperator.lean), and [Boundaries](Dao/Core/Kernel/Boundaries.lean)) uses `prelude` + `Init.Data.List.Basic` (15 `Init` modules instead of full `Init`'s 590), with no `Init.Classical`, `Dao.Core.Meta`/`Lean`, or `Arithmetic` in its transitive import closure; [`check_architecture.py`](scripts/check_architecture.py) enforces this against [`layers.toml`](layers.toml). Each theorem holds under the premises it states, and [SpineSharpness](Dao/Test/SpineSharpness.lean) records, for the main ones, what is known about whether those premises are needed.

A proof says nothing about whether a real situation meets its premises. Nor can a finite record always tell a safe future from an unsafe one ([FiniteLog](Dao/Core/Kernel/FiniteLog.lean)). Where conflicting values fit the same dynamics, the dynamics alone do not say which to choose ([Boundaries](Dao/Core/Kernel/Boundaries.lean)). Most of the mathematics is classical; [the guide lists the counterparts](../docs/KERNEL.md#ch10-counterparts-boundaries).

## Four ranks

A rank may import the ones above it and never the ones below. Alignment reaches Learning only through its bridge modules. [`layers.toml`](layers.toml) holds the policy, and [`check_architecture.py`](scripts/check_architecture.py) checks it.

| Rank | What it asks | Axioms |
|---|---|---|
| 0 · [Core](Dao/Core.lean) | What follows from steps, readings and guards alone? Start with the centre above | none, except in `Dao.Core.Meta`, which only defines attributes and which no other Core declaration may use |
| 1 · [Analysis](Dao/Analysis.lean) | How much is lost, with what probability, at what cost? Start with [Divergences](Dao/Analysis/Probability/Divergences.lean) or [belief synthesis](Dao/Analysis/Decision/BeliefSynthesis.lean) | standard, through Mathlib |
| 2 · [Learning](Dao/Learning.lean) | What can a given representation or learning rule do, and where does it fail? Start with [how identical units come apart](Dao/Learning/Neural/SymmetrySplitting.lean) or [compression](Dao/Learning/Neural/CompressionAndGrokking.lean) | none in `Discrete`, standard in `Neural` |
| 3 · [Alignment](Dao/Alignment.lean) | Who can still act, and what must a successor know? Start with [voting](Dao/Alignment/Governance/VoteHandoff.lean) or [generational handoff](Dao/Alignment/Theory/GenerationalHandoff.lean) | none in `Theory`, `Governance`, `Runtime` and `Evidence`; standard in `Quantitative` and `Bridges` |

"Standard" means at most `propext`, `Classical.choice` and `Quot.sound`. [`Dao.Test.Axioms`](Dao/Test/Axioms.lean) checks the axioms of every declaration outside `Dao.Test` and `Dao.Tools`. [The index](INDEX.md) gives the exact standing of each module, including what an independent kernel has checked. There Learning is called Domains (`R2 Domains`) and Alignment is called Systemic, *spine* marks what other results build on, and *extension* marks the rest.

## Results to start from

| | Theorem | What it gives |
|---|---|---|
| **Operator** | [`Triple.outerExactIff`](Dao/Core/Kernel/Unit.lean) | For a guard that can be read off the window: exactly when the body can be worked out from the readings and their steps alone |
| | [`sameIffBestSound`](Dao/Core/Kernel/Continuation.lean) | "No later question separates these two states" is again the operator, applied to pairs of states |
| **Looking back** | [`lateOrRound`](Dao/Core/Kernel/Link.lean) | If a fact never holds without arising there or holding at something read from, and only finitely many kinds of place are met by looking back, it arose fewer links back than there are kinds, or a way back meets one kind twice |
| | [`inTimeIff`](Dao/Core/Communication/Differences.lean) | From a drawing of which places read from which: exactly when some system drawn that way lets someone who sees a difference still act on it in time where no fixed course of acts would do |
| **Composition** | [`webMacroKernel`](Dao/Core/Structure/MacroUnit.lean) | For coupled units seen through one shared reading: when the reading alone tells where the whole lasts. The reading of a state lies in the lasting region of the larger unit exactly when that state is above the common floor and the condition asked of the readings lasts from it. Three premises: states with one reading offer the same moves, with the same next reading and the same standing above the floor; each offered move draws no more than the pool supplies; and local moves fit together, so that above the floor the whole always has a step. The first and third carry much of the weight: the reading must already be an exact summary of the joint process, and one-step progress is assumed, not derived. [A counterexample for each premise](Dao/Core/Structure/MacroUnit.lean) is in the same file. The module claims neither emergence nor new mathematics |
| | [`cycleGluesIffHolonomyFixpoint`](Dao/Core/Structure/GluingObstruction.lean) | Around a loop where each step fixes the next value, local agreement extends to the whole exactly when some value returns to itself and stays allowed all the way round |
| | [`closeContractKernel`, `rewriteStepViable`](Dao/Core/Structure/OpenInterfaceContracts.lean) | Closing an open component with an `InterfaceContract` onto a monotone coupled substrate yields `ViabilityKernel`, preserved by `ContractRefines` replacement (sufficient only, no tolerance preservation) and at most one admissible mid-run swap (without proving a target state exists); `ViabilityKernel` is safety without progress. See [the guide](../docs/KERNEL.md#ch6-larger-units) and [SDK](../docs/SDK.md#guarantees) |
| | [`loopInTimeWithinCapacity`, `liveAsOneIffCrossings`](Dao/Core/Structure/RecordedFeeding.lean) | On recorded balanced stretches (`Web`/`Flow`), for an inhabited feeding-closed list (`f ∈ members`) with positive individual draw at every step and stocks capped at `cap` over a stretch of length `N ≥ members.length * (cap + 1)`, a strictly time-ordered loop closes within `members.length * (cap + 1)` steps (attained by `Rotation`), and an inhabited feeding-closed roster of parts depending across lives as one iff every inhabited proper side receives an in-window feeding from outside; `halfStands` bounds pre-draw stock under unfed escalating draw without assuming or proving depletion |
| **Reserves** | [`Web.Carries.lastsWithin`, `Web.lateReturnFindsNone`, `Web.lpoOfEnding`](Dao/Core/Structure/ReserveDuration.lean) | An unsupported formation with decidable activity and a capacity-bounded carried reserve is active at most `k` times over any later stretch; with `Decays` and an explicit finality premise, later return of support finds it inactive forever; without `Decays`, a finite quiet-after step for every such formation implies `LPO` |
| **Revision** | [`openRevisionPreserves`](Dao/Core/Structure/OpenRevision.lean) | Premises under which a revision keeps earlier distinctions, answerable questions, definitions and viability |
| | [`keptAfterExtension`](Dao/Core/Structure/ChoiceAfterExtension.lean) | After a system is extended, the present reading is still enough to choose safely where it was before, if the guard still holds where it held, old situations are still told apart and no new one reads like them. Without the second condition the choice can be lost though the old situation and its look-alike could each be kept by someone who saw which it was (`lookalikeTakesTheChoice`) |
| | [`gapUnsaid`](Dao/Core/Kernel/Openness.lean) | If answers can always be changed, a vocabulary whose questions range over itself leaves some reading unsaid |
| | [`ReRevisableBy.notOfSilenced`, `ReRevisableBy.repairsInTime`](Dao/Core/Structure/StandardSoundness.lean) | In a step-closed region where no enabled move is allowed, a recoverable failing state refutes re-revisability (requiring `KeptByAt`); on `courseProcess`, re-revisable repair exists iff started before `NoReturnAt`. View-bound self-endorsement fails on same-view failures (`selfEndorsementCannotAuthorizeOfReads`); legitimacy stays external. See [the guide](../docs/KERNEL.md#ch8-open-revision) and [SDK](../docs/SDK.md#guarantees) |
| **Boundaries** | [`splitPassesBad`](Dao/Core/Kernel/FiniteLog.lean) | If a safe and an unsafe future share the same record so far, an alarm that never sounds falsely stays silent on the unsafe one |
| | [`ParamIndep.notEntailsDep`](Dao/Core/Kernel/Boundaries.lean) | If a law holds and does not depend on values, it cannot imply a goal that fails under other values at the same dynamics |
| **Applications** | [`sameAfterMail`](Dao/Alignment/Governance/VoteHandoff.lean) | What is enough to tell a successor before more votes arrive: the tally, and which of the later senders have voted |
| | [`reportEnoughIff`](Dao/Alignment/Theory/SuccessorReading.lean) | In a handoff model whose parameters satisfy `FollowableHarmony`, for a successor who sees only the present reading: the public report is enough to choose safely before the first handoff, by going on operating, and at no state after it. A reading is always enough exactly when it shows whether a revision is due (`enoughEverywhereIff`) |
| | [`cutVerdictMeans`](Dao/Alignment/Runtime/VerdictKernel.lean) | What the cut check in the runtime specification says of behaviour. It is given a graph of at most 64 nodes, with an edge where one node can write to another, marks on the nodes that policy writes to, and one node to protect, the anchor. Take systems in which what a node shows next is settled by itself, by the nodes with a listed edge into it and, at the marked nodes only, by what policy does. A pass: in every one of them the anchor shows what it would have shown, whatever policy does. A fail: in at least one of them what policy does comes to show at the anchor |
| | [`causalVoluntaryReleaseIff`](Dao/Alignment/Theory/VoluntaryRelease.lean) | In a two-regime model, exactly when noticing late still leaves enough reserve to let go |

[Using the proofs](../docs/SDK.md#guarantees) has a longer table with the exact conditions.

<!-- auto:quarantined_count -->12<!-- /auto:quarantined_count --> modules under [`Quarantined`](Dao/Alignment/Quarantined/) keep proofs whose reading as evidence was withdrawn or is held apart. [The index lists them](INDEX.md#quarantined-evidence-tier-3), and [How roles form](../docs/papers/how-roles-form/paper-zh.md) says why. They still compile, with `./formal/lakew build DaoQuarantined`, and use no axioms. No default target includes them. Outside that folder, only the axiom audit may import them.

## Build and check

```bash
# Per change: architecture and index, then only the module you touched
python3 -B -O formal/scripts/check_architecture.py
./formal/lakew build Dao.<Rank>.<Folder>.<Module>

# Before a release, on a server and never on the shared Mac (../AGENTS.md#verification)
(cd formal/core-isolated && lake build)
./formal/lakew build && ./formal/lakew test
```

A new module opens with a title in words and a line ``**Main theorem.** `name`: what it says``, where `name` is proved in that file (`**Main definition.**` if the file only defines). No `/-! -/` comment names tiers, tickets, commits or axiom status. The first namespace is the module path, and topic folders may be left out of it. A dotted name in backticks in the header, such as `Unit.Triple`, must exist in this repository; in a file that uses Mathlib only names starting with `Dao.` are looked up. Topic folders such as `Dao.Core.Structure` may not import each other in a circle.

[`check_headers.py`](scripts/check_headers.py) checks this as part of the architecture check. Faults older than the rule are listed in [`header_baseline.json`](scripts/header_baseline.json), and that list may only shrink. After repairing one, run `python3 -B formal/scripts/check_headers.py --shrink`.

When a Lean module moves or is added, or its title or main theorem line changes, refresh the index with `python3 -B formal/scripts/sync_formal_docs.py --write`. Match each new leaf to its question and public declarations in the [Wen atlas](../wen/atlas/dynamics_catalog.json). [Validate and render the atlas](../wen/atlas/README.md), then refresh the import graph with `python3 -B wen/scripts/audit_native_def_graph.py --write`. Its `--check` mode compares the recorded graph and source digests with the checkout.

When editing the [axiom policy](layers.toml), use `python3 -B formal/scripts/check_architecture.py --print-policy` to render the block between the two `POLICY_SPEC` markers in [the driver](Dao/Test/Axioms.lean). The block includes the call to the [shared sweep](Dao/Test/Audit.lean). Run `python3 -B -O formal/scripts/test_axiom_audit_negatives.py` to exercise it on small imported modules. Build `Dao.Test` to check both the audit and the [WASM consumer](Dao/Test.lean), which requires the no-import, round-trip and zero-float propositions.

<a id="worktree-dependencies"></a>
### Worktree dependencies

Use `./formal/lakew` from the repository root or `./lakew` inside `formal/`. On macOS, the first `build`, `env`, `test`, `exe`, `lean`, or `serve` in a linked worktree reuses the primary checkout's `.lake/packages` via APFS copy-on-write clones (shared initial blocks, local writes, private `.lake/build`). Reuse requires matching toolchain, lakefile, manifest, and clean pinned Git dependencies on the same volume; plain `lake` bypasses initialization.

- **Light vs. heavy slots (`scripts/in_slot.sh`):** On a machine with `bonfire-collab`, `build`, `env`, `test`, `exe`, and `lean` coordinate through [`scripts/in_slot.sh`](scripts/in_slot.sh) (`serve` and `env lean --run` do not queue). Focused `./formal/lakew build` calls on 1–3 explicit non-barrel leaf `Dao.*.*` modules automatically use the local light slot pool (`/tmp/theories-light-slot`, 2 slots, `LEAN_NUM_THREADS=1`, falling back to `bonfire-collab` when 1-minute load exceeds 20; override with `DAO_SLOT_MODE=light|heavy`). Heavy builds (full `lake build`, barrel/audit/WASM targets, `lake test`, Cargo, and WASM builds) continue to use the shared heavy slot (`bonfire-collab`). Exit code 2 with `timed out waiting` means the command has not run; `DAO_SLOT_WAIT` sets the wait in seconds (default 600).
- **Shared Lake artifact cache & stale-artifact cleanup:** `./formal/lakew build` automatically reuses and publishes to Lean 4.30's shared content-addressed artifact cache (`LAKE_CACHE_DIR`, via an offline `--no-build` publish pass; disable with `DAO_LAKE_CACHE_PUBLISH=0`). Use [`scripts/prune_stale_oleans.py`](scripts/prune_stale_oleans.py) (`--dry-run` or `--apply`) to remove orphaned `.olean` and related build artifacts whose `.lean` source no longer exists.
- **Rust & bridge verifier tooling:** [`../wen/Cargo.toml`](../wen/Cargo.toml) enforces `[workspace.lints.rust] warnings = "deny"` across workspace crates (and standalone `daoli-kernel-v2-wasm`) and sets `[profile.test]` to `opt-level = 1` + `debug = "line-tables-only"`. The bridge verifiers ([`../wen/bridges/verify_bridges.py`](../wen/bridges/verify_bridges.py) and [`../wen/bridges/general/verify_general_bridges.py`](../wen/bridges/general/verify_general_bridges.py)) support a persistent content-addressed cache (`~/.cache/theories-wen-bridges`), `--jobs N`, `--no-cache`, and `--only`.

The independent `formal/core-isolated` build needs no Mathlib. See [`../AGENTS.md`](../AGENTS.md#verification) for shared-machine verification scale.

Older archived libraries (`UmegakiDPI`, `PowersTypeIIIFactors`, `PalatiniVariation`, `StatisticalLearningBounds`, `Becoming/Kernel`, etc.) remain read-only in [`../history/pieces/MANIFEST.json`](../history/pieces/MANIFEST.json) and retired wrapper declarations in [`../history/pieces/formal-retired/REACTIVATION.md`](../history/pieces/formal-retired/REACTIVATION.md) (zero live imports into `formal/`); four zero-axiom core structure modules restored from `archive/v1-final`'s `Becoming/` (`StandardSoundness`, `ReserveDuration`, `RecordedFeeding`, `OpenInterfaceContracts`) now live under `Dao.Core.Structure`.
