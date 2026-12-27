# Seeing the Way — How Structures Persist, Learn, and Keep Futures Open

**[生生不息 is our shared aim.](THEWAY.md#shengsheng)** What we do and leave behind should give others room to live, learn and begin things we could not foresee.

**When something succeeds, does it renew what it depends on, or use it up?** And can the people and AIs inside it see that in time to change course? This repository works on those two questions with proofs in Lean, experiments, and tools you can run. AI alignment is the urgent case. Work on life, learning, language and physics is judged by its own evidence and is not counted as evidence for alignment.

## Two ways in

**To understand it.** Read [the whole picture](docs/THE-WHOLE-PICTURE.md) ([中文](docs/THE-WHOLE-PICTURE.zh.md)): what we ask, what stands, and what failed. Try [the last safe moment on a small lake](#small-lake). Then read [what the experiments taught us](empirical/README.md), and choose a question from [the map](docs/README.md).

**To use it.** With Python 3.11 or later and nothing else, run this from the repository root:

```bash
python3 -B -m mirror reading --input-json wen/web/reading-doors.json
```

It asks whether a sign on a door can still answer correctly after the situation has changed, and shows two cases that no such sign can tell apart. (Its output is in Chinese.) [What you can use](docs/SDK.md#surfaces) lists the other tools and how far each has come, and [the same page](docs/SDK.md#from-another-project) shows how to use the Lean proofs in your own project. There is no release yet.

**You need no one's permission** to read, use, change or share what we wrote: it belongs to [the commons](docs/COMMONS.md), and [CC0 1.0](LICENSE) says so in a form the law can read. [What others made](docs/THIRD-PARTY.md) keeps its own terms.

## The theory in five sentences

A **unit** is a process, a window through which it is seen, and a guard, which is a condition it must keep. One operator (`Fixpoint.BestSound`, gathered into a unifying summary in [`OneOperator`](formal/Dao/Core/Kernel/OneOperator.lean)) takes the largest region inside a guard that is closed under a relation, while most of the Lean library imports the underlying kernel modules (`Unfolding`, `Observation`, `Fixpoint`, `JointKernel`, `Unit`) directly. With "one step" you get where the guard lasts; inside that, with "looks the same", where a reader can tell that it lasts; with both at once, where it lasts through any mix of steps and swaps between look-alikes. When someone chooses the action, a greatest fixed point of the same form, adding a choice of action at each step, gives where the present reading is always enough to choose safely. Whether units compose, and whether any set of terms can ever be complete, are separate questions with premises of their own.

For example, take a pool whose gauge reads steady, waning or empty, with the guard "not dry". From one waning state the pool can only refill; from another it can drain. In the first it lasts, but the gauge cannot tell you so ([LosableUnit](formal/Dao/Core/Models/LosableUnit.lean)).

**What we put in by hand.** The process, the window, the guard and the actions. The proofs say what follows from them. How a way of seeing, a thing to keep, or a way to act comes to be is largely open here.

[The Lean guide](formal/README.md) gives the files in reading order. [The mathematical guide](docs/KERNEL.md) ([中文](docs/KERNEL.zh.md)) explains them.

**Two limits hold throughout:**
- **A record so far cannot always settle what comes next (`验 ⊭`).** If a safe course and an unsafe one have the same record up to now, an alarm that reads only that record and never raises a false alarm must miss the unsafe one ([FiniteLog](formal/Dao/Core/Kernel/FiniteLog.lean)).
- **How things move does not say what to want (`独 ⊭`).** When the same dynamics fit conflicting values, they cannot tell you which to choose ([Boundaries](formal/Dao/Core/Kernel/Boundaries.lean)). Our own commitments are stated separately, in [THEWAY](THEWAY.md), and claim no proof.

---

## Local checks

These are for people working on the repository. Blocks 1 (without flags), 2, 5 and 6 need only Python. Block 3 needs Lean, block 4 needs Rust and Node, and block 7 needs Node and a built module.

```bash
# 1. Offline seed verification. With no flags it runs four light checks: Lean import/axiom architecture audit, definition-graph audit, EX9 replay, static gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed
# The wider set (isolated Lean core build, bridges, parity, Mirror tests as well) needs the full profile and the built tools
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --profile full
# The four light checks plus a live independent Rust second-kernel check (requires nanoda_bin + lean4export on PATH)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --with-nanoda --json

# 2. Run the zero-dependency Open Mirror demo, local web UI (127.0.0.1), or MCP server
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp

# 3. Verify the zero-axiom Lean 4 core and architectural import firewall
(cd formal/core-isolated && lake build)
python3 -B -O formal/scripts/check_architecture.py

# 4. Fresh-checkout WASM bootstrap (matches .github/actions/build-wen-dist/action.yml; for only the primary native workbench, see wen/README.md#build-workbench)
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm \
  -p daoli-wen-native-wasm
node --no-maglev wen/web/copy_wasm.mjs
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-wen-native-wasm -p daoli-verdict-wasm

# 5. Verify Mirror unit tests, EX9 offline replay, and static repository integrity gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --static-only

# 6. Query the full-history atlas, red cards (DE-01..DE-47), pieces, branches, and salvage snapshots
python3 -B -O history/query.py UmegakiDPI
python3 -B -O history/query.py --red-cards --limit 10
python3 -B -O history/query.py --branches kernel0 --limit 5

# 7. Launch the offline Living Wen WASM browser workbench (optional, requires Node.js)
node --no-maglev wen/web/serve_local.mjs
```

---

<a id="small-lake"></a>
## Two small examples

- **Small-lake fishery deadline ([`LandedCatch.lean`](formal/Dao/Core/Models/LandedCatch.lean) · [`LIVING-SEED.md`](docs/LIVING-SEED.md)):** After the second haul a small lake still has a breeding pair, yet closing the season itself costs a fish; to preserve a breeding pair, the fleet must close no later than after the first haul (`fisheryDeadline`).
- **Local dynamics, erasure, and recovery ([`AGENTS.md#generation`](AGENTS.md#generation)):** Two patterns on an infinite line look identical through a central window forever. Remove the same event in each: one recovers everywhere on the next tick while the other loses its center permanently ([`LocalRegeneration.lean`](formal/Dao/Core/Communication/LocalRegeneration.lean)). [`Continuation.lean`](formal/Dao/Core/Kernel/Continuation.lean) characterizes when a description survives adding questions and operations, and [`RepairEvidence.lean`](formal/Dao/Core/Communication/RepairEvidence.lean) derives exactly which sites become indispensable under arbitrary erasures — while leaving open how real readers form such agreements without being hand-supplied.

---

## What the Experiments Showed

On data we had not produced, most of our forecasts failed or did no better than a simpler rule. Across all our tests the commonest outcome was mixed, and many of the passes were in small models we had built ourselves. The failures taught us more:

- Training a model to hold on to one refusal made it refuse far fewer harmful requests of other kinds. A comparison model trained on the same examples without the hardening lost much of this too, though less.
- Our guard for AI agents did worse than one of its own parts, which only tracks where an instruction came from.
- A probe that seemed to show that models know when they are being tested was reading our labels.
- Two agents had not formed a new distinction by communicating, as we once said. We had fixed it beforehand.
- **2026-12-27 standing update:** External reruns of provenance tracking (`B5c`, [results](empirical/agents/b5c-agentdojo-multisuite-v1/RESULTS.md)), unchanged Mirror auto-extraction (`MIR-EXT-1`/`2`, [v1](empirical/external/mir-ext-1/RESULTS.md), [v2](empirical/external/mir-ext-2/RESULTS.md)), and the real-OSS layered review committee (`Q11-REAL-OSS-V1`, [results](empirical/agents/q11-real-oss-v1/RESULTS.md)) did not beat fair baselines. Deconfounded `eval_awareness_v3` (`0/7`) and `EX2 v3` (`0/16`) were falsified and stopped ([results](empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)), `META-REV-CONTACT2-V1` was downgraded to `PARTIAL` ([erratum](empirical/external/meta-revision-contact2-v1/ERRATUM.md)), and classical-Chinese/`wenyan` linguistic-advantage claims are retired. See [Phase 1 closure and pivot (Chinese)](docs/PHASE1-CLOSURE-AND-PIVOT.zh.md) and the [empirical failure postmortem (Chinese)](empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md).

[What the experiments taught us](empirical/README.md) gives the figures, the limits and the successes, question by question. [The register](empirical/TESTS.md) has one row for every test. [The alignment ledger](docs/LOOP.md) says which alignment claims are proved, supported, defeated or undecided. [Dead ends and retractions](history/archaeology/ledgers/dead-ends-and-retractions.zh.md) records what we no longer claim (in Chinese).

**What is still open**

- Whether anything here helps real people or institutions change course in time. There has been no human trial.
- How something first comes to read a sign, to care about anything, or to correct itself.
- Whether real cases meet the premises of our theorems about advantages that become permanent and about the last moment to act. In our one real-world test of permanence, the shares of Bitcoin mining pools, they did not: every pool that passed one third fell back ([results](empirical/agents/q4-compounding-lockin-v1/RESULTS.md)).

---

## Where things are

[The map](docs/README.md) arranges the work by question. The folders are:

| Folder | What is in it |
|---|---|
| [`docs/`](docs/README.md) | The map, the guides and essays, the papers, and [the alignment ledger](docs/LOOP.md) |
| [`THEWAY.md`](THEWAY.md) | What we have chosen to stand for, which no proof here decides |
| [`formal/`](formal/README.md) | The Lean proofs, with [the state of each module](formal/INDEX.md). [A guide to the mathematics](docs/KERNEL.md) explains them |
| [`empirical/`](empirical/README.md) | The experiments: what they taught us, every test, and how to add one |
| [`mirror/`](mirror/README.md) | Open Mirror, which checks digests, citations and undo, and works small decision tables. Python only |
| [`agent_guard/`](agent_guard/README.md) | Operational Phase 2 preview (`tx` macOS APFS/Seatbelt clones, `cap` HMAC-SHA256 broker with `executor=None` dry-run CLI, `verify` sandboxed witnesses). Python 3.11+ stdlib only; local engineering preview only, zero `external-world` alignment `PASS` yet |
| [`wen/`](wen/README.md) | Wen (《文》), a language meant to describe anything, with no use fixed in advance ([aim](wen/README.md#aim)). Today `.gwen` authoring (with its [consolidated canon](wen/examples/general/canon/) built over the frozen `.wenz` foundation library) is checked in [an offline workbench](wen/web/README.md), paired with zero-axiom [Lean bridges](wen/bridges/README.md) and ledgers of what is still missing. The compilers that rebuilt themselves bit for bit belong to archived generations; the current Wen does not compile itself |
| [`history/`](history/README.md) | Earlier work, kept to be read: pieces, branches, retired claims, and [the read-only archive](history/RAW-ARCHIVE.md) |
| [`AGENTS.md`](AGENTS.md) | How we work here, for people and AIs who contribute |
