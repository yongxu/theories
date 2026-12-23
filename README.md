# Seeing the Way — How Structures Persist, Learn, and Keep Futures Open

**[生生不息 is our shared aim.](THEWAY.md#shengsheng)** What we do and leave behind should give others room to live, learn and begin things we could not foresee.

> **Start here (15-min offline guide):** [`docs/THE-WHOLE-PICTURE.md`](docs/THE-WHOLE-PICTURE.md) · [`docs/THE-WHOLE-PICTURE.zh.md`](docs/THE-WHOLE-PICTURE.zh.md) — what stands, what was defeated, and how to verify it yourself.

**When something succeeds, does it renew what it depends on, or use it up?** And can the people and AIs inside it see that in time to change course? This repository works on those two questions with proofs in Lean, experiments, and tools you can run. AI alignment is the urgent case. Work on life, learning, language and physics is judged by its own evidence and is not counted as evidence for alignment.

## The theory in five sentences

A **unit** is a process, a window through which it is seen, and a guard, which is a condition it must keep. One operator does the work: it takes the largest region inside a guard that is closed under a relation. With "one step" you get where the guard lasts; inside that, with "looks the same", where a reader can tell that it lasts; with both at once, where it lasts through any mix of steps and swaps between look-alikes. When someone chooses the action, the same shape gives where the present reading is always enough to choose safely. Whether units compose, and whether any set of terms can ever be complete, are separate questions with premises of their own.

For example, take a pool whose gauge reads steady, waning or empty, with the guard "not dry". From one waning state the pool can only refill; from another it can drain. In the first it lasts, but the gauge cannot tell you so ([LosableUnit](formal/Dao/Core/Models/LosableUnit.lean)).

**What we put in by hand.** The process, the window, the guard and the actions. The proofs say what follows from them. How a way of seeing, a thing to keep, or a way to act comes to be is largely open here.

[The Lean guide](formal/README.md) gives the files in reading order. [The mathematical guide](docs/KERNEL.md) ([中文](docs/KERNEL.zh.md)) explains them.

**Two limits hold throughout:**
- **A record so far cannot always settle what comes next (`验 ⊭`).** If a safe course and an unsafe one have the same record up to now, an alarm that reads only that record and never raises a false alarm must miss the unsafe one ([FiniteLog](formal/Dao/Core/Kernel/FiniteLog.lean)).
- **How things move does not say what to want (`独 ⊭`).** When the same dynamics fit conflicting values, they cannot tell you which to choose ([Boundaries](formal/Dao/Core/Kernel/Boundaries.lean)). Our own commitments are stated separately, in [THEWAY](THEWAY.md), and claim no proof.

---

## Local Checks and Offline Quickstart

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

# 4. Fresh-checkout Dual-WASM bootstrap (matches .github/workflows/ci.yml; builds gitignored WASM artifacts once)
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm
node --no-maglev wen/web/copy_wasm.mjs
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-verdict-wasm

# 5. Verify Mirror unit tests, EX9 offline replay, and static repository integrity gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --static-only

# 6. Query the full-history atlas, red cards (DE-01..DE-40), pieces, branches, and salvage snapshots
python3 -B -O history/query.py UmegakiDPI
python3 -B -O history/query.py --red-cards --limit 10
python3 -B -O history/query.py --branches kernel0 --limit 5

# 7. Launch the offline Living Wen WASM browser workbench (optional, requires Node.js)
node --no-maglev wen/web/serve_local.mjs
```

---

## Worked Examples: Small-Lake Fishery & Local Erasure Recovery

- **Small-lake fishery deadline ([`LandedCatch.lean`](formal/Dao/Core/Models/LandedCatch.lean) · [`LIVING-SEED.md`](docs/LIVING-SEED.md)):** After the second haul a small lake still has a breeding pair, yet closing the season itself costs a fish; to preserve a breeding pair, the fleet must close no later than after the first haul (`fisheryDeadline`).
- **Local dynamics, erasure, and recovery ([`AGENTS.md#generation`](AGENTS.md#generation)):** Two patterns on an infinite line look identical through a central window forever. Remove the same event in each: one recovers everywhere on the next tick while the other loses its center permanently ([`LocalRegeneration.lean`](formal/Dao/Core/Communication/LocalRegeneration.lean)). [`Continuation.lean`](formal/Dao/Core/Kernel/Continuation.lean) characterizes when a description survives adding questions and operations, and [`RepairEvidence.lean`](formal/Dao/Core/Communication/RepairEvidence.lean) derives exactly which sites become indispensable under arbitrary erasures — while leaving open how real readers form such agreements without being hand-supplied.

---

## What the Experiments Showed

[The register](empirical/TESTS.md) lists the runs with their outcomes and numbers. [The alignment ledger](docs/LOOP.md) says, claim by claim, what is proved, measured, runnable and still open. [Dead ends and retractions](history/archaeology/ledgers/dead-ends-and-retractions.zh.md) records what we no longer claim (in Chinese).

**What did not hold up**

- **Fixing one safety problem opened another.** We trained Llama-3.1-8B so that a targeted refusal would survive an attack, and it did. But the model then refused most harmless requests too. In a second version we added ordinary training data. That fixed the harmless requests, but on a separate test set the share of harmful requests it refused was `0.16`, against `0.74` for the untouched model, and `0.04` after the attack. A comparison model given the same data without the hardening also fell, to `0.32`. The first version had a pass mark for this; we had left it out of the second. The second version also missed its pass mark for general ability ([first version](empirical/llm/shared-latent-anchored-erasure/RESULTS.md), [second](empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md)).
- **Our causal oversight layer lost to one of its own parts.** On 120 unseen runs of a banking agent, it kept `0.883` of them both safe and useful. One rule from it used alone, which only tracks where each instruction came from, kept `0.958` ([results](empirical/agents/agentdojo-causal-oversight/RESULTS.md)).
- **A probe for whether a model can tell a test from ordinary work was reading our labels.** It separated the two kinds of prompt perfectly in 36 checkpoints from five model families. But each prompt began with a header naming its kind. With the headers removed, the score fell to `0.125` or lower in every checkpoint ([prompts](empirical/llm/real-llm-boundary-trials/probes.py#L30-L33), [replay and correction](empirical/llm/real-llm-gpu-followup/ERRATUM.md)).
- **Reviewing free prose by program did not work.** Several versions failed their tests. In the last one the planned comparison was inconclusive. On the 14 pairs that were pure prose, our added layer did no better than asking the model directly, so we withdrew the claim ([results](empirical/mirror/real-repo-incidents-v6/RESULTS.md)). Mirror's checks now cover structured records only; one command still suggests questions about a draft, and approves nothing.
- **Two sets of forecasts on outside data failed.** All five predictions on public human physiological data failed ([results](empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)). Our main rule for warning of severe declines in Bering Sea crab stocks missed both that occurred in the held-out years; two are also too few for a firm test ([results](empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md)).
- **We had said that communication made a new distinction form. It did not.** In a small game, a sender describes two-part objects and a listener picks them out. The sender's split into two parts was fixed from its inputs before the listener began to learn, and we had made one part `2.29` times larger than the other ([audit](empirical/synthetic/supply-swap-audit-v1/RESULTS.md)).

**What stands, within its limits**

- **The proofs.** The core uses no axioms. [The index](formal/INDEX.md) gives the standing of each module. Lean checks that a conclusion follows from its premises. It cannot check that the premises fit the world.
- **The tools.** [Open Mirror](mirror/README.md) checks digests and citations, and runs an action and its undo in a throwaway copy. Its action check only reminds; it stops nothing. [Wen](wen/web/README.md) is a language whose statements a small kernel checks, with some of them matched to Lean theorems.

**What is still open**

- Whether anything here helps real people or institutions change course in time. There has been no human trial.
- How something first comes to read a sign, to care about anything, or to correct itself.
- Whether real cases meet the premises of our theorems about advantages that become permanent and about the last moment to act. In our one real-world test of permanence, the shares of Bitcoin mining pools, they did not: every pool that passed one third fell back ([results](empirical/agents/q4-compounding-lockin-v1/RESULTS.md)).

---

## Navigation & Source Map (8 Top-Level Entries)

| Area | Entry Point | What You Can Inspect |
|---|---|---|
| **Alignment Honesty Ledger** | [`docs/LOOP.md`](docs/LOOP.md) | 11-row 4-leg verification ledger (receipts + open gaps) |
| **Normative Stance (`独 ⊭`)** | [`THEWAY.md`](THEWAY.md) | Explicit non-domination, agency, and open-future commitments (EN + ZH, zero Lean links) |
| **Full-Picture Docs & Papers** | [`docs/README.md`](docs/README.md) · [`COMMONS.md`](docs/COMMONS.md) | 8-row panorama, plain-language walkthrough (`LIVING-SEED.md`), <!-- auto:primary_papers -->17<!-- /auto:primary_papers --> papers, shared attribution |
| **Formal Proofs (Lean 4)** | [`formal/README.md`](formal/README.md) · [`docs/KERNEL.md`](docs/KERNEL.md) · [`formal/INDEX.md`](formal/INDEX.md) | 4-rank / <!-- auto:sub_namespaces -->22<!-- /auto:sub_namespaces -->-sub-namespace Lean 4 spine, 10-chapter math guide, auto-generated module index |
| **Empirical Scoreboard (`验 ⊭`)** | [`empirical/TESTS.md`](empirical/TESTS.md) · [`Health Audit`](empirical/EMPIRICAL-HEALTH-AUDIT.md) | Substrate-stratified GPU runs, agent trajectories, ecological defeats, `EX9` offline replay |
| **Open Mirror Tooling** | [`mirror/`](mirror/README.md) | Zero-dependency Python stdlib CLI (`verify-seed`), `127.0.0.1` UI, action gate, Dual-WASM bridge, MCP |
| **Wen (《文》) and its Offline Workbench** | [`wen/`](wen/web/README.md) · [`wen/bridges/`](wen/bridges/README.md) | A language meant to describe anything, with no use fixed in advance ([aim](wen/README.md#aim)). Today it checks what is written, with an offline workbench, zero-axiom Lean bridges and ledgers of what is still missing. The compilers that rebuilt themselves bit for bit belong to archived generations; the current Wen does not compile itself |
| **Living History & Raw Archive** | [`history/README.md`](history/README.md) · [`Offline Atlas`](history/archaeology/index.html) · [`Branches`](history/branches/README.md) | Inspectable historical pieces (`.ignore`-silent), retired formal vault (`RET-*`), unmerged branch overlays, archaeology, and read-only Git cold archives (`archive/v1-final`, `refs/salvage/*`) |
