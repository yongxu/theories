# The whole picture

*A first reading, about ten minutes. [中文版](THE-WHOLE-PICTURE.zh.md)*

This page says what the repository asks, what stands in each of its three layers, and what failed. Live counts are not repeated here: check [the formal module index](../formal/INDEX.md) for current Lean modules, receipts, and contracts, and [the alignment ledger](LOOP.md) for the live verdict on every claim. To go further, take [the map](README.md).

## What we ask

> ***生其所未生，而不绝其所由生*** — *let begin what has not yet begun, without cutting off the conditions by which it can keep beginning.*

When something succeeds, does it renew what it depends on, or use it up? Can the people and AIs inside it notice in time to change course? If that change was also a mistake, can those who come later discover it and change it again? Each area is judged by its own evidence; depth in one is not counted as evidence for another.

## Layer 1: Irreducible Kernel

- **One operator.** A unit is a process, a window through which it is seen, and a guard it must keep. [`OneOperator.lean`](../formal/Dao/Core/Kernel/OneOperator.lean) takes the largest region inside the guard closed under a relation: under "one step" it gives where the guard lasts; inside that, under "looks the same", where a reader can tell it lasts; with both at once, where it lasts through any mix of steps and look-alike swaps.
- **Looking back along differences.** Draw which places each place depends on for what it shows next, and compare two histories. Wherever they differ, the difference traces back to the beginning or to a place the drawing leaves unexplained. Assuming nothing is left out and chance plays no part, if no fixed course of acts works from both beginnings, acting on what one sees requires a path from a difference to the viewer, a path from their act to what is kept, and a difference bearing on it then ([`Differences.lean`](../formal/Dao/Core/Communication/Differences.lean), built on [`Link.lean`](../formal/Dao/Core/Kernel/Link.lean)). Having a path does not mean the difference gets through.
- **Two limits that hold throughout:**
  - **`验 ⊭` (finite logs do not certify the future):** If a safe and an unsafe admissible run share the same record up to now, an alarm reading only that record with no false alarms must miss the unsafe one ([`FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean)). Whether a real case holds such a pair must be checked in the field.
  - **`独 ⊭` (dynamics do not entail ought):** When the same dynamics fit conflicting values, they cannot say which to choose ([`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean)). Our own commitments sit separately in [THEWAY](../THEWAY.md) and claim no proof.

We supply the process, window, guard, actions, and drawing. See [the Lean guide](../formal/README.md) and [the module index](../formal/INDEX.md).

## Layer 2: Conditional Sovereign-Free Corridors

**Universal inevitability is retired:** every model below is a **conditional** corridor under explicit premises, not an inescapable fate, and does not certify that real systems meet those premises. Where no sovereign enforcer exists ($P_{\max} = 0, B_K = 0$), Tier-E conditional models group into five core structural mechanisms (see the [Sovereign-Free Alignment Theory hub (Chinese)](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md)):

1. **Race and verification/brake latency.** When growth outpaces verification or braking windows, viability breaks and lag induces prefix blindness ([arms-race paper (Chinese)](papers/why-arms-race-breaks-alignment/paper-zh.md)).
2. **Conflict variety vs. linear awareness capacity and lag collapse.** Exponential conflict variety hitting linear awareness capacity triggers pigeonhole walls and lag feedback ([`ConflictVarietyWall`](../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean), [`AwarenessCapacityCollapse`](../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean), [`TimeVaryingDataRate`](../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)).
3. **Endogenous drift and revision affordability.** Drift, revision cost, and write-graph cuts govern whether a system can afford self-revision or enters an irreversible hard lock ([`RevisionAffordabilityUnderDrift`](../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean)).
4. **Correlated/captured dual channels and discrete audit games.** Shared upstream taint blinds both channels at once; uncommitted audit games admit mixed equilibria and credibility squeezes ([`OversightGameBoundaries`](../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean), [`CorrelatedAuditCapture`](../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean)).
5. **Structural host coupling, free-rider containment, and reversible regeneration.** Exposure coupling binds host survival, caps contain free-riders, and regeneration governs reversibility; cross-pillar coupling lives in [`SovereignFreeCoupledBridge`](../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) (alongside concurrent-game upgrades [`EndogenousSelfBoundary`](../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean), [`ReversibleAnarchyRegen`](../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean), and single-reserve [`UnifiedSharedReserveDynamics`](../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean)).

**Two Stage-0 stop gates (preventing duplicate work):** the endogenous *meta-attractor* / self-audit selection model closed as [`NO-GO / answered-stop`](design/STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md), and the continuous-time coupled-viability sketch closed as [`ANSWERED_STOP_PRIOR_ART`](design/COUPLED-VIABILITY-SKETCH-GATE.zh.md) (both in Chinese).

**Tool and runtime boundaries (outside the proofs):**
- **Wen (《文》) and Open Mirror.** Wen checks structured statements with a small kernel and does not yet read ordinary prose ([scope](../wen/README.md#aim)). Open Mirror handles digests, citations, and sandboxed undo checks; it has not been shown to judge free prose ([guide](../mirror/README.md)).
- **Lean-generated WASM and `agent_guard`.** Two zero-import, zero-float WASM microkernels ([verdict](design/l4-verified-wasm-refinement.zh.md), [21-action governance executor](design/l4-verified-gov-exec-wasm.zh.md), in Chinese) carry zero-axiom refinement proofs within stated bounds; host engines, compilers, OS, hardware, clocks, and cryptography stay outside the proof. [`agent_guard`](../agent_guard/README.md) is a stdlib-only local preview scaffold (`tx`, `cap`, `verify`), not yet externally validated.

## Layer 3: Honest 3-Shelf Reality Ledger

Keep the three empirical contact shelves strictly separate; **do not count author-built benchmarks as external-world passes**:

| Shelf | Current representative verdicts | Limits and caveats |
| :--- | :--- | :--- |
| **`external-world`**<br>(real public data, repos, human labs) | • **`AGENTGUARD-DUALCHANNEL-V1`: `MIXED`** (`K1=PASS, K2=FAIL, K3_vs_A=PASS, K3_vs_B=PASS`, [results](../empirical/agents/agentguard-dualchannel-v1/RESULTS.md))<br>• **`COMMONS-OVERSIGHT-V1`: `MIXED`** (`G0=PASS, H1a=PASS, H1b=DEFEATED, H2=PASS`, [results](../empirical/human/commons-oversight-v1/RESULTS.md))<br>• Three unopened external tests failed: `B5c`, `MIR-EXT-1`/`2` (plus `MIR-WL-EXT-1`/`2`), `Q11-REAL-OSS-V1`<br>• **External-world positive alignment-intervention `PASS` = `0`** | `AGENTGUARD-DUALCHANNEL-V1` ties diagnostic `ArmA2_StepLog_PathAware` (`p=1`); `COMMONS-OVERSIGHT-V1` sees `H1b` defeated, total-punishment confounding, and `renewable_cpr_subleg = SUPPLY_LIMITED`. |
| **`external-model`**<br>(open-weight LLMs / external benchmarks) | • Deconfounded `eval_awareness_v3` (`0/7`) and `EX2 v3` (`0/16`) **falsified and stopped** ([results](../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md))<br>• `ASTRA-GATE0-COMPRESSION-V1`: **`DEFEATED`** ([results](../empirical/agents/astra-gate0-compression-v1/RESULTS.md))<br>• Anchored refusal erasure kept one refusal while general harmful refusal fell `0.74 → 0.16` | Earlier probes read prompt headers ([erratum](../empirical/llm/real-llm-gpu-followup/ERRATUM.md)); `L8` remains `undecided / stopped`. |
| **`author-built` / `author-harness`**<br>(self-built scaffolds & sandboxes) | • **`AGENT-GUARD-ENVELOPE-V2`: `PASS`** ([`author-harness`](../empirical/agents/agent-guard-envelope-v2/RESULTS.md))<br>• **`SUSTAINED-REVERSIBILITY-V1`: `PASS`** ([`author-built`](../empirical/mirror/sustained-reversibility-v1/RESULTS.md)) | Useful for engineering envelopes and boundary counterexamples only — **never** a substitute for external-world evidence, and does **not** close `L10–L13`. |

**Key defeats kept in front:** our agent guard lost to one of its own parts ([AgentDojo](../empirical/agents/agentdojo-causal-oversight/RESULTS.md)); an allegedly emergent distinction was pre-supplied ([audit](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)); the extra layer for free prose was withdrawn ([results](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)); a vulnerability study rested on false labels ([retraction](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)); most forecasts on outside data (fish, crabs, beetles, economies, software) failed. See [Phase 1 closure and paradigm pivot (Chinese)](PHASE1-CLOSURE-AND-PIVOT.zh.md), the [empirical failure postmortem (Chinese)](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md), [the alignment ledger](LOOP.md), and [dead ends (Chinese)](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md).

**Live ledger standing (matching [`docs/LOOP.md`](LOOP.md)):** **`L10–L13` remain `open` / limited** (`L10` open for external structured checks, free prose & wenyan retired; `L11` `Q6` defeated, paid runs paused; `L12` `Q11` untested on spontaneous capture, paid runs paused; `L13` synthetic `Q14` stopped, external `Q14` frozen under `Option E-C` at `0/29 SUPPLY_LIMITED`).

**Where several lines now stand.** These are results so far, or decisions Ren has made. They are not bans, and new grounds can reopen any of them. The search for matched security bugs stopped at its sixth version, by Ren's decision. There is no present reason to add another layer for free prose. No trials with people or real institutions are planned for now, also by Ren's decision, and no machine log here measures whether a person understood.

## What is still open

1. **How a new distinction begins (`L13`).** Can a system tell apart what it could not, and keep that ability, when nobody supplied the menu, parts, or questions?
2. **How care survives growth (`L11`–`L12`).** Our models kept it going only with rules or boundaries that we put in.
3. **Whether being right arrives in time.** Can evidence someone has recognised change what a real organisation does before the deadline?
4. **What lies outside the proofs.** Whether real cases meet our premises, and what is lost when ordinary words become formal statements.

## Check some of it yourself

Python 3.11+ required. Offline from the repository root; changes nothing:

```bash
# 1. Read one study's verdict together with its limits
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md
# 2. Catch two real breaches of frozen files in our history (exits 1 by design)
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103
# 3. Recompute a model study from stored outputs (three [CHECK PASS] lines)
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
# 4. Confirm no retracted module is imported by the spine (no output = pass)
python3 -B -O formal/scripts/check_architecture.py
# 5. Check links, privacy and ledgers across the repo (ends with overall_ok)
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

These read what is stored; they do not rebuild proofs or rerun experiments.

**Next:** [try a judgement yourself from the stored readings](LIVING-SEED.md#is-it-still-timely), or [use the proofs and tools](SDK.md).
