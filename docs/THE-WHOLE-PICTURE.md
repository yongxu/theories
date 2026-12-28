# The whole picture

*A first reading, about ten minutes. [中文版](THE-WHOLE-PICTURE.zh.md)*

This page says what the repository asks, what we found, and what we got wrong. It gives few figures on purpose: each one lives with the study or proof it belongs to, and the links lead there. When you want to go further, take [the map](README.md).

## What we ask

> ***生其所未生，而不绝其所由生*** — *let begin what has not yet begun, without cutting off the conditions by which it can keep beginning.*

Something succeeds. Does it renew what it depends on, or use it up? Can the people and AIs inside it notice while there is still time to change course? If that change was also a mistake, can those who come later discover it and change it again?

The question reaches into life, learning, language and physics. AI alignment is where it is most urgent now. Each area is judged by its own evidence, and depth in one is not counted as evidence for another.

## Two limits that hold throughout

**A record so far cannot always settle what comes next.** Two bays are fished empty by the end of the season. One will be full again next year and the other never. This season's records can be identical. If a safe course and an unsafe one share the same record up to now, an alarm that reads only that record and never raises a false alarm must miss the unsafe one ([proof](../formal/Dao/Core/Kernel/FiniteLog.lean)). Whether a real case contains such a pair has to be found out there. We write this limit `验 ⊭`.

**How things move does not say what to want.** When the same dynamics fit conflicting values, they cannot tell you which to choose ([proof](../formal/Dao/Core/Kernel/Boundaries.lean)). Our own commitments are stated separately, in [THEWAY](../THEWAY.md), and claim no proof. We write this limit `独 ⊭`.

## The centre of the proofs

A **unit** is a process, a window through which it is seen, and a guard, which is a condition it must keep. One operator takes the largest region inside the guard that is closed under a relation. With "one step", it gives where the guard lasts. Inside that, with "looks the same", it gives where a reader can tell that it lasts. With both at once, it gives where the guard lasts through any mix of steps and swaps between look-alikes ([one operator](../formal/Dao/Core/Kernel/OneOperator.lean)).

The proofs also look back. Call anything that shows something a place: a gauge, a person, a part of a machine. Draw which places each one depends on for what it shows next, and compare two histories. Wherever they differ, the difference can be followed back along the links, to the beginning or to a place the drawing does not explain: it differs there, though everything it depends on in the drawing was the same just before. That holds for any two histories and any drawing.

Now take two beginnings and something to be kept safe whichever of them is the real one, and suppose that no one course of acts, fixed in advance, keeps it safe in both cases. Acting on what one sees can then do so only if the ways are there: a difference can reach someone who sees it, what they then do can reach what is to be kept, and a difference can bear on it at that same moment. No amount of memory makes up for a missing way. This supposes that the drawing leaves nothing out and that chance plays no part, so that what each place shows next is settled by the places it depends on and by what is done; and that what serves from the one beginning can at least be done from the other ([Differences](../formal/Dao/Core/Communication/Differences.lean), which rests on [Link](../formal/Dao/Core/Kernel/Link.lean)). Having the ways does not mean that the difference gets through.

We supply the process, the window, the guard and the actions. For looking back we also supply the drawing, who sees what, and what is to be kept. Where any of these come from is largely open here. Whether units compose, and whether a vocabulary is ever final, have premises of their own and do not follow from the operator above. [The Lean guide](../formal/README.md) gives the reading order.

## What stands, and how far

- **The proofs.** The core uses no axioms beyond Lean's own rules. Lean checks that a conclusion follows from its premises. It cannot check that the premises fit the world, or that our words match the statement. [The index](../formal/INDEX.md) gives each module's standing, including which ones a second, independent checker has confirmed for the present source. See the [2026-12-27 bounded formal-closure report (Chinese)](design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md) for the three-part closure summary (including <!-- auto:total_pinned_count -->136<!-- /auto:total_pinned_count --> signature-pinned contracts [<!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> Tier-S + <!-- auto:extension_pinned_count -->114<!-- /auto:extension_pinned_count --> Tier-E] and <!-- auto:nanoda_v3_verified -->300<!-- /auto:nanoda_v3_verified --> `VERIFIED` second-kernel receipts [<!-- auto:nanoda_v3_total -->304<!-- /auto:nanoda_v3_total --> entries in `strict_module_receipts.json`, including <!-- auto:nanoda_v3_import_only -->4<!-- /auto:nanoda_v3_import_only --> `IMPORT_ONLY`], while preserving `验 ⊭`, `独 ⊭`, and `L11`–`L13` `open`).
- **Wen (《文》).** A small kernel checks what is written in it, and some of its statements are matched to Lean theorems. It does not yet read ordinary prose. [What it is for, and what it cannot do](../wen/README.md#aim).
- **Open Mirror.** It works for structured things: digests, citations, and whether an undo really restores the files when it is run in a throwaway copy. It has not been shown to judge ordinary prose. [Guide](../mirror/README.md).
- **Programs written out from Lean.** Two small zero-import, zero-float WebAssembly modules are generated by Lean programs and wired into the runtime with zero-axiom refinement proofs within stated bounds: [the verdict microkernel `daoli_verified_verdict.wasm`](design/l4-verified-wasm-refinement.zh.md) and [the 21-constructor governance executor `daoli_verified_gov_exec.wasm`](design/l4-verified-gov-exec-wasm.zh.md) (both in Chinese, including action-overflow fail-closed closure, the dual-WASM step contract, authoritative runtime wiring, and 4-way step-by-step parity). Two experimental zero-caller modules (the legacy `DCERT\x01` parser and the P3-A [`daoli_verified_xing.wasm`](design/p3-verified-xing-wasm.zh.md) checker) were archived on 2026-12-27 under [`history/verified-wasm-experimental-20261227/README.md`](../history/verified-wasm-experimental-20261227/README.md). The host and WASM engine, compilers, operating system, hardware, external clocks, and cryptographic checks remain outside the proof. So is anything lost when ordinary prose is turned into structured input.
- **`agent_guard` (Phase 2 operational preview, not yet externally validated).** A zero-dependency Python 3.11+ local agent safety scaffold (`tx` macOS APFS clones and Seatbelt sandbox, `cap` HMAC-SHA256 capability proxy [CLI `cap serve` defaults to dry-run `executor=None`], and `verify` sandboxed counterexample witnesses). Currently **zero** external-world alignment `PASS`es; see [guide](../agent_guard/README.md).

## What did not hold up

We keep the failures in view because they changed our minds more than the passes did.

- **Fixing one safety problem opened another.** We trained a model so that one refusal survived an attack. The model then refused far fewer harmful requests of other kinds, and our own pass rules did not cover that loss ([results](../empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md)).
- **Our guard for AI agents lost to one of its own parts.** Simply tracking where an instruction came from did better than the whole apparatus ([results](../empirical/agents/agentdojo-causal-oversight/RESULTS.md)).
- **A probe seemed to show that models know when they are being tested. It was reading our labels** ([correction](../empirical/llm/real-llm-gpu-followup/ERRATUM.md)).
- **We said that two agents had formed a distinction by communicating. They had not.** We had fixed it beforehand ([audit](../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)).
- **Most forecasts on outside data failed**, for fish, crabs, beetles, economies and software.
- **An extra layer for judging free prose showed no gain.** We withdrew the claim ([results](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)).
- **A study of security bugs rested on wrong labels.** The files had been locked and the replay was exact, yet the labels were false ([retraction](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)).
- **Standing update (2026-12-27).** Three unopened external tests did not pass fair baselines: provenance tracking (`B5c`, [results](../empirical/agents/b5c-agentdojo-multisuite-v1/RESULTS.md)), Mirror auto-extraction (`MIR-EXT-1` custom extractor [v1](../empirical/external/mir-ext-1/RESULTS.md); Focus 2 unmodified live extractor `MIR-EXT-2` [v2](../empirical/external/mir-ext-2/RESULTS.md), [v2 erratum](../empirical/external/mir-ext-2/ERRATUM.md)), and the layered review committee on real OSS code (`Q11-REAL-OSS-V1`, [results](../empirical/agents/q11-real-oss-v1/RESULTS.md), [erratum](../empirical/agents/q11-real-oss-v1/ERRATUM.md): `RBV12` witness was a missing-`__build_class__` harness artifact leaving `11/12` genuine `H` witnesses + `1` artifact, and `6/16` `real_clean` items use crash/type-only `weak_oracle` checkers). Deconfounded `eval_awareness_v3` (`0/7`) and `EX2 v3` (`0/16`) were both falsified and stopped ([results](../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)), `META-REV-CONTACT2-V1` was downgraded to `PARTIAL` ([erratum](../empirical/external/meta-revision-contact2-v1/ERRATUM.md)), and classical-Chinese/`wenyan` linguistic-advantage claims (`CGG4`, `SHARED-ROOTS-CODE-V1`, `COMPOSITIONAL-DISAMBIGUATION-V1`, etc.) are retired. See [Phase 1 closure and paradigm pivot (Chinese)](PHASE1-CLOSURE-AND-PIVOT.zh.md) and the [full empirical failure postmortem (Chinese)](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md).

[What the experiments taught us](../empirical/README.md) goes through all of this by question. [The alignment ledger](LOOP.md) gives each alignment claim its answer. [The list of dead ends](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) (in Chinese) records what we no longer claim.

**Where several lines now stand.** These are results so far, or decisions Ren has made. They are not bans, and new grounds can reopen any of them. The search for matched security bugs stopped at its sixth version, by Ren's decision. There is no present reason to add another layer for free prose. No trials with people or real institutions are planned for now, also by Ren's decision, and no machine log here measures whether a person understood.

## What is still open

1. **How a new distinction begins.** Can a system come to tell apart what it could not, and keep that ability, when nobody has supplied the menu, the parts or the questions?
2. **How care survives growth.** Our models kept it going only with rules or boundaries that we had put in.
3. **Whether being right arrives in time.** Can evidence that someone has recognised change what a real organisation does before the deadline?
4. **What lies outside the proofs.** Whether real cases meet our premises, and what is lost when ordinary words become formal statements.

## Check some of it yourself

You need Python 3.11 or later. The commands work offline from the repository root and change nothing.

```bash
# 1. Read one study's verdict together with its limits
python3 -B -O -m mirror cite empirical/mirror/real-repo-incidents-v6/RESULTS.md
```

One line, with `verdict=MIXED` and the reasons it is only mixed.

```bash
# 2. Catch a real change to files that were supposed to be frozen
python3 -B -O -m mirror collab-lighthouse --range 01ff72d103~5..01ff72d103
```

Two breaches of a frozen archive, from our own history. The command exits with 1 because it found something.

```bash
# 3. Recompute a model study from its stored outputs
python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
```

Three lines that begin with `[CHECK PASS]`.

```bash
# 4. Check that no retracted module is imported by the proofs others build on
python3 -B -O formal/scripts/check_architecture.py
```

No output means that it passed.

```bash
# 5. Check links, privacy and the ledgers across the whole repository
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

A report that ends with `overall_ok`. It takes longer than the others.

These read what is stored. They do not rebuild the proofs or rerun the experiments.

**Next:** [try a judgement yourself from the stored readings](LIVING-SEED.md#is-it-still-timely), or [use the proofs and tools](SDK.md).
