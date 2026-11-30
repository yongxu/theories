# Wave one of the frontier of wisdom: implementer's brief (rows FW1–FW8, 1 December 2026)

## What we are doing

The project maps 道理 / wisdom formally: its invariants are proved in Lean 4 as laws, so that different traditions, disciplines, humans and AI can check one common ground. The wisdom store keeps sayings from every tradition beside the laws they bear on. Ren asked us to "keep pushing the frontier of wisdom", and on the frontier the readers found claims about the dynamics that many traditions hold and no law yet proves. He said "Yes, start wave one". Your row is one of these candidate laws. The traditions point; the proof decides. If the statement is false as written, find where it holds and where it fails, and prove that instead. That is a result too.

Read first:
- `AGENTS.md` (the rules; rule 1: the Lean first, its statements must say what we mean);
- your row: `_process/board/rows/<ROW>.md`;
- your candidate in the reader's report named below, in `tmp/frontier-2026-12-01/`. Its statement, proof sketch, nearest records, and what would count against it are there.

## Where you write

Only in your overlay: `/Users/ren/theories/tmp/frontier-wave1-1201/<ROW>/Becoming/<Module>.lean`, plus one report file `/Users/ren/theories/tmp/frontier-wave1-1201/<ROW>/REPORT.md`. Write nothing else anywhere: no git command that changes anything, no edits to landed modules, no records, no board.

The Lean root is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming`, with landed modules in `Becoming/`. Read whatever you need there.

## How you build (the machine is shared and loaded)

Build only your module, through the shared queue:

```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming
/Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/frontier-wave1-1201/<ROW> Becoming.<Module>
```

- A clean module prints `unclean` empty and `with_axioms` `{}`. Both are required: the core is Init-only with no axiom at all (no `Classical`, no `propext` beyond `.injEq`, no `sorry`, no `native_decide`, no Mathlib).
- If leanq exits 75 (on hold), run the same command again. It does not count against your cap.
- Cap: 60 Lean runs. Never call `lake`; never run a full build or tests.

## Rules for the Lean

- **Ring direction.** A core module may not import an instances or applications module: `Becoming.Hexagrams`, `HexagramPlaces`, `HexagramCommuting`, `HexagramLaws`, `HexagramSites`, `HexagramSequences`, `PlaceTransitionNets`, `RoomNet`, `RoomRuns`, `ReaderRebuilding`, `RuleRebuilding`, `SinkTriangleFirings`, `Dispatch`, `GuardHorizon`, `ResponseLearning`, `Coverage`, `SeedReach`, `ScopedReach`, `OpenedCorrection`. Import only what you use.
- **Generated constants.** `rw [f]` with a recursive `f` that has an instance argument can generate `f.congr_simp` on `Quot.sound`, an axiom. Use `change` to the definitional step, or `simp only [f]`/`unfold`, and confirm `with_axioms` is `{}`.
- **Statements say what we mean.** Each main theorem gets a docstring in plain English: what is proved and under which premises, and which landed law it makes a case or extends (by Lean name). Where a premise is needed, give a wall: a small witness showing the conclusion fails without it, if it is cheap.
- **Reuse.** Prove by the landed laws where they fit, and say so. A reader prefers the proof that makes an old result a case of the new one.
- Natural numbers and counts, as the neighbouring modules do. If a reader's sketch uses reals, find the counting form.
- Constructive where the statement allows. If a step needs a search, bound it explicitly.

## Your report (REPORT.md, and the same text as your final message)

1. The theorems proved, by name, each with its statement in plain words and its premises.
2. What did not go through, and exactly where it stopped. If the candidate was false as written, the counterexample and the corrected statement.
3. The landed laws it makes cases of, or uses.
4. Walls proved.
5. The last scratch_build output lines (`unclean`, `with_axioms`) and how many Lean runs you used.
6. Any sentence in the reader's report or the row that the Lean shows to be wrong or overstated.

Keep to the truth of what is proved: "proved" only for what compiles clean; everything else is "argued" or "not reached".
