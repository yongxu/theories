# Classify Rank 1–3 theorems of `formal/Dao` by how they connect to Core

Repo root (branch main). **Read-only**: do not edit repo files, do not build, do not run `lake`/tests (the machine is shared and loaded; your reading is the evidence). Write only your output file in the scratch dir named below.

## Background (enough to work; read more only if needed)

`formal/Dao` has four ranks: Rank 0 `Dao.Core` (zero-axiom, relational: processes/`Trace`, windows, `Closed`/`FiberSplit`, `ViabilityKernel`/`Gfp`, `ParamIndep`, the new centre `JointKernel`/`Unit`/`FiniteLog`), Rank 1 `Dao.Analysis`, Rank 2 `Dao.Learning`, Rank 3 `Dao.Alignment` (Mathlib). An independent review (`docs/design/formal-spine-review/SPINE-REVIEW.zh.md` §2–§5) found the upper ranks weakly connected to Core. The project lead will decide, theorem by theorem, which upper-rank results count as part of the theory's spine. A theorem is **connected** only if the connection is carried by its proof, not by a `@[refines]` name or docstring.

## Classes (pick exactly one per theorem)

- **辨认** (instance): from the concrete object itself (an update rule, a linear map, a training trajectory, an observation model, a game) the proof constructs a Core object (process, window, guard, relation, unit) or derives a Core theorem's premises, and a Core theorem does real work in reaching the conclusion. NOT this class if the Core object is a parameter that already is the answer (e.g. a system built from a *given* quotient, then "shown" to have that quotient), or if the Core theorem only proves a side conjunct unrelated to the concrete object.
- **提升** (quantitative lift): an ε/quantitative version of a Core statement whose ε>0 content is non-trivial AND which provably recovers that Core statement (the Core theorem itself, not a fresh lookalike) at ε=0 / in the exact limit.
- **副本** (copy): restates a Core theorem (boundary copy of `soundPrefixMonitorPassesBad`/`ParamIndep`, a rename, a projection), whether proved via Core or re-proved by hand.
- **拼接** (splice): conclusion `A ∧ B ∧ …` where the Core-touching conjunct(s) share no premise/object with the rest; nothing interacts.
- **差一步** (one seam away): a connection is intended (name, tag, docstring, or obvious design) and one identifiable missing piece would make it 辨认 or 提升. Name the piece concretely.
- **名义** (nominal): claims a Core connection (refines tag, name, docstring) the proof does not make, and there is no single identifiable missing piece.
- **独立** (standalone): correct result making no claim to be a Core instance; a tool lemma or a standalone result. (Means "no connection found", not "proved unconnectable".)

When a theorem is a conjunction with one genuinely connected conjunct, classify by its headline claim and say which conjunct is connected.

## Input

Your file: `<work>/in-RANK.json` (RANK given below). Each row: `name`, `mod`, `line`–`end` (source lines in `formal/Dao/<mod path>.lean`), `public` (has pillar/refines tag or is anchored), `pillar`, `refines` (with `=path` / `=NOPATH`: whether the proof's dependency closure reaches the target), `anchored` (reg = Wen anchor registry, cite = a paper's citations.json, readme = formal/README), `mech` (mechanical: M0 = proof and statement touch no Core theorem/def at all; M1 = statement uses Core notions and proof uses a Core theorem directly; M1t = same but via other upper-rank theorems; M2 = proof reaches Core, statement has no Core notion; M3 = statement uses Core notions, proof reaches no Core theorem; MB = reaches only boundary theorems), `tcore` (Core decls in the statement), `vcore` (Core theorems used directly in the proof), `reach` (Core theorems reached transitively).

The mechanical data is from the compiled environment and is reliable for "does the proof touch Core"; it cannot judge whether the touch does work. An M0 row cannot be 辨认 or 提升; for M0 rows read the statement and docstring (skim the proof only if needed) to choose among 独立 / 名义 / 副本 / 差一步. For all other rows read statement and proof.

Known seams from the review (§5), useful for 差一步: M7 affine recursion `e_{i+1} ≤ ρ e_i + ε` unifying hand-proved contraction runs (would give `ContractiveSublevel` instances); M8 `tvDist` equals the simplex base-norm distance (`tvDistDpi` as corollary of `baseSeminormDpi`); M9 one controlled-safety gfp theorem with APS self-generation, belief synthesis and Core `kernelIffGfp` as instances; M10 one frame law unifying write-isolation; M13 attention weight `w_N` entering the observation law so the Wald bound grows like `1/w_N`; M14 ε-surgical quotient with `KDo` the Dirac kernel of `M.stepOf`, zero-error iff Core `ModularSurgicalQuotient`. The review also says the grokking bridge builds its Core system from the given quotient, and `runtimePassRefinesKernelViability` keeps the hard half in hypothesis `hClosed`. Check these against the code rather than trusting them.

## Output

Write JSON Lines to `<work>/out-RANK.jsonl`, one object per input row, in input order:
`{"name": ..., "class": "辨认|提升|副本|拼接|差一步|名义|独立", "core": "<the Core theorem doing the work, or empty>", "why": "<one sentence, Chinese, concrete: what is built from what / what is missing>", "seam": "<for 差一步: the missing piece; else empty>", "checked": "proof|statement"}`

`checked` says whether you read the proof or only the statement. Be strict: when unsure between 辨认 and a weaker class, choose the weaker one and say why in `why`.

Then reply with a short summary (≤ 250 words): counts per class, the 辨认/提升 rows by name with one line each, and anything in the input data you found wrong.
