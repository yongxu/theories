# Wave one of the frontier of wisdom: second reader's brief (rows FW1–FW8, 1 December 2026)

## What we are doing

The project maps 道理 / wisdom formally. Its invariants are proved in Lean 4 as laws, so that traditions, disciplines, humans and AI can check one common ground. Ren asked us to push the frontier of wisdom: to prove laws that many traditions hold and the stock did not yet state. Seven implementers have each written one new core module, and each compiles clean (Init-only, no axioms). You did not write any of it.

A green build checks the proofs. It does not check the telling. Your job is to read the Lean against what is said about it: by its docstrings, by the implementer's report, and by the board row. The project's rule 1 says statements must say what we mean. A theorem can compile and still prove something weaker, vacuous, or other than what its words claim.

## Your input

- **The module:** `tmp/frontier-wave1-1201/<ROW>/Becoming/<Module>.lean`.
- **The implementer's report:** `tmp/frontier-wave1-1201/<ROW>/REPORT.md`.
- **The board row:** `_process/board/rows/<ROW>.md`.
- **The reader's candidate:** in `tmp/frontier-2026-12-01/` (the row names which report).
- **The landed modules it imports or claims to make cases of:** in `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/`.

## What to check

1. **Each main theorem's statement against its docstring and the report's plain words.**
   - Are the premises as stated, and none vacuous? A premise that can never hold, or that already assumes the conclusion, fails this.
   - Is the quantifier right ("every", "some", "from some step on")?
   - Does it prove what the row claims, no more and no less?
2. **Each "makes X a case" or "reproves X" claim.** Is it literally a case or a reproof? Or only a reading, a restatement, or a parallel result?
3. **Walls.** Does each wall meet every other premise and fail exactly the one it names?
4. **Overstatements** in the docstrings, the report or the row. Quote each and give the corrected sentence.
5. **Ring direction.** The module must import no instances or applications module (the list is in `check_becoming.py`, names `INSTANCES` and `APPLICATIONS`).
6. **Whether a simpler statement or a join was missed**, if you see one. This is optional.

## Rules

- **Read only.** Write nothing; return your full report as your final message. Run no builds and no tests: the implementer's clean builds and the coordinator's rebuilds are the evidence, and the machine is shared and loaded.
- **Quote the Lean** where you judge it, by declaration name and line.
- **Rate each finding:** *must fix before landing* (a statement that says other than what it proves, or a false claim), *should fix* (an overstatement in prose), or *note*.
