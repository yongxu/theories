# Wave one of the frontier of wisdom: fixer's brief (1 December 2026)

A second reader has read your row's module against its docstrings, report and board row. Their report is `tmp/frontier-wave1-1201/<ROW>/SECOND-READ.md`. Apply it.

## What to do

1. **Fix every item rated *must fix* and *should fix*** in the module `tmp/frontier-wave1-1201/<ROW>/Becoming/<Module>.lean`, in the reader's corrected wording where it gives one.
   - Where the reader offers a Lean fix that makes the prose true (a weaker premise, a general wall in place of an instance, a stated lemma for an unstated form), prefer the Lean fix if it is cheap.
   - Otherwise correct the prose.
2. **Take the optional items** the reader marks as cheap and worth taking (walls, a literal case via an existing lemma). Skip anything large.
3. **Do not change what a theorem proves except to strengthen it or make it say what its words say.** Keep every theorem name that other files or the report cite, unless the reader asks for a rename. If you rename, update every use in the module.
4. **Rebuild through the queue until clean.** `unclean` must be empty and `with_axioms` `{}`.

```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming
/Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/frontier-wave1-1201/<ROW> Becoming.<Module>
```

Cap: 25 Lean runs. If leanq exits 75 (on hold), run it again; that does not count.

## Rules (as the implementer's brief, `tmp/frontier-wave1-1201/BRIEF.md`)

- **Write only the module file.** No other file anywhere: no git, no records, no board.
- **Core rules hold.** Init-only, no axioms, no Mathlib, and no import of an instances or applications module.
  - Avoid `omega`, `ac_rfl`, `simp` closing AC goals, `Nat.mul_left_comm` and `Nat.mul_assoc`: they bring in `propext` here. Use the Prelude's `mul_turn` and explicit rearrangements.
  - Avoid `rw [f]` with a recursive `f` that has an instance argument.
- **Rule 1.** Statements and docstrings say what is proved, under which premises.

## Return as your final message

- Each finding, with what you did (fixed in prose, fixed in Lean, or skipped and why).
- The new names of anything renamed or added.
- The last `scratch_build` lines (`unclean`, `with_axioms`, `theorems`) and the number of Lean runs.
- Any sentence of the report (`REPORT.md`) or the board row that the fixes make wrong, so the coordinator can correct it in the record.
