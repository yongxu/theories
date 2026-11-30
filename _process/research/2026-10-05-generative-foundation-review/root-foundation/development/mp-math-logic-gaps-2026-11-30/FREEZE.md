# How the lane briefs of row MP are frozen (30 November 2026)

Each lane folder `lanes/<lane>/` holds two files:

- `SCOUT.json`: a read-only scout's sweep and proposals.
- `CRITIC.json`: an independent critic's attack on those proposals.

Together with `BRIEF.md`, the rules below and the lane's own line in `LANES.md`, they are the frozen brief. The implementer reads all of these before writing any Lean.

1. **The critic's decisions govern.**
   - `cut`: do not build it. If it is a re-packing of a stock law, say that in the module docstring and point to the stock law.
   - `modify`: build the `amended_statement`.
   - `keep`: build the scout's statement.
   - Where the critic names a stock theorem the proof must call, the proof calls it (by proof term), and the docstring says so.
2. **What the critic says the scout missed** is in scope where it is a join to a landed law or a better target than the scout's.
   - Build the ones that do the most work within the cap.
   - Report which you took and which you left, and why.
3. **Tests.** Where the critic's `test_verdict` amends the scout's test, the amended test is the frozen one. A test met only by construction (an `rfl`, or a call made only to pass) does not count; say so if that is all that is left.
4. **Already in the stock.** Cite it in the docstring and do not reprove it. A theorem whose statement is a stock theorem with renamed variables is not written.
5. **Stacking on another row's unlanded work** is allowed only on a committed SHA the scout or critic names. Copy the file byte for byte with `git -C /Users/ren/theories show <sha>:<path>` into your overlay, record its sha256 in your report, and edit nothing in it. Prefer not stacking where a landed law does the same job.
6. **Wrong can mean not at the end** (Ren, 29 November). If a frozen statement turns out false, do not just narrow it.
   - Find the form that holds and push it to its end: the exact condition, an iff, or the witness that stops it.
   - Report the original as failed, with the counterexample checked in Lean.
7. **Caps.**
   - About 25 Lean runs per lane, through the queue only.
   - Report at most 400 words, plus the theorem list.
   - Core modules must end with `unclean: []` and `with_axioms: {}`. Mathlib files compile clean, with no `sorry` and no `private`.
8. **Names and docstrings** say what is proved, with its premises. A theorem is named after a classical result only when its statement is that result.
