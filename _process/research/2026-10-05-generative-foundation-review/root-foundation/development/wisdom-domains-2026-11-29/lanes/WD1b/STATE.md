# WD1b state (30 Nov, 03:40 WIB; held until train TR-30N is on main)

- `overlay/Becoming/RuinAndTime.lean`: 665 lines, 34 theorems, 37 declarations, empty axiom report (`build.json`, rebuilt 30 Nov 03:3x after a comment-only edit). The 22 earlier statements are unchanged. One proof step (`Nat.pow_succ`) was fixed by the coordinating session at 02:16. The head comment's zero-grid and uncapped-stake sentences now say "one step", which is what `numeraire_walls` proves.
- **One telling.** `REPORT.md` (the builder's, as written), `record.json` and `HOME.md`. The record and the paragraph were merged on 30 Nov by a session that wrote neither draft (Ren's "resolve problem elegantly"), reading both against the Lean:
  - statement: keeps the course-order law beside the two new laws, with "on a share tending to one" and "at each fixed horizon" (300 characters);
  - laws: the builder's exact count forms for `kelly_numeraire` and `below_every_fraction`, the writer's wording for the stake rule, "no edge or grid premise";
  - boundaries: eight items. The copied-draw and identical-factor boundaries share one item under their witness `boundaries` (both drafts had moved the tie to `fraction_without_gap`, which does not prove it); the no-gap wall has its own item; the two one-step walls are one item; the fixed-horizon scope (not Breiman, not almost-sure ruin) is an item;
  - dependencies: the writer's two additions stand; `ConditionalWeights.mass_eq_total` and `mass_mono` are each declared by the record named;
  - `HOME.md`: the neighbours' shape with the Lean names, 180 words; 留有余地 kept; the 8/27 wall, the floor wall and the attained case are left to the record;
  - `check_enum.py` was re-run and passes.
- `superseded/` keeps both drafts, the writer's report and the earlier build output. Nothing was deleted.
- **Owed after the train lands.**
  1. Rebase onto main's `RuinAndTime` and rebuild.
  2. Then the next train (core receipt, record status, home paragraph into its chapter).

## 30 Nov, after the independent read (FINDINGS.md)
The coordinating session applied fixes 1–12: Kelly as the proportional allocation at every p, q; the docstring's Markov form and "not Breiman"; "fully invested, at fixed odds"; "a consequence of holding back"; what the enumeration counts test; joins labelled; the uncapped wall's reason. Only comments and tellings changed; the Lean recompiles below. Note on finding 14: `fraction_without_gap` does prove the identical-factor tie for holding factors at every p, q, c, n; the record's witness stands.
