# Wave one of the frontier of wisdom: what the train does with this payload

*AI-written, 1 December 2026. Worktree `.claude/worktrees/ws-build-20261130`, branch `claude/fw-wave1-20261201`, cut from main at `48ed9fba8b`. Rows FW1, FW2, FW3, FW5, FW6, FW7 and FW8 (FW4 is not in this wave). Uncommitted when written; the coordinator commits.*

## What the payload proves

Seven core leaves, each `Init` only with every axiom report empty, each built, read once by an independent reader, and fixed after that read (the reports, reads and fixes are in this folder, one subfolder per row):

| Row | Module | What it proves, in one line |
|---|---|---|
| FW1 | `Becoming.RingTurns` | on a ring of links on a band, the loop's sign is the parity of its reversing links; an even loop returns every condition one circuit later, an odd one two circuits later, each from a stated step on, both bounds attained; the one-link ring is `RunTurns.reversing_period_two` and `BandRest.rests_on_band` |
| FW2 | `Becoming.CascadeError` | members hearing earlier acts in turn (a lead of two, else their own reading) cascade from a member that depends on the world; the majority of acts errs strictly above `q²/(p²+q²)` at every size and tends to it, while the majority of own readings falls below it and, for `q ≤ p`, never errs more |
| FW3 | `Becoming.AnsweredBreach` | on any course of all-or-nothing giving, a pair each answering the other's withholding within `d` has one in every window after a withholding and never settles into giving together; a decided return leaves its last withholding unanswered; families, chains and loops of waits; landed `Withholding` and `WindowedWaiting` laws read as cases |
| FW5 | `Becoming.ExcessElsewhere` | in a balanced flow whose whole gains nothing over a stretch, a family raised above its start with the slack brings a condition beyond below a bearer's need and, where activity needs support, ends the bearer; so the cap of `Web.FitsBand` is derived |
| FW6 | `Becoming.BalancedRuin` | on unit steps of equal weight, in counts: reflection exactly, the stopped mean kept, exit from a band, ruin in time once `n > (2·r·m)²`, and under weights `p`, `q` a reaching share at most `(q/p)ᵐ` |
| FW7 | `Becoming.PooledDraws` | pooling independent draws keeps the mean, defers ruin without escaping it, gains nothing from copied draws, and raises the typical block strictly (`n ≥ 2`, `p, q > 0`, positive `u ≠ d`), which can turn growth's sign; a finite-alphabet typical order of which `RuinAndTime.typical_order` at positive factors is a case |
| FW8 | `Becoming.KeptAllAlong` | a holding kept all along a line of generations (a premise: no fall of more than `h` so far) has a floor `1 − (d/u)^(h+1)` where `d < u`, is lost in time at or below the tie, and its share bounded below holds exactly when `d < u`; endpoint laws do not see keeping |

The modules' own heads are the full statements; the index entries in `Becoming.lean` say the same in a paragraph each.

## On the branch

- **Seven new core leaves** in `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/` (sha256 of the files built):
  - `RingTurns.lean` `95663365df8cf4e034cf9b8d140862675d8d76969a454315ca9dc818abbfaba2`, importing `RunTurns`, `LoopReturn`;
  - `CascadeError.lean` `dbb59584483ed13bc0f5c3d795e12ce78098d596744314089d477997c043ffe3`, importing `JudgingTogether`, `ReachedCascade`;
  - `AnsweredBreach.lean` `6be0c46eca4ef428d1b18bd6db60919332ffb3edff3b0085992a3335e630d87c`, importing `WindowedWaiting`, `PairForgiveness`;
  - `ExcessElsewhere.lean` `55a069ca07199c6c127fb2e23c1c0de4a0fe2584ce492d4fcb2d943535db37a6`, importing `DrawnBeyond`, `Admission`;
  - `BalancedRuin.lean` `a8daf2ddef3ef4934ed31883b301c09b3fdc6d9af081f56cfcb81cbae0f6daf8`, importing `ConditionalWeights`;
  - `PooledDraws.lean` `3dd772c1d4d98e5c86bd795c6c999ace898e344100ff37ec4d7a7a66e08ed1df`, importing `RuinAndTime`, `SurvivingDraws`;
  - `KeptAllAlong.lean` `ae573e4a06c7df38301f1fc0e32b91088d171e5e466366a90359dae06414bf05`, importing `PassingOn`.
- **One fold into a stock module (rule 4; FW5's second read, §2).** `Web.MetOn.short_of_falls`, the stretch form, moved from `ExcessElsewhere.lean` into `Becoming/DrawnBeyond.lean` (sha256 `d5b54808e028116c0181ba26056b383ad011a8b6f927b6dbc3e7d7d57fff5112`), just before `Web.MetOn.breaks_of_falls`. `breaks_of_falls` keeps its statement byte for byte and is now its case at `T = t + 1`, a two-line `match` on `short_of_falls`; its docstring gains that sentence, and `short_of_falls`'s docstring names it as the case and `ExcessElsewhere` as its stretch reader. `ExcessElsewhere` loses `short_of_falls` (the duplicated body) and the twin `breaks_of_falls_as_stretch`; its head now points to `short_of_falls` in `DrawnBeyond`, and its three calls of it are unchanged (same name, same namespace). No other module named either. Counts: `DrawnBeyond` 43 theorems, 55 declarations (one of each added); `ExcessElsewhere` 26 theorems, 44 declarations (two of each removed). No stock statement changed.
- **The registration of the seven leaves,** as `Becoming.UnreadUnderExchange` was registered:
  - `Becoming.lean`: seven imports, each right after the last-imported of its own imports (`BalancedRuin` after `ConditionalWeights`, `RingTurns` after `RunTurns`, `ExcessElsewhere` after `DrawnBeyond`, `PooledDraws` after `RuinAndTime`, `CascadeError` after `JudgingTogether`, `AnsweredBreach` after `PairForgiveness`, `KeptAllAlong` after `PassingOn`), and seven index entries (L1, board item named, what is proved with the theorem names, the imports), each after a parent's entry (`RunTurns`, `ReachedCascade`, `WindowedWaiting`, `DrawnBeyond`, `ConditionalWeights`, `SurvivingDraws`; `KeptAllAlong` after `BalancedRuin`, since `PassingOn` has no entry).
  - `check_becoming.py`: the seven names appended to `CORE` (before `"Becoming"`), and one sentence each in `SCOPE`, after the parent's sentence (`RunTurns`, `ReachedCascade`, `WindowedWaiting`, `DrawnBeyond`, and `ConditionalWeights` for the three on weighted courses).
  - `becoming/README.md`: seven L1 rows, each after a parent's row.
  - `theories/becoming/results/data/regions.json`: seven core module entries appended at the end of `modules` (where the recent leaves stand): RingTurns map/general, CascadeError collective/general, AnsweredBreach collective/general, ExcessElsewhere map/old-base, BalancedRuin knowing/general, PooledDraws knowing/general, KeptAllAlong life/general, each note naming the row and two or three theorems.
  - `becoming/README.zh.md` gets no rows: that page is not kept in step with the English and has no row for `UnreadUnderExchange` or the row WD leaves either.
- **This folder:** the briefs, the frontier reads, one subfolder per row (`REPORT.md`, `SECOND-READ.md`, `FIXES.md`; FW6 has no `FIXES.md` in the folder) and this page.

**Record drafts are on the branch** in [`records/`](records/README.md): seven schema-2 drafts, status `open`, receipt hash `TO-BIND-AT-THE-TRAIN-AFTER-THE-CORE-RUN`, written from the corrected statements of the second reads and fixes. Their README lists, per record, the landed records its laws make cases of or extend, and the install steps: install each into `theories/becoming/results/records/` after the core run with status `recorded-checked` and the receipt bound; rebind `DrawnBeyond.lean`'s hash in `what-a-rise-draws-from-beyond` and add `Web.MetOn.short_of_falls` to its declarations; narrow `exit-from-a-margin`'s "a balanced walk recurs" line to the unequal-step case (FW6). **Not on the branch:** no count, no receipt, no chapter edit, no render, no board edit.

## Checked

- **Scratch builds** from the worktree with an empty overlay, through the shared queue (`leanq.sh`, `BECOMING_JOBS=1`), with the leaves already in `CORE` so the signature and prelude-only steps ran:
  - Run 1, the eight changed modules: 166 closure modules, 32 steps run and 316 reused, `unclean: []`, every `with_axioms` `{}`. Theorems/declarations: `DrawnBeyond` 43/55, `ExcessElsewhere` 26/44, `RingTurns` 49/65, `CascadeError` 55/77, `AnsweredBreach` 44/57, `BalancedRuin` 62/69, `PooledDraws` 114/134, `KeptAllAlong` 63/70. Stock importers of `DrawnBeyond` in that closure (`Optimum`, `PairSelection`) recompiled clean.
  - Run 2, the root `Becoming` with `JointDraw` and `Reversal` (the other two direct importers of `DrawnBeyond`) and the eight again: the whole root closure, 567 modules, 84 steps run (the modules downstream of `DrawnBeyond` and the root, each compiled and again from the prelude) and 1,072 reused, `unclean: []`, every `with_axioms` `{}` (`JointDraw` 25/31, `Reversal` 13/28, the eight as in run 1). So every module importing `DrawnBeyond`, directly or not, compiles with the fold, and the root imports the seven leaves.
- **Ring direction:** none of the seven imports an `INSTANCES` or `APPLICATIONS` module, directly or in its transitive import closure (closures of 13 to 129 modules, computed from the sources against the lists in `check_becoming.py`). The fold adds no import.
- **Focused tests,** each alone, after the registration: `tools/research/tests/test_front_consistency` (4), `test_lean_catalogue_links` (2), `test_architecture` (16), all pass. No gate, no full suite, no render; `check_becoming.py` was not run.
- **The texts:** every theorem name cited in the new index entries and README rows was checked to exist as a declaration in the package; each entry was written from the module's own head, with the corrections the second reads asked of the landing text taken (FW1's M1: an odd ring returns as its reflection only where every link is the identity or the reflection; FW2: some worlds never reach the lead of two; FW5: "brings", not "is", and the stretch law's home; FW6: only unit steps of equal weight, the `+q`/`−p` balanced case not proved; FW7: the block is compared with `n` times the lone factor). The entries have had no independent read.

## What the train does

1. **The core run** with the seven leaves, the fold and the registration. The CORE list grows by seven; the closure by seven modules.
2. **`tools/research/proof_uses.py`** after the core run and before the render (the gate's proof-uses check fails without it), and **`tools/research/shared_laws.py`** before the render.
3. **The counts** the core run gives (closure, core, theorems, declarations), wherever the fronts and `lean-architecture.json` state them.
4. **The records.** None is drafted in this folder. Owed before or with the train, each bound to the core run's receipt:
   - a record per row (or the row owner's choice of amendments), from its `REPORT.md` as corrected by `FIXES.md` and the "record sentences the fixes make wrong" lists there;
   - `what-a-rise-draws-from-beyond`: add `Becoming.Web.MetOn.short_of_falls` to the declarations of its `Becoming/DrawnBeyond.lean` reference (it lists `breaks_of_falls` among them and in law 2), and say that `breaks_of_falls` is now its case at one step;
   - the source hash of `Becoming/DrawnBeyond.lean` changes, so the seven records citing it are re-hashed after reading the diff (statements unchanged): `a-rise-past-the-inflow-is-drawn-from-beyond`, `re-optimizing-above-a-renewal-ends-it`, `room-read-off-the-exchange`, `several-optimizers-drain-by-their-joint-capacity`, `what-a-set-point-optimum-does-beyond`, `what-an-optimum-does-beyond-what-couples-in`, `what-a-rise-draws-from-beyond`;
   - record amendments the second reads point to: `exit-from-a-margin`'s "a balanced walk recurs, not proved here" narrowed to the `+q`/`−p` case (FW6 §"Narrowing the record's DNS"); `a-cascade-at-the-histories-reached`'s world-dependent starting position, of which `CascadeError` gives a case for the hearing rule (FW2); the nearest records FW8's second read lists.
5. **Render, then the gate.** Someone other than the author of this registration reads the gate's `restated` list and the seven index entries.

## Remaining risks

- **The root compile** passed in scratch (run 2) on this checkout; the core run is still the evidence of record, and a main that moves before the train may change what it rebuilds.
- **Generated constants.** Scratch builds are known to miss axioms of generated constants (`match` auxiliaries, `.congr_simp`); the core run's environment audit is the evidence for them, not these builds.
- **Registration text unread.** The seven index entries, README rows, `SCOPE` sentences and regions notes were written by this session from the heads and second reads, and no one else has read them. They abbreviate; where they differ from a module's head, the head (and the Lean) governs.
- **Placement is a choice.** Imports, index entries and README rows sit next to a parent, as `UnreadUnderExchange` did; the row WD leaves were appended at the end instead. Neither placement is checked by anything.
- **Board rows and reports** still carry sentences the second reads and fixes mark wrong (listed in each row's `FIXES.md` and `SECOND-READ.md`, e.g. FW1's M1 and M2, FW5's row sentences, FW6's "needs balance"); this payload does not touch the board or the reports.
- **regions.json chapter tags** (`05`, `03`, `04` after the notes of FW2, FW3, FW6, FW7, FW8) follow the region's chapter as the row WD notes do; no chapter section has been written for any of these laws yet.
