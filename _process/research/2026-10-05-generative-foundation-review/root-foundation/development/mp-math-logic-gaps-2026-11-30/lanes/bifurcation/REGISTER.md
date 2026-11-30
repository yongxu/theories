# Lane bifurcation (row MP): register

## What the lane proves

Take a family of whole-number steps `f x H` that keeps the order of levels and falls as the draw `H` rises. Within a bound `hi`, each level has two computed thresholds on the draw axis, `lowKeptFrom` and `highLostAt`, both from `RegimeMargin.leading_exact`. For `L ≤ U ≤ hi`, under every course of draws in `[L, U]`, `a` is kept exactly when `lowKeptFrom ≤ L`, and `b` exactly when `U < highLostAt`. The forward directions need only the fall in the draw. This rests on an exact edge law over any parameter type: a down-set is kept under all draws dominated by an admissible edge iff `rel a a ∧ rel (f a e) a`. Walls show that each premise does work, and without a bound, deciding the loss threshold for every family is equivalent to LPO.

Leaving a level needs a draw past its threshold, with no premise on rests. Long enough at a draw with no middle rest, a run settles, and later draws inside the band keep it there, so the draws before decide the level (the `Hump` witness). On the Mathlib side, the fold `x + h(m − x²)` has rests `±√m` exactly when `m ≥ 0`. For `h, m > 0` with `h√m < 1`, runs within an explicit `r` of `√m` converge to it at the explicit geometric rate `c < 1`. For `m < 0`, the time to pass the fold lies between `1/(h√(−m))` and `2/(h√(−m)) + 1`.

## Modules and count

- `overlay/Becoming/Hysteresis.lean` (core, Init only, imports `Becoming.DrawHistory` and `Becoming.HistoryIdeals`).
  - Run 14: `unclean: []`, `with_axioms: {}`.
  - 73 theorems, 92 declarations.
  - sha256 `c18394b8…868cbe3d`.
- `FoldBifurcation.lean` (Mathlib side, imports the landed lib `SlowingDown`).
  - Run 11 with `lake +leanprover/lean4:v4.30.0-rc2 env lean`: exit 0, no messages.
  - 15 theorems, with only the three standard axioms (run 12, on the scratch copy `axcheck-FoldBifurcation.lean`).
  - sha256 `fe3c4de3…fafba8c`.
- In total, 88 theorems.

## The second reader's new findings, as handled in this round (runs 9 to 14)

| Finding | Action |
|---|---|
| `lowKeptFrom` docstring said "at and above" | **Fixed.** It now reads "least draw at which…; only under `lowers` does every later draw up to `hi` keep it". The module bullet and `highLostAt` are fixed the same way. |
| "each premise does work" | **Fixed.** Added `Walls.trans_needed`, a non-transitive relation on three states, and `Walls.edge_needed`, with no admissible draw. The text now says the conjunct `rel a a` cannot be dropped. |
| "whose regime has neither" was unproved | **Fixed.** Added `LoopWall.regime_unordered`, which decides both negations (6 → 8 against 7 → 7 at draw 0; 8 → 7 at draw 1 against 8 → 8 at draw 2). |
| The name `Sharper.leaving_needs_nothing` read as its opposite | **Fixed.** Renamed `Sharper.leaving_needs_zero_draw` throughout the lane's Lean. The old name survives only in the earlier round records `PUSH-RESULT.json` and `CHECK-RESULT.json`. |
| `fold_node_draws_closer` side remark failed at `m = 0` | **Fixed.** It now says `m > 0` and gives the `m = 0` interval. |
| Local convergence stopped short | **Pushed to the end.** Added `fold_node_step_bound` and `fold_node_attracts`: explicit `c` and `r`, `|fⁿx − √m| ≤ cⁿ|x − √m|`, and `Tendsto` to `√m`. |

Also closed: the implementer's leftover "the forward direction needs no order". It is now `band_low_forward` and `band_high_forward`, which `band_low_iff` and `band_high_iff` call.

## What remains owed

**Payload status (30 November, after the folds):** items 2 and 3 are done on the payload branch: `below_closed` and `kept_below_iff` moved into `Viability`, which `OpenComposition`'s one-step certificate calls; `falls_at_most` and `regime_not_before` moved into `RegimeMargin`, and `RegimeMargin.not_before` is their case `Y = 0`. Item 1's check is the register step's joint build, which audited `Viability` and its importers. Item 4 stays open.

1. **Viability re-check (integrator, after `round-a-joins` lands).**
   - The branch rewrites `Viability.lean`.
   - Rerun `scratch_build.py <overlay> Becoming.Hysteresis` against the new main. It must give `unclean []` and `with_axioms {}`.
   - The lane uses `Kernel`, `Certificate.kernel`, `certificate_disturbed_iff`, `disturbed`, `history`, `never_leaves_iff_kernel` and `certificate_never_leaves`.
2. **Move the edge law down so the inline copies become calls (integrator, after item 1).**
   - Move `Hysteresis.below_closed` and `Hysteresis.kept_below_iff` into `Viability.lean`, namespace `Viability`. They need only `Reach`, `Kernel` and the certificate laws.
   - Then reprove as a call of it the one-step certificate at `H_safe` in `OpenComposition.lean` (about lines 118–125), whose proof (`indexedStep_antitone_H`, then `indexedStep_mono`) has the law's pattern; check the proof term before the edit.
   - Point Hysteresis at the moved name.
   - `EndogenousTurning.safe_regime_step_viable` is not a case. A read of its proof (EndogenousTurning.lean 269–297, by the confirm reader) shows no order premise and no comparison of the step at `d` with the step at the edge, so it is not reproved as a call.
3. **`RegimeMargin.not_before` as the case `Y = 0` (integrator with RegimeMargin's owner).**
   - Move `Hysteresis.falls_at_most` and `Hysteresis.regime_not_before` into `RegimeMargin.lean`, above `not_before`.
   - Reprove `not_before g early` as `regime_not_before (Y := 0) (Nat.zero_le H) (fun _ _ => Nat.zero_le _) n` from `early`, rewritten by `Nat.sub_zero`. First check that `(Law.run (step g H) x).state n` is `Law.orbit (step g H) x n` by `rfl`.
   - Hysteresis then cites the moved theorems. Hysteresis imports RegimeMargin, so the call cannot go the other way.
4. **`SlowingDown.foldStep_hasDerivAt` as a case (integrator, owner of `warning/SlowingDown.lean`).**
   - Move `FoldBifurcation.foldStep_hasDerivAt_at` into `SlowingDown.lean`.
   - Prove `foldStep_hasDerivAt h m` as `foldStep_hasDerivAt_at h m (Real.sqrt m)`, since `foldMultiplier` unfolds to `1 − 2h√m`.
   - Delete the copy in FoldBifurcation and cite the moved theorem.
5. **Landing wiring (integrator).**
   - Put the core module at `L/becoming/Becoming/Hysteresis.lean`.
   - Add `import Becoming.Hysteresis` and its module-list line to `Becoming.lean`.
   - Run the proof-uses step before the render.
   - Put the Mathlib file at `L/warning/FoldBifurcation.lean` and add it to `lakefile.toml`, either as `roots = ["SlowingDown", "FoldBifurcation"]` in the `SlowingDown` lib or as its own `[[lean_lib]]` with `srcDir = "warning"`.
6. **Records and crosswalk (row MP's landing, through the result workflow; never hand-edit generated pages).**
   - Update the "does not show" and "Next" items in `the-draws-before.md`: the least draw that breaks the band, the recovery draw, and leaving the inflow upward. In `slowing-down-before-an-own-end.md`, update the "does not show" item "a run of the nonlinear step stays near its rest". `fold_node_attracts` now covers the noise-free step; the variance claims stay open.
   - Update the crosswalk entries `cx-dpc-hysteresis` and `cx-dpc-fold`, and attractor-atlas PLAN row CY(b).
7. **Row WD's pointer (row WD's landing).**
   - The module docstring cites `Reversal.two_rest_cost` on branch `claude/wisdom-domains-20261129` at `521e0815b`.
   - When WD lands, replace the branch-and-SHA pointer with the landed module name. Nothing is stacked on it.
8. **Frozen test (5) (Ren).**
   - The Rule 2 hysteresis test on a measured stock is design only, held under his hold of 6 November.
   - If run, the series must first be checked for `ordered` (or `mono` and `lowers`) and for the no-middle-rest premises.

Not owed but open: no global basin of `√m` is stated (only the explicit neighbourhood), and the fold's normal form is not shown to be generic.

Checks run: the core scratch builds and the Mathlib single-file compile through the queue. The full suite, core run and gate were deliberately deferred, so this is selected evidence, not a full pass.
