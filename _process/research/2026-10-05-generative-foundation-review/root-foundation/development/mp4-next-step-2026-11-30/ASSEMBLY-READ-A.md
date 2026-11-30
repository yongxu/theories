# Row MP4: the read of the assembly, reader A (the fold and the Lean-side text)

*AI-written, 30 November 2026. An Opus reader who wrote none of the payload, briefed to check the assembler's sentences against the Lean statements. Saved as returned; the confirm read follows the first report.*

I've finished reader A's read. Two conditions of the CircleAggregation fold are met in full and the third with one small caveat. Across the assembled sentences I found 1 FALSE, 3 OVERSTATED, 6 UNCLEAR and 0 STALE. Nothing was built, run or edited. My only outputs are four helper files in `tmp/mp-round3-2026-11-30/assembly/read-A/`: `circle-head.lean`, `circle-new.lean`, `circle-head.stm` and `circle-new.stm`.

## Verdict on the three fold conditions

**(i) Every earlier statement byte-identical: met.**
- I ran the statement lister on `HEAD:CircleAggregation.lean` and on the payload file. HEAD has 163 entries and the payload has 185.
- All 163 earlier entries match byte for byte and keep their order. No earlier name has a changed statement.
- Exactly 22 entries were added, all in one block after `gridPotential` and before `strip_same`: `Diff`, `GridLabels`, `rim`, `cellTurn`, `loop_zero_of_same`, `flat_iff_zero`, `sumBelow`, `sumBelow_succ`, `pairSum`, `pairSum_succ`, `cellSum`, `plus_left_comm`, `erase_edge`, `glue_horizontal`, `glue_vertical`, `strip_turns`, `rectangle_turns`, `green_identity`, `pairSum_zero`, `flat_rectangle_sides`, `flat_square_sides`, `colSum_shift`.
- My diff carries the same 22 entries as `$SF/lanes/green/circle-statements.diff` (theirs is unified format, mine plain).
- `git diff HEAD` has only two hunks: the header bullet, and the insertion plus the new body of `strip_same`. Among earlier proofs, only `strip_same` changed, as the assembler says.

**(ii) A reader who did not write it: met** by this read.

**(iii) A header that says only what is proved: met, with one caveat.**
- Every arrow in the claimed chain is real; each was checked in the proof body of the theorem on the left:
  - `Equilibria.exact_of_flat` → `flat_iff_potential` (`CircleAggregation.flat_iff_potential.mp flat`)
  - `flat_iff_potential` → `potential_first` (in its forward half)
  - `potential_first` → `strip_same` (`strip_same flat hx y hy`)
  - `strip_same` → `flat_rectangle_sides` (`have sides := flat_rectangle_sides (w := 1) (k := y) …` with labels shifted by `x`, then `colSum_shift`; a genuine call)
  - `flat_rectangle_sides` → `green_identity` (term mode, `(green_identity h v w k).trans …`, with `pairSum_zero` and `loop_zero_of_same`)
  - `path_potential` → `potential_first` (the `true :: p` case)
  - `GridFixedPoint.boundary_same_of_flat` → `path_potential` (`path_potential flat (ups N ++ rights N) …`)
  - `GridSperner.boundary_cell_sum` → `rectangle_turns`
- The staircase law: `stair_same_row_then_column` → `stair_same_upto` → `path_potential`. The header's "the case of `path_potential` at the staircase path" holds through that step.
- The obstruction: `anonymous_stair_turns_even_of_flat` → `stair_turns_same_row_add_column_of_flat` → `stair_same_row_then_column`.
- Also traced: `PlaneFixedPoint` → `zero_or_sign_change_cell` → `sign_change_cell` → `unflat_cell_of_sides` → `sides_same_of_flat` → `boundary_same_of_flat`. So the square Brouwer theorem now rests on `green_identity` through this chain.
- **`green_identity` in plain words:** for any edge labels `h` (rightward) and `v` (upward) valued in difference pairs, and any `w`, `k`, the bottom row sum to `w` plus the right column `w` up to `k` is alike the left column plus the top row `k`, plus the sum of the cell turns over the `w × k` cells. A cell's turn is (bottom + right) minus (left + top). The rectangle is anchored at the origin.
- **`flat_rectangle_sides` in plain words:** if on every cell `i < w`, `j < k` right-then-up is alike up-then-right, then bottom plus right is alike left plus top.
- The header sentences match both. The `Equilibria.exact_of_flat` sentence matches its statement (`Flat N (firstGain pay₁) (secondGain pay₂)` gives `∃ Φ, ExactPotential (gridDev N) (twoPay …) Φ`). The `GridSperner.boundary_cell_sum` sentence matches its `3 ≤ n` and `NearGrid N n` premises.
- **Caveat (UNCLEAR, finding 9 below):** the header's "This discrete Stokes step is stated once". The fold adds `flat_square_sides`, whose statement is identical to the stock `GridFixedPoint.boundary_same_of_flat` (`GridLabels Diff` unfolds to `Nat → Nat → Nat × Nat`). The same law now has two proofs, one through `path_potential` and one through `green_identity`.

## Findings by grade

**FALSE**

1. `internal-model/LinearInternalModel.lean`, docstring of `not_observable_iff_shift_witness` (the hand-edited sentence).
   - As written: "The witness's state space `ℕ → U` is infinite-dimensional unless `U` is zero: a finite-dimensional controller for which the transfer fails is not constructed here."
   - Lean: `observation_wall` constructs exactly that. The controller is `I = 1` on the scalar field `𝕜` with `K = I` and start `1`. Then `Generates I I 1 S Γ w`, `aeval I (X - 1) 1 = 0`, `aeval S (X - 1) w ≠ 0`, and `¬ ObservableOnOrbit S Γ w`. So a one-dimensional controller for which the transfer fails is in the file. What is not constructed is a finite-dimensional witness for every unobservable exosystem (the lane read's intended point). The SCOPE string says it correctly: "The general converse supplies no finite-dimensional witness guarantee."
   - Also, "infinite-dimensional unless `U` is zero" is right but argued, not stated in Lean.
   - Replacement: "The witness's state space `ℕ → U` is infinite-dimensional when `U` is nonzero (argued, not proved here). For an arbitrary unobservable exosystem no finite-dimensional witness is constructed, though `observation_wall` gives one scalar controller for which the transfer fails."

**OVERSTATED**

2. `becoming/Becoming/ConleyResolution.lean`, "Not proved here" pointer.
   - As written: "(`Becoming.ConleyListed` takes it on listed configurations, with strict chains, a decided total order on the scale and `d x y ≤ 0 → x = y`: `listed_complete`)".
   - Lean: `listed_complete` also requires `diag : ∀ x, d x x = M.zero` and `positive : ∃ e, Strict M M.zero e`. These two premises are dropped. It needs only a total preorder (`total`, `compareLe`), not a total order.
   - Replacement: "(`Becoming.ConleyListed` takes it on listed configurations, with strict chains, a decided total preorder on the scale with a positive value, zero diagonal and `d x y ≤ 0 → x = y`: `listed_complete`)".

3. `becoming/Becoming/ConleyResolution.lean`, calibration bullet.
   - As written: "(`Becoming.ConleyListed` shows that, over all listed types, it suffices exactly where two-valued unique choice holds on them, `separation_iff_bool_choice`)".
   - Lean: `separation_iff_bool_choice : ListedSeparation.{u} ↔ ListedBoolChoice.{u}` is an equivalence of two principles, each over all listed types of a universe and, for separation, all equivalences decided in `Prop`.
     - It is not per type: separation at `S` comes from choice at `S × S` (`separation_of_choice` calls `choose (S × S) (pairsOf all all)`).
     - It is not specific to mutual reach. That choice suffices for mutual reach follows as a case. That the `Prop` form for mutual reach alone gives choice is not stated.
   - Replacement: "(`Becoming.ConleyListed` shows that, taken over all listed types of a universe at once, separating every equivalence decided in `Prop` is equivalent to two-valued unique choice on listed types, `separation_iff_bool_choice`. That choice principle therefore suffices for mutual reach; whether it holds without `Classical.choice` is not settled)".

4. `theories/becoming/results/data/regions.json`, note of record `tricolored-triangles-count-the-boundary-rounds-on-three-places`.
   - As written: "GridSperner: Sperner's lemma in two dimensions, by the winding of the boundary".
   - Lean: `triangle_sperner` covers only the standard triangulation of the right triangle `x + y ≤ N` (diagonal from lower right to upper left). GridSperner's own header says "Not proved here: Sperner's lemma for an arbitrary triangulation".
   - Replacement: "GridSperner: Sperner's lemma on the standard triangulation of the right triangle, by the winding of the boundary".

**UNCLEAR**

5. `becoming/Becoming/DescriptionComplexity.lean` pointer: "no pairing that is one to one in both arguments has overhead `size e + c`". `no_constant_index_allowance` assumes joint injectivity: `pair e w = pair e' w' → e = e' ∧ w = w'`. "One to one in both arguments" can be read as injective in each argument separately, a weaker premise. Replacement: "no pairing that is one to one on pairs (equal words only from equal index and input) has overhead `size e + c` for a constant `c`".

6. `becoming/README.md`, CircleAggregation row: "for arbitrary difference-pair edge labels on any grid rectangle …". `green_identity` is stated for the rectangle `[0, w] × [0, k]` at the origin; other rectangles need relabelling (as `strip_same` does with `colSum_shift`). Replacement: "… on any grid rectangle with a corner at the origin (others by shifting the labels) …". In the same row, the Chichilnisky clause now sits inside the sentence that begins "On that flat grid …", so it reads as if it were under that grid's premise. Start it as its own sentence.

7. `becoming/README.md`, TreeSubcritical row.
   - "the exact subcritical rate": `subcritical_rate` gives a lower and an upper bound at the same rate `m^n`, up to constant factors. The record id says "up to constants".
   - "At equal weights the gap equation forces the lower numerator to be zero." This is arithmetic stated in no theorem.
   - Replacement: "the subcritical rate up to constant factors …; at `p = q` the gap equation makes `c = 0`, so the lower bound is empty (arithmetic, not a theorem)".

8. `internal-model/LinearInternalModel.lean` header: "The plant and tracking premises below identify its output with the required input on that course." `generates_of_zero_error_tracking` also needs `inj : Function.Injective B` and the regulator equation along the orbit. `noninjective_input_tracking_without_generation` shows injectivity is needed. Replacement: "With an injective input map, the tracked course and the regulator equation along the exosystem orbit, the plant premises identify its output with the required input on that course." The header also never states the module's headline theorem, `Generates.hasEigenvalue_of_observed_mode`, which the record is named after. Adding one sentence for it is suggested.

9. `becoming/Becoming/CircleAggregation.lean` header: "This discrete Stokes step is stated once, over labels". The fold adds `flat_square_sides`, statement-identical to `GridFixedPoint.boundary_same_of_flat`, and `GridSperner.flat_forward_sides` uses the new one. Under rule 4, one of the two should become a call of the other, or the sentence should say both proofs exist. Replacement if left as is: "This discrete Stokes step is stated over labels, in two forms (`green_identity` for any labels, `flat_iff_potential` and `path_potential` on flat cells, the second resting on the first through `strip_same`), and other grids are its cases: …".

10. Record id `separating-a-propositionally-decided-equivalence-is-two-valued-unique-choice` (regions.json and the draft). The id reads per equivalence, while the theorem is an equivalence of universal principles over listed types. The note is right. Rewording the id is optional.

**STALE:** none found.

**Observations outside the sentence scope**
- The four periphery receipts named in `periphery-manifest.json` (`representation/perron-primitive-verification.json`, `description-complexity/kolmogorov-pairing-verification.json`, `internal-model/linear-internal-model-verification.json`, `fixed-point/plane-fixed-point-verification.json`) do not exist yet. INSTALL.md says they are produced at the core run.
- `payload-scratch-build.json` has `unclean` empty and empty axiom reports. Its `ran` list shows only signature, audit and prelude drivers for the five new modules, plus the rebuilt `CircleAggregation`, `GridFixedPoint`, `GridSperner`, `Equilibria` and `OpenGamesOneShot`. The four docstring-edited core modules (`InternalModel`, `TreeThreshold`, `ConleyResolution`, `DescriptionComplexity`) appear in neither `ran` nor `audits`. INSTALL.md counts them among thirteen built modules. I did not settle this; I am noting it, not calling it a finding.

## Coverage, and what I found right

**A1.** The statement comparison, the proof-body changes and the whole call chain above. The header bullet's `green_identity` sentence, its `strip_same` sentence, and both "its cases" sentences are right.

**A2. Pointer paragraphs**, each checked against the named statements with premises:
- **InternalModel:** `holds_of_model_along`, `held_iff_model_from_one` (detection, decided equality, listing window `n ≤ is.length * as.length`), `lpo_of_held_extension`, and "Robustness is proved in neither". All right.
- **TreeThreshold:** `subcritical_rate`. Right; the prefactor `(2q+p)c/(2q²)` and the rate `(2p/(p+q))^n` match the cross-multiplied form.
- **ConleyResolution:** findings 2 and 3.
- **GridFixedPoint:** `poincare_miranda_square`, `brouwer_square`, the call through `zero_or_sign_change_cell`, and `triangle_sperner` with all its premises. Right.
- **DescriptionComplexity:** the decoders, `word''_overhead`, and the fuelled-decoder sentence. Right, apart from finding 5.
- **PerronGap:** `primitive_settles` and `primitive_generalized`. Right; the Lean of `primitive_generalized` needs even less (no nonnegativity).
- **"Not proved" lists:** checked against the new modules. Each remains not proved in its own module, and the "since proved" paragraphs scope the rest correctly. Conley's theorem, robustness, the imprimitive case, the real-valued limit and prefix-free complexity are still not proved anywhere read.

**A3. Headers of the new modules.**
- InternalModelSufficiency: every claim right, including the walls, `held_extension_iff_orbit_extension`, the `Option Nat` LLPO and LPO forms, and the open converse from propositional LPO.
- TreeSubcritical: right; the witness constants 5/8 and 14/18 check.
- DescriptionPairing: right; the thresholds, Kraft for injective pairings and for prefix-free words, `Within` as "every window", and the `[[false],[true]]` depth-zero wall.
- ConleyListed: right, including `closed_line_wall` and its careful choice sentence.
- GridSperner: right. The walls and the hand-added "left and hypotenuse conditions not shown" line are accurate (nothing else was found in the file), and so is the "for every cycle size" equal-sides sentence (`flat_forward_sides` has no `3 ≤ n`).
- Mathlib-side headers: PerronPrimitive right, including all three walls; KolmogorovPairing right; PlaneFixedPoint right (the left-side wall, rectangles down to segments and singletons); LinearInternalModel has findings 1 and 8.

**A4. Registration.**
- **README:** rows for InternalModelSufficiency, ConleyListed, GridSperner and DescriptionPairing are right. CircleAggregation and TreeSubcritical have findings 6 and 7.
- **regions.json:** all nine module notes and twelve of the thirteen record notes are right. The thirteen record ids match the thirteen drafts, and the manifest's regions match regions.json.
- **lakefile.toml:**
  - `Representation.PerronPrimitive` was added to the Representation roots and `KolmogorovPairing` to the KolmogorovCodes roots.
  - Two new libs: `LinearInternalModel` (`srcDir` `internal-model`) and `PlaneFixedPoint` (`srcDir` `fixed-point`).
  - The new folders' `lean-toolchain` files match their siblings (v4.30.0-rc2).
- **lean-architecture.json:** both libs and all four modules are added to the bridges-domain layer. Its description is right.
- **periphery-manifest.json:** the four entries' sources, checkers and records are consistent with the tree.
- **Imports, against the files:**
  - PerronPrimitive imports PerronGap and Mathlib.
  - KolmogorovPairing imports KolmogorovCodes and `Becoming.DescriptionPairing`.
  - PlaneFixedPoint imports `Becoming.GridFixedPoint` and Mathlib.
  - LinearInternalModel imports Mathlib only.
- **Checkers:**
  - All four have the same structure as `check_perron_gap.py` and `check_kolmogorov_codes.py`: target, receipt, retained folder, standard axioms, `bridges-domain`, `BecomingBridges`. Paths resolve: `module_checker` sits at `HERE.parent` for every checker, module stems are unique, and `module_index` walks the whole Lean root.
  - Every SCOPE string checked against the Lean is right, including the PerronPrimitive premise split, the LinearInternalModel walls and silent-signal cases, and the PlaneFixedPoint empty-rectangle clause. Nothing a sibling does is missing.
- **Becoming.lean / check_becoming.py:** five root imports; five names in `CORE`, with no duplicates.
  - None of the five new modules imports a module in `INSTANCES` (12) or `APPLICATIONS` (7), directly or in its transitive core closure.
  - Every module in those closures is in `CORE`.

**A5.** No other Lean-side change. `git diff HEAD` holds only the files above. `Becoming.lean` (+5 imports) and `check_becoming.py` (one `CORE` line) carry nothing else, and `KolmogorovCodes.lean` is unmodified.

---

## Confirm read (after the corrections)

*The reader was sent the list of corrections and asked to check each against the Lean and the branch.*

Confirmed, reader A. All six corrections are right against the Lean. One of them, the new "two proofs" sentence in the CircleAggregation header, brings in a small new UNCLEAR, given at item 4. No other new error. I only read and ran the statement lister; nothing was built or edited.

1. **`LinearInternalModel.lean`: right as it stands.**
   - The new header sentence, that "an excited mode of a generated signal that is observed (`S w = μ • w`, `Γ w ≠ 0`) is a root of every polynomial killing the controller start, and an eigenvalue of a finite-dimensional controller", matches both theorems it names. `Generates.isRoot_of_observed_mode` has no observability premise and no dimension premise. `Generates.hasEigenvalue_of_observed_mode` adds `[FiniteDimensional 𝕜 V]`.
   - The Reading sentence now names `inj : Function.Injective B`, `track` and `regulator`, which are the premises of `generates_of_zero_error_tracking`. Zero error is carried by the sentence before it.
   - The docstring of `not_observable_iff_shift_witness` now marks the infinite dimension as "argued, not proved here". It says no finite-dimensional witness is constructed for an arbitrary unobservable exosystem, and that `observation_wall` gives a scalar one for one exosystem. That is true of `observation_wall`.
   - Statements unchanged: the lister gives 34 entries. `not_observable_iff_shift_witness`, `generates_of_zero_error_tracking` and `observation_wall` read as before.

2. **`ConleyResolution.lean`: right as it stands.**
   - The `listed_complete` pointer now carries every premise: covering list, decided total preorder, a positive value, `d x x = 0`, and `d x y ≤ 0 → x = y`.
   - The calibration is now an equivalence of two principles, taken over all listed types of a universe at once. It says choice therefore suffices for mutual reach, which is a case of `separation_of_choice`. It leaves open whether choice holds without `Classical.choice`. This matches `separation_iff_bool_choice` and the module's own "not settled".

3. **`DescriptionComplexity.lean`: right as it stands.** "One to one on pairs (equal words only from equal index and equal input)" is exactly the `inj` premise of `no_constant_index_allowance`.

4. **`CircleAggregation.lean`: the statements are right; one new sentence is UNCLEAR.**
   - **Lister:** I re-ran it. It gives 185 entries, byte-identical to the list from my first read: the 163 earlier entries are unchanged and in order, and the 22 added still sit between `gridPotential` and `strip_same`. Everything from the Green section to the end of the file is byte-identical to what I read before, so only header text changed. "Stated over labels" is right.
   - **New UNCLEAR:** the sentence "The flat square's rim law has two proofs, neither a call of the other: `flat_square_sides` here, from `green_identity`, and `GridFixedPoint.boundary_same_of_flat`, from `path_potential`."
     - It is literally true: neither theorem calls the other.
     - But it reads as two independent proofs, and they are not. `boundary_same_of_flat` → `path_potential` → `potential_first` → `strip_same` → `flat_rectangle_sides` → `green_identity`.
     - `flat_square_sides` is `flat_rectangle_sides flat` at `N × N`. So both rest on `flat_rectangle_sides`.
     - Suggested replacement: "The flat square's rim law is proved twice, neither proof calling the other: `flat_square_sides` here is `flat_rectangle_sides` on the `N × N` square, and `GridFixedPoint.boundary_same_of_flat` goes through `path_potential`, which reaches `flat_rectangle_sides` through `strip_same`."

5. **`README.md`: right as it stands.**
   - CircleAggregation row: "a grid rectangle with its corner at the origin (any other by shifting the labels)" matches `green_identity`. The Chichilnisky clause is now its own sentence, and the rest of the row is unchanged.
   - TreeSubcritical row: "up to constant factors" matches `subcritical_rate`. The `p = q` remark is marked "arithmetic, not a theorem" and is correct: `c + p = q` with `p = q` gives `c = 0`, so `(2q+p)c = 0`.

6. **`regions.json`: right as it stands.** The Sperner note now says "on the standard triangulation of the right triangle", which is the scope of `triangle_sperner`.

7. **Record id (my finding 10):** the decision to leave it is fine. The note and the record's statement carry the universal form.

The explanation of the receipt (modules restored by hash, the four edited modules in `audits`) settles my side observation.

---

## Read of the move in GridFixedPoint (after the owner's answer)

*After the hand-over the owner of CircleAggregation asked that the stock laws with a second proof have one. The reader was sent the change and the texts around it.*

Reader A, third read. **The move stands.**
- Every claimed call is real.
- No proof in `GridFixedPoint` calls `path_potential` or `path_independent`.
- Both chains reach `CircleAggregation.flat_rectangle_sides`.
- The statement counts match yours in all three files.

The findings are in the texts around the move: 3 FALSE, 2 STALE, 3 UNCLEAR. The most important is that two declarations you did not list, `pathEnd_append` and `pathSum_append`, are now also called by no proof. That makes nine uncalled declarations, not seven. Nothing was built, run or edited. My lister outputs are in `tmp/mp-round3-2026-11-30/assembly/read-A/`: `gfp-base.stm`, `gfp-new.stm`, `gs-9d.stm`, `gs-new.stm`, `circle-new3.stm`.

## a. Statement lister
- **GridFixedPoint** (`68013e5032` against now): 126 entries become 128. All 126 earlier entries are byte-identical and in order, none is removed, and two are added after `loop_shift`: `boundary_rim` and `boundary_cell_sum`. Content agrees with your `gridfixedpoint-statements.diff`.
- **GridSperner** (`9d24cd8d7d` against now): 38 entries become 34. Exactly `boundary_rim`, `boundary_cell_sum`, `flat_boundary_walk` and `flat_forward_sides` are gone. The other 34 are byte-identical and in order. The two moved statements are byte-identical to their GridSperner originals. There are 19 `theorem`s.
- **CircleAggregation:** identical to the list from my first read: 163 earlier entries unchanged, 22 added.

## b. Proof bodies
- **Claimed calls, all real:**
  - `boundary_same_of_flat` is the term `flat_square_sides flat`.
  - `flat_square_sides` is `flat_rectangle_sides flat`, and `flat_rectangle_sides` is `(green_identity h v w k).trans …`.
  - `boundary_cell_sum` uses `rectangle_turns (hMove F) (vMove F) N N`, then `(boundary_rim hn F).trans rect.symm`.
  - `boundary_turns_zero_of_flat` is `(boundary_cell_sum three F).trans (pairSum_zero N fun y hy => pairSum_zero N fun x hx => flat_iff_zero.mp flat x y hx hy)`.
  - `sides_same_of_flat` calls `boundary_same_of_flat flat`.
  - In GridSperner, `grid_counts` calls `boundary_cell_sum` and `triangle_sperner_signed` calls `boundary_rim`, both through `open … GridFixedPoint`.
- **`path_potential` / `path_independent` in GridFixedPoint:** they appear only in header text (lines 23–24). No proof calls them.
- **`loop_shift`:** its definition is its only occurrence in the Lean root, the Mathlib-side folders included.
- **`ups`, `rights`, `pathEnd_ups`, `pathEnd_rights`, `ups_sum`, `rights_sum`:** no proof outside this group calls them. Within the group, `ups` and `rights` appear in the statements and recursions of `pathEnd_ups`, `pathEnd_rights`, `ups_sum` and `rights_sum`.
- **New: `CircleAggregation.pathEnd_append` and `pathSum_append` are also now uncalled.** Their only callers were the old body of `boundary_same_of_flat` (lines 126 and 129 at `68013e5032`). Now they occur only in their own recursion. Nine declarations are uncalled, not seven.
- **`flat_boundary_walk`, `flat_forward_sides`, `GridSperner.boundary_cell_sum`:** no `.lean`, `.py` or `.json` file in the Lean root names them. They survive only in text: the HOME draft (STALE 2 below), the green-lane history and reports, and the old copies under SF in W, which are replaced when the new texts are copied.

## c. Changed header and docstring sentences
- **The two chains to `flat_rectangle_sides`, both verified.**
  - Two-sides law: `boundary_same_of_flat` → `flat_square_sides` → `flat_rectangle_sides`.
  - Obstruction: `anonymous_stair_turns_even_of_flat` → `stair_turns_same_row_add_column_of_flat` → `stair_same_row_then_column` → `stair_same_upto` → `path_potential` → `potential_first` → `strip_same` → `flat_rectangle_sides`.
  - The nearly fixed point also reaches it: `nearly_fixed_point` → `small_readings_point` → `sign_change_cell` → `unflat_cell_of_sides` → `sides_same_of_flat` → `boundary_same_of_flat`.
- **GridFixedPoint:** right, apart from UNCLEAR 6 below. This covers the first bullet, the reworded degree-law bullet, the section title, the Sperner "for one triangulation" sentence, and the docstrings of `boundary_same_of_flat`, `boundary_rim`, `boundary_cell_sum` and `boundary_turns_zero_of_flat`.
- **GridSperner header:** right.
- **CircleAggregation header:** right. `flat_square_sides` is `flat_rectangle_sides` on the square, `boundary_same_of_flat` is a call of it, and the `GridFixedPoint.boundary_cell_sum` name is now correct.

## d. README rows
- **GridFixedPoint row:** right ("a call of `CircleAggregation.flat_square_sides`", `boundary_cell_sum` on at least three places, and the degree law as its flat case).
- **GridSperner row:** right.

## e. Texts for the batch
- **`landed-record-edits.json`:** the record is unchanged since `68013e5032`. All eight `old` values equal the file's current values. Every name in edits 3, 8 and 9 exists in its module under `Becoming.GridFixedPoint` or `Becoming.CircleAggregation`, with no duplicates.
  - Edits 1, 2, 4, 5, 6, 7 and 8 are right against the Lean. Edit 9 and the history entry (edit 10) have findings below.
  - In the new reference list of edit 8, only `decidableSame` (a local instance, absent before too) and `loop_shift` are missing.
- **Record drafts** (tmp copies compared with the SF copies in W):
  - `record-draft-2.json`: law 0 is right. So are its declaration lists, the two dependency details, the 34 / 19 scope and the new history entry. All names exist. The GridSperner reference lists 33 of the 34 declarations; the missing one is `decidableSame`.
  - `record-draft.json`: the related detail and the new history entry are right.
  - Both drafts' pins have a problem (FALSE 3 below).
- **HOME-draft:**
  - Item 6's `old` occurs exactly once in `03-KNOWING.md`. Its link target `05-COLLECTIVES.md#r-a-grid-rectangle-rim-is-alike-the-sum-of-its-cell-turns` is the anchor that paragraph 1 carries. Its `new` has UNCLEAR 7.
  - The item 4 note is right.
  - The item 2 "In part: …" text is right against `triangle_sperner`'s premises.
- **Assembly README** section 6 and the last paragraph of "How it was made": right, including every "rest on" claim. The sentence "Reader A checked the move" is true now.
- **INSTALL:** the "One proof" bullet (126 + 2, no path-law call in GridFixedPoint), the counts (GridSperner 19 / 34, GridFixedPoint 75 / 128, CircleAggregation 136 / 185) and the new first row of the record-edit table are right. The "Later pieces" bullet has FALSE 1.

## Findings

**FALSE**

1. **`assembly/INSTALL.md`, "Later pieces".**
   - As written: "Seven declarations are now called by no proof: `GridFixedPoint.loop_shift`, and in `CircleAggregation` the path helpers `ups`, `rights`, `pathEnd_ups`, `pathEnd_rights`, `ups_sum` and `rights_sum` … (row MP for the six)."
   - Lean: `pathEnd_append` and `pathSum_append` are also uncalled (b above). Both are in the landed record's lists.
   - Replacement: "Nine declarations are now called by no proof: `GridFixedPoint.loop_shift`, and in `CircleAggregation` the path helpers `ups`, `rights`, `pathEnd_append`, `pathSum_append`, `pathEnd_ups`, `pathEnd_rights`, `ups_sum` and `rights_sum` … (row MP for the eight)."
   - The same two names belong in the edit 10 history sentence of `landed-record-edits.json`, which lists the same seven.

2. **`landed-record-edits.json`, edit 9** (removes `Becoming.CircleAggregation.plus_zero_right` from `references[1].declarations`).
   - Its reason as written: "No proof of this record calls it now."
   - Lean: `plus_zero_right` is called by `path_potential`'s empty-path case (`Integers.Same.of_eq (plus_zero_right _)`) and by the base cases of `rights_sum`, `ups_sum` and `stairs_sum`. All four stay in this record's law 0 and its reference list.
   - With edit 3 (which rightly drops it from law 1) and no other record naming it, a called declaration would be bound by no record.
   - Replacement: keep `plus_zero_right` in `references[1].declarations`, and add it to `laws[0].declarations`, the path law that calls it. Edit 9 then changes nothing and can be dropped.

3. **Reference pins in the tmp record drafts.**
   - `record-draft.json` pins CircleAggregation at `3558109699f0…` and `record-draft-2.json` pins GridSperner at `a1102bcf9900…`.
   - These are the bytes of `tmp/…/lanes/green/overlay/Becoming/{CircleAggregation,GridSperner}.lean`, the lane overlay from before assembly. They are not the payload bytes: now `81d2b3864e8a…` and `ef95218164f6…`.
   - The SF copy had pinned the right file at `9d24cd8d7d` (`9d8b35e848f9…`), so the tmp copy is a regression.
   - Fix: re-pin both at the copy step, not only the GridFixedPoint placeholder.

**STALE** (HOME-draft paragraphs the move made untrue; untouched by this change)

1. **Paragraph 1 (Green):**
   - As written: "The path proof supplies both the staircase case on a flat square and the two-sides law on that square (link to `03-KNOWING.md#r-a-grid-map-nearly-fixes-some-point`)."
   - Lean: the two-sides law is now `flat_square_sides` and no longer comes from the path proof.
   - Replacement: "The path proof supplies the staircase case on a flat square; the two-sides law on that square (link to `03-KNOWING.md#r-a-grid-map-nearly-fixes-some-point`) is the flat case on the square (`CircleAggregation.flat_square_sides`)."

2. **Paragraph 2 (Sperner):** it names removed or moved declarations.
   - "(`GridSperner.boundary_cell_sum`, …)" should be `GridFixedPoint.boundary_cell_sum`.
   - Its sentence on `GridSperner.flat_boundary_walk` and `GridSperner.flat_forward_sides` names declarations that no longer exist.
   - Replacement for that sentence: "With flat cells on at least three places the boundary walk is alike zero, the stock degree law (`GridFixedPoint.boundary_turns_zero_of_flat`), and bottom then right is alike left then top for any cycle size (`GridFixedPoint.sides_same_of_flat`)."

**UNCLEAR**

1. **`GridFixedPoint.lean` header, new first bullet.**
   - As written: "For any edge labels on a rectangle of the grid".
   - Lean: `green_identity` is stated for the rectangle with its corner at the origin.
   - Replacement: "on a rectangle of the grid with its corner at the origin (any other by shifting the labels)". This matches the README and section 6.

2. **HOME item 6 `new`.**
   - As written: "For any edge labels, the walk round the boundary of a near grid on at least three places is alike the sum of its cell turns".
   - Lean: `boundary_cell_sum` is about a near grid's own labels (`hMove F`, `vMove F`), not arbitrary labels.
   - Replacement: "For any near grid on at least three places, flat or not, the walk round its boundary is alike the sum of its cell turns (`GridFixedPoint.boundary_cell_sum`, from …)".

3. **Double binding and apply order.**
   - `GridFixedPoint.boundary_rim` and `boundary_cell_sum` would be declarations of both `a-grid-map-nearly-fixes-some-point` (edit 3, law 1) and `tricolored-…` (`record-draft-2`, law 0, which now only restates GridFixedPoint's laws). Under rule 4 one home suffices; `record-draft-2`'s law 0 could become a pointer to the other record.
   - Also, edit 7 inserts at `dependencies[0]`, so edits 4–6 (which address `dependencies[0]`) must be applied before it. Saying so in the file would help.

---

## Confirm of the fixes after the move's read

Reader A, last confirm. Seven of the eight fixes are right as they stand. FALSE 1 is right in the history entry, but the "Later pieces" bullet it fixed is still wrong about `loop_shift`: once the record edits apply, `loop_shift` is bound by no record (details at FALSE 1 below). No other fix introduced an error. Nothing was built, run or edited. My only new helper output is `tmp/mp-round3-2026-11-30/assembly/read-A/gfp-new2.stm`.

**FALSE 1: the count is right; the bullet needs one more change.**
- The INSTALL "Later pieces" bullet now says nine declarations and lists `pathEnd_append` and `pathSum_append` ("row MP for the eight"). The history entry (edit 10) lists the same eight helpers. The count is right.
- The same bullet still says the nine stay "so that no landed declaration leaves with it (row MP2's landed record names them)". After the edits apply, that is no longer true of `loop_shift`:
  - Edit 4 drops it from law 1.
  - Edit 8 drops it from `references[0]`.
  - No other record names it.
- The eight `CircleAggregation` helpers stay named in law 0 and in `references[1]`.
- Fix, either way:
  - Keep `Becoming.GridFixedPoint.loop_shift` in edit 8's new `references[0].declarations`, and in law 1's list if the schema needs every listed name to sit under a law. Then the parenthetical holds as written.
  - Or reword the parenthetical to: "(row MP2's landed record names the eight helpers; `loop_shift` is named by no record after this payload's record edits)".

**FALSE 2: right as it stands.**
- Edit 2's `old` equals the file's current `laws[0].declarations`. Its `new` adds only `Becoming.CircleAggregation.plus_zero_right`.
- All eight `old` values equal the record's current values.
- I applied the ten edits in order to an in-memory copy of the record. Every replace matched at apply time, and the two appends leave every earlier index valid. No index shift is needed.
- Result after applying:
  - `plus_zero_right` is in law 0 and in `references[1]`, and out of law 1.
  - Green's record is appended as the fourth dependency.

**FALSE 3 (pins): right as a procedure.** Re-pinning every reference whose sha256 differs from the placed file, then checking all pins, covers both stale overlay pins.

**STALE 1: right.** Paragraph 1 now says: "The path proof supplies the staircase case on a flat square; the two-sides law on that square is the flat case on the square itself (`CircleAggregation.flat_square_sides`)." That matches the Lean.

**STALE 2: right.**
- Paragraph 2 now cites `GridFixedPoint.boundary_cell_sum`.
- It says "With flat cells that walk is alike zero: the degree law of the grid paragraph above (`GridFixedPoint.boundary_turns_zero_of_flat`), now the flat case of the sum." Both the `3 ≤ n` premise and the anchor `#r-a-grid-map-nearly-fixes-some-point` are right, since this paragraph lands directly after that one in 03.
- The removed names are gone from both paragraphs.

**UNCLEAR 1: right.** The header now says "with its corner at the origin (any other by shifting the labels)". I re-ran the lister on `GridFixedPoint.lean`: its output is identical to my third read, so 126 + 2 still holds.

**UNCLEAR 2: right.** Item 6's `new` begins "For any near grid on at least three places, flat or not, the walk round its boundary is alike the sum of its cell turns". That matches `boundary_cell_sum`; the rest of the sentence was right before.

**UNCLEAR 3: right.**
- `record-draft-2.json` has four laws. Their declarations are exactly the 33 names of its one Lean reference (`GridSperner.lean`), with no duplicates.
- Every `Becoming.*` name in the draft is in that reference.
- `GridFixedPoint.boundary_cell_sum` and `boundary_rim` appear only in the dependency details and in the history entry, which is where a dependency names another record's declarations.
- The dependency detail on `a-grid-map-nearly-fixes-some-point` correctly says that `grid_counts` calls `boundary_cell_sum` and `triangle_sperner_signed` calls `boundary_rim`.
- The two boundary laws now have one home: law 1 of the landed record, through edits 4 and 8.

*Assembler's note: the one remaining point, the parenthetical on `loop_shift` in the hand-over, was reworded as the reader's second option.*

---

## Read of the merge with main and of the pointer sentence in Equilibria

*After train TR-30F landed, main was merged into the branch and the sentence row MP's owner asked for was added to Equilibria's header.*

Reader A, the merge read. The Equilibria pointer sentence is right, and the merge lost nothing from either side. One hand-over line needs adding: the Re-pointing list (below). Nothing was built, run or edited. My helper outputs are in `tmp/mp-round3-2026-11-30/assembly/read-A/` (`eq-base.stm`, `eq-main.stm`, `eq-new.stm`, `og-base.stm`, `og-new.stm`).

## 1. The pointer sentence in `Equilibria.lean`: right as it stands
- **Against `GridSperner.triangle_sperner`:** every premise of the theorem is named in the sentence.
  - "labels in three values" is `within : ∀ x y, y ≤ N → x ≤ N - y → f x y < 3`.
  - "the three corners labelled differently" is `ab`, `bc` and `ca`.
  - "each side carrying only its two corners' labels" is `bottom`, `hypotenuse` and `left`.
  - The conclusion, `∃ j, triangleCount N f = j + j + 1`, is "odd".
- **"Standard triangulation":** `triangleCount` counts the lower triangle of each cell when `x ≤ N - (y + 1)` and the upper one when `x < N - (y + 1)`. That is the triangle `x + y ≤ N` with every unit square cut from lower right to upper left. "Standard triangulation" is the wording GridSperner's own header uses.
- **Statements:** the lister gives 143 entries for both main (`34f427007a`) and the working file, byte-identical. `git diff 34f427007a` has a single hunk, in the "Not here" header paragraph.
- **"Sperner beyond one dimension" is still rightly listed as not in the module.** Equilibria imports `Training`, `Kernel.Enriched`, `LastChange`, `Frontier`, `EndogenousOrder`, `Gluing` and `CircleAggregation`, not GridSperner. Its only Sperner content is `sperner_one`.

## 2. The merge
- **`check_becoming.py`:** CORE holds 536 names: main's 531 (main added only `Becoming.WholeFlows`) plus my five. No name appears twice and none is lost from either side. INSTANCES (12) and APPLICATIONS (7) are unchanged. The merged file differs from main only in the CORE line.
- **`regions.json`:** valid JSON.
  - Records: 712 = 696 at base + my 13 + main's 3. Each value equals its side's, and nothing is lost or extra.
  - Main added three record entries, not two: `a-composition-runs-down-or-renews-in-time`, `loops-do-not-join-a-composition` and `wholes-summed-into-a-flow-of-their-own`.
  - Modules: 591 = 581 at base + my 9 + main's `Becoming.WholeFlows`. Each value matches its side, and no key was changed by both sides.
- **`Becoming.lean`, `README.md`, `lean-architecture.json`:** for each file, the merge against main carries exactly my changes, and the merge against my earlier tip carries exactly main's changes. Nothing is dropped from either side.
  - `Becoming.lean` keeps my five imports and main's `WholeFlows` import and header line.
  - The README keeps my five rows and the CircleAggregation (Green) row, and main's `WholeFlows` row with the line edits around it.
  - `lean-architecture.json` keeps my two libs, four modules and description, and main's 553 / 531 counts.
  - `lakefile.toml` and `periphery-manifest.json` were not touched by main.
- **Files the payload relies on or edits, changed by main since `68013e5032`?**
  - Not changed: `CircleAggregation`, `GridFixedPoint`, `GridSperner`, `InternalModel`, `TreeThreshold`, `ConleyResolution`, `DescriptionComplexity`, `Representation/PerronGap`, `Representation/Perron`, `KolmogorovCodes`. Also unchanged: the imports of the new modules (`ConleySplit`, `RequisiteVariety`, `ReadingSchedule`, `Flow`, `StrictTransport`, `Onward`, `Change`, `Likeness`, `Integers`, `Population`, `CausalGrowth`).
  - Changed: `Equilibria` and `OpenGamesOneShot`. Main renamed the "pay" vocabulary to "utility" (`twoPay` → `twoUtility`, `byPay` → `byUtility`, `pennies_pay_fst` → `pennies_utility_fst`).
    - `exact_of_flat` keeps its name and its premise. Its conclusion now reads `ExactPotential (gridDev N) (twoUtility pay₁ pay₂) Φ`, and its body still opens with `CircleAggregation.flat_iff_potential.mp flat`.
    - So the CircleAggregation header sentence ("… has an exact potential (`Equilibria.exact_of_flat`, through `flat_iff_potential`)") stays true.
    - No payload text names a renamed declaration. The only place `twoPay` appears is my own dated first report (`ASSEMBLY-READ-A.md`), quoting the Lean as it was then. That is history; leave it as is.
  - The three landed records the payload edits (`a-grid-map-nearly-fixes-some-point`, `near-aggregation-on-a-cycle`, `sperner-on-a-line`) changed on main only in sha256 pins. All `old` values in `landed-record-edits.json` still equal the merged record.

## Finding

**STALE: `assembly/INSTALL.md`, "Re-pointing".**
- As written: "Landed records that pin a file this payload changed: `near-aggregation-on-a-cycle` (`CircleAggregation.lean`: the fold), and row MP2's seven records, …"
- The payload now also changes `Equilibria.lean`, and two landed records pin it at main's bytes (`712b2cc4…`): `sperner-on-a-line` and `where-unilateral-improvement-comes-to-rest`. Neither is listed.
- Replacement: add "`sperner-on-a-line` and `where-unilateral-improvement-comes-to-rest` (`Equilibria.lean`: one docstring clause)" to the list. No declaration they name changed its statement.

*Assembler's note: the re-pointing list in the hand-over now names the two records that pin Equilibria.*
