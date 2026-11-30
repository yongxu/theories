**Lane `green` (row MP4): statement reader's findings**

I read the whole of `GridGreen.lean` and checked it against the frozen targets and the stock declarations it calls. Its SHA-256 matches the report's `c3eaaa09…`. The build receipt shows `unclean: []`, `with_axioms: {}` and 27 theorems; I counted 27 `theorem` lines in the file. The module imports only `Becoming.GridFixedPoint` and `Becoming.Flow`, and neither is in `INSTANCES` or `APPLICATIONS`.

I wrote two scripts, both under `tmp/mp-round3-2026-11-30/lanes/green/reader/`:
- **`enum81.py`** enumerates all 81 corner labellings. It confirms both `three_place_cell` and `cell_counts`, with 0 failures. The counts are 12 cells turning forward with 1 tricolored triangle, 12 turning backward with 1, 51 not turning with 0, and 6 not turning with 2. The other diagonal (a–c) gives the same counts.
- **`tri.py`** checks that `triangleCount` equals an independent count over all N² unit triangles of the standard triangulation of x + y ≤ N. It also checks that this count is odd on 18,000 random Sperner labellings for N = 1…6, with no failures.

There are no high- or medium-severity problems. All findings are low.

**Findings**

1. **`square_sperner`: stops short (low).** It covers only a winding of +1 (boundary alike `(3, 0)`) or −1 (alike `(0, 3)`). `grid_counts` already gives the general law: the boundary is alike `(3P, 3M)` and the triangle count is `P + M + 2D`. So for any winding w, `P = M + w` and the triangle count has the parity of w. A winding of zero then gives an even count. The end form is `Same (boundaryTurns F) (3 * w, 0) → k forward = k backward + w ∧ ∃ j, k triangles = j + j + w % 2`, plus its mirror. ±1 can stay as corollaries.

2. **`triangle_sperner`: stops short (low).** The conclusion is parity only. The signed form (cells turning one way less cells turning the other is ±1) is proved on the filled square but not stated for the triangle. Target 7 asked only for parity, so this is optional.

3. **`boundary_cell_sum`: a join that is proved but not told (low).** For any n ≥ 3 the boundary walk is alike the sum of the cell turns. The stock's `boundary_turns_zero_of_flat` and `sides_same_of_flat` are therefore its flat cases. Neither the module header nor the report's "Existing stock" section says so, and they should, for the later fold.

4. **Module header and docstrings say too little (low).** The header is three sentences. It names neither the main theorems with their premises nor the join to the stock, i.e. that `boundary_same_of_flat` is the flat case of `green_identity`. Several theorems have no docstring: `flat_iff_zero`, `boundary_rim`, `boundary_cell_sum`, `fill_count`, `two_label_side`'s companions and `on_corners`. The fix is a header paragraph listing `green_identity`, `boundary_same_of_flat` (with the stock's type), `square_sperner` and `triangle_sperner`, each with its premises, plus a docstring on `fill_count` saying the count is preserved exactly.

5. **`three_place_cell` is not used by anything downstream (low).** Target 4 is met through it, but `grid_counts` and the theorems after it run through `cell_counts`, which talks about the edge-label `cellTurn`, not the walk `cellTurns`. Both lemmas are true and both are needed for the targets as frozen. A one-line note would tell the reader that the two agree, because a step back on three places is a swapped step (`move_reverse`).

6. **No wall for the boundary condition in `triangle_sperner` (low).** There is no witness that dropping a side condition or corner distinctness can give an even count. The frozen targets did not ask for one; the stock has the pattern in `boundary_needs_three_places`.

7. **Names `Field`, `Pair` and `boundary_same_of_flat` (low).** `abbrev Field` and `abbrev Pair` are very general names. `Field` would collide with Mathlib's `Field` if `Becoming.GridGreen` is ever opened on the Mathlib side. `GridGreen.boundary_same_of_flat` has the same short name as the stock theorem while `GridFixedPoint` is opened; the brief asked for this, but the later fold must remove one of the two. A rename such as `Grid2`/`Diff` would avoid the first.

**Sound as stated**
- **Target 1:** `cellTurn` (right then up, less up then right) and `flat_iff_zero`. It is an iff with `Flat`, using `loop_shift` and `same_of_loop`.
- **Target 2:** `green_identity` is pushed further than frozen, to any w × k rectangle.
  - **Sides:** bottom row y = 0 and right column x = w, against left column x = 0 and top row y = k.
  - **Orientation:** `rim` is bottom + right − left − top.
  - **Summation:** cells x < w, y < k, summed rows of columns.
  - **Proof:** `strip_turns` and `rectangle_turns` glue by `erase_edge`. I traced the logic and it is correct.
- **Target 3:** `boundary_same_of_flat` has exactly the stock statement's type (`Field Pair` unfolds to `Nat → Nat → Nat × Nat`). Its proof is a call of `green_identity` with `pairSum_zero` and `flat_iff_zero`.
- **Targets 4 and 5:** `three_place_cell` and `cell_counts`.
  - The diagonal runs from lower right to upper left, giving triangles {a, b, d} and {b, c, d}. "Tricolored" means pairwise distinct.
  - The three-way disjunction is exhaustive. It is proved by `below_three` four times, then `decide`, and the axiom report is empty.
  - The 81-case enumeration confirms both lemmas.
- **The chain to target 6:** `boundary_rim` (needs 3 ≤ n, used for `turns_reverse`), `boundary_cell_sum`, `sum_scaled`, the `gridTotal` lemmas and `grid_counts`.
- **Target 6:** `square_sperner` in both orientations. Here "one boundary round" is the stock's counterclockwise `boundaryTurns` alike `(3, 0)`, or `(0, 3)` for the other way. The conclusion is the signed excess of one plus a triangle count of `j + j + 1`.
- **Target 7:**
  - `two_label_side` is correct.
  - `fill` / `filledGrid` copy each row's hypotenuse label rightward.
  - `fill_count` preserves the count exactly. I checked its three cases (x < r, x = r, x > r) by hand: every filler triangle has two equal corners.
  - `triangleCount` counts both orientations of small triangle inside x + y ≤ N and none outside, matching an independent count of all N² triangles.
  - `corner_round` is correct.
  - `triangle_sperner` assumes exactly the classical condition: labels below 3, three distinct corner labels, and each side carrying only its two endpoints' labels. Its conclusion is odd parity.
- **Names:** "Sperner" is used only for dimension two, on the square cut by one fixed diagonal and on the standard triangulation of the right triangle.
- **The report:** its account of the targets, proof calls, theorem count and hash is accurate.

**Verdict: ready.** The low items above are telling fixes and optional end forms, and are worth doing before landing.

**What I did not read**
- The statements of the helper lemmas in `Flow`, `Amounts` and `Change` (`total_congr_on`, `steps_within`, `total_add`, `total_steps_add`, `mark_zero`, `Naturals.add_congr`) beyond their names and use. I relied on the clean build for them.
- The rest of `GridFixedPoint.lean`, `CircleAggregation.lean` and `Flow.lean` beyond the declarations the lane calls.
- `PROMPT.md` and `cx-run1.txt`.
- The records under `theories/becoming/results/records/`. My sweep for an existing two-dimensional Sperner was a grep of `Becoming/*.lean` only, which found just `Equilibria.sperner_one`, the one-dimensional case.
- Whether the modules `GridFixedPoint` and `Flow` themselves import, further down, a module listed in `INSTANCES` or `APPLICATIONS`. I checked only the direct imports.
