I read the lane's Lean against all six frozen targets and the stock it calls. There is nothing false or unproved. The findings are all docstring or packaging fixes, so the verdict is **ready after the listed fixes**.

## Findings

1. **`separation_iff_bool_choice` docstring** (docstring-overclaims, medium). The docstring says: "Lean's constructive core does not prove two-valued unique choice. This equivalence does not prove its unprovability."
   - The first sentence is a claim about what Lean can prove, and no theorem here proves it. It is also about general unique choice, while the equivalence is about the listed form, `ListedBoolChoice`. The general form being unprovable would not make the listed form unprovable. A reader may still infer that `ListedSeparation` is unprovable, which nothing here shows.
   - "Lean's core" can also be read to include `Classical.choice`, and with it (b) holds.
   - The brief asked for exactly this sentence; the reader prompt says the docstring should only say this lane proves neither. I followed the reader prompt.
   - Fix: "Whether the listed principle holds without `Classical.choice` is not settled; with it, it holds. This lane proves neither the principle nor that it is unprovable." Optionally point to the open notes in `Likeness.lean:150` and `ProcessRepresentation.lean:63`.

2. **`listed_complete`, and the report's "Existing stock" section** (already-in-stock / join-not-by-proof-term, medium).
   - On a listed space with `separates`, `nonneg` and `antisymm`, the cutoff of `ConleyResolution.exact_law_separate` already holds at the closed resolution `ε = 0`: `d x y ≤ 0 → x = y`.
   - So the stock already gives a code at a closed resolution that never rises along `T`, falls exactly where `¬ Law.Returns T x`, and separates the law's components.
   - What is new in `listed_complete` is the positive strict resolution and the passage to every positive `δ`. The code clauses themselves are a fresh call of `reach_separate`.
   - The report says the stock "assumed a cutoff" but does not say the cutoff is met here at `0`.
   - The join the lane misses: at `ε₀` the strict code equals the law's code, `reachCode all (lawEdge T)`, by `bits_congr` and `reachB_eq` with `strict_reach_iff_law`. That is the step `exact_law_separate` makes, and stating it shows the code does not depend on `ε₀`.
   - Fix: state that equality and say plainly in the report what the stock already gives.

3. **`closed_line_wall`** (stops-short, low). The witness does meet every other premise of `listed_complete`:
   - listed: `Merge3.every`
   - zero diagonal: `line.refl`
   - zero only for equal points: from `line_exact`
   - a total decided order on `Nat`
   - a positive value, `1`

   The theorem states none of these, so the reader has to check them by hand.
   - Fix: add the premises as conjuncts, including a `TotalOrder natOrderedScale` value. Also add `¬ ChainRecurrent natOrderedScale next line.d .a`, so one theorem shows strict chains right and closed chains wrong at the same point.

4. **`listed_resolution`, premise `positive`** (stops-short, low).
   - It is used only when every distance is zero.
   - It is also necessary, because `Isolates` contains `Strict M M.zero ε`.
   - The end form is an iff under the other premises: `(∃ ε, Isolates M d ε) ↔ ∃ e, Strict M M.zero e`. A one-line corollary.

5. **`listed_resolution`, `antisymm` with `separates`** (other, low).
   - `antisymm` is used only to turn `d x y ≤ 0 ∧ 0 ≤ d x y` into `d x y = 0`.
   - With `separates` stated as `M.le (d x y) M.zero → x = y` (the stock's `exact` form), `TotalOrder.antisymm` is no longer needed in `make`. It is still used for the right disjunct in the case with no positive distance.
   - So this is a matter of phrasing, but worth noting.

6. **`Strict`** (already-in-stock, low). `StrictTransport.Strict Le a b := Le a b ∧ ¬ Le b a` is the same definition. Either reuse it as `StrictTransport.Strict M.le`, or note that it duplicates it.

7. **Module header** (other, low). It names neither `listed_complete` nor the wall nor the calibration. It does not say what stays out (the compact metric theorem, a continuous Lyapunov function, attractor–repeller pairs); only the report says that. The phrase "A strict chain can use a jump at its endpoint only at a larger resolution" is opaque.
   - Fix: lead with the main theorem and its premises, name the wall and the calibration, and add a "not proved here" line.

## What I checked on the points you flagged

- **(1) Order structure and premises.**
  - `OrderedScale` gives reflexivity and transitivity.
  - `TotalOrder` adds totality (used in `least_weight`), antisymmetry (used in `make` and when all distances are zero), and the decided comparison (used in the filter, in `make` and in `distanceEq`).
  - The positive element is the explicit premise `positive`.
  - `nonneg` and `separates` are used in `make`.
  - The zero diagonal is not a premise of `listed_resolution`; it enters only through `law_step_strict`. This matches targets 2 and 3.
- **(2) `chain_recurrent_iff_returns`.**
  - It quantifies over every `δ` with `Strict 0 δ` on the correct side, as a nonempty return (`Branching.Returns`).
  - The forward direction uses only `iso`, at `ε₀`.
  - The required docstring sentence is in `listed_complete`.
- **(3) The three clauses of `listed_complete`** are exactly:
  - `code (T x) ≤ code x`;
  - `code (T x) < code x ↔ ¬ ChainRecurrent`;
  - `code x = code y ↔ ∀ δ > 0, mutual strict reach at δ`.

  The recurrence equivalence is added as a fourth clause.
- **(4) The wall is correct.** On `Nat` every positive `ε` is at least 1, `a` returns by closed chains at every positive resolution (`chain_returns_mono` with `coarse_returns`), and `a` does not return under the law.
- **(5) The calibration.**
  - Both principles are in `Prop` and quantified over every `S : Type u` with a covering list, with no decided equality.
  - The proof of (b) → (a) applies (b) at `S × S`, in the same universe.
  - Both directions follow the brief's sketch, and (b) → (a) goes by proof term through `separating_iff_decided`.

## Theorems read and found sound as stated

- `strict_step_closed`, `closed_step_strict` and `nat_strict_succ_iff_closed`: target 1, with the exact successor shift on `Nat`.
- `least_weight`; `listed_resolution`, whose middle disjunct together with the lower-bound clause does make `ε` the least positive distance whenever one occurs.
- `law_step_strict`, `strict_reach_iff_law`, `chain_recurrent_iff_returns`, `reach_iff_every_positive`.
- `strictEdge_decides`, `distanceEq`, `listed_complete`.
- `closed_line_wall` (true as stated; see finding 3).
- `choice_of_separation`, `separation_of_choice`, `separation_iff_bool_choice`. I checked the two-valued case split on `v x = v a` by hand.
- Each claimed call by proof term is in the proof text: `reach_separate`, `law_returns_iff_reach`, `separating_iff_decided`, `chain_returns_mono`, `Witness.coarse_returns`, `Witness.law_not_returns`, `mem_pairsOf`.
- The core module imports only `Becoming.ConleyResolution`. Neither it nor `ConleySplit`'s direct imports appear in `INSTANCES` or `APPLICATIONS`.
- The build receipt shows `unclean: []`, `with_axioms: {}` and 15 theorems, matching the report. The file's SHA-256 matches the one in the report.
- The report's account of each target is accurate, apart from the missing stock overlap in finding 2.

## Verdict

Ready after the listed fixes. Findings 1 and 2 are the ones that matter; the rest are optional. Nothing is false or unproved, and every frozen target is met: target 5 is pushed slightly further, and target 2 matches the target as frozen.

## Not read

- `Kernel/Enriched.lean` beyond what is reachable through `OrderedScale` (in `DissipativeOpen`).
- `ConleySplit.lean`, apart from its imports and `law_returns_iff_reach`.
- `ConleyResolution` lines 1–197 (the `bits` lemmas) and the definitions of `reachB` and `pairsOf`/`mem_pairsOf`.
- The bodies of the stock lemmas in `ListTests` and `Prelude`.
- The transitive import closure beyond `ConleySplit`'s direct imports.
- `cx-run1.txt` and `build.err`, which I only looked at the head of; it was empty.
