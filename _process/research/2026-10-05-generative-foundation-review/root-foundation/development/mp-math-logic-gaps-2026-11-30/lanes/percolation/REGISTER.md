# Row MP, lane percolation: register (30 November 2026, finishing fixer)

## What the lane proves

Take courses of independent true/false steps, where each step has its own natural weights `P i : Q i` (a product weighting) and no positivity is assumed. Under every such weighting, two rising events correlate positively: `mass A · mass B ≤ mass (A ∧ B) · T n` (`Correlation.ProductWeighting.harris`, Harris's inequality in counting form). Each induction step calls `FreeEnergyCounting.rearrange`. Falling events correlate too, and a rising event anticorrelates with a falling one. With one weight `p : q` at every step, every rising event's share is nondecreasing exactly when `p·q' ≤ p'·q` (`rising_share_mono_iff`). On finite webs whose links are kept by the steps, "formation `b` gives by step `t`" is a rising event (through `Lasting.below_orbit`), so these events correlate under every product weighting. With every threshold 1 they are reach within `t` kept links (`kept_reach`). On a web whose formations are all listed, reach by a chain of any length is giving at step `all.length` (`kept_connected`, through the stock `Iteration.iter_within_length` and `commutes_false`). So connection events correlate, and their share rises with the kept share. For one tolerating formation, the stock Chebyshev and exponential tails give a finite window in the kept share. Nothing is stated about a giant component, a critical probability or limits in `n`.

## Modules and count

- `overlay/Becoming/Correlation.lean`: 44 theorems, sha256 `c6146b70…96f7`.
- `overlay/Becoming/WebEnsembles.lean`: 42 theorems, sha256 `dcf30779…4f3a`.
- Total: 86 theorems.
- Build: run14 for Correlation, run13 for WebEnsembles. Both are `unclean []` and `with_axioms {}`, and the scratch copies have the same sha256.
- Lister: `lister/calls3.txt` shows the following calls.
  - `kept_reach_within` calls `Iteration.iter_within_length` and `Iteration.commutes_false`.
  - `product_not_needed` calls `ProductWeighting.cross`.
- This pass used 5 Lean runs (runs 11 to 15). There is no Mathlib-side file.

## Findings closed in this pass

- **N1.** `Witness.product_not_needed` now reads `¬ ∃ W P Q T, ProductWeighting W P Q T ∧ ∀ w ∈ courses 2, W w = agree w`. Before, it held only because `agree [] = 0`. The proof is still `cross` on the agreed values.
- **N2.** The WebEnsembles opening now says "first two bullets". It also says which laws take every product weighting and which take one weight.
- **N3.** Pushed to its end. It adds `keptStep`, `keptReach_iter`, `iter_keptReach`, `kept_reach_within` and `kept_connected`.
- **N4.** "Those need the reals" is removed. The text now says "a threshold for a whole web"; the finite one-formation window is in WebEnsembles.

## Owed

1. **Landing** (row MP integrator).
   - Copy both overlay files byte for byte into `L/becoming/Becoming/`.
   - Add `import Becoming.Correlation` and `import Becoming.WebEnsembles` to `L/becoming/Becoming.lean`.
   - Run the core run, then `tools/research/proof_uses.py`, then the render.
   - The full suite and gate were deliberately not run here.
2. **Crosswalk** (atlas owner, through the integrator; regenerate with `tools/research/atlas.py`, never hand-edit the pages).
   - In `theories/becoming/results/atlas/entries/correspondences.json`, entry `cx-dpc-percolation`:
     - set `"carried": "not-carried"` to `"carried-in-part"`;
     - set `targets` to `Becoming.Correlation.ProductWeighting.harris`, `Becoming.WebEnsembles.kept_connected`, `Becoming.WebEnsembles.kept_correlate`, `Becoming.WebEnsembles.kept_share_mono` and `Becoming.WebEnsembles.threshold_above`/`threshold_below`;
     - change the reading to: positive association of connection events and monotonicity in the kept share, on every finite web; one formation's finite window; giant component, critical probability and size scaling not carried.
   - In `entries/correspondence_groups.json`, group `dynamics-physics-complexity`, change "…self-organized criticality, percolation or dissipative structure" to "…self-organized criticality, percolation beyond positive association and monotonicity of connection events on finite webs, or dissipative structure".
3. **Records** (row MP integrator). Write one result record in `theories/becoming/results/records/`: Harris for product weightings, the exact share order (`rising_share_mono_iff`), and the correlation of connection events (`kept_connected` with `kept_correlate`).
4. **Second read of this pass's new text** (the next checker). This covers `kept_reach_within`, `kept_connected`, the restated `product_not_needed`, and the two edited openings.
5. **An extension, not a defect** (row MP, any lane). Share monotonicity with a weight for each step. The statement: `ProductWeighting W P Q T → ProductWeighting W' P' Q' T' → (∀ i, P i * Q' i ≤ P' i * Q i) → Rising A → ∀ n, mass W A * T' n ≤ mass W' A * T n`. It uses the same `rearrange` step as `rising_share_mono`, and raising one link's reliability needs it. `rising_share_mono`, `ensemble_share_mono` and `kept_share_mono` stay one weight until then.
