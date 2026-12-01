# Row MP, lane robustness: register (30 November 2026)

## What the lane proves

`Becoming.RobustReading` reads a target `R` of worlds through observations `obs i w` under a family of models `i`. With no axioms, it proves that one model-free decoder reads `R` exactly iff `R` agrees at any two (model, world) pairs that share an observation. This is Kernel I's `exactSummary_iff_fibers` on models × worlds.

For certificates of observations, a certificate is sound under every model iff it lies below the fiber box, so the box is the greatest sound certificate. A complete certificate grants `o` iff the fiber diamond holds at `o`. Through the kernel bus `agree_refutes_closed_cert`, an observation reached from both sides is withheld by every sound certificate and certified by no exact one. Under two one-bit models, each model reads exactly, yet the pool grants nothing.

At the coded family over Boolean sequences, robust reading is Horizon's `Passes` pointwise. It is refutable at finite stages exactly under Markov's principle, never verifiable, and every run is approached by runs that do not read robustly. That an actual family of models meets these premises, no proof gives.

## Modules and build

- `overlay/Becoming/RobustReading.lean`: 268 lines, 11 theorems, 15 declarations.
- Last build: `build-RobustReading.json`, with `unclean: []` and `with_axioms: {}`.
- `lister-RobustReading.txt` comes from the same tree. All five checks in `Lister.lean` compile.
- The lane has used 13 Lean runs in all; this pass used 2.
- The full suite was deliberately not run.

## This pass (findings of the second read)

- **N1: fixed.** Added `sound_iff_below_fiberBox`, the positive law. `sound_withholds_iff` now calls it in both directions, so "greatest sound certificate" is now a stated theorem.
- **N4: fixed.** Renamed the three coded-family theorems:
  - `robust_not_verifiable` → `coded_not_verifiable`
  - `refutable_robust_iff_markov` → `refutable_coded_iff_markov`
  - `adheres_not_robust` → `adheres_not_coded_robust`

  Nothing outside the lane cited the old names. I checked the MP folder, main and the worktrees.
- **N2: fixed in the text.** Claims that rested on the `Lister.lean` checks now read "a few lines; not stated". The EV17 citation no longer carries a SHA. Item 2 below is what is owed.
- **N5: partly fixed.** The module docstring went from 105 lines to 66, and the module from 291 lines to 268. Item 1 removes about 20 more lines. The remaining excess over about 120 lines is accepted: it comes from the reader's end forms.
- **F6 wording:** now reads "does not by itself exhibit a confused pair".

## Owed

**Payload status (30 November, after the folds):** item 1 is done on the payload branch: the calibration at one process is `Sequences.refutable_passes_iff_markov` in `Horizon`, and Horizon's `refutable_passes_iff_markov` and `Verification.verifiable_compl_refutable_markov` call it. Item 2 is met: `SelectionHorizon` landed in train TR-30N, and the docstring now names it without the branch.

1. **Move the fixed-process calibration into Horizon (N3, medium; a landing condition).** Owner: Horizon's owner, or the integrator at landing. The steps:
   - (a) Move `RobustReading.refutable_passes_at_sequences_iff_markov`, with its statement and proof unchanged, into `L/becoming/Becoming/Horizon.lean`. Put it after `refutable_passes_iff_markov` (line 453) as `Becoming.Sequences.refutable_passes_iff_markov` or a name the owner prefers.
   - (b) Replace the `.mp` direction of `refutable_passes_iff_markov` with `Lister.lean` example (a): the calibration applied to `law Unit Bool (Sequences.process Bool) (fun n r => r.act n) …`.
   - (c) Replace the argument inside `Verification.verifiable_compl_refutable_markov` (`Verification.lean:511`) with `Lister.lean` example (b): `¬ Eventually ↔ Passes`, through `Ideals.RefutableBy.congr`.
   - (d) In `RobustReading`:
     - delete the theorem;
     - change the last step of `refutable_coded_iff_markov` to Horizon's name;
     - change the docstring's "its home is Horizon … owed at landing" into a pointer.
2. **EV17 citation (N2, low).** Owner: the integrator. The module docstring names row EV17's `SelectionHorizon.threshold_locating_band_failure_iff_markov`. It is unlanded, on `claude/ev17-selection-horizon-20261129` at `b5eb20825`. If EV17 is not on main when RobustReading lands, delete that sentence. Otherwise leave it.
