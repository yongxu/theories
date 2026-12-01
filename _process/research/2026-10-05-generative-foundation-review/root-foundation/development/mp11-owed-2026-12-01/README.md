# Row MP11: what row MP's line still owed after MP7

*AI-written, 1 December 2026. Implementer and readers on GPT Astra (high effort) through `cx`, at Ren's word ("use astra to do more work"); coordinated by the session that held rows MP and MP7. A study: it records the pass.*

## What was done

Row MP7's records named five things as owed in row MP's own line. This row did them, on a branch above MP7's frozen tip `4275043a29`.

1. **The two owed independent reads** ([READ-OWED.md](READ-OWED.md)): the percolation lane's finishing text, and the equilibria lane's last fix. Neither lane had recorded these reads. They found docstrings that said more, or other, than their theorems:
   - in `WebEnsembles`:
     - the threshold bound was written divided by `m²` where `m` may be zero;
     - `toleratingB_iff`'s bridge was misnamed;
     - `keptReach_iter` was told as both directions;
     - a strict correlation was told as a general sufficient condition;
   - in `Correlation`: the opening's restriction, iteration and share sentences;
   - in `Equilibria`: `acyclic_existence_iff_weakly` without nonemptiness, and four more.

   Two record sentences dropped premises: rising-events' dependency on the shortening law, and where-unilateral's weak-decidedness hypothesis. All are corrected.
2. **`Hysteresis`'s module docstring** names `L ≤ hi` and `U ≤ hi`, as its band and loop laws carry them. Its `EndogenousTurning` sentence was checked and is true as it stands.
3. **`Representation/Perron.lean`'s docstrings** are brought to the pin. Mathlib's matrix-norm and primitive-matrix modules are compiled. The bridge from this file's rate to the `linfty` operator norm is the next Lean step. The primitivity premise is `Matrix.IsPrimitive` by `Matrix.isPrimitive_iff`.
4. **The crosswalk entry for reversal and collapsibility** (`theories/becoming/results/atlas/entries/correspondences.json`), owed since row MP's install. Collapsibility is told as concerning odds ratios, not what the pooling record states, and attributions are marked as unverified recollection.
5. **Four records** drop the owed items from their next steps, and say in their scopes what was read and built. Each has one history entry.

## How it was checked

- **Docstrings and comments only.** Every declaration header and proof body in the five Lean files is byte-identical to `4275043a29` (394 headers, checked by two independent scripts).
- **Core builds.** Queued scratch builds of `Hysteresis`, `WebEnsembles`, `Correlation` and `Equilibria`: no unclean build step, empty axiom reports ([part2-build.json](part2-build.json), [read-c-build.json](read-c-build.json)).
- **Mathlib side.** `Perron` compiles with the pinned toolchain, exit 0 ([perron-compile.log](perron-compile.log)).
- **An independent read of the whole diff** ([READ-INDEPENDENT.md](READ-INDEPENDENT.md)) found eight more. One was wrong: a scope said the receipt bound "the current bytes", which MP11's own edits had changed. All eight were fixed, and the same reader confirmed them ([READ-CONFIRM.md](READ-CONFIRM.md)).
- No person has reviewed it.

## For the train

The core run covers the four core modules: their bytes changed in docstrings only. The periphery receipt covers `Representation.Perron`. Then the records' pins, the render (the crosswalk page is generated from `correspondences.json`), and the path-selected gate.
