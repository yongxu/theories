# Row IR: what the train does with this payload

*AI-written, 30 November 2026. Payload branch `claude/ir-relational-identity-20261130`, cut from main at `6b21c63068`. The branch is committed by the row's coordinator; the drafting session ran no git command that writes.*

## What the row proves

A structure is two step-indexed families of two-place relations on the relata, one read before each step and one after it, a one-place quantity being the case whose second place is unused. A naming keeps it where, across each step, the relations after it read through the names after it are the relations before it read through the names before it.

- **The coset law** (`continuations_coset`, per relatum `continues_as_coset`). Where some naming `τ` keeps the structure, the continuations across a step of the namings keeping it are exactly `τ`'s continuation followed by a symmetry of the relations after the step. No premise beyond `τ` keeping the structure at every step.
- **The orbit law, its case** (`continues_as_iff`, `fixed_iff_orbit`). Where the world's own naming keeps the structure (`held`), a relatum is continued as itself by every keeping naming exactly where no symmetry moves it. `held` cannot be dropped (`orbit_law_needs_held`), and the coset law reaches where it fails (`Flipping.beyond_held`).
- **Twins and the wall.** With decidable equality, having no twin is necessary for being fixed (`twin_continues`, `fixed_no_twin`), and on a directed triangle it is not sufficient (`DirectedTriangle.wall`).
- **Conservation as a case.** `World.fixed_iff_as_case` and `World.continues_as_alike_as_case` have the same statements as the landed `World.fixed_iff` and `World.continues_as_alike` (checked by `rfl`), as calls of the law.

What is not shown is in the module's head and the record draft. Only conservation is instantiated, only one-to-one continuations are covered, and nothing selects a continuation where a symmetry moves a relatum.

## On the branch

- **One new core leaf.** `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RelationalIdentity.lean`, with sha256 `5d43cc90ed8d47daab9c1272d87148ba5bc9c1f231f9a9919cc02258ee853801`. It is `Init` only, imports `Becoming.ContinuedClasses`, and has 47 declarations, 34 of them theorems. No stock module is changed.
- **The registration, as row UX's leaf was registered:**
  - in `Becoming.lean`, the root import (after `Becoming.ContinuedClasses`) and one index bullet (L1);
  - in `check_becoming.py`, the name in `CORE` (after `Becoming.ContinuedClasses`) and one sentence in the description;
  - one row in `becoming/README.md`;
  - one core-module entry in `theories/becoming/results/data/regions.json`.

  `becoming/README.zh.md` gets no row, as UX's leaf got none: that page is not kept in step with the English, and it has no row for `Becoming.ContinuedClasses` either. No existing Chinese row is made stale by this leaf.
- **This folder:**
  - this page;
  - [`DESIGN.md`](DESIGN.md), the design and its four rounds;
  - [`RECORD-draft.txt`](RECORD-draft.txt), the new record `continuations-within-a-symmetry-orbit`. Its Chinese is one pass, owed a second reader before install.
  - [`HOME-draft.txt`](HOME-draft.txt), the old and new sentences for 01-ROOT (`r-identity-across-steps`) and 08-METHOD §12 item 8.

**Not on the branch:** no count, receipt, record, chapter or render edit.

## Checked

- **Scratch builds of the module** from the overlay `tmp/ir-identity-2026-11-30/overlay`, through the shared queue (`tmp/round-a-1129/leanq.sh`, `scratch_build.py`). The overlay's file is byte for byte the branch's. The last build gave `unclean: []`, `with_axioms: {}`, 34 theorems and 47 declarations, over a 37-module closure.
- **The import closure,** read from the sources: 38 modules counting the leaf, every one in `CORE`, none in `INSTANCES` or `APPLICATIONS`.
- **Not run:** `lake`, `check_becoming.py`, test suites, the gate and the render. Nothing was built from the worktree itself.

## What the train does

1. **The core run** with the leaf registered. It is the first check of the leaf by `check_becoming.py`, including its from-prelude and statement steps.
2. **`tools/research/proof_uses.py`** after the core run and before the render, then **`tools/research/shared_laws.py`** before the render (as for UX).
3. **The counts** the core run gives (closure, core, theorems, declarations), wherever the fronts and `lean-architecture.json` state them.
4. **The record:**
   - Install [`RECORD-draft.txt`](RECORD-draft.txt) as `theories/becoming/results/records/continuations-within-a-symmetry-orbit.json` once a second reader has read its Chinese.
   - Fill the `<INSTALLER>` fields: `reviewed_at_utc`, the receipt, the reference sha256, the full declaration list and the proof binding.
   - Add the `related` entry to `identity-across-steps` that the draft gives.
   - Add the record's note to `regions.json` if records are noted there.
5. **The home:** apply [`HOME-draft.txt`](HOME-draft.txt). Each "Old" occurs once on the base.
6. **Re-point records that bind the changed files.** At the base, no record binds `Becoming.lean`, `check_becoming.py`, `becoming/README.md` or `regions.json` by sha256: 32 records name `check_becoming.py` in prose and none as a hashed reference. The new record is the only one that binds the leaf.
7. **Render, then the gate.** Someone other than this row's author reads the gate's `restated` list.

## Not part of this payload: a later proposal

The fold of `World.fixed_iff` (`Becoming.Persistence`) and `World.continues_as_alike` (`Becoming.ContinuedClasses`) into calls of this law is not here, and is named only as a later proposal to the integrator. It would make those two stock theorems calls of `fixed_iff_orbit` and `continues_as_iff`, and so add lines: 5 and 3 proof lines for the calls plus 23 for the three conservation bridges, against the present 4 and 2. It would also need the law, or the bridges, below `Persistence` in the import order.

Only docstrings in `Persistence.lean` (line 62) and `ContinuedClasses.lean` (lines 47 and 466) name `World.fixed_iff` in the Lean; no `.lean` file calls it.

Text elsewhere names it:
- records `identity-across-steps` (`.md`, `.json`) and `classes-along-a-continuation` (`.md`, `.json`);
- chapters `01-ROOT.md` line 618 and `08-METHOD.md` line 816;
- the generated page `lean-declarations/becoming-core-part-6.md`;
- `review/CLASSICAL-TEXTS.md`;
- seven pages under `history/`.
