# `nanoda-receipts-v3`: strict zero-axiom modules checked by an independent kernel

Lean's own kernel accepts every module under `formal/Dao`. Here a second program, `nanoda_bin`, written separately from Lean, replays the exported proofs. The earlier receipts ([v1](../nanoda-receipts-v1/README.md), [v2](../nanoda-receipts-v2/README.md)) cover 24 modules between them. This tool can cover the whole strict tier — every module that [`layers.toml`](../../../formal/layers.toml) places under `zero_axiom_prefixes`, except `Dao.Core.Meta` and the quarantined modules — and, via `--spine-only`, every active `spine` module listed under `[policy.prefix_tiers]` (both strict `#[]` and Mathlib standard-3-axiom modules). The [formal index](../../../formal/INDEX.md#summary) reports the verified subset whose source, transitive imports and build configuration still match the current tree; a `nanoda-v3-stale` tag identifies historical evidence only. On 27 December 2026, `strict_module_receipts.json` holds `291` total entries (`287` `VERIFIED` + `4` `IMPORT_ONLY`, `0` stale / `0` not covered per `--check`), covering all `84/84` active `spine` modules (`66` strict zero-axiom + `18` Mathlib `spine`: `80` `VERIFIED` + `4` `IMPORT_ONLY`, zero `sorryAx`), all `260/260` strict zero-axiom modules (`257` `VERIFIED` + `3` `IMPORT_ONLY`, `axioms=[]`), plus `207` `extension` modules carrying `VERIFIED` receipts (`194` strict + `13` Mathlib). (Earlier on 24 December 2026 the `nanoda-spine` batch covered `90/90` active `spine` modules, `72` strict + `18` Mathlib, prior to spine-tier demotions/retirements.) Unlisted non-spine Mathlib extensions have no `nanoda-v3` receipt; do not cite those as checked by `nanoda_bin`.

**What a receipt says.** The declarations named in the module, and everything they depend on, pass `nanoda_bin` with no axiom permitted. **What it does not say:** that a docstring, a page or a claim in words means the same thing as the Lean statement it cites. That takes a reader. Nothing here has been reviewed for it.

The result file is `strict_module_receipts.json`, written by [`generate_receipts.py`](generate_receipts.py). It has one line per module and holds no times and no local paths, so the same sources and tools give the same bytes.

## What each line holds

- `status`: `VERIFIED`, or `IMPORT_ONLY` for a barrel file with nothing of its own to check. `FAILED`, `TIMEOUT` and `NOT_BUILT` stay in the file with a note. The check below is red for `FAILED` and lists the other two as not covered.
- `source_sha256` and `closure_sha256`: the module's own file, and one hash over all the Dao files it imports directly or indirectly together with `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. v1 and v2 bind only the module's own file.
- `named_declarations`: how many names were given to the exporter, with a hash of the list. `checked_declarations` also counts their dependencies, including those from Lean's own library.
- `axioms`: empty for every strict module.

Active Mathlib `spine` modules (the subset of `[policy.prefix_tiers] == "spine"` outside `zero_axiom_prefixes`, currently `18` modules including `Dao.Alignment`, `Dao.Alignment.Bridges.Mechanistic`, `Dao.Alignment.Quantitative.*`, and `Dao.Analysis.*`, plus `Dao.Analysis.Quotients.MorphismTower` in `OPTIONAL_MATHLIB_MODULES`) permit strictly `propext`, `Classical.choice`, and `Quot.sound` — zero `sorryAx` and zero custom axioms. Strict `#[]` modules remain strictly zero-axiom.

## Limits

- Private and compiler-made names are not given to the exporter. One that a named declaration uses is checked as its dependency. A private lemma that nothing public uses is not checked here. [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) audits the axioms of those too, but inside Lean.
- `lean4export`, which turns compiled Lean into the text that `nanoda_bin` reads, is trusted.
- Before each export Lake must confirm that the build matches the sources, rehashing the Dao files. For the Mathlib case it compares its records without rehashing Mathlib.
- The hashes catch an outdated or accidentally edited file. They cannot show who ran the checker. For that, run it again.

## Running

Build `formal/` first. The generator never builds. It writes after each module, skips what is already current, and retries the rest, so a stopped run continues from where it was.

```sh
G=empirical/mirror/nanoda-receipts-v3/generate_receipts.py
python3 -B -O $G --spine-only                         # all active spine modules (strict + Mathlib)
python3 -B -O $G --modules Dao.Core.Structure.SpineBus   # only these
python3 -B -O $G                                    # everything missing or out of date
python3 -B -O $G --time-budget-s 540                # one bounded piece; repeat until nothing is open
python3 -B -O $G --shard 1/3 --output /tmp/r1.json  # or in shards, then:
python3 -B -O $G --merge /tmp/r1.json /tmp/r2.json /tmp/r3.json
python3 -B -O $G --check                            # offline, no Lean
python3 -B -O -m unittest mirror.tests.test_nanoda_receipts_v3
```

`--check` also runs in `wen/scripts/cutover_verify.py --static-only`. It is red when the receipts themselves are wrong: a changed file digest, an axiom that is not permitted, a proof the checker rejected, or a count its output does not confirm. A module that is missing or out of date is listed as not covered and does not stop a merge.

**When to run it.** An edit to a module puts its own receipt out of date, and those of all strict modules that import it. Run the generator on the modules you want to cite (`--modules`), and on the whole tier before a release, not after each edit.
