# Row NP, stage A: Lean names at what they prove

29 November 2026, Claude session (AI-written), on [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-29-other-names-at-what-is-proved.md) "Yes, claim it". Built on the joint KJ/RA tip `9d2c52daa`, stacked so as not to wait for it on main.

**What changed.** Twenty-two declarations renamed by what their statements state ([table](RENAME-TABLE.json)), statements and proofs unchanged, no aliases. Eleven were Prop-valued predicates named `*Law` on 27–28 November that fill the `law` slot of `ParamIndep.not_entails`, none a law in [method §10](../../../../../../theories/becoming/chapters/08-METHOD.md#law)'s three senses; ten are the theorems that inhabit them; one is `unified_periodic_table`, now `four_quadrants_hold`. Docstrings beside them that called them "law", "Genuine" or "Non-hollow" now say what they state. The names the joint batch renames itself (`54f50c054`) are not here.

**Found on the way.** `EvidenceAboveUpkeepGainAboveOutlay` (formerly `ChainAcquiredLaw`, in the spine) restates three fields of `ChainAcquiredSystem`, so it holds of every such system; the non-entailment in `reversed_efficacy_twin_not_entails` is from a predicate true of every system of the type. Its docstrings now say so. The theorem is correct; it says less than its old wording.

**Read.** A second reader (Opus, read only) checked each entry against its Lean body: sixteen as drafted, six corrected (three names, four readings). The implementer's comment-stripping comparison shows the seventeen edited `.lean` files identical to `9d2c52daa` outside comments, after the rename.

**Checks run.**
- `Becoming.DownstreamConcernAndMediatedReturn` by `scratch_build.py`: `unclean: []`, `with_axioms: {}`, 41 theorems.
- Each edited Mathlib-side file compiled with Lean v4.30.0-rc2 against the main checkout's build, read only (mirrored oleans in a git-ignored scratch folder): ScaleIrreducibility (Core, PeriodicTable), GenerativeViability (Core, LoveField, ContinuousFEPBridge, LoveFieldBridges, CognitiveFlow, CognitiveBridges), OperationalSpace.PeriodicTable, OpenOntology (Core, PeriodicTable), ConcernEmergence (Core, ScaleConcern, PeriodicTable, root). All passed.

**Not run, left to the batch on the combined tree.** The `OperationalSpace` root file (blocked by a stale olean in the main checkout; its only change is one line of its module comment); the two tamper tests that embed the names (`test_generative_viability_tampers.py`, `test_concern_emergence_tampers.py`, edited, need a package build); the core run, the package receipts, `proof_uses.py`, record re-pointing (the records `concern-emergence-and-open-ontology-phases`, `generative-viability-core`, `material-cognitive-flow-and-metacognition`, `non-possessive-generative-coupling-and-love-field`, `open-ontology-and-scale-condensation`, `scale-irreducibility-hierarchy` and the atlas entries still name the old identifiers), the render (`DAOLI-ROSETTA` from `wisdom-ir.json`, the Lean index and declaration pages) and the full gate.

**Stage B, not started.** The module and package names `ConcernEmergence`, `LoveField`, `CognitiveFlow`, the `PeriodicTable` files and their module headers; also "genuine reserve-updating" in a few dynamics docstrings, and the `law` binder of `not_entails`, kept.
