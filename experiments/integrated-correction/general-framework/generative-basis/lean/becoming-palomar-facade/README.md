# `Becoming` Palomar Challenge / Solution Facade (`BecomingPalomarFacade`)

A zero-axiom, `Init`-only (zero Mathlib) Palomar-format Challenge / Solution contract facade for the `Becoming` core kernel (`leanprover/lean4:v4.30.0-rc2`, unified `lean/` workspace).

## Attribution & License

This facade adapts the Challenge / Solution / `comparator.json` / `formalization.yaml` structure from [`PalomarRegistry/PalomarTemplate`](https://github.com/PalomarRegistry/PalomarTemplate) (commit `2891de4c48955af824969a263d31b25e7a9a1406`), licensed under the **Apache License 2.0** (`Apache-2.0`). A verbatim copy of the upstream license and template files is stored in [`sources/ai-formal-proofs-2026/palomar-and-ym-methodology/`](../../../../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/ANALYSIS.md).

## Structure

- `BecomingPalomarFacade.lean` (141 lines): proved solution module (`0` `sorry`, `#print axioms` = `[]`, `-DwarningAsError=true`) inside the unified `lean/` workspace proving all 14 `BecomingPalomar.*` theorems directly from `Becoming.Kernel.{Modal, DissipativeOpen, Enriched, Diagonal}` and `Becoming.FinitePrefixFirewall`.
- `Challenge.lean.template` (121 lines): trusted Palomar statement contract declaring the exact 14 `BecomingPalomar.*` theorem signatures (kept as `.lean.template` so the unified workspace contains zero `.lean` files with `sorry`; rename to `Challenge.lean` alongside `BecomingPalomarFacade.lean` -> `Solution.lean` in a standalone Palomar runner).
- `check_becoming_palomar_facade.py` & `test_becoming_palomar_facade_tampers.py`: unified-workspace verifier and negative tamper suite checking `-j1` live `lean` `v4.30.0-rc2` compilation (`-DwarningAsError=true`), `14/14` `#print axioms` = `[]`, exact `Challenge.lean.template` vs `BecomingPalomarFacade.lean` theorem signature alignment, `.olean` dominator-tree skeleton extraction, fresh/external kernel replay, zero commercial-vocabulary leakage, zero Python `assert`, and tamper rejections, emitting `becoming-palomar-facade-verification.json`.
- `extract_olean_skeleton.py`: inspects compiled `.olean` `Environment`, `ConstantInfo`, and `Expr` AST references directly via `lean --stdin` (no regex scraping), producing [`MINIMAL-SKELETON.md`](MINIMAL-SKELETON.md) and [`olean-skeleton.json`](olean-skeleton.json) with exact transitive closures, dominator-tree ownership folding, `Meta.isDefEq` cross-checks, and ratio vs the 619-module `becoming-verification.json` core (`6/619` modules, `128/40776` core `.olean` constants).
- `external_kernel_replay.py`: checks `PATH` via `shutil.which` for `lean4export`, `nanoda_bin`, `con-leche`, `con-ron`, and `comparator`, honestly records `"not_installed"` when absent locally without fabricating external replay, and runs an independent fresh-process Lean 4.30.0-rc2 `Lean.Kernel.check` + `Lean.Kernel.isDefEq` + `Meta.isDefEq` + 0-axiom replay (`external-kernel-replay.json`).
- `comparator.json`: specifies `permitted_axioms: []` (strictly stronger than Palomar's 3-axiom cap) and `enable_nanoda: true`.
- `formalization.yaml`: Palomar v0.4 metadata record.

## Covered Theorems (14 `BecomingPalomar.*`, `0` Axioms `[]`)

- **P1** (Quotient blindness, window coarsening, exact contextual summaries): `p1_fiberSplit_refutes_closed_cert`, `p1_fiberSplit_map_coarsen`, `p1_exactSummary_iff_fibers`
- **P2** (`Modal.Gfp` step viability, carrier-polymorphic cyclic dissipative invariance, `VSimulation` absorbing radius transfer): `p2_gfp_step_viability`, `p2_cyclic_scale_pair_dissipative_invariant`, `p2_absorbing_radius_transfer`
- **P3** (Crossed-context anti-ranking, monotone scalar collapse): `p3_total_refutes_crossed_relations`, `p3_monotone_scalar_collapse`
- **P4** (Lawvere diagonal unsaid, open unfolding non-return): `p4_gap_unsaid`, `p4_unfolds_never_returns`
- **Dual Non-Entailment** (`验 ⊭` and `独 ⊭`): `bp_finite_prefix_sound_monitor_passes_bad`, `bp_finite_prefix_agree_refutes_exact_classifier`, `bp_param_indep_cannot_entail`, `bp_param_indep_cannot_entail_dep`

## Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/check_becoming_palomar_facade.py --with-tampers
```

## Epistemic Boundaries (`验 ⊭` & `独 ⊭`)

- **验 ⊭ (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** As documented in Palomar and `Becoming`, a green Lean build, `.olean` minimal-skeleton audit, and empty `#print axioms` establish formal type-checking and `Challenge`-to-`Solution` definitional equality under `Init` alone; finite verification logs never substitute for empirical validation of theorem premises on real systems.
- **独 ⊭ (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`):** Purely structural and dynamical theorems in the minimal kernel skeleton never entail normative choices without an explicit normative stance (`ParamIndep.cannot_entail`).
