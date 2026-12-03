# CausalFlowPhysics (CFP1)

What can a local observer recover from a reversible joint evolution, and what changes when a finite system is observed at increasing scales?

| Module | Result and boundary |
| --- | --- |
| [`InternalEntropyProduction`](CausalFlowPhysics/InternalEntropyProduction.lean) | `exact_quantum_entropy_production` identifies local production with mutual information plus bath relative entropy for a product preparation with final bath support contained in the reference support. `quantum_landauer_thermal_bound` specializes to Gibbs baths. `past_hypothesis_necessary_bell_countermodel` and `singular_bath_support_necessary_swap_countermodel` each give −log 2, dropping only preparation or only support containment, respectively. |
| [`DecoherenceAndClassicality`](CausalFlowPhysics/DecoherenceAndClassicality.lean) | `pointer_decoherence_entry_law` computes the damping of each matrix entry. `orthogonal_records_eq_pinch` recovers exact dephasing; `cz_partial_decoherence_wall` retains a nonzero off-diagonal entry for a biased bath. |
| [`CurieWeissSSB`](CausalFlowPhysics/CurieWeissSSB.lean) | `cwExpectedMag_zero_field_eq_zero` is exact at finite size. For positive β and βJ > 1, `cw_noncommuting_thermodynamic_limits` proves a common positive floor eventually in size at each positive field, not convergence to a specified infinite-volume magnetization. `cwParamagnetic_tendsto_zero` concerns mean-field iterations for 0 ≤ βJ < 1. |
| [`CausalFlowPhysics`](CausalFlowPhysics.lean) | `local_observation_prefix_cannot_certify_global_isolation` and `finite_magnetization_prefix_cannot_certify_permanent_lock` rule out exact prefix-based classifiers. `causal_flow_physics_firewall_not_entails` supplies a physically admissible witness and an adverse evaluation; dynamics alone do not entail unrestricted evaluation. |

## Reproduce

From this directory, with the parent Lake project's pinned toolchain and built dependency oleans available locally:

```sh
python3 -B -O check_causal_flow_physics.py
```

The verifier snapshots and hashes the four sources, compiles them in order in a fresh directory with `-DwarningAsError=true`, checks headline theorems in their defining modules, and audits **every** module-owned environment constant (including generated helpers) for axiom dependencies and forbidden flags. Authored counts separate named theorems, definitions (including abbreviations), and structures. It rejects `UniversalKernel` throughout the import closure. The allowed axiom set is `Classical.choice`, `Quot.sound`, `propext`, not the empty set.

Inventory: **113 theorems / 159 authored declarations**; no unused leading theorem premises detected. [HeadlineContracts.lean](HeadlineContracts.lean) pins all 36 headline types independently of the modules. The verifier checks exact coverage and compiles these contracts against its fresh build.

`python3 -B -O test_causal_flow_physics_tampers.py` runs the 19 named controls independently. Each physical or evaluative counterexample first compiles a proof of the negation of the proposed claim, then requires the attempted proof to fail at that claim for the expected reason. The frozen-path gate checks branch edits since the merge-base (`git diff main...HEAD`) plus dirty working-tree paths (`git status --porcelain`). `diff_main_tip` reports tip parity separately; an advancing `main` does not by itself fail this gate. No frozen file is updated.

Read [`causal-flow-physics-verification.json`](causal-flow-physics-verification.json) for the verdict, imports, and per-constant axioms. `frozen.head` records `HEAD` at receipt-generation time, before committing the receipt. The `modules` and `checker_files` SHA-256 digests attest the four Lean modules and the checker, control suite, and contract specification. A full pass requires exit 0, `status: passed`, and `true` for `headline_contracts_verified`, `frozen_paths_checked_untouched`, and `tampers_checked`; `--skip-tampers` cannot attest to the controls. These conditional theorems do not establish their premises for an observed system.
