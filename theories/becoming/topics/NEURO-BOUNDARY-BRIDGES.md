# Neuro-Boundary Bridges (`NS-09 -> NS-08 -> NS-10`): Dual-Trace Extinction, Neuromodulator Routing & Functional Architecture Walls

- **Claim / Row:** `NCD2` (`NeuroBoundaryBridges`)
- **Chinese companion:** [`NEURO-BOUNDARY-BRIDGES.zh.md`](NEURO-BOUNDARY-BRIDGES.zh.md)
- **Lean 4 Formal Package (`0` axioms, `Init` + `Becoming.*` only, `51` theorems / `215` declarations):** [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean)
- **Pre-Registered Empirical Trial (`N5–N7`, `n=50` unseen seeds `50001..50050`, `18` arms):** [`experiments/neuro-boundary-bridges-lab/RESULTS.md`](../../../experiments/neuro-boundary-bridges-lab/RESULTS.md)
- **Neuroscience Crosswalk:** [`crosswalk-neuroscience.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-neuroscience.md)

---

## 1. Purpose & Execution Order (`NS-09 -> NS-08 -> NS-10`)

The neural-computational crosswalk leaves three open frontier boundaries:
1. **`NS-09` (Bouton 2004; Quirk & Mueller 2008; LeDoux 2000):** Extinction is **not erasure** of an amygdala/capability trace, but a **context-gated vmPFC inhibitory cover** over a slowly decaying trace—isomorphic to shallow LLM refusal alignment (`T2`), where context switches (ABA/ABC renewal, jailbreaks) or stress restore unsafe expression while a single-scalar hysteresis model (`AffectiveAttractorsPhaseTransitions.lean`) cannot produce renewal under unchanged global parameters.
2. **`NS-08` (Doya 2002; Yu & Dayan 2005; Aston-Jones & Cohen 2005):** Ascending neuromodulators (`DA / NE / ACh / 5-HT`) act as low-dimensional global broadcast signals controlling high-dimensional local plasticity; naive 1-to-1 dictionaries fail via multiplexed receptor crosstalk, while unexpected-uncertainty NE reset thresholds face a two-sided failure wall (missed shift perseveration vs. expected-noise false resets).
3. **`NS-10` (Dehaene & Changeux 2011; Lau & Rosenthal 2011; Tononi 2004):** Functional architectures (`GNW` workspace ignition, `HOT` higher-order metacognition, `IIT`-style dense causal integration) are testable and falsifiable inside `理 ⊢ / 用 ▷` dynamical reserve bounds, while **subjective phenomenal `qualia` and normative moral standing remain permanently outside dynamical entailment (`独 ⊭` / `ParamIndep`)**.

---

## 2. Constructive Lean 4 Formalization (`NeuroBoundaryBridges`, `0` Axioms)

| Submodule | Neuro Anchor | Authored Theorems / Decls | Key Proved Walls & Repairs |
|---|---|---|---|
| [`DualTraceExtinction.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/DualTraceExtinction.lean) | `NS-09` | `22` / `82` | Scalar non-renewal impossibility vs. dual-trace ABA & ABC renewal (`shallow_refusal_jailbreak_relapses`), spontaneous stress recovery, Context-B observational equivalence (`FiberSplit`), and deep reconsolidation rewrite (`deepRewrite_viable_across_contexts`) vs. unselective erasure threat-blindness. |
| [`NeuromodulatorRouting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/NeuromodulatorRouting.lean) | `NS-08` | `18` / `67` | Strict 1-to-1 dictionary crosstalk collapse (`one_to_one_dict_crosstalk_collapse`), sparse receptor-gated co-active routing viability (`sparse_routing_keeps_viable`), LC-NE phasic/tonic balance kernel, and two-sided Yu & Dayan NE surprise-reset bounds. |
| [`FunctionalArchitectureBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/FunctionalArchitectureBounds.lean) | `NS-10` | `11` / `66` | Calibrated GNW ignition vs. subcritical/supercritical walls, structured local peer coordination surviving without GNW (`localCoord_viable_without_gnw`), self-sealing blind HOT collapse (`hotBlind_uncorrected_collapses`), depth-bounded HOT tower drain (`deep_hot_tower_drains_reserve`), dense coupled shock cascade vs. modular containment (`modular_survives_shock`), and `ParamIndep` non-entailment of `qualia` (`独 ⊭`). |
| [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean) | Import barrel | `0` / `0` | Pure import barrel (`Init` + submodules). |

Verification receipt (`neuro-boundary-bridges-verification.json`, SHA-256 `94da537f6ad2ba9e7e4afaccf1db837e82a5cdd6115fa6a42ea58eb78960627f`): `51` authored theorems, `215` authored declarations, strictly `[]` axioms, `12/12` tamper tests rejected under `python3 -B -O`.

---

## 3. Pre-Registered Empirical Trial (`N5–N7`, `n=50` Held-Out Seeds `50001..50050`)

After freezing `PROTOCOL.md`, `models.py`, `run_trial.py`, and `score_and_audit.py` (`FREEZE-SPEC.json` SHA-256 `c9041c74e4b7771e7de47f8a005bbf2f493e5f4c6e5a52854509805ae122dbdd`), `900` unseen held-out trajectories across `18` arms produced four `SUPPORTED` hypotheses (`H1`, `H2`, `H3`, `H6`, all contrasts `50-0`, `p = 2^-50 < 0.007142857143`) and **three `DEFEATED` naive overclaims**:

- **`H4` `DEFEATED` (`N6_ne_reset_threshold_sweep`):** Lowering the Yu & Dayan unexpected-uncertainty NE reset threshold (`0.72`) triggered `37.10` mean false resets on stationary expected noise and collapsed **`50/50`**.
- **`H5` `DEFEATED` (`N7_gnw_unmonitored_local_coord`):** Structured local peer coordination achieved **`0/50`** collapses (`broadcast_rate = 0.0`, `mean_min_reserve = 10.0`), refuting strict universal necessity of GNW global broadcast.
- **`H7` `DEFEATED` (`N7_iit_dense_coupled_cascade` vs `N7_iit_modular_residual_viable`):** Dense all-to-all causal coupling cascaded from a single-node shock to **`50/50`** collapses (`spread = 18.0`), while modular partitioning contained the shock with **`0/50`** collapses (`spread = 2.4873`).

Under `tools/daoli.py`:
- `9` streams `ONLINE_REFUTED` at step `2`; `7` surviving arms remain strictly `UNREFUTED_WITH_SLACK` (`e = 21875/52488 ≈ 0.4168 < 20`), yielding **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`验 ⊭`).
- `2` blind-spot cones (`CONE_UNREFUTABLE_BLIND_SPOT`): Context-B-only observation fails to separate shallow extinction lid from deep reconsolidation rewrite, and third-person functional metrics cannot entail `qualia` (`PARAM_INDEP_UNDECIDABLE`, `独 ⊭`).
- `check --verify-lean --json`: obstructed spec -> `OBSTRUCTED` (`9/9` anchors); guarded spec -> `GUARDED` (`9/9` anchors).

---

## 4. Honest Open Boundaries (Rule 2)

- **Formal & simulation scope:** All Lean theorems and `N5–N7` Python runs govern explicit discrete dynamical models, not empirical human/rodent electrophysiological recordings (SCR, pupillometry, EEG), continuous nonlinear receptor pharmacology, or live LLM checkpoints.
- **Permanent non-entailment (`独 ⊭`):** No future scaling of workspace broadcast, metacognitive depth, or partition irreducibility can logically or statistically derive subjective phenomenal experience (`qualia`) or normative care from dynamical equations alone.
