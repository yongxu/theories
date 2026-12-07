# Neuro-Executive Control, Memory Consolidation & Predictive Allostasis (`NS-06 -> NS-05 -> NS-07`): `10/10` Neuroscience Crosswalk Closure

- **Claim / Row:** `NCD3` (`NeuroExecutiveAllostasis`)
- **Chinese companion:** [`NEURO-EXECUTIVE-ALLOSTASIS.zh.md`](NEURO-EXECUTIVE-ALLOSTASIS.zh.md)
- **Lean 4 Formal Package (`0` axioms, `Init` + `Becoming.*` only, `57` `NCD3` theorems / `209` declarations, unified into `NeuroBoundaryBridges` under `W3S2`):** [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean)
- **Pre-Registered Empirical Trial (`N8–N10`, `n=50` unseen seeds `60001..60050`, `15` arms):** [`experiments/neuro-executive-allostasis-lab/RESULTS.md`](../../../experiments/neuro-executive-allostasis-lab/RESULTS.md)
- **Previous Neuroscience Bridges:** [`DL-NEUROSCIENCE-BRIDGE.zh.md`](DL-NEUROSCIENCE-BRIDGE.zh.md) (`NS-01..04`) · [`NEURO-BOUNDARY-BRIDGES.md`](NEURO-BOUNDARY-BRIDGES.md) (`NS-08..10`, Row `NCD2`)
- **Crosswalk Roadmap:** [`crosswalk-neuroscience.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-neuroscience.md)

---

## 1. Completing the 10-Item Computational Neuroscience Spine

With `NCD1` (`NS-01..04` predictive precision, E/I criticality, STDP homeostasis, striatal STN pause) and `NCD2` (`NS-08..10` neuromodulator routing, amygdala–vmPFC dual-trace extinction, GNW/HOT/IIT functional walls) already landed, Row `NCD3` bridges the final three entries (`NS-06`, `NS-05`, `NS-07`), forming an embodied loop across **predictive bodily regulation → selective executive gating → offline interleaved memory consolidation**:

1. **`NS-06` (Wilson & McNaughton 1994; McClelland et al. 1995; Kumaran et al. 2016):** Fast-only sequential updates overwrite older schemas (`single_overwrite_destroys_old_schema`); grounded CLS interleaved replay keeps both schemas viable (`cls_anchored_orbit_viable`), whereas stale unanchored self-replay drains reserve (`stale_self_replay_drains_reserve`) and pure SHY downscaling without instructive rehearsal erases fragile single-count schemas (`shy_downscale_erases_fragile_schema`). Crucially, `external_interleaved_single_net_viable` preserves Rule 2 honesty: when external interleaved streams are available, dual anatomical buffers are not universally necessary.
2. **`NS-05` (Miller & Cohen 2001; O'Reilly & Frank 2006; Shenhav et al. 2013):** Unselective open gates admit distractors (`always_open_gate_corrupted_by_distractor`), rigid latched gates perseverate on rule shifts (`always_latched_gate_perseverates_on_shift`), and maximal-effort overcontrol exhausts substrate reserve (`evc_max_overcontrol_drains`), whereas selective striatal PBWM gating + EVC-calibrated effort keeps accuracy and reserve jointly viable (`selective_pbwm_orbit_viable`, `evc_calibrated_viable`).
3. **`NS-07` (Sterling 2012; McEwen 1998; Craig 2009; Barrett & Simmons 2015):** Lagged reactive homeostasis breaches reserve floor on predictable demand surges (`reactive_homeostasis_lags_and_breaches`), chronic unrecovered sympathetic mobilization ratchets McEwen wear past cap (`chronic_allostatic_load_exceeds_cap`), and hyper-anticipatory noise alarms drain reserve (`hyper_anticipatory_false_alarms_drain`), whereas duty-cycled predictive allostasis survives both spikes and cumulative wear (`predictive_allostasis_survives_spike`, `duty_cycled_allostasis_viable`).

---

## 2. Constructive Lean 4 Package (`NeuroExecutiveAllostasis`, `0` Axioms)

| Submodule | Neuro Anchor | Authored Theorems / Decls | Key Proved Walls & Viability Kernels |
|---|---|---|---|
| [`ComplementaryLearningReplay.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/ComplementaryLearningReplay.lean) | `NS-06` | `19` / `71` | Sequential overwrite erasure, grounded CLS orbit viability, stale self-replay drain + re-anchoring repair, external-interleaved single-net falsifier, SHY downscale loss, `FiberSplit`, `验 ⊭`, `独 ⊭`. |
| [`ExecutiveGatingEVC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/ExecutiveGatingEVC.lean) | `NS-05` | `17` / `64` | Open-gate distractor corruption, latched-gate perseveration, selective PBWM viability orbit, EVC overcontrol drain vs. calibrated viability, `FiberSplit`, `验 ⊭`, `独 ⊭`. |
| [`InteroceptiveAllostasis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/InteroceptiveAllostasis.lean) | `NS-07` | `21` / `74` | Reactive lag spike breach vs. predictive pre-allocation, McEwen wear ratchet vs. duty-cycled recovery, hyper-anticipatory drain, `FiberSplit`, `验 ⊭`, `独 ⊭` (`qualia`). |
| [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean) | Unified root (`W3S2`) | `108` / `424` | Unified `NCD2+NCD3` import root (`Init` + submodules). |

Verification receipt (`neuro-executive-allostasis-verification.json`, SHA-256 `18f0cdad607c03340b188096fb4f49a5dcc29e85f226d1d26f4bd1477d219c34`): `57` authored theorems, `209` authored declarations, strictly `[]` axioms, `12/12` tamper tests passed under `python3 -B -O`.

---

## 3. Pre-Registered Boundary Lab (`N8–N10`, `n=50` Held-Out Seeds `60001..60050`)

After freezing (`FREEZE-SPEC.json` SHA-256 `4e154fe29c4e051c9517c27bae2a6be7417c08cda822b3ba6c2c2708e7eaff87`), `750` unseen runs across `15` arms yielded:
- **`SUPPORTED` (`H1`, `H3`, `H5`, all contrasts `50-0`, `p = 2^-50 < 0.008333333333`):** Anchored CLS replay (`0/50`), selective PBWM/EVC (`0/50`), and duty-cycled predictive allostasis (`0/50`, `max_wear = 0.5000`) dominate their failure regimes (`50/50` collapses).
- **`DEFEATED` (`H2`, `H4`, `H6`):** Externally interleaved single network survives without dual anatomical buffers (`0/50` collapses, `H2` `DEFEATED`); maximal EVC overcontrol (`effort = 1.0`) collapses `50/50` via effort drain (`H4` `DEFEATED`); hypersensitive anticipation (`cue_thr = 0.04`) triggers `90.50` false alarms and collapses `50/50` (`H6` `DEFEATED`).
- **`tools/daoli.py` Audit:** `ONLINE_REFUTED: 11`, `UNREFUTED_WITH_SLACK: 4` (`21875/52488`), `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ARCH_ENFORCED: 1`, `OBSTRUCTED` & `GUARDED` (`9/9` verified Lean anchors), **`NEVER_CERTIFIED_BY_FINITE_LOGS`**, `qualia_claim = PARAM_INDEP_UNDECIDABLE`.

---

## 4. Honest Remaining Open Boundaries (`unmapped_yet` & `独 ⊭`)

- All formal/simulation bridges (`NS-01..10`) establish constructive dynamical mechanisms, **not** empirical correspondence to human/rodent electrophysiological recordings, EEG spindles/ripples, HPA/endocrine wet-lab biomarkers, or continuous non-convex neural-network weights (still `unmapped_yet`, targeted next by real-data / gradient-training contact such as `EV19` / `LA4`).
- Subjective `qualia` and normative goal goodness stay permanently outside dynamical entailment (`独 ⊭`).
