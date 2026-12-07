# Living Mind Full-Map Boundary Lab (`LMM1`)

> **Epistemic Status (`AGENTS.md` Rule 2):** `SYNTHETIC_DISCRETE_TRIAL_ONLY`. This lab tests synthetic discrete dynamical models corresponding to [`LivingMindMap`](../integrated-correction/general-framework/generative-basis/lean/living-mind-map/LivingMindMap.lean); passing synthetic trials never establishes empirical correspondence with human psychology, neuroscience, pedagogy, or deployed LLMs (`NEVER_CERTIFIED_BY_FINITE_LOGS`).

## Structure
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): Pre-registered hypotheses `H1`–`H9`, `25` regimes across Suites A, B, and C, held-out seed range (`50000..50039`, `n = 40`, `120` steps/seed, `1,000` episodes total).
  - **Suite A (`学/习/教/育/改/悟/误`):** `xue_without_xi`, `xi_steady_efficient`, `xi_shift_rigid`, `xue_xi_recalibrated`, `yu_graded_autonomy`, `ni_over_pampering_collapse`, `gai_in_frame_ok`, `gai_frame_blind_fail`, `wu_frame_refinement_rescue`.
  - **Suite B (Endogenous Dual-Pathway Attention, Fatigue & Meta-Attention):** `attn_pure_bottom_up`, `attn_pure_top_down`, `attn_gated_dual_pathway`, `attn_unrested_fatigue_collapse`, `attn_periodic_rest_survives`, `meta_continuous_starves`, `meta_cadenced_breaks_lock`.
  - **Suite C (`七情六欲` & `验 ⊭`):** `ai_depressive_freeze`, `ai_manic_denial`, `ai_live_unbinding`, `you_productive_forethought`, `si_zero_info_rumination`, `desire_five_senses_bounded`, `desire_yi_unbounded_hijack`, `desire_six_gates_grounded`, `wall_post_T_crowding_switch`.
- [`run_lab.py`](run_lab.py): Pure-stdlib simulation generating [`results/summary.json`](results/summary.json).
- [`test_lab.py`](test_lab.py): `-B -O`-safe unit verification (`7` suites covering hygiene, determinism, `H1`–`H9`, and Suites A–C).

## Reproduce
```bash
python3 -B -O -W error experiments/living-mind-map-lab/run_lab.py
python3 -B -O -W error -m unittest discover -s experiments/living-mind-map-lab -v
```
