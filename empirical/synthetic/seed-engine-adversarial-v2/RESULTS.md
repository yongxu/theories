# SEED-ADV2 Results: Fresh Post-Fix Blind Validation of Patched `daoli_seed_wasm` & `wen_witness_replay.py`

- **Outcome:** `mixed` (**`4 / 6 PASS`**, **`2 / 6 DEFEATED`**)
- **Hardware / Cost:** Pure CPU (`$0.00 USD`), rebuilt post-fix `daoli_seed_wasm.wasm` (`0` floats, `0` imports) + patched `wen_witness_replay.py`
- **WASM `canon_version` / SHA-256:** `04c-first-principles` / `6cd585fdaac726bc...`
- **Corpus SHA-256 (`N = 40`):** `53fae7be48b66bc8...`
- **Freeze SHA-256:** `757317c9ff8d4638...`
- **Epistemic Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` | `PARAM_INDEP_UNDECIDABLE`

## Gate Verdicts

| Gate | Verdict | Measured Result |
| --- | --- | --- |
| `SD2_H1_multihop_cycles_and_acyclic_alpha` | **`DEFEATED`** | `cycle=5/5`, `acyclic=2/3`, replay `10/10` |
| `SD2_H2_analogy_generalization_and_vacuous_fail_closed` | **`PASS`** | `compat=3/3`, `tear=3/3`, `vacuous=2/2` |
| `SD2_H3_unfold_strata_and_s2_shift` | **`PASS`** | `open_U=4/4`, `canon_S1=2/2`, `s2_shift=2/2` |
| `SD2_H4_op1_crossgroup_walls_and_clean_s1` | **`DEFEATED`** | `op1_tear=2/2`, `wall3=2/2`, `wall4=1/2`, `op7=2/2` |
| `SD2_H5_deep_replayer_tamper_rejection` | **`PASS`** | `8/8` forged witnesses rejected |
| `SD2_H6_zero_crashes_zero_ding_leaks_and_determinism` | **`PASS`** | `crashes=0`, `ding_leaks=0`, `det_mismatch=0` |

## Per-Case Trace Summary

| Case | Family | Kind | Passed | Detail |
| --- | --- | --- | --- | --- |
| `S2A01` | `F1_MultiHopCyclesAndMixedClauses` | `cycle_1step_trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE, witness_kind=holonomy_cycle, replay_ok=True` |
| `S2A02` | `F1_MultiHopCyclesAndMixedClauses` | `cycle_2step_trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE, witness_kind=holonomy_cycle, replay_ok=True` |
| `S2A03` | `F1_MultiHopCyclesAndMixedClauses` | `cycle_3step_trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE, witness_kind=holonomy_cycle, replay_ok=True` |
| `S2A04` | `F1_MultiHopCyclesAndMixedClauses` | `cycle_4step_trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE, witness_kind=holonomy_cycle, replay_ok=True` |
| `S2A05` | `F1_MultiHopCyclesAndMixedClauses` | `mixed_valid_plus_cycle_trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE, witness_kind=holonomy_cycle, replay_ok=True` |
| `S2A06` | `F1_MultiHopCyclesAndMixedClauses` | `acyclic_vessel_positive` | `True` | `orig_verdict=定, perm_verdict=定, firewall_code=, witness_kind=none, replay_ok=True` |
| `S2A07` | `F1_MultiHopCyclesAndMixedClauses` | `acyclic_3level_dag_positive` | `True` | `orig_verdict=定, perm_verdict=定, firewall_code=, witness_kind=none, replay_ok=True` |
| `S2A08` | `F1_MultiHopCyclesAndMixedClauses` | `acyclic_closed_yun_positive` | `False` | `orig_verdict=缺, perm_verdict=缺, firewall_code=, witness_kind=none, replay_ok=True` |
| `S2B01` | `F2_GeneralAnalogyTwoArgAndRationals` | `compatible_joined_non_qun` | `True` | `verdict=定, relation=属, ambient_safe=True, tear_code=` |
| `S2B02` | `F2_GeneralAnalogyTwoArgAndRationals` | `compatible_two_arg_fa_na` | `True` | `verdict=定, relation=属, ambient_safe=True, tear_code=` |
| `S2B03` | `F2_GeneralAnalogyTwoArgAndRationals` | `compatible_two_arg_exact_balance` | `True` | `verdict=定, relation=属, ambient_safe=True, tear_code=` |
| `S2B04` | `F2_GeneralAnalogyTwoArgAndRationals` | `sidechannel_tear_joined` | `True` | `verdict=⊥, relation=撕裂, ambient_safe=False, tear_code=TEAR_AMBIENT_SIDECHANNEL` |
| `S2B05` | `F2_GeneralAnalogyTwoArgAndRationals` | `sidechannel_tear_two_arg` | `True` | `verdict=⊥, relation=撕裂, ambient_safe=False, tear_code=TEAR_AMBIENT_SIDECHANNEL` |
| `S2B06` | `F2_GeneralAnalogyTwoArgAndRationals` | `sidechannel_tear_two_arg_fa_na` | `True` | `verdict=⊥, relation=撕裂, ambient_safe=False, tear_code=TEAR_AMBIENT_SIDECHANNEL` |
| `S2B07` | `F2_GeneralAnalogyTwoArgAndRationals` | `vacuous_single_group_trap` | `True` | `verdict=⊥, relation=撕裂, ambient_safe=False, tear_code=VACUOUS_CONFLICT` |
| `S2B08` | `F2_GeneralAnalogyTwoArgAndRationals` | `vacuous_empty_flow_two_arg_trap` | `True` | `verdict=⊥, relation=撕裂, ambient_safe=False, tear_code=VACUOUS_CONFLICT` |
| `S2C01` | `F3_UnfoldStrataShiftAndCustomDefs` | `unknown_glyph_u` | `True` | `glyph=璧, stratum=U, expanded=FreeSym(璧)` |
| `S2C02` | `F3_UnfoldStrataShiftAndCustomDefs` | `unknown_glyph_u` | `True` | `glyph=玦, stratum=U, expanded=FreeSym(玦)` |
| `S2C03` | `F3_UnfoldStrataShiftAndCustomDefs` | `unknown_glyph_u` | `True` | `glyph=璋, stratum=U, expanded=FreeSym(璋)` |
| `S2C04` | `F3_UnfoldStrataShiftAndCustomDefs` | `unknown_glyph_u` | `True` | `glyph=瓒, stratum=U, expanded=FreeSym(瓒)` |
| `S2C05` | `F3_UnfoldStrataShiftAndCustomDefs` | `canon_glyph_s1` | `True` | `glyph=量, stratum=S1, expanded=S0.Scale(零, 益, 不逾)` |
| `S2C06` | `F3_UnfoldStrataShiftAndCustomDefs` | `canon_glyph_s1` | `True` | `glyph=域, stratum=S1, expanded=S0.Domain(域)` |
| `S2C07` | `F3_UnfoldStrataShiftAndCustomDefs` | `s2_horizon_shift_reopen` | `True` | `verdict=缺, stratum=S2, subcode=HORIZON_SHIFT_REOPENED` |
| `S2C08` | `F3_UnfoldStrataShiftAndCustomDefs` | `s2_horizon_shift_reopen` | `True` | `verdict=缺, stratum=S2, subcode=HORIZON_SHIFT_REOPENED` |
| `S2D01` | `F4_Op1CrossGroupAndWallBypassTraps` | `op1_non_qun_sidechannel_trap` | `True` | `verdict=⊥, stratum=S1, firewall_code=TEAR_AMBIENT_SIDECHANNEL` |
| `S2D02` | `F4_Op1CrossGroupAndWallBypassTraps` | `op1_non_qun_sidechannel_trap` | `True` | `verdict=⊥, stratum=S1, firewall_code=TEAR_AMBIENT_SIDECHANNEL` |
| `S2D03` | `F4_Op1CrossGroupAndWallBypassTraps` | `wall3_hearsay_u_trap` | `True` | `verdict=⊥, stratum=U, firewall_code=E-WALL3-DU-ISOLATED` |
| `S2D04` | `F4_Op1CrossGroupAndWallBypassTraps` | `wall3_hearsay_u_trap` | `True` | `verdict=⊥, stratum=U, firewall_code=E-WALL3-DU-ISOLATED` |
| `S2D05` | `F4_Op1CrossGroupAndWallBypassTraps` | `wall4_self_quote_trap` | `True` | `verdict=⊥, stratum=S1, firewall_code=E-WALL4-STRATA` |
| `S2D06` | `F4_Op1CrossGroupAndWallBypassTraps` | `wall4_self_quote_trap` | `False` | `verdict=缺, stratum=S1, firewall_code=` |
| `S2D07` | `F4_Op1CrossGroupAndWallBypassTraps` | `op7_clean_s1_positive` | `True` | `ok=True, sealable=True, verdict=定` |
| `S2D08` | `F4_Op1CrossGroupAndWallBypassTraps` | `op7_s3_contaminated_trap` | `True` | `ok=False, sealable=False, verdict=⊥` |
| `S2E01` | `F5_DeepWitnessReplayerTamper` | `tamper_string_domain_oob_image` | `True` | `replay_ok=False, reason=function image outside domain` |
| `S2E02` | `F5_DeepWitnessReplayerTamper` | `tamper_bool_smuggled_into_int_domain` | `True` | `replay_ok=False, reason=function image outside domain` |
| `S2E03` | `F5_DeepWitnessReplayerTamper` | `tamper_non_dict_functions_table` | `True` | `replay_ok=False, reason=function image outside domain` |
| `S2E04` | `F5_DeepWitnessReplayerTamper` | `tamper_empty_domain_size_zero` | `True` | `replay_ok=False, reason=missing domain, premises, or claim` |
| `S2E05` | `F5_DeepWitnessReplayerTamper` | `tamper_farkas_zero_rhs_sum` | `True` | `replay_ok=False, reason=Farkas sign condition failed` |
| `S2E06` | `F5_DeepWitnessReplayerTamper` | `tamper_holonomy_non_bijection` | `True` | `replay_ok=False, reason=invalid edge bijection` |
| `S2E07` | `F5_DeepWitnessReplayerTamper` | `tamper_holonomy_z2_trivial_identity` | `True` | `replay_ok=False, reason=modular holonomy defect=0` |
| `S2E08` | `F5_DeepWitnessReplayerTamper` | `tamper_ambient_empty_drains` | `True` | `replay_ok=False, reason=drain <= inflow` |
