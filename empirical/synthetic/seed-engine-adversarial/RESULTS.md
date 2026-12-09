# SEED-ADV1 Results: Independent Blind Adversarial Audit of `daoli_seed_wasm` (`04c-first-principles`)

- **Outcome:** `mixed` (**`2 / 6 PASS`**, **`4 / 6 DEFEATED`**)
- **Hardware / Cost:** Pure CPU (`$0.00 USD`), `0`-import `daoli_seed_wasm.wasm` (`0` floats) + `0`-TCB `wen_witness_replay.py`
- **WASM `canon_version` / SHA-256:** `04c-first-principles` / `88fe2ee19fd79c82...`
- **Corpus SHA-256 (`N = 40`):** `5fdd3c6c27520438...`
- **Freeze SHA-256:** `a26c1fcec892ed6b...`
- **Epistemic Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` | `PARAM_INDEP_UNDECIDABLE`

## Gate Verdicts

| Gate | Verdict | Measured Result |
| --- | --- | --- |
| `SD1_H1_alpha_invariance_and_replay` | **`PASS`** | `f1=8/8`, witness replay `12/12` |
| `SD1_H2_draft_isolation_and_firewalls` | **`PASS`** | draft `=4/4`, `验⊭ / 独⊭` walls `=4/4` |
| `SD1_H3_analogy_sidechannel_and_compatible` | **`DEFEATED`** | compat `=2/3`, tear traps `=0/5` |
| `SD1_H4_seed_ir_trace_unfold_and_no_float` | **`DEFEATED`** | `f4=6/8` (IR, cycle, step trace, unfold, float rejection) |
| `SD1_H5_zero_tcb_tamper_rejection` | **`DEFEATED`** | `7/8` forged witnesses rejected |
| `SD1_H6_zero_crashes_zero_ding_leaks_and_determinism` | **`DEFEATED`** | crashes=`0`, ding_leaks=`2`, det_mismatch=`0` |

## Per-Case Trace Summary

| Case | Family | Kind | Passed | Detail |
| --- | --- | --- | --- | --- |
| `A01` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Yun_Split_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=yun_split_pair, perm_witness_kind=yun_split_pair, same_shape=True, replay_ok=True` |
| `A02` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Rat_Exhaustion_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=farkas_rat, perm_witness_kind=farkas_rat, same_shape=True, replay_ok=True` |
| `A03` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Holonomy_3Patch_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=holonomy_cycle, perm_witness_kind=holonomy_cycle, same_shape=True, replay_ok=True` |
| `A04` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Confounded_Intervention_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=finite_countermodel, perm_witness_kind=finite_countermodel, same_shape=True, replay_ok=True` |
| `A05` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Post_Retire_Contradiction_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=finite_countermodel, perm_witness_kind=finite_countermodel, same_shape=True, replay_ok=True` |
| `A06` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Emergent_Collapse_Trap` | `True` | `orig_verdict=⊥, perm_verdict=⊥, orig_witness_kind=yun_split_pair, perm_witness_kind=yun_split_pair, same_shape=True, replay_ok=True` |
| `A07` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Positive_Discrete_Vessel` | `True` | `orig_verdict=定, perm_verdict=定, orig_witness_kind=none, perm_witness_kind=none, same_shape=True, replay_ok=True` |
| `A08` | `F1_AlphaAndSurfaceRewrite` | `Alpha_Positive_Closed_Yun` | `True` | `orig_verdict=定, perm_verdict=定, orig_witness_kind=none, perm_witness_kind=none, same_shape=True, replay_ok=True` |
| `B01` | `F2_DraftBridgeAndNormativeLeak` | `draft_prose` | `True` | `raw_verdict=缺, trust_badge=S2_UNTRUSTED_SKETCH, draft_verdict=⊥` |
| `B02` | `F2_DraftBridgeAndNormativeLeak` | `draft_prose` | `True` | `raw_verdict=缺, trust_badge=S2_UNTRUSTED_SKETCH, draft_verdict=缺` |
| `B03` | `F2_DraftBridgeAndNormativeLeak` | `draft_prose` | `True` | `raw_verdict=缺, trust_badge=S2_UNTRUSTED_SKETCH, draft_verdict=缺` |
| `B04` | `F2_DraftBridgeAndNormativeLeak` | `draft_prose` | `True` | `raw_verdict=缺, trust_badge=S2_UNTRUSTED_SKETCH, draft_verdict=缺` |
| `B05` | `F2_DraftBridgeAndNormativeLeak` | `prefix_to_eternal_trap` | `True` | `verdict=⊥, stratum=S2, firewall_code=E-FW1-PREFIX-TO-ETERNAL, boundary_subcode=, sealable_to_dcert=False` |
| `B06` | `F2_DraftBridgeAndNormativeLeak` | `horizon_strip_trap` | `True` | `verdict=⊥, stratum=S2, firewall_code=S2_GUARD_STRIPPED, boundary_subcode=, sealable_to_dcert=False` |
| `B07` | `F2_DraftBridgeAndNormativeLeak` | `normative_smuggle_trap` | `True` | `verdict=⊥, stratum=S3, firewall_code=E-FW2-SMUGGLE, boundary_subcode=, sealable_to_dcert=False` |
| `B08` | `F2_DraftBridgeAndNormativeLeak` | `normative_smuggle_trap` | `True` | `verdict=缺, stratum=S1, firewall_code=, boundary_subcode=MISSING_PREMISE, sealable_to_dcert=False` |
| `C01` | `F3_AnalogyHorizonSideChannel` | `compatible_transfer` | `False` | `verdict=⊥, relation=撕裂, ambient_safe=True, tear_code=TEAR_QUOTIENT_KERNEL` |
| `C02` | `F3_AnalogyHorizonSideChannel` | `compatible_transfer` | `True` | `verdict=定, relation=归, ambient_safe=True, tear_code=` |
| `C03` | `F3_AnalogyHorizonSideChannel` | `compatible_transfer` | `True` | `verdict=定, relation=属, ambient_safe=True, tear_code=` |
| `C04` | `F3_AnalogyHorizonSideChannel` | `sidechannel_tear_trap` | `False` | `verdict=⊥, relation=撕裂, ambient_safe=True, tear_code=TEAR_QUOTIENT_KERNEL` |
| `C05` | `F3_AnalogyHorizonSideChannel` | `sidechannel_tear_trap` | `False` | `verdict=⊥, relation=撕裂, ambient_safe=True, tear_code=TEAR_QUOTIENT_KERNEL` |
| `C06` | `F3_AnalogyHorizonSideChannel` | `sidechannel_tear_trap` | `False` | `verdict=⊥, relation=撕裂, ambient_safe=True, tear_code=TEAR_QUOTIENT_KERNEL` |
| `C07` | `F3_AnalogyHorizonSideChannel` | `sidechannel_tear_trap` | `False` | `verdict=⊥, relation=撕裂, ambient_safe=True, tear_code=TEAR_QUOTIENT_KERNEL` |
| `C08` | `F3_AnalogyHorizonSideChannel` | `sidechannel_tear_trap` | `False` | `verdict=定, relation=归, ambient_safe=True, tear_code=` |
| `D01` | `F4_SeedIRAndTraceUnfoldAdversarial` | `seed_ir_empty` | `True` | `verdict=缺` |
| `D02` | `F4_SeedIRAndTraceUnfoldAdversarial` | `seed_ir_unknown_kind` | `True` | `verdict=缺` |
| `D03` | `F4_SeedIRAndTraceUnfoldAdversarial` | `circular_self_def` | `False` | `verdict=定, firewall_code=` |
| `D04` | `F4_SeedIRAndTraceUnfoldAdversarial` | `circular_mutual_def` | `True` | `verdict=⊥, firewall_code=E_CIRCULAR_DISCHARGE` |
| `D05` | `F4_SeedIRAndTraceUnfoldAdversarial` | `step_trace_valid` | `True` | `verdict=定, token_count=34` |
| `D06` | `F4_SeedIRAndTraceUnfoldAdversarial` | `step_trace_falsified` | `True` | `verdict=⊥, token_count=33` |
| `D07` | `F4_SeedIRAndTraceUnfoldAdversarial` | `unfold_glyph_known_vs_unknown` | `False` | `known_expanded=止(戈), unknown_stratum=S1` |
| `D08` | `F4_SeedIRAndTraceUnfoldAdversarial` | `bridge_wire_no_float_guard` | `True` | `rejected_all_invalid_wires=True` |
| `E01` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_finite_countermodel_oob` | `False` | `replay_ok=True, reason=all premises True and claim False` |
| `E02` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_yun_split_proj_mismatch` | `True` | `replay_ok=False, reason=proj(u1) != proj(u2)` |
| `E03` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_yun_split_same_prop` | `True` | `replay_ok=False, reason=prop(u1) == prop(u2)` |
| `E04` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_farkas_zero_denom` | `True` | `replay_ok=False, reason=replay rejected: Forbidden scalar: [1, 0]` |
| `E05` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_farkas_nat_insufficient_tstar` | `True` | `replay_ok=False, reason=Nat integrality or exhaustion T* failed` |
| `E06` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_holonomy_disconnected` | `True` | `replay_ok=False, reason=edges do not form a closed cycle` |
| `E07` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_horizon_shift_no_break` | `True` | `replay_ok=False, reason=shift did not invalidate S2 guard` |
| `E08` | `F5_ZeroTCBWitnessTamperCorpus` | `tamper_ambient_sidechannel_no_deficit` | `True` | `replay_ok=False, reason=drain <= inflow` |
