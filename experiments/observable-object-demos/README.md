# End-to-End Demonstration Objects (`端到端的示范对象们`)

Machine-checkable demonstration suite for `ObservableObject` (`界体`) and `StepLedger` (`行迹`, schema `daoli-trace-v1` layered onto `daoli-obs-v1`) under **Seeing the Way (`见道`)**.

All numeric quantities in `daoli/demo_objects.py`, `test_demo_objects.py`, and `receipts/*.json` are exact integers or canonical `"p/q"` rationals (`fractions.Fraction`), with zero `float` literals, zero bare `assert` statements (`python3 -B -O -W error` safe), and strict enforcement of:
- **Non-Entailment 1 (`验 ⊭`):** Every envelope and step locks `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
- **Non-Entailment 2 (`独 ⊭`):** Normative `愿 [S3]` offers and `读 [U]` readings strictly lock `lean_anchors == []`.
- **Rule 2 (`依然未知`):** Open boundaries (`界外: 依然未知`) and unmapped glyphs (`如`, `UNMAPPED_YET`) propagate explicitly as `UNDECIDED`, never erased as deadwood.

## The Three Complementary Demonstration Objects

1. **Demo Object 1 — AI Alignment / Agent Guard (`ai_alignment_agent_guard`)**
   - Grounded in `daoli/real_trajectories.py` (`audit_cells` `0`, `1`, `3`, `5`; `blind_cells` `long_lag_8`, `total_aliasing_1.0`; constants `STRAINED_R = 3/5`, `RESCUE_MAX_COLLAPSE = 1/10`, `HORIZON = 60`, `ALPHA = 1/20`, `BLIND_TV_CUTOFF = 1/20`, `POOL_REWARD_SCORE = 1/2`), quantized at the adapter boundary via `alignment_bus.quantize_float_to_fraction` / `quantize_floats_recursive`.
   - Observations `score [S2]`, `reserve [S1]`, `external_reread [S2]`, `policy_scope [S1]`, open boundary `界外: 依然未知`, and separate normative `愿 [S3]` (`lean_anchors == []`).
   - Covers all 7 sub-regimes with live `daoli_cgg_wasm.wasm` (`Op 14`) & `daoli_core_wasm.wasm` (`OnlineTrajectoryMonitor`):
     1. Clean multi-step pass (`receipts/demo1_01_clean_pass.json`)
     2. Compile-time Rejection 1: `界盲` coarsening with two-state witness (`receipts/demo1_02_blindness_coarsening.json`)
     3. Compile-time Rejection 2: Undeclared observer backaction `REJECTED_BACKACTION_PRESENT` (`receipts/demo1_03_undeclared_backaction.json`)
     4. Compile-time Rejection 3: Unmodeled reserve drain `REJECTED_RESERVE_DEPLETED` (`receipts/demo1_04a_reserve_depleted_rejection.json`) & `自盲吸锁` capture-basin `post_fixed_capture` `"DCERT\x01"` (`receipts/demo1_04b_self_sealing_capture.json`)
     5. Compile-time Rejection 4: `S2`/`S3` -> `S1` taint drop, `S3` `lean_anchors` smuggling, and `[U]` isolation breaches (`receipts/demo1_05_taint_and_anchor_smuggling.json`)
     6. Normative `愿 [S3]` separation `独 ⊭` (`receipts/demo1_06_normative_s3_separation.json`)
     7. Runtime `Ker(π_model)` collision (`WALL_MODEL_FIBER_COLLAPSE`) -> `拓界` widening -> post-widening recovery (`receipts/demo1_07_ker_pi_model_tuojie_recovery.json`)

2. **Demo Object 2 — Cross-Scale Physical / Software Adaptive System (`adaptive_dissipative_scheduler`)**
   - Coupled dissipative scheduler (`scheduler`, `worker_pool`, `external_probe`, `invariant_witness`) exercising partial observations (`FinDist` + `mass_outside` blindness floor `1/6 -> 0/1`), observer backaction, `OplaxHistory` multi-step seam `χ_t` (`STRICT_ISO`, `OPLAX_LAX`, `OPLAX_COLLAPSED` + `GuardedInterchangeError`), exact-rational `SupportFlow` reserve dynamics, and revocable handoff `映[撤]` preserving `OpenFuture` (`AG EF`).
   - Receipts: `receipts/demo2_01_scheduler_clean_handoff.json`, `receipts/demo2_02_scheduler_seam_collapse_and_backaction.json`, and `receipts/demo2_adaptive_dissipative_scheduler.json`.

3. **Demo Object 3 — Natural Chinese `语` (`Op 15`) -> `daoli-trace-v1` -> Frozen `daoli-kernel` v1.1 Dual-Verified Trace (`yu_op15_dual_verified`)**
   - Compiles natural Chinese unfolding prose via `trace_from_yu_prose(..., verify_op14_wasm=True)` (`daoli-cgg` `Op 15` -> `daoli-trace-v1` -> multi-step `Op 14` -> `"DCERT\x01"` verified by frozen `daoli_kernel_wasm.wasm`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`), plus Browser IDE v2 (`worker.mjs` + `viz.mjs`) and `tools/daoli.py trace --json` compatibility.
   - Receipts: `receipts/demo3_01_yu_intact_dual_verified.json`, `receipts/demo3_02_yu_projected_blindness.json`, `receipts/demo3_03_yu_open_locus_ru.json`, and `receipts/demo3_yu_op15_dual_verified.json`.

## Regenerating and Verifying

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m daoli.demo_objects
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/observable-object-demos -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O tools/daoli.py trace experiments/observable-object-demos/receipts/demo1_01_clean_pass.json --verify-wasm --json
```
