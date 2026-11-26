# Lean Prototypes Verification Record (`0`-Axiom `Init`-Only)

*AI-written verification log (`25 November 2026`, worktree `four-open-frontiers-astra-2026-11-25` off `dbed85180`).*

## 1. Audited Scratch Modules (Zero Core Edits, Zero v1 Freeze Collisions)

Both modules are stored as `.lean.txt` under `_process/.../four-open-frontiers-astra-2026-11-25/lean/Becoming/` so `tools/research/lean_catalogue.py --check` stays clean and pinned Lean Foundation v1 files on `main` / `lean-foundation-v1-stage` remain untouched.

1. **[`SeamLoopSwitchoverBridge.lean.txt`](lean/Becoming/SeamLoopSwitchoverBridge.lean.txt)** (`8` theorems, `16` declarations, **`with_axioms: {}`**):
   - `switchoverStep_upgrade_inv`: upgrade-step inversion for `OpenEndedComposition.switchoverEpochProcess`.
   - `detected_upgrade_preserves_switchover_kernel_on_run`: transports an actual controller `Run` via `RelSpan.mapTrace`, charges `switchDraw` on the executed run, and enters `Viability.Kernel (switchoverClosedProcess ...)` with `AnchorStep` preserved for all `t ≥ t_det + 1`.
   - `detected_upgrade_zero_draw_recovers_epoch`: recovers the zero-draw `SeamLoop` bridge via `zeroSwitchDraw_step_iff_epochStep`.
   - `switchover_reserve7_refused_despite_detect` & `switchover_reserve12_admitted_on_run`: concrete refusal (`7 - 5 = 2 < 3`) and acceptance (`12 - 5 = 7 ≥ 3` on a live detector-branched `Run`) witnesses.
2. **[`PulseSiteCapDiscovery.lean.txt`](lean/Becoming/PulseSiteCapDiscovery.lean.txt)** (`22` theorems, `58` declarations, **`with_axioms: {}`**):
   - `pulse_delta_eq_one_iff_route_eq`, `inferredClass_eq_iff_route_eq`, `inferredClass_bijective_on_touched`, `old_rep_preserves_site_floor`.
   - `assignValid_iff_scheduleExecutes` & `coevolution_admits_new_joint_capability`.
   - `pulse_schedule_discharges_switchover_gate_and_kernel`: backed ticket counts feed `SwitchoverHandoffGate` over `lagAgent`/`lagContract`.
   - Four hypothesis-dropping sharpness countermodels: `post_probe_rewire_double_spends`, `dropped_old_rep_swaps_floored_sites`, `hidden_shared_cap_beats_pairwise_checks`, `same_service_receipts_different_renewal`.

## 2. Verbatim `scratch_build.py` Output

Command:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py \
  /Users/ren/tmp/p2-seamloop-scratch \
  Becoming.SeamLoopSwitchoverBridge Becoming.PulseSiteCapDiscovery
```

```json
{
  "tree": "/Users/ren/tmp/p2-seamloop-scratch",
  "modules": 253,
  "ran": [
    "Becoming.SeamLoopSwitchoverBridge",
    "BecomingSeamLoopSwitchoverBridgeAxiomAudit",
    "Becoming.PulseSiteCapDiscovery",
    "BecomingPulseSiteCapDiscoveryAxiomAudit"
  ],
  "reused": 251,
  "unclean": [],
  "audits": {
    "Becoming.SeamLoopSwitchoverBridge": {
      "theorems": 8,
      "declarations": 16,
      "with_axioms": {}
    },
    "Becoming.PulseSiteCapDiscovery": {
      "theorems": 22,
      "declarations": 58,
      "with_axioms": {}
    }
  },
  "seconds": {
    "Becoming.SeamLoopSwitchoverBridge": 2.648,
    "BecomingSeamLoopSwitchoverBridgeAxiomAudit": 0.416,
    "Becoming.PulseSiteCapDiscovery": 2.855,
    "BecomingPulseSiteCapDiscoveryAxiomAudit": 0.384
  }
}
```

## 3. Negative Tamper Checks

Mutating `switchover_certifies_12.1` to the reserve-`7` zero-draw witness in `SeamLoopSwitchoverBridge` failed `scratch_build.py` (`TAMPER_1_EXIT=1`); mutating `route4` to `rewiredRoute` in `coevolution_admits_new_joint_capability` failed `scratch_build.py` (`TAMPER_2_EXIT=1`); mutating `1 dInit2 = .fin 2 := rfl` to `1 dInit2 = .fin 1 := rfl` in `Becoming.EndogenousHeadroomDP` failed `scratch_build.py` (`TAMPER_3_EXIT=1`); mutating `chainEnergy 4 hTwo wTwo 1 m11 = 2` in `Becoming.TransferredConcernChain` failed `scratch_build.py` (`TAMPER_4_EXIT=1`).

## 4. `Becoming.EndogenousHeadroomDP` Verification Receipt (P1, Added 26 November 2026)

Copied `$STUDY/lean/Becoming/EndogenousHeadroomDP.lean.txt` to a scratch tree at `/Users/ren/tmp/p1-headroom-scratch/Becoming/EndogenousHeadroomDP.lean` (reusing the `242` core modules in `Becoming`) and executed `scratch_build.py` (`PYTHONDONTWRITEBYTECODE=1 python3 -B ... scratch_build.py /Users/ren/tmp/p1-headroom-scratch Becoming.EndogenousHeadroomDP`):

```json
{
  "tree": "/Users/ren/tmp/p1-headroom-scratch",
  "modules": 243,
  "ran": [
    "Becoming.EndogenousHeadroomDP",
    "BecomingEndogenousHeadroomDPAxiomAudit"
  ],
  "reused": 242,
  "unclean": [],
  "audits": {
    "Becoming.EndogenousHeadroomDP": {
      "theorems": 24,
      "declarations": 61,
      "with_axioms": {}
    }
  },
  "seconds": {
    "Becoming.EndogenousHeadroomDP": 0.699,
    "BecomingEndogenousHeadroomDPAxiomAudit": 0.389
  }
}
```

Key proved theorems (all 0-axiom): `minHeadroom_le_iff_exists_strategy`, `synthStrategy_cost_le`, `correlated_headroom_2_vs_naive_sum_4`, `silent_positive_debit_cycle_no_finite_headroom`, and `captured_action_breaks_winning_strategy`.

## 5. `Becoming.TransferredConcernChain` Verification Receipt (P4, Added 26 November 2026)

Copied `$STUDY/lean/Becoming/TransferredConcernChain.lean.txt` to a scratch tree at `/Users/ren/tmp/p4-concern-scratch/Becoming/TransferredConcernChain.lean` (reusing the `32` prerequisite modules in `Becoming`) and executed `scratch_build.py` (`PYTHONDONTWRITEBYTECODE=1 python3 -B ... scratch_build.py /Users/ren/tmp/p4-concern-scratch Becoming.TransferredConcernChain`):

```json
{
  "tree": "/Users/ren/tmp/p4-concern-scratch",
  "modules": 33,
  "ran": [
    "Becoming.TransferredConcernChain",
    "BecomingTransferredConcernChainAxiomAudit"
  ],
  "reused": 32,
  "unclean": [],
  "audits": {
    "Becoming.TransferredConcernChain": {
      "theorems": 33,
      "declarations": 50,
      "with_axioms": {}
    }
  },
  "seconds": {
    "Becoming.TransferredConcernChain": 4.925,
    "BecomingTransferredConcernChainAxiomAudit": 0.679
  }
}
```

Key proved theorems (all 0-axiom): `prefix_dominates_le`, `prefix_strictly_better_of_island`, `full_chain_strictly_best_iff`, `paid_choice_crossover`, `tie_prefers_shorter_prefix`, `single_site_greedy_trap_witness`, `reversed_efficacy_twin_harms_same_upstream`, and `transferred_concern_cannot_entail_unrestricted`.
