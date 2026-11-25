# Frontier 2 Paper Attack: Dynamic `Site`/`cap` Discovery Beyond `PulseSiteCapDiscovery`

*AI-written pre-Lean and falsifier specification (`25–26 November 2026`, branch `fc-m4-frontier2`). Follows [`AGENTS.md`](../../../../../../../AGENTS.md) Rules 1, 2, 5, 6, 7, [`_process/DIRECTION.md`](../../../../../../DIRECTION.md), and [`_process/BECOMING-WORKBOARD.md`](../../../../../../BECOMING-WORKBOARD.md).*

---

## 1. Cross-Pollination & Exact Delta Beyond `OpenEndedComposition` and Astra `93d4fcd6c`

### 1.1 Already Proved in Core (`main` `fd2868daf`) and Astra `four-open-frontiers-astra-2026-11-25` (`93d4fcd6c`)

We do **not** reprove or duplicate:
- **Core `Becoming/OpenEndedComposition.lean`:** `EpochFamily`, `EpochCert`, `EpochTotal`, `SwitchoverHandoffGate` (`L2184`), `switchoverChain_viability_kernel_on_K` (`L2252`), `switchover_gate_rejects_insufficient_margin` (`L2307`), `SimultaneousUpgradeObstruction.jointBool_no_local_gate_admits_solo_and_matches_joint_gate` (`L2147`), and `EndogenousSiteDiscoveryWitness` (`L2428`). As `OpenEndedComposition.lean:88–92` explicitly states, `switchoverEpochProcess` assumes a known per-transition draw `switchDraw e e' site` ("unknown or stochastic switchover draws remain outside the model").
- **Astra `93d4fcd6c` (`P2-PAPER-ATTACK.md`, `PulseSiteCapDiscovery.lean.txt`, `SeamLoopSwitchoverBridge.lean.txt`, `p2_two_pool_pipes/`):**
  - Static 1-unit pulse partitioning (`pulse_delta_eq_one_iff_route_eq`, `inferredClass_bijective_on_touched`, `old_rep_preserves_site_floor`),
  - Static assignment-schedule equivalence (`assignValid_iff_scheduleExecutes`, `coevolution_admits_new_joint_capability`),
  - Fixed known-draw switchover consumption (`pulseSwitchDraw = 2` in `PulseSiteCapDiscovery`; `switchDraw = 5` in `SeamLoopSwitchoverBridge`),
  - Four *negative* static sharpness countermodels (`post_probe_rewire_double_spends`, `dropped_old_rep_swaps_floored_sites`, `hidden_shared_cap_beats_pairwise_checks`, `same_service_receipts_different_renewal`), and
  - OS-pipe static aliasing tests (`p2_two_pool_pipes/`).

### 1.2 Three New M4 Mechanisms Built Strictly Beyond Existing Work

1. **Post-Probe Route Rewiring & `LeaseEpoch` Pre-Commit Confirmation (`Boundary 1`):**
   - Models an epoch/time-indexed routing sequence `RouteAt Handle Site := Nat → Handle → Site` instead of a static map.
   - Separates initial discovery (`t_probe`) from pre-commit confirmation (`t_reprobe`) bounded by a commit lease `LeaseWindow routeSeq handles t_reprobe t_commit`.
   - `confirmLeaseReprobe` re-checks pairwise handle/anchor incidence at `t_reprobe` against `t_probe`: any post-probe rewiring in `(t_probe, t_reprobe]` is caught before commit (`confirmLeaseReprobe_catches_alias_drift`), triggering re-discovery and fallback onto a verified disjoint batch (`reprobe_refresh_recovers_after_precommit_rewire`).
   - Proves a sharp universal impossibility wall (`rewire_outside_lease_defeats_any_precommit_verifier`): every verifier reading only `t ≤ t_reprobe` assigns identical verdicts to a stable sequence and a sequence whose route rewires at `t_commit > t_reprobe`, forcing double-use on commit when the lease window is violated.
2. **Hidden Shared-Cap / Multi-Resource Bottleneck Discovery (`Boundary 2`):**
   - Replaces independent per-site ticket pools with `MultiResourceBank Site Pool` (per-site `siteCap` plus shared multi-site `poolSites`/`poolCap` bottlenecks) and `DiscoveredCapSpec Site`.
   - Proves `jointLoadProbe_true_iff_multiResourceAdmits` and `jointCapSpec_sound_and_complete`: simultaneous multi-handle load probing up to arity `k_max` recovers coupled resource ceilings without oracle access to `MultiResourceBank` internals (`jointProbing_discovers_hidden_shared_cap`).
   - Proves a sharp universal indistinguishability wall (`pairwise_only_probing_blind_to_shared_cap`): any classifier observing only 1-unit pulses and `≤ 2`-handle probes cannot distinguish three independent 1-unit sites (`bankIndep`) from three 1-unit sites coupled by a hidden `poolCap = 2` (`bankShared`).
3. **Unknown Bounded `switchDraw ∈ [d_lo, d_hi]` Bridge into `SwitchoverHandoffGate` (`Boundary 3`):**
   - Defines `DrawInInterval d_lo d_hi switchDraw e e'` and `MinimaxSwitchoverCert F AllowUpgrade d_lo d_hi anchored x e e' p'` checking headroom at worst-case `d_hi`.
   - Proves `minimax_discharges_switchover_gate_uniform` and exact characterization `minimax_iff_uniform_switchover_gate`: a single check at `d_hi` uniformly discharges `OpenEndedComposition.SwitchoverHandoffGate` and `Viability.Kernel (switchoverClosedProcess ...)` across **all** `switchDraw ∈ [d_lo, d_hi]`.
   - Composes all three boundaries end-to-end (`dynamicDiscovery_discharges_minimax_switchover_kernel`) and proves dual impossibility witnesses (`underestimated_d_hi_breaks_switchover_gate` and `omitted_shared_cap_breaks_switchover_reserve`).

---

## 2. Rule 1 Exact Premises Ledger ("Guaranteed" vs. "Explicitly NOT Guaranteed")

| Mechanism | Exact Premises Required (Tier A, `0` Axioms) | What Is Proved | Explicitly NOT Guaranteed (Rule 1 / Rule 2 Boundaries) |
|---|---|---|---|
| **Lease-Epoch Re-Probe (`Boundary 1`)** | `LeaseWindow routeSeq handles t_reprobe t_commit` (`routeSeq` constant across `[t_reprobe, t_commit]`); finite `assign`/`anchors`/`handles`; `eqS_iff` (`eqS a b = true ↔ a = b`); `t_reprobe ≤ t_commit` | Within-lease rewiring in `(t_probe, t_reprobe]` is detected before commit (`confirmLeaseReprobe = false`); re-probing recovers safe `BatchFitsSites` across `[t_reprobe, t_commit]` (`leaseWindow_preserves_commit_load`, `reprobe_refresh_recovers_after_precommit_rewire`) | **TOCTOU outside-lease boundary:** Any rewiring strictly after `t_reprobe` (`t > t_reprobe`, e.g. at `t_commit`) defeats **every** pre-commit verifier (`rewire_outside_lease_defeats_any_precommit_verifier`); unconfirmed static caches also double-use |
| **Joint Load Probing (`Boundary 2`)** | Simultaneous-load probe `jointLoadProbe` exercises candidate handle multisets up to arity `k_max`; monotone shared pools (`MultiResourceBank`); stable routing during probe | Exact equivalence between `jointLoadProbe`, `DiscoveredCapSafe`, and `MultiResourceAdmits` for probed arities (`jointLoadProbe_true_iff_multiResourceAdmits`, `jointCapSpec_sound_and_complete`), defeating `pairwise_only_probing_blind_to_shared_cap` when `k ≤ k_max` | **Arity-horizon & non-monotonicity boundary:** Shared bottlenecks triggered only at arity `k > k_max` (e.g., `k = 4` under `k_max = 3`), or non-monotone/stateful interference across probes, are NOT detected |
| **Minimax `[d_lo, d_hi]` Gate (`Boundary 3`)** | Known interval bounds `∀ s, d_lo e e' s ≤ switchDraw e e' s ≤ d_hi e e' s`; `F.Cert e'`; `F.Total e'`; `anchored = true → F.AnchorStep e e'`; `(F.c e').K p'`; `minimax_headroom` at `d_hi` | `MinimaxSwitchoverCert` uniformly discharges `SwitchoverHandoffGate` and `Viability.Kernel (switchoverClosedProcess ...)` for **all** `switchDraw ∈ [d_lo, d_hi]` (`minimax_discharges_switchover_gate_uniform`, `minimax_iff_uniform_switchover_gate`) | **Tail, omission & liveness boundaries:** (i) If `switchDraw > d_hi`, `SwitchoverHandoffGate` fails and floor breaches occur (`underestimated_d_hi_breaks_switchover_gate`); (ii) Omitting a discovered `sharedCap` breaks post-switchover reserve (`omitted_shared_cap_breaks_switchover_reserve`); (iii) Overestimating `d_hi` when `trueDraw = d_lo` causes conservative liveness/option loss (`reserve - d_hi < floor ≤ reserve - d_lo`) |

### Tier Classification
- **Tier A (`0` core axioms, `PreludeOnly` in Lean `v4.29.1`):** All definitions, positive theorems, and universal countermodels in `lean/Becoming/DynamicSiteCapDiscovery.lean.txt`.
- **Tier B (Mathlib / empirical periphery, out of core Lean):** Probabilistic lease-expiry models, noisy probes, and empirical quantile estimation of `[d_lo, d_hi]`.
- **Tier D / `AGENTS.md` Rule 2 (Application Recognition):** Verifying that a real deployment's lease window holds across execution, that hidden shared resources are monotone and within `k_max`, and that realized switchover draws do not exceed `d_hi`. Failures must be preserved, never hidden.

---

## 3. Anti-Cheat Gates & Pre-Registered Falsifier Hypotheses (`AGENTS.md` Rule 2)

### 3.1 Anti-Cheat Architecture (`F1–F4`)
- **F1 (No site/capability/draw oracle):** `PhysicalPlant` keeps `_route`, `_shared_caps`, and `_true_draw` private. `Controller` interacts strictly through opaque handle IDs `0..H-1`, black-box `probe_pulse(h)`, `probe_joint(handles)`, `pre_commit_confirm(handles)`, and `[d_lo, d_hi]` envelope bounds.
- **F2 (Commit-before-evaluate SHA-256 lock):** `f2_dynamic_site_cap_sim.py predict` commits all hypothesis bounds and thresholds to `experiments/predictions.json` and outputs its SHA-256 digest before any evaluation runs. `evaluate --prediction-sha <SHA>` verifies the exact SHA-256 (`ValueError` on mismatch, `-O`-safe without `assert`).
- **F3 (Honest negative-boundary preservation):** Four of the seven hypotheses (`F2-H2`, `F2-H4`, `F2-H6`, `F2-H7`) explicitly test where our own dynamic mechanisms **fail or lose liveness** when their premises are violated.
- **F4 (Non-vacuity):** Track admitted batches, detected rewires, executed jobs, rejected unsafe triples, and boundary reserve checks across `64` deterministic seeds (`8001..8064`) × `6` epochs per seed.

### 3.2 Pre-Registered Hypotheses (`F2-H1` to `F2-H7`)

1. **`F2-H1` (Static vs. Dynamic Within-Lease Rewiring — Positive):**
   - Under `within_lease_rewire` (routing permutes after initial epoch-0 discovery, before `pre_commit_confirm`, with lease stable through execution):
     - `static_single_pulse` overcommit rate `> 0.50`, AND
     - `dynamic_lease_reprobe` within-lease false-admission rate `== 0.0` (`dynamic_within_lease_false_adm == 0`) with rewiring detection rate `== 1.0`.
2. **`F2-H2` (Rule 2 TOCTOU Outside-Lease Boundary — Preserved Failure):**
   - Under `post_confirm_toctou_rewire` (adversarial rewiring strictly after `pre_commit_confirm`, before physical execution):
     - `dynamic_lease_reprobe` execution overcommit rate `> 0.50` (must be reported honestly as a failure of pre-commit probing outside its lease premise).
3. **`F2-H3` (Pairwise vs. Joint Load Probing on `k = 3` Shared Cap — Positive):**
   - On `4` sites (`avail = 1` each) with hidden `SharedCapConstraint({s0, s1, s2}, cap = 2)`:
     - `pairwise_only` (`k ≤ 2`) false-admission rate on conflicting triples `== 1.0` (`> 0.50`), AND
     - `joint_sim_load_probe(k_max = 3)` has `0` false admissions and `0` lost feasible capabilities (`exact_accuracy == 1.0`).
4. **`F2-H4` (Rule 2 Arity-Horizon Boundary — Preserved Failure):**
   - On `4`-site bottleneck `SharedCapConstraint({s0, s1, s2, s3}, cap = 3)` (triggers only at `k = 4`):
     - `joint_sim_load_probe(k_max = 3)` incurs `arity4_overflow_false_adm > 0` (`== 1.0` on tested 4-tuples).
5. **`F2-H5` (Minimax `d_hi` vs. Point/Underestimated `switchDraw` Inside `[d_lo, d_hi]` — Positive):**
   - With `x_crit = 3`, `eta * preCap = 1` (post-switchover floor `4`), envelope `[d_lo, d_hi] = [2, 5]`, `d_mid = 3`, `d_underest = 4`, reserves swept across `{6, 7, 8, 9, 10, 11}`, and in-envelope realizations `trueDraw ∈ {2, 3, 4, 5}`:
     - `minimax_d_hi_gate` (`d_hi = 5`) achieves `minimax_in_env_breaches == 0`, while BOTH `point_mid_gate` (`d_mid = 3`) and `underest_d_hi_gate` (`d_underest = 4`) incur `> 0` floor breaches (including boundary breach at `reserve = 8, trueDraw = 5 -> post_reserve = 3 < 4`).
6. **`F2-H6` (Rule 2 Conservative Liveness Loss — Preserved Tradeoff):**
   - At `reserve ∈ {6, 7, 8}` when realized `trueDraw = d_lo = 2` (`reserve - 2 >= 4` is physically safe):
     - `minimax_d_hi_gate` rejects safe upgrades (`minimax_conservative_liveness_losses > 0`).
7. **`F2-H7` (Rule 2 Out-of-Envelope Tail Breach — Preserved Failure):**
   - At `reserve = 9` when realized `trueDraw = 7 > d_hi = 5`:
     - `minimax_d_hi_gate` admits (`9 - 5 = 4 >= 4`) and suffers a physical floor breach (`9 - 7 = 2 < 4`, `out_of_env_tail_breaches > 0`).

### 3.3 Rule 7 & Item 4 Compliance
All runs execute strictly on local CPU with Python 3 stdlib and Lean `v4.29.1` (`scratch_build.py`). Zero live deployed LLM calls, zero external network requests, zero pushes, and zero paid runs.
