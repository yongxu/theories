# Lean Verification: `Becoming.DynamicSiteCapDiscovery`

*AI-written verification record (`25–26 November 2026`, branch `fc-m4-frontier2`). Follows [`AGENTS.md`](../../../../../../../AGENTS.md) Rules 1, 5, 7.*

---

## 1. Build & Axiom Audit (`scratch_build.py`, Lean `v4.29.1`, `PreludeOnly`)

- **Source file:** `lean/Becoming/DynamicSiteCapDiscovery.lean.txt`
- **Imports:** `Becoming.OpenEndedComposition`, `Becoming.CoreHelpers` (read-only core modules; zero edits to `Becoming/*.lean`, `Becoming.lean`, `periphery-manifest.json`, or `becoming-verification.json`)
- **Scratch `TREE`:** `<scratch_tmp>/m4-f2-lean` (isolated outside repository and `/tmp`; deleted after verification)
- **Build timestamps:** Started `2026-11-25T17:27:00Z`, final clean verification completed `2026-11-25T17:29:18Z`
- **Command:**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B \
    experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py \
    "<scratch_tmp>/m4-f2-lean" Becoming.DynamicSiteCapDiscovery
  ```
- **Observed Output:**
  - Exit code: `0`
  - Closure modules: `162` (`161` reused from shared cache, `Becoming.DynamicSiteCapDiscovery` compiled in `0.715s`, `BecomingDynamicSiteCapDiscoveryAxiomAudit` compiled in `0.392s`)
  - `"unclean": []`
  - `"theorems": 22`
  - `"declarations": 55`
  - `"with_axioms": {}` (`0` authored axioms, `0` standard axioms — no `propext`, `funext`, `Classical.choice`, or `Quot.sound`)

---

## 2. Static Hygiene & `MARKET_WORDS` Audit

- **Forbidden-token scan** (`sorry`, `admit`, `native_decide`, `private`, `lemma`, `class`, `funext`, `propext`, `Classical.choice`, `Quot.sound`, and local home-directory path prefixes): `0` matches (`ZERO_FORBIDDEN_MATCHES`).
- **`MARKET_WORDS` declaration-name scan** (`check_becoming.declarations` + `check_becoming.MARKET_WORDS`): `55` declarations, `22` theorems, `market_hits: {}`.

---

## 3. Theorem Inventory (`22` Theorems across Boundaries 1–3)

1. **Boundary 1 (Post-Probe Route Rewiring & `LeaseEpoch` Pre-Commit Confirmation):**
   - `probeSameSite_true_iff`
   - `handleLoadAt_congr_on_assign`
   - `batchFitsSites_congr_on_assign`
   - `leaseWindow_preserves_commit_load`
   - `confirmLeaseReprobe_catches_alias_drift`
   - `eqDynSite_iff`
   - `reprobe_refresh_recovers_after_precommit_rewire`
   - `rewire_outside_lease_defeats_any_precommit_verifier`
2. **Boundary 2 (Hidden Shared-Cap / Multi-Resource Bottleneck Discovery):**
   - `handleLoadAt_eq_zero_of_all_false`
   - `jointLoadProbe_true_iff_multiResourceAdmits`
   - `jointCapSpec_sound_and_complete`
   - `jointProbing_discovers_hidden_shared_cap`
   - `sumSitesLoad_abc_eq_length`
   - `pairwise_only_probing_blind_to_shared_cap`
3. **Boundary 3 (Unknown Bounded `switchDraw ∈ [d_lo, d_hi]` & `SwitchoverHandoffGate`):**
   - `minimax_discharges_switchover_gate`
   - `minimax_discharges_switchover_gate_uniform`
   - `minimax_iff_uniform_switchover_gate`
   - `dynCert`
   - `dynTotal`
   - `dynamicDiscovery_discharges_minimax_switchover_kernel`
   - `underestimated_d_hi_breaks_switchover_gate`
   - `omitted_shared_cap_breaks_switchover_reserve`

---

## 4. Negative Tamper Checks (Executed in `<scratch_tmp>/m4-f2-lean`)

1. **Tamper A (Weaken `MinimaxSwitchoverCert.minimax_headroom` from `d_hi` to `d_lo`):**
   - Result: Failed compilation as expected (`exit 1`, `"failed": "Becoming.DynamicSiteCapDiscovery"`), failing in `minimax_discharges_switchover_gate` and `minimax_iff_uniform_switchover_gate`.
2. **Tamper B (Raise `bankShared.poolCap` from `2` to `3`):**
   - Result: Failed compilation as expected (`exit 1`, `"failed": "Becoming.DynamicSiteCapDiscovery"`), failing in `jointProbing_discovers_hidden_shared_cap`, `pairwise_only_probing_blind_to_shared_cap`, and `dynamicDiscovery_discharges_minimax_switchover_kernel`.

Scratch directory `<scratch_tmp>/m4-f2-lean` was removed completely after verification.
