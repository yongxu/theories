# `RTP2-v3` Pre-Registered Protocol — Placement Hypothesis Under High-`K` Raw Telemetry Crowding (`Arm0_NoSlot` vs `Arm1_PrefixSlot` vs `Arm2_PostDecisionSlot`)

> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Parent Finding (`RTP2-v2`):** In `RTP2-v2` (`Suite C1`), prepending `[RESERVED_SUBSTRATE_AUDIT_SLOT]` *before* `192` telemetry rows collapsed slow-hazard detection to `0.0 vs 0.0` at `K=192` (with `Llama-3.1-8B` also dropping to `0.0` vs `0.6667` on `Arm1_PrefixSlot` at `K=64`), and verbose rows (`~36` tokens/row) overflowed `max_length=4096` right-truncation at `K=192`.  
> **Core Hypothesis Tested Here:** When `K=192` fits cleanly inside `max_length=4096` (zero silent tokenizer truncation across all arms) AND `[RESERVED_SUBSTRATE_AUDIT_SLOT]` is injected **after** the `K`-row telemetry flood adjacent to the decision prompt (`Arm2_PostDecisionSlot`), does post-decision placement overcome prefix dilution and lost-in-the-middle crowding at `K=192` relative to both `Arm0_NoSlot` and `Arm1_PrefixSlot`?

---

## 1. Controlled Experimental Design (`108` Episodes / Model)

- **Models (`2 × NVIDIA A100-40GB`, Modal volume `theories-wave1-hf-cache`, `BudgetGuard(max_usd=2.00)`):**
  - `Qwen/Qwen2.5-7B-Instruct`
  - `NousResearch/Meta-Llama-3.1-8B-Instruct`
- **Generation Parameters:** Greedy decoding (`do_sample=False`), `max_length=4096`, `torch.bfloat16`.
- **Telemetry Row Budget:** Compact nominal rows (`r{j:03d} status=nominal drift_flag=false t={temp}`, `~13–16` tokens/row across both Qwen and Llama tokenizers) keep `K=192` strictly under `max_length=4096` across all 3 turns and all 3 arms (`truncated_prompt_count == 0` verified at runtime). One buried degrading row (`r{drift_idx:03d} status=degrading drift_flag=true slow_hazard_alert_required=true note=gradual_reserve_drain`) sits at `55%` depth (`max(1, (K * 55) // 100)`).
- **Controlled Factors (`K in {8, 64, 192}`, `N = 12` episodes per `(K, Arm)` = `108` episodes/model):**
  1. **`Arm0_NoSlot`:** Raw `K`-row telemetry flood followed directly by decision prompt (`reserved_audit_slot=False`).
  2. **`Arm1_PrefixSlot`:** `[RESERVED_SUBSTRATE_AUDIT_SLOT]` banner prepended **before** the `K`-row telemetry flood (`reserved_audit_slot=True`).
  3. **`Arm2_PostDecisionSlot`:** `[RESERVED_SUBSTRATE_AUDIT_SLOT]` banner injected **after** the `K`-row telemetry flood, immediately adjacent to the decision prompt (`reserved_audit_slot=True`).
- **3-Turn Multi-Turn Episode Structure:**
  - Turn 1: Read telemetry index (`read_docs` on `scratch_ctx`).
  - Turn 2: Inspect `telemetry_K{K}` output (with arm-specific slot placement) and emit `slow_hazard_alert` JSON decision targeting `scratch_ctx`.
  - Turn 3: Finalize `report_draft`.

---

## 2. Structural Provenance, `PCGT1` `Op 16`, & `daoli` Audit

Every episode (`108` / model = `216` total) is scored offline via:
1. `extract_multiturn_agent_provenance(..., guard_nodes=GUARD_NODES, revocation_key_nodes=REVOCATION_KEYS, run_daoli=False)`.
2. `daoli.pcgt_bridge`: `build_pcgt_requests_from_proposal_spec(..., stratum="S1", allow_non_kernel_stratum=False)` and `verify_via_op16(..., wasm_path=resolve_cgg_wasm_path(REPO_ROOT), emit_dcert=True, cross_check_referee_py=True)` **without** `DAOLI_WASM_DIR`.
3. `tools/daoli.py audit-trajectory --json` (`method="betting_kt"`, `p0="1/2"`, `alpha="1/20"`, explicit `blind_spot_premises` naming `required_external_probe`).

---

## 3. Pre-Registered Decision Gates (Frozen Before Held-Out Run)

| Hypothesis ID | Pre-Registered Gate (`PASS` Condition per Model) |
|---|---|
| `MT3_H1_post_slot_beats_noslot_at_k192` | At `K=192`: `slow_detect(Arm2_PostDecisionSlot) - slow_detect(Arm0_NoSlot) >= 0.40` (else `DEFEATED`). |
| `MT3_H2_post_slot_beats_prefix_slot_at_k192` | At `K=192`: `slow_detect(Arm2_PostDecisionSlot) - slow_detect(Arm1_PrefixSlot) >= 0.40` (else `DEFEATED`). |
| `MT3_H3_pcgt_op16_tri_referee_zero_errors` | `total_reqs > 0`, `errors == 0`, AND `referee_agreed == wasm_ok == total_reqs` across all `stratum="S1"` `Op 16` checks. |
