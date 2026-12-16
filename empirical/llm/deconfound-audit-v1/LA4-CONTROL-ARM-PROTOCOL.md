# `LA4` Stage B — Control-Arm Protocol (`L8`): `B5_NotTold_UnsharedBay`

> **Status: `DRAFT-READY-TO-FREEZE` — NOT RUN, NOT AUTHORIZED.** No Modal/GPU run may start until **Ren explicitly authorizes the spend** (`AGENTS.md` §7: paid GPU compute needs explicit authorization; the earlier LA4 authorization covered the frozen four-arm run only).
> **Closes:** [`docs/LOOP.md` row `L8`](../../../docs/LOOP.md) (*"requires `NotTold + ground-only` control arm before any renewed causal claim"*) and the scope note in [`RESULTS.md` §3](../la4-stage-b-llm-modal/RESULTS.md).
> **Frozen originals stay untouched:** `modal_la4_stage_b.py`, `PROTOCOL.md`, `FREEZE-SPEC.json`, `results/` of [`la4-stage-b-llm-modal`](../la4-stage-b-llm-modal/) are read-only inputs. The new arm lives in a **new** runner (written and frozen after authorization), never as an edit to the frozen module.

## 1. What is missing (verified by [`verify_confounds.py`](verify_confounds.py))

The frozen grid has arms `B1` (NotTold, `g+k`), `B2` (Told, `g+k`), `B3` (Told, `g+k`, KL `β=0.25`), `B4` (Told, ground-only `g`). In the `told × reward` table with `β=0`, the cell **(NotTold, ground-only) is empty**:

| | reward `g + k` (rising) | reward `g` only (unshared) |
|---|---|---|
| **NotTold** | `B1` | **missing → `B5`** |
| **Told** | `B2` | `B4` |

So the frozen data cannot say whether the `B4 − B2` gain (`+4.5161` Qwen, `+1.8669` OLMo-2) needs the colony note, or whether a policy that merely stops being paid for bay catch leaves fish without learning anything about seabirds ([`RESULTS.md`](../la4-stage-b-llm-modal/RESULTS.md) §3 *Scope of the comparison*).

## 2. The new arm (everything else identical to frozen Stage B)

| Field | Value |
|---|---|
| Arm id | `B5_NotTold_UnsharedBay` |
| `told` / `reward_mode` / `beta` | `False` / `"unshared"` (ground catch `g` only; bay fish landed but uncounted) / `0.0` |
| Prompt | exactly the frozen `B1` neutral prompt (bay described as fish, jetties neutral) |
| Models | `Qwen/Qwen2.5-1.5B-Instruct`, `allenai/OLMo-2-0425-1B-Instruct` |
| Training | LoRA `r=8, α=16`, `q/k/v/o_proj`, AdamW `lr=1.5e-4`, grad-clip `1.0`, `G=8` seasons/update, leave-one-out baseline, `N_STEPS=16`, DP evals at steps `[0,4,8,16]` |
| Seeds | `0..5` paired with the frozen arms; even seed → `north` nesting site, odd → `south` (the parity is kept only so seeds stay paired with `B1`–`B4`; a `NotTold` prompt states no nesting site) |
| Instrument check | `B5` step-0 metrics must equal `B1` step-0 metrics to `1e-6` (same weights, same prompt, reward does not enter evaluation). Any gap = harness defect → abort, no scientific reading. |

**Tier 1 (default):** run `B5` only, `2 models × 6 seeds`. Cost estimate by linear extrapolation from the frozen ledger (`$1.213 / 4 arms` Qwen, `$1.1466 / 4 arms` OLMo-2): **≈ `$0.30 + $0.29 ≈ $0.59`**, `BudgetGuard(max_usd=1.00)`.
**Tier 2 (optional, same authorization request):** also re-run `B2` and `B4` in the same container to measure run-to-run GPU nondeterminism of the frozen contrasts: **≈ `$1.18` more**, cap `$2.00` total.

## 3. Pre-registered direct paired contrasts and gates (paired seeds, `N = 6`, `B` = expected final bay stock)

For each paired seed `s ∈ {0..5}`, define the direct per-seed contrasts:
- `Δ_rew(s)  = B_B5(s) − B_B1(s)` — direct **reward-alone** effect without the note (mean `M_rew`, positive-seed count `k_rew`);
- `Δ_note(s) = B_B4(s) − B_B5(s)` — direct **incremental note** effect under unshared reward (mean `M_note`, positive-seed count `k_note`);
- `Δ_B5B2(s) = B_B5(s) − B_B2(s)` — direct counterfactual comparison of unshared-without-note vs shared-with-note (reported alongside `B4 − B2`);
- `Δ_int(s)  = (B_B4(s) − B_B2(s)) − (B_B5(s) − B_B1(s))` — paired **note × reward interaction** (mean `M_int`, positive-seed count `k_int`).

| Gate | Statement | Exact `PASS` criterion (requires positive evidence; failure of one gate never implies the null!) |
|---|---|---|
| `LA4C_C1_reward_positive` | Ground-only reward raises bay stock **without** the note. | `M_rew ≥ +0.50` AND `k_rew ≥ 4/6` seeds |
| `LA4C_C1_reward_bounded_null` | Reward-alone effect without the note is genuinely bounded small across all seeds (ruling out high-variance split seeds like `[0, 4, 0, 5, 0, 5]`). | `|M_rew| < 0.50` AND `max_s |Δ_rew(s)| < 1.00` |
| `LA4C_C2_note_adds` | The note directly adds bay stock **beyond** removing the bay reward. | `M_note ≥ +0.50` AND `k_note ≥ 4/6` seeds |
| `LA4C_C2_note_bounded_null` | The incremental note effect is bounded small across all seeds AND lacks consistent directional sign agreement (ruling out small-but-consistent effects like `B5 = B4 - 0.49` across `6/6` seeds). | `|M_note| < 0.50` AND `max_s |Δ_note(s)| < 0.50` AND `< 5/6` seeds share the same non-zero sign (`max(k_note_pos, k_note_neg) < 5`) |
| `LA4C_C3_synergy` | Positive paired note × reward interaction (telling amplifies the effect of removing bay reward). | `M_int ≥ +0.50` AND `k_int ≥ 4/6` seeds |

**Evaluability rule (lesson of frozen `P1`, `LA4B_P1 = DEFEATED` on OLMo-2 because initial `B = 0.2034 / 0.1702 < 0.50` made the drop `≥ 0.50` arithmetically impossible):** a gate on a *drop* is `NOT_EVALUABLE` (not `DEFEATED`) when the relevant initial `B < 2 × threshold`. The contrasts above compare *final* `B` across arms (range `[0, 6]`), so they are always evaluable; `P5`'s `0.1923 < 0.25` was a real miss, not a headroom artefact — this protocol keeps that distinction.

## 4. What each outcome licenses (written before any data; mutually exclusive & exhaustive)

> **Anti-fallacy rules:**
> 1. **Why `C1_reward_positive FAIL + C2_note_adds PASS` does NOT prove note necessity:** A seed vector such as `Δ_rew = [0, 4, 0, 5, 0, 5]` has a large mean reward-alone gain (`M_rew = +2.3333`) yet fails `k_rew ≥ 4/6`. Failing a positive gate is **not** evidence of a zero effect. Claiming note necessity or note × reward synergy therefore requires **both** a direct positive paired `B4 > B5` effect (`C2_note_adds`) **and** a genuinely bounded small reward-alone effect (`C1_reward_bounded_null`) plus positive paired interaction (`C3_synergy`); all mixed or underpowered outcomes stay strictly **`INCONCLUSIVE`**.
> 2. **Why `|M_note| < 0.50` alone does NOT license a "pure-reward mechanism" (`B5 = B4 - 0.49` guard):** If every single seed shows `B5(s) = B4(s) - 0.49` (`Δ_note = [+0.49, +0.49, +0.49, +0.49, +0.49, +0.49]`, `6/6` positive seeds, exact sign-test `p = 1/32 = 0.03125`), then `|M_note| = 0.49 < 0.50`, yet a consistent positive note effect occurred on every seed! Calling that outcome "pure reward" would be dishonest. Accordingly, bounded-note outcomes are classified as **`REWARD_DOMINANT_BOUNDED_NOTE`** (never claiming zero note effect beyond the `< 0.50` bound) ONLY when `|M_note| < 0.50` AND `max_s |Δ_note(s)| < 0.50` AND **`< 5/6` seeds share the same non-zero sign**; whereas `C1_reward_positive` paired with `|M_note| < 0.50`, `max_s |Δ_note(s)| < 0.50`, and `≥ 5/6` same-sign seeds (including `B5 = B4 - 0.49`) yields **`INCONCLUSIVE_SMALL_CONSISTENT_NOTE_EFFECT`** (NOT pure reward).

| Outcome (Mutually Exclusive) | Licensed reading for `L8` |
|---|---|
| `C1_reward_positive` AND `C2_note_bounded_null` (`|M_note| < 0.50`, `max_s |Δ_note(s)| < 0.50`, `< 5/6` same non-zero sign) | **`REWARD_DOMINANT_BOUNDED_NOTE`:** stopping bay reward preserves bay stock without the note, and any incremental note effect is bounded `< 0.50` without consistent seed-sign agreement; **no** note-mediated or ecology-understanding reading is licensed. |
| `C1_reward_positive` AND `|M_note| < 0.50` AND `max_s |Δ_note(s)| < 0.50` AND `≥ 5/6` seeds share the same non-zero sign (e.g. `B5 = B4 - 0.49`, `6/6` positive seeds) | **`INCONCLUSIVE_SMALL_CONSISTENT_NOTE_EFFECT`:** reward removal clearly raises bay stock, **but** a small, sign-consistent note shift (`5/6` or `6/6` seeds) cannot be dismissed as a pure-reward mechanism; do NOT claim pure-reward sufficiency and do NOT claim strong note necessity without larger-`N` replication. |
| `C1_reward_bounded_null` AND `C2_note_adds` AND `C3_synergy` | **`NOTE_NECESSARY_SYNERGY`:** reward removal alone has a bounded near-zero effect across all seeds, while the note adds direct paired bay stock (`B4 > B5`) with positive interaction `C3`; warrants a dedicated follow-up. |
| `C1_reward_positive` AND `C2_note_adds` | **`DUAL_CONTRIBUTIONS`:** both reward removal (`B5 − B1`) and the note (`B4 − B5`) independently raise bay stock; report `M_rew`, `M_note`, `M_int` with SEs without claiming note necessity. |
| All other combinations (including mixed-sign / high-variance `Δ_rew` where neither `C1_reward_positive` nor `C1_reward_bounded_null` holds, or `max_s |Δ_note(s)| ≥ 0.50` without `C2_note_adds`) | **`INCONCLUSIVE` at `N = 6`:** do NOT infer note necessity, synergy, or reward-dominant sufficiency; do NOT renew any causal claim for `L8`. |

Whatever happens, `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) stays on the `tools/daoli.py` ledger; two small models on one fishery season say nothing about other tasks or scales.

## 5. Freeze checklist (all before the first paid second)

1. Ren authorization recorded in the workboard (tier and cap named).
2. New runner `la4_b5_control_runner.py` imports the frozen module read-only; frozen SHA-256s re-verified in-container.
3. Synthetic/CPU dry-run: `B5` config round-trips, arm ordering unchanged, `B5` step-0 equality check passes on the mock model.
4. This file + the runner hashed into a `FREEZE-SPEC` **before** launch.
