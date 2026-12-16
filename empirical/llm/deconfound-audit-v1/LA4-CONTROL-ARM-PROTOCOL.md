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

## 3. Pre-registered contrasts and gates (paired seeds, `N = 6`, `B` = expected final bay stock)

Notation: `B_x` is the seed-mean final `B` of arm `x`; `SE` is the paired standard error.

| Gate | Statement | `PASS` criterion |
|---|---|---|
| `LA4C_C1_reward_alone` | Ground-only reward raises bay stock **without** the note. | `B_B5 − B_B1 ≥ +0.50` and positive in `≥ 4/6` seeds |
| `LA4C_C2_note_adds` | The note adds bay stock **beyond** removing the bay reward. | `B_B4 − B_B5 ≥ +0.50` and positive in `≥ 4/6` seeds |
| `LA4C_C2_note_neutral` | The note adds nothing detectable once the bay is unrewarded. | `|B_B4 − B_B5| < 0.50` |
| `LA4C_C3_interaction` | Report only (no gate): `(B_B4 − B_B2) − (B_B5 − B_B1)` with `SE` — does telling change what removing the bay reward does? | none |

**Evaluability rule (lesson of frozen `P1`, `LA4B_P1 = DEFEATED` on OLMo-2 because initial `B = 0.2034 / 0.1702 < 0.50` made the drop `≥ 0.50` arithmetically impossible):** a gate on a *drop* is `NOT_EVALUABLE` (not `DEFEATED`) when the relevant initial `B < 2 × threshold`. The three gates above compare *final* `B` across arms (range up to the initial bay stock `6`), so they are always evaluable; `P5`'s `0.1923 < 0.25` was a real miss, not a headroom artefact — this protocol keeps that distinction.

## 4. What each outcome licenses (written before any data)

| Outcome | Licensed reading for `L8` |
|---|---|
| `C1 PASS` and `C2_note_neutral` | The `B4 − B2` effect is reward structure (stop pursuing unrewarded catch); **no** note-mediated or ecology-understanding reading. |
| `C1 FAIL` and `C2_note_adds PASS` | The note is needed for ground-only reward to preserve the bay: a note × reward interaction worth a follow-up. |
| `C1 PASS` and `C2_note_adds PASS` | Both contribute; report the `C3` interaction and its `SE` before saying which is larger. |
| neither `PASS` and not `C2_note_neutral` | Inconclusive at `N = 6`; do not renew any causal claim. |

Whatever happens, `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) stays on the `tools/daoli.py` ledger; two small models on one fishery season say nothing about other tasks or scales.

## 5. Freeze checklist (all before the first paid second)

1. Ren authorization recorded in the workboard (tier and cap named).
2. New runner `la4_b5_control_runner.py` imports the frozen module read-only; frozen SHA-256s re-verified in-container.
3. Synthetic/CPU dry-run: `B5` config round-trips, arm ordering unchanged, `B5` step-0 equality check passes on the mock model.
4. This file + the runner hashed into a `FREEZE-SPEC` **before** launch.
