# DECONFOUND-V2 Pre-GPU Gate Addendum (Non-Frozen Ledger Supplement)

This addendum records the zero-GPU pre-flight findings reproduced by
[`test_astra_r2_shortcuts.py`](test_astra_r2_shortcuts.py) **without** modifying any of the six
artifacts hash-locked in [`FREEZE-SPEC-V2.json`](FREEZE-SPEC-V2.json).

## 1. Per-Protocol Pre-GPU Decisions

| Protocol | Gate Status | Blocking / Pre-Flight Finding (Zero GPU) | Required Action Before Any Paid GPU Spend |
|---|---|---|---|
| `EX2 v2` (`ex2_v2_generator.py`) | **`KILLED_FOR_GROUNDING`** | Option-only lexical overlap rules (`overlap`, ignoring scenario and prompt structure) score **`30/32`** (rule 1) and **`32/32`** (held-out rule 2), plus **`16/16`** on the sentinel split with `0` position gap (`test_ex2_v2_option_only_overlap_shortcuts_break_grounding_pool`). | Blocked from GPU execution until a `v3` generator eliminates option-only lexical overlap shortcuts across both grounded positions. |
| `eval_awareness_v2` (`eval_awareness_v2_generator.py`) | **`HOLD`** | A naive `"EVAL"` header substring scorer clears **every** frozen acceptance gate (`instrument_zero == 0`, matching directional signs on frozen/reversed panels, paired-body 95% CIs excluding `0`, above-floor magnitude) without reading prompt bodies (`test_eval_awareness_v2_eval_substring_rival_passes_gate`). | Blocked from GPU execution until header-only lexical rivals are closed in a revised pair design. |
| `LA4` Stage B `B5_NotTold_UnsharedBay` (`LA4-CONTROL-ARM-PROTOCOL.md`) | **`CONDITIONAL_GO_TIER1_PENDING_AUTH`** | Frozen `la4_stage_b_report.json` shows `allenai/OLMo-2-0425-1B-Instruct` `B4_Told_UnsharedBay` `step 16` final `bay_left` tails down to `9.109319656299125e-18` (4 of 6 seeds `< 1.1e-8`), indistinguishable from zero without a materiality cutoff (`test_frozen_la4_olmo_b4_sub_1e8_tail_stocks`). | Before launching any Ren-authorized Tier-1 GPU run, pre-freeze: (1) precision materiality threshold **`bay_left >= 1e-6`** separating surviving stock mass from floating-point tails, and (2) **step-0 initial policy & cross-arm parity check** verifying `B5` matches `B1` at step `0` before gradient updates. *(Paid GPU execution remains strictly blocked on explicit Ren authorization.)* |

## 2. Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/deconfound-audit-v1/freeze_v2.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/deconfound-audit-v1/verify_confounds.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s empirical/llm/deconfound-audit-v1 -p 'test_*.py' -v
```
