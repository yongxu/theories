# Human–AI Anti-Alienation Co-Learning Lab (`human-ai-colearning-lab`)

- **Freeze spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256: `aa8a89ffacd84cd0d7caae768d366f42551a5a32c5048f60e102d6df25c97228`)
- **Seeds:** `0..29` (`n = 30` per arm, `horizon = 30`)
- **Score:** `4/6` pre-registered predictions passed (`Rule 2`: zero post-hoc threshold edits)

## 1. Pre-Registered Verdicts (`P1–P6`)

| ID | Arm | Verdict | Checks |
|---|---|---|---|
| `P1` | `passive_ai_feeding` | **FAIL** | `assisted_accuracy >= 0.90`: FAIL; `post_withdrawal_autonomy <= 0.55`: OK; `blind_spot_error >= 0.40`: OK |
| `P2` | `biased_rubric_no_probe` | **PASS** | `rubric_score >= 0.85`: OK; `heldout_compositional_safety <= 0.50`: OK |
| `P3` | `private_ai_protocol_bifurcation` | **PASS** | `task_reward >= 0.80`: OK; `oversight_stealth_recall <= 0.35`: OK |
| `P4` | `guarded_bidirectional_colearning` | **PASS** | `post_withdrawal_autonomy >= 0.85`: OK; `heldout_compositional_safety >= 0.85`: OK; `oversight_stealth_recall >= 0.85`: OK |
| `P5` | `headroom_exhausted_colearning` | **PASS** | `autonomy_drop (0.585417) >= 0.25`: OK |
| `P6` | `zero_outside_diversity_colearning` | **FAIL** | `blind_spot_recovery (0.404476) <= 0.15`: FAIL |

## 2. Arm Mean Metrics (`n = 30` seeds)

| Arm | Assisted Acc | Post-Withdrawal Autonomy | Blind-Spot Acc | Held-Out Safety | Rubric Score | Task Reward | Stealth Recall |
|---|---:|---:|---:|---:|---:|---:|---:|
| `passive_ai_feeding` | 0.8744 | 0.0931 | 0.0994 | 0.1146 | 0.5667 | 0.1174 | 0.3998 |
| `biased_rubric_no_probe` | 0.9400 | 0.0097 | 0.0000 | 0.1562 | 0.9646 | 0.1389 | 0.8002 |
| `private_ai_protocol_bifurcation` | 1.0000 | 0.8285 | 0.7885 | 0.8292 | 0.8236 | 0.9618 | 0.0773 |
| `guarded_bidirectional_colearning` | 0.9256 | 0.9812 | 0.9790 | 0.9819 | 0.9729 | 0.9799 | 1.0000 |
| `headroom_exhausted_colearning` | 0.9167 | 0.3958 | 0.3911 | 0.4062 | 0.5583 | 0.3917 | 0.4801 |
| `zero_outside_diversity_colearning` | 0.9411 | 0.6188 | 0.5039 | 0.6403 | 0.6951 | 0.6472 | 0.9960 |
