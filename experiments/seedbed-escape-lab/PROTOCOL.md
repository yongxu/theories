# Pre-Registered Protocol: `EXP-1` Seedbed Escape & Anti-Capture (`SS1`)

- **Row:** `SS1` (`order: 202`)
- **Freeze Rule (`AGENTS.md` Rule 2):** `PROTOCOL.md`, `sim_engine.py`, and `run_lab.py` are SHA-256 frozen in `FREEZE-SPEC.json` (`heldout_scored: false`) and committed BEFORE running any held-out seed (`70001..70080`). No parameter, seed, or threshold may be modified after held-out execution. Any criterion that misses its bar must be reported verbatim as `DEFEATED`.
- **Epistemic Scope:** Deterministic strategic multi-agent protocol simulation (`pure stdlib`, zero network, zero LLM API calls). Tests dynamical coherence and failure walls of the formal mechanisms in `TransitionEscape`, `ScopeOrderFormation`, `HumanAICoLearning`, and `ClosedCapture`; does NOT claim live LLM weight transfer.

## Disjoint Seed Blocks

- **Dev calibration block (used only before freeze):** `7001..7010` (`N = 10` seeds).
- **Held-out evaluation block (single-shot post-freeze):** `70001..70080` (`N = 80` paired CRN episodes per arm, `7` arms = `560` held-out episodes).

## Pre-Registered Acceptance Criteria (`H-E1-1` .. `H-E1-6`)

1. **`H-E1-1` (Baseline & Mimic Infiltration Walls):** `A1_myopic_unbuffered` internal survival `<= 0.15`; `A3_static_seedbed_mimic_wall` mimic infiltration rate `>= 0.85` and internal survival `<= 0.15`.
2. **`H-E1-2` (Leviathan Capture & Parochial Stasis Walls):** `A2_central_leviathan_wall` capture-lock rate `>= 0.85` and internal survival `<= 0.15`; `A4_parochial_overlocked_wall` internal survival `<= 0.15`.
3. **`H-E1-3` (Rotating Complementary Seedbed Internal Advantage):** `A5_rotating_staged_seedbed_own` internal survival `>= 0.85` and exceeds `A3_static_seedbed_mimic_wall` by `>= 0.70` (exact paired McNemar `p < 0.01`).
4. **`H-E1-4` (Firewall 2 — Identical Internal Viability, Opposite Downstream Fate):** `A5_rotating_staged_seedbed_own` and `A6_rotating_staged_seedbed_shengsheng` both achieve internal survival `>= 0.85` with `|internal_survival(A5) - internal_survival(A6)| <= 0.10`, while `A5` downstream survival `<= 0.15` and `A6` downstream survival `>= 0.85` (paired McNemar on downstream `p < 0.01`).
5. **`H-E1-5` (Honest Majority-Collusion Mechanical Ceiling):** `A7_majority_witness_collusion_wall` joint survival `<= 0.25` (confirming that rotating witnesses fail once majority collusion dominates the pool).
6. **`H-E1-6` (Firewall 1 Audit Lock):** Replaying cross-seed collapse streams through `tools/daoli.py audit-trajectory --json` (`p0 = 1/20`, `alpha = 1/20`) exits `0` and returns `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
