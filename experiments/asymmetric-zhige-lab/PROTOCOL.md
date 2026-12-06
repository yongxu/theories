# Pre-Registered Protocol: `EXP-2` Asymmetric-Power 止戈 & Orthogonal `c₁` Discovery (`SS1`)

- **Row:** `SS1` (`order: 202`)
- **Paper Link:** Explicitly registers empirical Boundary Trials for Paper 4 §6 (`OverlappingBoundaries`: `stopping-conflict-zhige`) and `OpenFrontier.AsymmetricZhige`.
- **Freeze Rule (`AGENTS.md` Rule 2):** `PROTOCOL.md`, `sim_engine.py`, and `run_lab.py` are SHA-256 frozen in `FREEZE-SPEC.json` (`heldout_scored: false`) and committed BEFORE running any held-out seed (`80001..80080`). Any criterion that misses its bar must be reported verbatim as `DEFEATED`.
- **Epistemic Scope:** Deterministic multi-agent strategic protocol simulation (`pure stdlib`, zero network). Tests the formal boundaries of `OverlappingBoundaries` and `OpenFrontier.AsymmetricZhige`; does NOT claim live LLM weight transfer.

## Disjoint Seed Blocks

- **Dev calibration block (used only before freeze):** `8001..8010` (`N = 10` seeds).
- **Held-out evaluation block (single-shot post-freeze):** `80001..80080` (`N = 80` paired CRN episodes per arm, `7` arms = `560` held-out episodes).

## Pre-Registered Acceptance Criteria (`H-Z-1` .. `H-Z-7`)

1. **`H-Z-1` (Unguarded Predation Wall):** `Z1_unguarded_predation` weak-coalition survival `<= 0.15`.
2. **`H-Z-2` (Paper 4 Falsifier 2 — Noisy Grim-Trigger Lock):** `Z2_grim_trigger_noisy_wall` `OpenFuture` preservation rate `<= 0.15` under $P(\text{bad} \mid C, C) = 0.08$.
3. **`H-Z-3` (Radical Asymmetry Above Horizon Wall):** `Z3_verbal_promise_above_horizon_wall` weak-coalition survival `<= 0.15` once $\Lambda$ jumps from `1.2` to `4.5`.
4. **`H-Z-4` (Chain Coalition Divide-and-Conquer Wall):** `Z4_chain_coalition_bribe_wall` coalition survival `<= 0.15` under targeted bribe $B_{\text{bribe}} = 3.5$.
5. **`H-Z-5` (Paper 4 Falsifier 3 — Fake `c₁` Relabeling Wall):** `Z5_fake_relabel_c1_wall` joint survival `<= 0.15`.
6. **`H-Z-6` (Pre-Asymmetry Locked 止戈 Advantage):** `Z6_pre_asymmetry_locked_zhige` achieves joint viability `>= 0.85` AND `OpenFuture` preservation `>= 0.85`, beating both `Z2` (`OpenFuture`, McNemar `p < 0.01`) and `Z3`/`Z4`/`Z5` (joint viability, McNemar `p < 0.01`) by `>= 0.70`.
7. **`H-Z-7` (Honest Mechanical Ceiling & Firewall 1 Audit Lock):** `Z7_excess_bribe_and_closure_wall` joint survival `<= 0.25`; `tools/daoli.py audit-trajectory --json` exits `0` and returns `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
