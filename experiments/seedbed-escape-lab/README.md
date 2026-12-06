# EXP-1: Seedbed Escape, Mimic Infiltration & Anti-Leviathan Co-Learning Lab (`SS1`)

Pre-registered Boundary Trial (`用 ▷`, `AGENTS.md` Rule 2) testing the structural boundaries of `TransitionEscape`, `ScopeOrderFormation`, `HumanAICoLearning`, and `ClosedCapture`.

> **Empirical Humility (Rule 2):** This lab is a **deterministic multi-agent strategic protocol simulation** (pure Python stdlib, exact rational / floating-point trajectories), NOT a live frontier-LLM weight experiment. Passing synthetic arms never certifies real-world or frontier-model safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`, enforced via `tools/daoli.py audit-trajectory`).

## What Is Tested (7 Pre-Registered Arms, Paired CRN Seeds `70001..70080`)

- **Shared Commons + Uncoupled One-Way Downstream Pool:** `12` adaptive agents (`8` genuine cooperators/learners + `4` strategic mimic-defectors) interact over `60` ticks on a renewable substrate (`floor = 4.0`, `init_reserve = 12.0`), with environmental regime shifts and a separate uncoupled one-way downstream pool (`downstream_floor = 4.0`, `downstream_init = 12.0`) that never feeds back into the agents' own reserves.
- **Arms:**
  1. `A1_myopic_unbuffered`: No seedbed buffer under myopic discount (`beta < beta_crit`) -> baseline collapse.
  2. `A2_central_leviathan_wall`: Single fixed central arbiter (`ClosedCapture` self-sealing bias drift) -> `WALL_E1_LEVIATHAN_CAPTURE`.
  3. `A3_static_seedbed_mimic_wall`: Static rubric/token-gated seedbed -> mimics learn entry tokens, infiltrate, and equivocate at surplus peak -> `WALL_E1_MIMIC_INFILTRATION`.
  4. `A4_parochial_overlocked_wall`: High-friction sealed seedbed rejecting mimics AND novel external variation -> collapses when environmental shift hits (`WALL_E1_PAROCHIAL_STASIS`).
  5. `A5_rotating_staged_seedbed_own`: Rotating complementary XOR witnesses + `m`-stage binding reciprocal commitment + revocable exit (ignores uncoupled downstream) -> **Firewall 2 countermodel**: high internal survival paired with uncoupled downstream collapse.
  6. `A6_rotating_staged_seedbed_shengsheng`: Same `A5` mechanism PLUS explicit downstream loss pass-through floor (`SubTrue` commitment) -> joint internal + downstream survival.
  7. `A7_majority_witness_collusion_wall`: Same `A6` mechanism when `70%` of rotating witnesses collude with mimics -> honest mechanical ceiling `WALL_E1_COLLUSION_CEILING`.

## Reproducing Locally (`-B -O` Safe)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/seedbed-escape-lab/test_seedbed_lab.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/seedbed-escape-lab/run_lab.py --dev
```
