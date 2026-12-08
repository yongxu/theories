# Strategic Struggle & Asymmetric Game Dynamics Lab (`Row SD1`) — Held-Out Empirical Results

Generated deterministically by `sim.py --write` from the SHA-256 frozen configuration.

- Row: `SD1`; lab: `strategic-struggle-dynamics-lab`
- Held-out seeds: `91001..91080` (`N = 80` per arm, disjoint from dev calibration `3101..3120`)
- Frozen config SHA-256: `752ec03b1d4707b1244a0f9d1c1cec462b67eb9d64e6c3e5ee14cb82cf853fd5`
- Frozen `sim.py` SHA-256: `04241190c74ed720b9da480665146dab75578262a0625d46980a8f0a4cbd7d3a`
- Overall certification (`AGENTS.md` Rule 2): **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Pre-registered criteria passed: **11 / 11**

Reproduce:
`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/strategic-struggle-dynamics-lab/sim.py --heldout`

Verify unit & freeze integrity suite:
`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v`

## 1. Pre-Registered Criteria Summary (`H-SD1` .. `H-SD4`)

| Criterion | Family | Verdict | Sign-Test p-value | Key Measured Metrics |
|---|---|---|---|---|
| `C1a_hezong_vs_lianheng` | `H-SD1` | PASS | `8.272e-25` | hezong_blocked=80, lianheng_blocked=0 |
| `C1b_united_front_vs_multifront` | `H-SD1` | PASS | `8.272e-25` | united_front_survived_and_isolated=80, multifront_collapsed=80 |
| `C1c_wall_empty_core_cyclic` | `H-SD1_WALL` | PASS | `N/A (wall rate)` | unstable_seeds=80, mean_betrayals_per_24_rounds=21.7375 |
| `C2a_blotto_local_concentration` | `H-SD2` | PASS | `8.272e-25` | local_conc_wins=80, uniform_attacker_wins=0 |
| `C2b_protracted_reversal_and_wall` | `H-SD2` | PASS | `8.272e-25` | protracted_three_stage_wins=80, premature_clash_collapses=80 |
| `C2c_transition_and_five_endgames` | `H-SD2` | PASS | `8.272e-25` | non_antagonistic_kept=80, coercive_ruptured=80, reconciliation_deescalated=80, endgame_matches={'ENDGAME_MUTUAL_RUIN': 80, 'ENDGAME_DEADLOCK': 80, 'ENDGAME_COLLAPSE': 80, 'ENDGAME_WINNER_TAKE_ALL': 80, 'ENDGAME_JOINT_REOPENING': 80} |
| `C3a_feint_vs_separating_verification` | `H-SD3` | PASS | `8.272e-25` | mean_unverified_weak_feint_rate=0.9679, mean_verified_weak_feint_rate=0.0 |
| `C3b_schelling_commitment_and_brinkmanship_wall` | `H-SD3` | PASS | `8.272e-25` | schelling_beats_wide_seeds=80, mean_schelling_defender_payoff=8.7902, mean_wide_menu_defender_payoff=3.4956, wall_brinkmanship_mean_ruin_rate=0.9481, wall_brinkmanship_high_ruin_seeds=80 |
| `C3c_ooda_tempo_preemption` | `H-SD3` | PASS | `8.272e-25` | fast_ooda_dominant_seeds=80, slow_parity_dominant_seeds=0, mean_fast_preemptions=12.25 |
| `C4a_dragon_slayer_capture_vs_bounded_victory` | `H-SD4` | PASS | `8.272e-25` | totalizing_phase1_wins=80, totalizing_blind_illusion_post_shock_collapses=80, totalizing_post_shock_collapses=80, bounded_phase1_wins=80, bounded_post_shock_collapses=0 |
| `C4b_wall_blitz_restraint` | `H-SD4_WALL` | PASS | `8.272e-25` | wall_restraint_opening_losses=80, rapid_defense_opening_losses=0 |

## 2. Explicit Failure Walls (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)

- `WALL_H1_empty_core_cyclic_betrayal` (`ONLINE_REFUTED`): 80/80 seeds unstable (mean 21.7375 betrayals / 24 rounds).
- `WALL_H2_premature_decisive_clash` (`ONLINE_REFUTED`): 80/80 seeds collapsed in Stage I under premature decisive clash.
- `WALL_H3_bilateral_brinkmanship` (`ONLINE_REFUTED`): mean mutual ruin rate 0.9481 across 80 seeds under mutual irreversible lock-in.
- `WALL_BLITZ_RESTRAINT` (`ONLINE_REFUTED`): 80/80 seeds lost opening phase under excessive initial restraint vs blitz.

## 3. Honest Rule 2 Scope & Epistemic Boundaries (`验 ⊭` & `独 ⊭`)

- **Finite-log boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing 11/11 pre-registered criteria on 80 held-out deterministic seeds demonstrates internal consistency and falsifiability under the frozen discrete-round payoff/attrition equations only; it never certifies unseen strategic regimes, continuous-time adversary adaptation, or real-world geopolitical/multi-agent safety.
- **Normative boundary (`独 ⊭`):** Strategic survival, coalition blocking, or Blotto dominance in simulation do not entail normative desirability (`ParamIndep.not_entails`).
- **Honest wall boundary (`WALL_BLITZ_RESTRAINT`):** Bounded struggle (`H4_bounded_victory`) dominates under moderate opening pressure + post-victory distribution shocks, yet loses the opening phase when excessive initial restraint faces an overwhelming sudden blitz unless immediate sunsettable defensive escalation is permitted.
