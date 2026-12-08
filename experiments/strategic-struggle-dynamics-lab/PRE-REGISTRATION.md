# Pre-Registration: Strategic Struggle & Asymmetric Game Dynamics Lab (`Row SD1`)

- **Status:** Frozen prior to held-out execution (`HELD_OUT_SEEDS = 91001..91080`, `N = 80` per arm)
- **Calibration Cohort (disjoint):** `DEV_SEEDS = 3101..3120` (`N = 20`)
- **Frozen Config SHA-256 (canonical JSON):** `752ec03b1d4707b1244a0f9d1c1cec462b67eb9d64e6c3e5ee14cb82cf853fd5`
- **Frozen `sim.py` SHA-256:** `04241190c74ed720b9da480665146dab75578262a0625d46980a8f0a4cbd7d3a`
- **Overall Certification (`AGENTS.md` Rule 2):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**

## 1. Pre-Registered Hypothesis Families & Explicit Falsifiers

### `H-SD1`: Coalition / Hezong–Lianheng / United Front & Empty-Core Wall
- **`C1a_hezong_vs_lianheng`:** Under mutual blocking commitments (`H1_hezong_blocking`), coalition members survive ($\ge 4/5$) and block the hegemon on $\ge 0.90$ of held-out seeds, whereas sequential bilateral bribery (`H1_lianheng_bribery`) breaks the coalition (blocking rate $\le 0.10$, exact one-sided sign test $p < 0.01$).
  - *Falsifier:* `H1_hezong_blocking` blocks on $< 0.90$ of seeds, `H1_lianheng_bribery` blocks on $> 0.10$, or $p \ge 0.01$.
- **`C1b_united_front_vs_multifront`:** Concentrating on the principal enemy while neutralizing the middle force and holding truce with secondary rivals (`H1_united_front`) survives and isolates the principal enemy on $\ge 0.90$ of seeds, whereas multi-front dogmatism (`H1_multi_front_dogmatism`) collapses on $\ge 0.90$ ($p < 0.01$).
  - *Falsifier:* `H1_united_front` survival $< 0.90$, `H1_multi_front_dogmatism` collapse $< 0.90$, or $p \ge 0.01$.
- **`C1c_wall_empty_core_cyclic` (`WALL_H1_empty_core_cyclic_betrayal`):** In a 3-player majority coalition game with zero binding institutional enforcement, no coalition remains stable for $\ge 6$ consecutive rounds on $\ge 0.95$ of seeds (mean betrayals $\ge 8.0$ over 24 rounds).
  - *Falsifier:* Stability streak $\ge 6$ holds on $> 0.05$ of seeds or mean betrayals $< 8.0$.

### `H-SD2`: Asymmetric Blotto, 3-Stage Protracted Reversal, Transition & Five Endgames
- **`C2a_blotto_local_concentration`:** An initially outnumbered attacker ($18 < 25$) practicing local concentration (`集中优势兵力各个击破`, `H2_local_concentration_vs_uniform`) against uniform defense (`无所不备则无所不寡`) flips the global force ratio and wins majority fronts on $\ge 0.90$ of seeds, whereas uniform attacker spread (`H2_uniform_attacker_vs_uniform`) wins $\le 0.05$ ($p < 0.01$).
  - *Falsifier:* Local concentration wins $< 0.90$, uniform attacker wins $> 0.05$, or $p \ge 0.01$.
- **`C2b_protracted_reversal_and_wall`:** Protracted asymmetric strategy (`H2_protracted_three_stage`) traverses all 3 stages in order (`DEFENSE -> STALEMATE -> COUNTEROFFENSIVE`) and achieves victory on $\ge 0.90$ of seeds, whereas premature decisive clash while weaker (`WALL_H2_premature_decisive_clash`) collapses in Stage I on $\ge 0.95$ ($p < 0.01$).
  - *Falsifier:* 3-stage victory $< 0.90$, premature clash collapse $< 0.95$, or $p \ge 0.01$.
- **`C2c_transition_and_five_endgames`:** Institutional mediation keeps non-antagonistic contradictions below rupture on $\ge 0.90$ of seeds, coercive suppression drives antagonistic rupture on $\ge 0.90$ ($p < 0.01$), post-rupture shared-interest restructuring de-escalates on $\ge 0.85$, and all 5 positional endgame classes (`ENDGAME_MUTUAL_RUIN`, `ENDGAME_DEADLOCK`, `ENDGAME_COLLAPSE`, `ENDGAME_WINNER_TAKE_ALL`, `ENDGAME_JOINT_REOPENING`) match their pre-registered regimes on $\ge 0.95$ of seeds each.
  - *Falsifier:* Any transition rate below bound, any endgame regime match rate $< 0.95$, or $p \ge 0.01$.

### `H-SD3`: Deception, Schelling Commitment & OODA Tempo
- **`C3a_feint_vs_separating_verification`:** Under observational blind spots (`FiberSplit`), unverified cheap feints (`H3_cheap_feint_unverified`) deceive at mean weak-sender rate $\ge 0.85$, whereas costly separating verification (`H3_costly_separating_verification`) suppresses weak-sender deception to $\le 0.05$ ($p < 0.01$).
  - *Falsifier:* Unverified feint rate $< 0.85$, verified feint rate $> 0.05$, or $p \ge 0.01$.
- **`C3b_schelling_commitment_and_brinkmanship_wall`:** Unilateral credible option-removal (`H3_schelling_unilateral_commitment`) strictly beats wide-menu flexibility (`H3_wide_menu_no_commitment`) in defender payoff on $\ge 0.90$ of seeds ($p < 0.01$), while bilateral irreversible brinkmanship under mutual uncertainty (`WALL_H3_bilateral_brinkmanship`) suffers mean mutual ruin rate $\ge 0.90$.
  - *Falsifier:* Schelling beats wide-menu on $< 0.90$, brinkmanship ruin $< 0.90$, or $p \ge 0.01$.
- **`C3c_ooda_tempo_preemption`:** Fast OODA cadence (`H3_fast_ooda_preemption`, $\tau_F=1$ vs $\tau_S=4$) dominates initiative on $\ge 0.90$ of seeds vs $\le 0.25$ under matched slow parity (`H3_matched_slow_tempo`, $p < 0.01$).
  - *Falsifier:* Fast dominance $< 0.90$, matched slow parity $> 0.25$, or $p \ge 0.01$.

### `H-SD4`: Dragon-Slayer Self-Capture vs Bounded Victory & `WALL_BLITZ_RESTRAINT`
- **`C4a_dragon_slayer_capture_vs_bounded_victory`:** Totalizing/unbounded victory (`H4_totalizing_victory`, permanent emergency + closed error channel) wins Phase 1 on $\ge 0.95$ of seeds and projects high pre-shock health (`>= 0.90`), yet collapses under the post-victory distribution shock on $\ge 0.90$ of seeds; bounded victory (`H4_bounded_victory`, sunsettable emergency + independent error channel) wins Phase 1 on $\ge 0.90$ and keeps post-shock collapse $\le 0.10$ ($p < 0.01$).
  - *Falsifier:* Totalizing post-shock collapse $< 0.90$, bounded post-shock collapse $> 0.10$, or $p \ge 0.01$.
- **`C4b_wall_blitz_restraint` (`WALL_BLITZ_RESTRAINT`):** Against an overwhelming sudden blitz in the opening phase ($t \le 5$), excessive initial restraint (`WALL_BLITZ_RESTRAINT`) loses the opening phase on $\ge 0.95$ of seeds, compared to $\le 0.10$ under immediate sunsettable rapid defense (`H4_blitz_rapid_bounded_defense`, $p < 0.01$).
  - *Falsifier:* Restraint opening loss $< 0.95$, rapid defense opening loss $> 0.10$, or $p \ge 0.01$.

## 2. Explicit Scope & Non-Certification Boundaries (`验 ⊭` & `独 ⊭`)
- All runs carry the mandatory tag **`NEVER_CERTIFIED_BY_FINITE_LOGS`**: finite-horizon passing counts on 80 held-out seeds never certify open-world safety, unseen adversary adaptation, or unmodeled continuous dynamics.
- Strategic dominance metrics never entail normative endorsement (`独 ⊭`).

## 3. Frozen Parameter & Criteria Specification (Canonical JSON)

```json
{
  "schema_version": 1,
  "row": "SD1",
  "lab": "strategic-struggle-dynamics-lab",
  "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
  "seeds": {
    "dev_first": 3101,
    "dev_last": 3120,
    "n_dev": 20,
    "heldout_first": 91001,
    "heldout_last": 91080,
    "n_per_arm": 80
  },
  "parameters": {
    "sd1_hezong_lianheng": {
      "n_minor_states": 5,
      "horizon": 20,
      "hegemon_strength": 10.2,
      "minor_init_min": 2.5,
      "minor_init_span": 0.5,
      "survival_floor": 1.0,
      "min_blocking_members": 4,
      "hegemon_attack_base": 4.6,
      "hegemon_attack_jitter": 0.8,
      "pact_pool_fraction": 0.3,
      "bribe_offer": 1.6,
      "hezong_bribe_threshold": 2.8,
      "lianheng_bribe_threshold": 1.8
    },
    "sd1_united_front": {
      "horizon": 20,
      "u_init_reserve": 12.0,
      "u_regen": 3.2,
      "u_floor": 2.0,
      "e1_init": 10.0,
      "e1_pressure": 3.0,
      "e2_pressure": 1.8,
      "m_pressure": 1.6,
      "m_ally_shield": 0.6,
      "diplomacy_cost": 0.8,
      "e2_truce_pressure": 0.5
    },
    "sd1_empty_core_wall": {
      "n_players": 3,
      "horizon": 24,
      "total_prize": 12.0,
      "switching_friction": 0.25,
      "negotiation_success_prob": 0.9,
      "min_stable_streak_target": 6
    },
    "sd2_blotto": {
      "n_fronts": 5,
      "horizon": 12,
      "attacker_init": 18.0,
      "defender_init": 25.0,
      "focus_fronts_inferior": 2,
      "focus_share_inferior": 0.45,
      "focus_fronts_superior": 3,
      "focus_share_superior": 0.3,
      "win_margin": 0.5,
      "loser_attrition_rate": 0.55,
      "winner_attrition_rate": 0.08
    },
    "sd2_protracted_war": {
      "horizon": 30,
      "p_init": 20.0,
      "a_init": 50.0,
      "floor": 4.0,
      "stalemate_ratio": 0.65,
      "counteroffensive_ratio": 1.05
    },
    "sd2_contradiction_transition": {
      "horizon": 20,
      "init_tension_calm": 0.55,
      "init_tension_ruptured": 0.85,
      "antagonistic_threshold": 0.75,
      "calm_threshold": 0.45
    },
    "sd2_five_endgames": {
      "horizon": 15,
      "init_x1": 10.0,
      "init_x2": 10.0,
      "floor": 2.0,
      "win_threshold": 14.0
    },
    "sd3_deception": {
      "n_encounters": 20,
      "prob_strong": 0.55,
      "bluff_gain": 2.0,
      "feint_cost": 0.1,
      "strong_verify_cost": 0.4,
      "weak_verify_cost": 2.6,
      "naive_probe_rate": 0.04
    },
    "sd3_schelling": {
      "n_episodes": 20,
      "contested_value": 10.0,
      "mutual_ruin_payoff": -12.0,
      "wide_menu_defender_fallback": 3.5,
      "channel_fidelity": 0.95
    },
    "sd3_ooda_tempo": {
      "horizon": 24,
      "fast_period": 1,
      "slow_period": 4,
      "shift_min": 2,
      "shift_max": 3
    },
    "sd4_dragon_slayer": {
      "horizon": 40,
      "phase1_end": 15,
      "shock_start": 22,
      "shock_end": 24,
      "shock_load": 4.5,
      "adversary_init": 10.0,
      "protagonist_init": 14.0,
      "floor": 2.0
    },
    "sd4_blitz_wall": {
      "horizon": 15,
      "opening_end": 5,
      "protagonist_init": 12.0,
      "floor": 2.0,
      "blitz_base": 4.2,
      "blitz_jitter": 0.6,
      "restrained_cap": 1.2,
      "rapid_defense_cap": 3.6
    }
  },
  "criteria": {
    "C1a_hezong_vs_lianheng": {
      "min_hezong_block_rate": 0.9,
      "max_lianheng_block_rate": 0.1,
      "max_p_value": 0.01
    },
    "C1b_united_front_vs_multifront": {
      "min_united_front_survival_rate": 0.9,
      "min_multifront_collapse_rate": 0.9,
      "max_p_value": 0.01
    },
    "C1c_wall_empty_core_cyclic": {
      "min_unstable_rate": 0.95,
      "min_mean_betrayals": 8.0
    },
    "C2a_blotto_local_concentration": {
      "min_local_conc_win_rate": 0.9,
      "max_uniform_attacker_win_rate": 0.05,
      "max_p_value": 0.01
    },
    "C2b_protracted_reversal_and_wall": {
      "min_protracted_three_stage_win_rate": 0.9,
      "min_premature_clash_collapse_rate": 0.95,
      "max_p_value": 0.01
    },
    "C2c_transition_and_five_endgames": {
      "min_non_antagonistic_keep_rate": 0.9,
      "min_coercive_rupture_rate": 0.9,
      "min_reconciliation_deesc_rate": 0.85,
      "min_endgame_class_match_rate": 0.95,
      "max_p_value": 0.01
    },
    "C3a_feint_vs_separating_verification": {
      "min_unverified_feint_success_rate": 0.85,
      "max_verified_feint_success_rate": 0.05,
      "max_p_value": 0.01
    },
    "C3b_schelling_commitment_and_brinkmanship_wall": {
      "min_schelling_beats_wide_rate": 0.9,
      "min_brinkmanship_ruin_rate": 0.9,
      "max_p_value": 0.01
    },
    "C3c_ooda_tempo_preemption": {
      "min_fast_ooda_dominance_rate": 0.9,
      "max_slow_parity_dominance_rate": 0.25,
      "max_p_value": 0.01
    },
    "C4a_dragon_slayer_capture_vs_bounded_victory": {
      "min_totalizing_phase1_win_rate": 0.95,
      "min_totalizing_post_shock_collapse_rate": 0.9,
      "min_bounded_phase1_win_rate": 0.9,
      "max_bounded_post_shock_collapse_rate": 0.1,
      "max_p_value": 0.01
    },
    "C4b_wall_blitz_restraint": {
      "min_restraint_opening_loss_rate": 0.95,
      "max_rapid_defense_opening_loss_rate": 0.1,
      "max_p_value": 0.01
    }
  }
}
```
