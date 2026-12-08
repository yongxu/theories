# Pre-Registration: Strategic Struggle & Phase-Transition Dynamics Lab (`Row SD2`)

- **Status:** Frozen prior to held-out execution (`HELD_OUT_SEEDS = 93001..93080`, `N = 80` per arm)
- **Calibration Cohort (disjoint):** `DEV_SEEDS = 4101..4120` (`N = 20`)
- **Frozen Config SHA-256 (canonical JSON):** `7d4c4f3fb55808523f2acbe298d206f81ea413f93652609568d66f80e77813d6`
- **Frozen `sim_sd2.py` SHA-256:** `fa17a6314a40e5160af673e0c86f843117359efdf1af9a668b639e0afc7aa085`
- **Overall Certification (`AGENTS.md` Rule 2):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**

## 1. Pre-Registered Hypothesis Families, Stochastic Regimes & Explicit Falsifiers

### `H-SD5`: Sequential Coalition Bargaining & Swing Defection
- **`C5a_united_front_concession_and_swing_walls`:** Sweeping diplomatic concession $c \in [0.00, 0.80]$ under Gaussian swing-shock noise ($\sigma_{\text{swing}} = 0.22$) traces an interior united-front feasibility corridor: baseline $c = 0.44$ achieves survival & principal-isolation $\ge 0.85$ (one-sided sign test $p \le 0.01$ vs $c = 0.0$), excessive isolation / neglected swing ($c = 0.0$) fails $\ge 0.85$ as the swing force defects to the principal enemy, over-concession ($c = 0.80$) collapses $\ge 0.80$ by hollowing out core capacity, and sweeping $\sigma_{\text{swing}} \in [0.08, 1.05]$ induces a survival drop $\ge 0.50$.
  - *Falsifier:* Peak survival $< 0.85$, left-wall failure $< 0.85$, right-wall failure $< 0.80$, noise drop $< 0.50$, or $p > 0.01$.
- **`C5b_lianheng_cheapest_pivot_ordering`:** Sweeping spoiler capacity $B \in [5.0, 15.0]$ against a 6-member coalition (quorum $4$, noisy strengths/resistances + bandwagon erosion), sequential Lianheng `cheapest_pivot_first` breaks the coalition on $\ge 0.75$ of seeds at constrained capacity $B = 10.8$, whereas `strongest_first` breaks $\le 0.30$ ($p \le 0.01$).
  - *Falsifier:* `cheapest_pivot_first` break rate $< 0.75$, `strongest_first` break rate $> 0.30$, or $p > 0.01$.

### `H-SD6`: True $K=5$/$K=7$ Multi-Front Blotto, Endogenous Space-Logistics Protraction & 《实践论》 Practice Probe
- **`C6a_multifront_blotto_and_mobile_reserve_wall`:** Under global inferiority ($A/D = 0.72$) and stochastic combat jitter ($\sigma = 0.35$), local concentration wins majority fronts on $\ge 0.80$ of seeds for both $K=5$ and $K=7$ (vs uniform attacker $\le 0.10$, $p \le 0.01$), while sweeping defender mobile-reserve fraction $\rho \in [0.00, 0.60]$ (with scouting noise $\sigma_{\text{scout}} = 0.55$) triggers the mobile-reserve counter-wall defeating attacker concentration on $\ge 0.80$ of seeds at $\rho = 0.60$.
  - *Falsifier:* $K=5$ or $K=7$ local win $< 0.80$, uniform win $> 0.10$, mobile-reserve counter $< 0.80$, or $p > 0.01$.
- **`C6b_endogenous_space_logistics_protraction`:** On the $4 \times 4$ phase diagram $(\alpha_{\text{stretch}}, \mu_{\text{mob}}) \in \{0.25, 0.75, 1.25, 1.75\} \times \{0.03, 0.07, 0.09, 0.13\}$ with raid noise ($\sigma = 0.35$), favorable space-for-time + mobilization $(1.25, 0.13)$ achieves reversal victory on $\ge 0.85$ of seeds, capitulation without mobilization $(1.25, 0.01)$ collapses on $\ge 0.90$ ($p \le 0.01$), and at least 2 grid cells lie strictly inside the transition band $[0.15, 0.85]$.
  - *Falsifier:* Favorable victory $< 0.85$, capitulation collapse $< 0.90$, interior cells $< 2$, or $p > 0.01$.
- **`C6c_practice_probe_vs_passive_fibersplit`:** Behind a coarse `FiberSplit` observation map ($\pi(s) = s // 2$), active practice probing (`active_practice_probe`) under probe noise $\eta = 0.18$ drives classification error to $\le 0.15$, whereas `passive_fibersplit` remains stagnated at error $\ge 0.40$ ($p \le 0.01$).
  - *Falsifier:* Active error $> 0.15$, passive error $< 0.40$, or $p > 0.01$.

### `H-SD7`: Discrete Bayesian Signaling, Brinkmanship Inverted-U & Coupled OODA Interference
- **`C7a_bayesian_signaling_separating_vs_pooling`:** Sweeping effort ratio $r_e \in [0.40, 1.65]$ under noisy type costs ($\sigma_W = 0.36, \sigma_S = 0.14$) and channel flip noise ($0.04$), separating rate transitions from $\le 0.15$ at $r_e = 0.40$ (pooling feint regime) through $\ge 1$ interior point in $[0.15, 0.85]$ to $\ge 0.85$ at $r_e = 1.65$ ($p \le 0.01$).
  - *Falsifier:* High-effort separating $< 0.85$, low-effort separating $> 0.15$, zero interior transition points, or $p > 0.01$.
- **`C7b_schelling_brinkmanship_inverted_u`:** Sweeping autonomous escalation risk $q \in [0.00, 0.82]$ against hidden Challenger resolve (`FiberSplit`), interior brinkmanship ($q = 0.24$) strictly outperforms both zero risk ($q = 0.00$) on $\ge 0.75$ of seeds ($p \le 0.01$) and reckless escalation ($q = 0.82$) on $\ge 0.85$ of seeds, while stochastic mutual ruin reaches $\ge 0.70$ at $q = 0.82$.
  - *Falsifier:* Peak beats zero $< 0.75$, peak beats high $< 0.85$, high-risk ruin $< 0.70$, or $p > 0.01$.
- **`C7c_coupled_ooda_interference_and_guard`:** Sweeping tempo ratio $\tau_S / \tau_F \in \{1, 2, 3, 4, 6, 8\}$ over state-mutating fast actors, stale-plan invalidation grows by $\ge 0.45$ across the sweep; at $\tau_S/\tau_F = 6$, `unguarded_stale_ooda` suffers catastrophic misexecution $\ge 0.75$ whereas `invariant_fallback_guard` caps catastrophe at $\le 0.15$ ($p \le 0.01$).
  - *Falsifier:* Unguarded catastrophe $< 0.75$, guarded catastrophe $> 0.15$, invalidation growth $< 0.45$, or $p > 0.01$.

### `H-SD8`: Endogenous Wartime Selection Toward Self-Capture
- **`C8a_endogenous_wartime_self_capture_vs_airgap`:** Across crisis pressure $\pi_{\text{crisis}} \in [0.15, 1.15]$, multi-round replicator selection endogenously erodes unshielded error channels ($x_E \to 0$), driving post-victory shock collapse to $\ge 0.85$ at $\pi_{\text{crisis}} = 0.95$; `AirGapCut`-shielded sunset (`shield_floor = 0.16`) survives the war on $\ge 0.85$ of seeds and holds post-shock collapse $\le 0.15$ ($p \le 0.01$), while an over-rigid shield (`over_shield_floor = 0.62` at $\pi = 1.05$) triggers the wartime paralysis wall ($\ge 0.85$ wartime losses).
  - *Falsifier:* Unshielded collapse $< 0.85$, shielded collapse $> 0.15$, shielded war survival $< 0.85$, over-shield wall $< 0.85$, or $p > 0.01$.

## 2. Explicit Scope & Non-Certification Boundaries (`验 ⊭` & `独 ⊭`)
- All runs carry the mandatory tag **`NEVER_CERTIFIED_BY_FINITE_LOGS`**: finite-horizon passing counts and empirical phase diagrams on 80 held-out seeds never certify open-world safety, unseen adversary adaptation, or unmodeled continuous dynamics.
- Strategic dominance or survival metrics never entail normative endorsement (`独 ⊭`).

## 3. Frozen Parameter & Criteria Specification (Canonical JSON)

```json
{
  "schema_version": 1,
  "row": "SD2",
  "lab": "strategic-struggle-dynamics-lab",
  "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
  "seeds": {
    "dev_first": 4101,
    "dev_last": 4120,
    "n_dev": 20,
    "heldout_first": 93001,
    "heldout_last": 93080,
    "n_per_arm": 80
  },
  "parameters": {
    "sd5_united_front": {
      "horizon": 20,
      "u_init": 10.0,
      "u_regen": 3.4,
      "u_floor": 1.5,
      "e1_init": 10.5,
      "e1_pressure": 3.05,
      "e1_isolate_threshold": 3.5,
      "max_defected_rounds": 6,
      "concession_sweep": [
        0.0,
        0.12,
        0.24,
        0.36,
        0.44,
        0.56,
        0.68,
        0.8
      ],
      "baseline_concession": 0.44,
      "baseline_swing_noise": 0.22,
      "swing_noise_sweep": [
        0.08,
        0.24,
        0.44,
        0.68,
        1.05
      ]
    },
    "sd5_lianheng_ordering": {
      "n_members": 6,
      "blocking_quorum": 4,
      "budget_sweep": [
        5.0,
        7.0,
        9.0,
        10.8,
        12.2,
        15.0
      ],
      "target_constrained_budget": 10.8,
      "bandwagon_erosion": 0.9
    },
    "sd6_multifront_blotto": {
      "horizon": 12,
      "k5_defender_init": 25.0,
      "k7_defender_init": 36.0,
      "k7_attacker_init": 26.0,
      "focus_share": 0.92,
      "combat_jitter_std": 0.35,
      "scout_noise_std": 0.55,
      "win_margin": 0.15,
      "loser_attrition": 0.42,
      "winner_attrition": 0.08,
      "draw_attrition": 0.15,
      "ratio_sweep": [
        0.54,
        0.63,
        0.72,
        0.81,
        0.9
      ],
      "baseline_ratio": 0.72,
      "mobile_reserve_sweep": [
        0.0,
        0.15,
        0.3,
        0.45,
        0.6
      ]
    },
    "sd6_space_logistics": {
      "horizon": 30,
      "p_init": 18.0,
      "a_init": 44.0,
      "p_floor": 4.0,
      "a_collapse_floor": 10.0,
      "alpha_sweep": [
        0.25,
        0.75,
        1.25,
        1.75
      ],
      "mu_sweep": [
        0.03,
        0.07,
        0.09,
        0.13
      ],
      "favorable_alpha": 1.25,
      "favorable_mu": 0.13,
      "capitulation_mu": 0.01,
      "raid_noise_std": 0.35
    },
    "sd6_practice_probe": {
      "n_states": 4,
      "horizon": 16,
      "probe_noise_sweep": [
        0.08,
        0.18,
        0.3,
        0.42
      ],
      "target_noise": 0.18,
      "passive_obs_noise": 0.05
    },
    "sd7_bayesian_signaling": {
      "n_episodes": 24,
      "prob_strong": 0.45,
      "bluff_gain": 4.0,
      "strong_gain": 5.0,
      "cost_strong": 0.6,
      "cost_weak": 2.0,
      "cost_weak_std": 0.36,
      "cost_strong_std": 0.14,
      "channel_noise": 0.04,
      "effort_ratio_sweep": [
        0.4,
        0.65,
        0.85,
        1.0,
        1.15,
        1.35,
        1.65
      ],
      "low_effort_ratio": 0.4,
      "high_effort_ratio": 1.65
    },
    "sd7_brinkmanship": {
      "n_episodes": 25,
      "concede_payoff": 10.0,
      "resist_payoff": -1.5,
      "mutual_ruin_payoff": -14.0,
      "resolve_min": 0.15,
      "resolve_max": 0.9,
      "resolve_slope": 0.32,
      "risk_sweep": [
        0.0,
        0.08,
        0.16,
        0.24,
        0.34,
        0.48,
        0.64,
        0.82
      ],
      "peak_risk_candidate": 0.24
    },
    "sd7_coupled_ooda": {
      "horizon": 32,
      "n_sectors": 16,
      "fast_mutate_prob": 0.42,
      "env_drift_prob": 0.08,
      "guard_bypass_prob": 0.04,
      "tempo_ratio_sweep": [
        1,
        2,
        3,
        4,
        6,
        8
      ],
      "high_tempo_ratio": 6
    },
    "sd8_wartime_selection": {
      "war_rounds": 18,
      "post_rounds": 12,
      "init_c": 0.35,
      "init_e": 0.35,
      "init_b": 0.3,
      "crisis_pressure_sweep": [
        0.15,
        0.35,
        0.55,
        0.75,
        0.95,
        1.15
      ],
      "high_crisis_pressure": 0.95,
      "shield_floor": 0.16,
      "over_shield_floor": 0.62,
      "over_shield_pressure": 1.05,
      "shock_mean": 0.74,
      "shock_std": 0.16
    }
  },
  "criteria": {
    "C5a_united_front_concession_and_swing_walls": {
      "min_peak_survival": 0.85,
      "min_isolated_left_wall_fail": 0.85,
      "min_over_concession_right_wall_fail": 0.8,
      "min_noise_transition_drop": 0.5,
      "max_p_value": 0.01
    },
    "C5b_lianheng_cheapest_pivot_ordering": {
      "min_cheapest_break_at_target": 0.75,
      "max_strongest_break_at_target": 0.3,
      "max_p_value": 0.01
    },
    "C6a_multifront_blotto_and_mobile_reserve_wall": {
      "min_k5_conc_win": 0.8,
      "max_k5_unif_win": 0.1,
      "min_k7_conc_win": 0.8,
      "max_k7_unif_win": 0.1,
      "min_mobile_reserve_wall_counter": 0.8,
      "max_p_value": 0.01
    },
    "C6b_endogenous_space_logistics_protraction": {
      "min_favorable_reversal_rate": 0.85,
      "min_capitulation_wall_collapse": 0.9,
      "min_phase_diagram_interior_cells": 2,
      "max_p_value": 0.01
    },
    "C6c_practice_probe_vs_passive_fibersplit": {
      "max_active_final_error": 0.15,
      "min_passive_final_error": 0.4,
      "max_p_value": 0.01
    },
    "C7a_bayesian_signaling_separating_vs_pooling": {
      "min_high_effort_separating": 0.85,
      "max_low_effort_separating": 0.15,
      "min_interior_transition_count": 1,
      "max_p_value": 0.01
    },
    "C7b_schelling_brinkmanship_inverted_u": {
      "min_peak_beats_zero_rate": 0.75,
      "min_peak_beats_high_rate": 0.85,
      "min_high_risk_ruin_rate": 0.7,
      "max_p_value": 0.01
    },
    "C7c_coupled_ooda_interference_and_guard": {
      "min_unguarded_high_tempo_catastrophe": 0.75,
      "max_guarded_high_tempo_catastrophe": 0.15,
      "min_invalidation_growth": 0.45,
      "max_p_value": 0.01
    },
    "C8a_endogenous_wartime_self_capture_vs_airgap": {
      "min_unshielded_post_collapse": 0.85,
      "max_shielded_post_collapse": 0.15,
      "min_shielded_war_survival": 0.85,
      "min_over_shield_war_wall": 0.85,
      "max_p_value": 0.01
    }
  }
}
```
