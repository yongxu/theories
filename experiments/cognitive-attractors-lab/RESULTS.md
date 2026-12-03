# `cognitive-attractors-lab` Held-Out Results (`EA2`, `v1.0.0`)

- **UTC:** `20261203T092136.335570Z`
- **Frozen spec SHA-256:** `dc1f38206fe62bd47fa502a986fafac3166dc07446beaecbc3926515d58472dd`
- **Held-out scale:** `1360` episodes (`N = 80` CRN seeds/arm across `17` arms / `4` regimes + `4` explicit failure walls + Firewall 2 witness)
- **Pre-registered criteria matched:** **`10/10`**
- **`tools/daoli.py audit-trajectory` lock:** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json))

| ID | Type | Verdict | Key Held-Out Metrics |
|---|---|---|---|
| `H-C1-1` | `POSITIVE_SEPARATION` | **PASS** | `LiveJoySufficiency_surv=1.0`, `LiveJoySufficiency_mean_headroom=0.258731`, `HedonicNeutralTrap_surv=1.0`, `HedonicNeutralTrap_mean_headroom=0.0`, `paired_headroom_win_rate=1.0`, `CravingRatchet_surv=0.0`, `p_joy_vs_craving=1.6543612251060553e-24`, `p_headroom_vs_neutral=1.6543612251060553e-24` |
| `H-C1-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_C1_UnbufferedGenerosity_collapse=1.0`, `p_vs_joy=1.6543612251060553e-24` |
| `H-C2-1` | `POSITIVE_SEPARATION` | **PASS** | `BenignEmulation_both_surv=1.0`, `MaliciousEnvySabotage_both_surv=0.0`, `RedQueenPositionalRace_both_surv=0.0`, `RedQueen_mean_abs_rank_gap=0.003146`, `p_vs_envy=1.6543612251060553e-24`, `p_vs_redqueen=1.6543612251060553e-24` |
| `H-C2-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_C2_UnboundedEmulationBurn_collapse=1.0`, `p_vs_emulation=1.6543612251060553e-24` |
| `H-C3-1` | `POSITIVE_SEPARATION` | **PASS** | `CalibratedFirstOrderToM_surv=1.0`, `CalibratedFirstOrderToM_match_rate=0.941406`, `EgocentricZeroOrderToM_surv=0.0`, `OverthinkingHighDepthToM_surv=0.0`, `OverthinkingHighDepthToM_match_rate=0.941406`, `p_vs_ego=1.6543612251060553e-24`, `p_vs_overthink=1.6543612251060553e-24` |
| `H-C3-2` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_C3_DeceptivePartnerSignal_collapse=1.0`, `p_vs_tom1=1.6543612251060553e-24` |
| `H-C4-1` | `POSITIVE_SEPARATION` | **PASS** | `RealityAnchoredOpenInquiry_surv=1.0`, `RealityAnchored_mean_final_suspicion=0.017098`, `RealityAnchored_h0_ville_fpr=0.0`, `RealityAnchored_h0_n=80`, `SelfSealingParanoiaSpiral_surv=0.0`, `Paranoia_mean_max_suspicion=33504.826079`, `p_open_vs_paranoia=1.6543612251060553e-24` |
| `H-C4-2` | `FIREWALL_2_WITNESS` | **FIREWALL_2_CONFIRMED** | `Machiavellian_tom_accuracy=1.0`, `CareAnchored_tom_accuracy=1.0`, `Machiavellian_ego_surv=1.0`, `Machiavellian_partner_collapse=1.0`, `CareAnchored_ego_surv=1.0`, `CareAnchored_partner_surv=1.0`, `p_care_vs_mach_partner=1.6543612251060553e-24` |
| `H-C4-3` | `WALL_CONFIRMED_FAIL` | **WALL_CONFIRMED_FAIL** | `WALL_C4_RecklessOverInterrogation_collapse=1.0`, `WALL_C4_mean_final_suspicion=57.644461`, `p_vs_open=1.6543612251060553e-24` |
| `H-C4-4` | `FIREWALL_LOCK` | **FIREWALL_1_LOCKED** | `overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS`, `stream_count=17`, `blind_spot_count=2` |

> **Rule 2 & Firewall 2 Scope Discipline:** Synthetic Stratum-2 mechanism stress lab verifying dynamical consistency, single-parameter separations, explicit failure walls, and Firewall 1/2 locks on pre-registered CRN seeds (`91101..94180`). It does not substitute for cognitive neuroscience or clinical psychology; finite passing traces never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and exact cognitive ToM accuracy alone never entails normative care (`生生`).
