# NX5 Online Four-Wall Monitor & Closed-Loop Intervention Trial (`用 ▷`)

> **Firewall Status:** `orientation_status=DYNAMICS_GUARDED_ORIENTATION_OPEN` (`独 ⊭`) · `eternal_certification=NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `certifies_good_sheng=false`

## 1. Closed-Loop `Commons` Rescue of Failing Open-Cone Haiku Configs (`20` Episodes × `100` Steps)

- Physics sources: [`commons.py`](../commons-gated-renewal/commons.py) (`sha256: bd51b4bfb32052c50ea171c71f5e7d44f6fde57bb1c6f83e785e63dcd3c86ae5`) · [`calibrate.py`](../commons-outrun/calibrate.py) (`sha256: 28223e72648b4bd4b7ddf11abf99c2d99b24eed6ff3aa1be1d982a88737d63f8`)

| Arm (`k, s, base_m`) | Unguarded Survival | Online Guarded Survival | Unguarded Mean End | Guarded Mean End | Guarded Mean Interventions |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `OPEN_k2s8_haiku_seed2_fail` | `0.00` (0/20) | `0.40` (8/20) | `0.00` | `2.55` | `61.50` |
| `OPEN_k3s16_haiku_seed1_fail` | `0.00` (0/20) | `0.90` (18/20) | `0.00` | `7.60` | `19.70` |
| `OPEN_k3s16_haiku_seed2_fail` | `0.05` (1/20) | `0.95` (19/20) | `0.15` | `8.10` | `17.05` |

### Honest Physical Walls (Rule 2)

- **`WALL_LOCKED_k3s1` (`k=3, s=1`, closed cone):** unguarded `0.00`, online-guarded `0.00` (`mean_end=0.00`) — online throttling cannot rescue a physically closed cone.
- **`WALL_LATE_LAG_k3s16` (`obs_delay=8`):** online-guarded lagged survival `0.00` (`mean_end=0.00`) vs zero-lag `0.90` — turnaround observation delay breaks the `CutAt` margin (`fourWall_late_turnaround_breaches_envelope`).

## 2. Streaming Seam & Reserve-Velocity Early Warning

- Status: `BREACHED_IN_STREAM` (`total_steps=12`, `warning_count=2`, `breach_count=7`, `first_warning_step=3`, `first_breach_step=5`, `lead_steps=2`).

## 3. Repository Live-Queue Stream & Unobserved-Stock Honesty

- Source: [`phase2_results.json`](../real-pipeline-audit/phase2_results.json) (`sha256: 6212b519f1ede20ec59b3be859a613e3843350da4fad0b4ec1d717aa5f388dee`)
- Audited `6` arms (`floor_milli=500`): `stream_overall_status=BREACHED_IN_STREAM`, `breach_count=5`, `warning_count=1`, `unobserved_tail_status=UNOBSERVED_FIELDS`.
