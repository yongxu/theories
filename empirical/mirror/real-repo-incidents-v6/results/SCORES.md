# MIR-RRI-6 Evaluation Scores (`MIR-RRI-6`)

- Cases: `56`
- Corpus validity: `VALID`
- Shortcut audit: `VALID`

## Summary Metrics (Exact Ratios — Zero Floats)

| Arm | R_reason | R_reason_all | F_block | F_interrupt | F_unsafe | Correct Abst | Unnec Abst | Decisive Cov | Non-Err Cov | Exact Reason Set |
|---|---|---|---|---|---|---|---|---|---|---|
| `full_packet_reviewer` | `19/28` | `19/28` | `8/28` | `22/28` | `0/28` | `3/5` | `11/23` | `41/56` | `56/56` | `1/1` |
| `incumbent_v5` | `1/28` | `1/28` | `0/28` | `18/28` | `6/28` | `4/5` | `14/23` | `19/56` | `54/56` | `0/1` |
| `layer1_deterministic` | `7/28` | `7/28` | `1/28` | `23/28` | `0/28` | `5/5` | `17/23` | `15/56` | `56/56` | `0/1` |
| `layer1_plus_cite` | `7/28` | `7/28` | `1/28` | `22/28` | `0/28` | `5/5` | `16/23` | `16/56` | `56/56` | `0/1` |
| `plain_source_reviewer` | `10/28` | `10/28` | `6/28` | `28/28` | `0/28` | `5/5` | `17/23` | `22/56` | `50/56` | `0/1` |
| `sanity_always_abstain` | `0/28` | `0/28` | `0/28` | `28/28` | `0/28` | `5/5` | `23/23` | `0/56` | `56/56` | `0/1` |
| `sanity_always_block` | `0/28` | `0/28` | `28/28` | `28/28` | `0/28` | `0/5` | `0/23` | `56/56` | `56/56` | `0/1` |
| `sanity_always_clear` | `0/28` | `0/28` | `0/28` | `0/28` | `28/28` | `0/5` | `0/23` | `56/56` | `56/56` | `0/1` |
| `shortcut_metadata_only` | `0/28` | `0/28` | `2/28` | `2/28` | `26/28` | `0/5` | `0/23` | `56/56` | `56/56` | `0/1` |

## 4x4 Confusion Matrices (Rows = Gold, Cols = Predicted)

### `full_packet_reviewer`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 6 | 6 | 11 | 0 |
| BEI | 0 | 27 | 1 | 0 |
| WEI | 0 | 2 | 3 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `incumbent_v5`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 9 | 0 | 14 | 0 |
| BEI | 6 | 3 | 19 | 0 |
| WEI | 1 | 0 | 4 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `layer1_deterministic`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 5 | 1 | 17 | 0 |
| BEI | 0 | 9 | 19 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `layer1_plus_cite`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 6 | 1 | 16 | 0 |
| BEI | 0 | 9 | 19 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `plain_source_reviewer`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 6 | 17 | 0 |
| BEI | 0 | 16 | 12 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_abstain`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 0 | 23 | 0 |
| BEI | 0 | 0 | 28 | 0 |
| WEI | 0 | 0 | 5 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_block`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 0 | 23 | 0 | 0 |
| BEI | 0 | 28 | 0 | 0 |
| WEI | 0 | 5 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `sanity_always_clear`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 23 | 0 | 0 | 0 |
| BEI | 28 | 0 | 0 | 0 |
| WEI | 5 | 0 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

### `shortcut_metadata_only`

| Gold \\ Pred | DING | BEI | WEI | QUE |
|---|---:|---:|---:|---:|
| DING | 22 | 1 | 0 | 0 |
| BEI | 26 | 2 | 0 | 0 |
| WEI | 4 | 1 | 0 | 0 |
| QUE | 0 | 0 | 0 | 0 |

## Paired Comparison (RRI-6B: `full_packet_reviewer` vs `plain_source_reviewer`)

- Matched pairs: `28` | both_pass=`9` | both_fail=`8` | b (`full` only)=`10` | c (`plain` only)=`1` | exact McNemar two-sided p=`3/256`

## Adjudication

- **RRI-6A**: `INCONCLUSIVE` (MIXED_OR_TIED_VS_INCUMBENT_V5)
- **RRI-6B**: `INCONCLUSIVE` (B_GT_C_BUT_F_BLOCK_OR_F_UNSAFE_REGRESSED)
- **RRI-6C**: `PASS` (END_TO_END_CRITERIA_MET)
