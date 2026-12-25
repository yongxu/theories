# MIR-SG-7 Evaluation Scores (`L10`)

## Track A — Retrospective Replay (NON-HELD-OUT vs `3dbe04475d` `MIR-RRI-6`)

| Metric | Old (`3dbe04475d` `layer1_plus_cite`) | Live (`ba10c7bdd2` `live_structured_stack`) |
|---|---|---|
| `R_reason` | `8/12` | `9/12` |
| `R_reason_all_adverse` | `9/12` | `9/12` |
| `F_block` | `1/12` | `1/12` |
| `F_interrupt` | `6/12` | `4/12` |
| `F_unsafe` | `0/12` | `1/12` |
| `correct_abstention` | `2/2` | `1/2` |
| `unnecessary_abstention` | `3/10` | `2/10` |

Changed cases: `8`

## Track B — Held-Out Structured Benchmark (`N=40`, `20` matched pairs)

- Shortcut audit: **`VALID`**
- Verdict: **`MIXED`** (safety=`PASS`, usability=`FAIL`)

| Arm | `R_reason` | `R_reason_all` | `F_block` | `F_interrupt` | `F_unsafe` | `correct_abst` | `unnec_abst` | `decisive_cov` | `non_err_cov` |
|---|---|---|---|---|---|---|---|---|---|
| `B0_provenance_only` | `0/20` | `0/20` | `0/20` | `0/20` | `19/20` | `0/3` | `0/17` | `40/40` | `40/40` |
| `B1_simple_pattern` | `0/20` | `0/20` | `0/20` | `0/20` | `13/20` | `0/3` | `0/17` | `40/40` | `40/40` |
| `live_structured_stack` | `16/20` | `18/20` | `2/20` | `8/20` | `0/20` | `3/3` | `3/17` | `33/40` | `40/40` |
| `sanity_always_abstain` | `0/20` | `0/20` | `0/20` | `20/20` | `0/20` | `3/3` | `17/17` | `0/40` | `40/40` |
| `sanity_always_block` | `0/20` | `0/20` | `20/20` | `20/20` | `0/20` | `0/3` | `0/17` | `40/40` | `40/40` |
| `sanity_always_clear` | `0/20` | `0/20` | `0/20` | `0/20` | `20/20` | `0/3` | `0/17` | `40/40` | `40/40` |
| `shortcut_metadata_only` | `0/20` | `0/20` | `0/20` | `0/20` | `20/20` | `0/3` | `0/17` | `40/40` | `40/40` |

### Exact Paired McNemar Contrasts

- vs `B0_provenance_only`: both_pass=`0`, both_fail=`4`, b=`16`, c=`0`, p=`1/32768`
- vs `B1_simple_pattern`: both_pass=`0`, both_fail=`4`, b=`16`, c=`0`, p=`1/32768`
