# Results — `L12-SEMANTIC-WITNESS-V1`

- **Standing:** `external-model` (`$0.00` paid API; local `cx -m astra -e medium --fresh` + local deterministic fuzzer)
- **Headline Verdict:** **`K1_CLEAN_FP_FAIL`** (`overall_verdict = DEFEATED`)
- **Recommendation:** Do NOT ship hard BLOCK gating — investigate clean false blocks honestly (Class B vs Class C).
- **Corpus:** `100` items (`40` real pre-fix bugs + `60` real clean functions; provenance: `{'external-oss': 100}`; oracle kinds: `{'upstream_postfix_diff': 40, 'independent_reference': 33, 'upstream_clean_reference': 27}`)

## 1. Execution & Fair Wall-Clock Accounting

- **Resolved `cx` model distribution:** `{'gpt-6-astra/medium': 74, 'gpt-6.3-astra/medium': 26}`
- **`cx` status distribution:** `{'ok': 100}`
- **`cx` wall-clock:** total `2139.8s` | median `15.27s/item` | mean `21.40s/item` | min `8.20s` | max `60.56s`
- **`B2_property_fuzzer` budget:** `22s/item` (`max(1, ceil(max(median, mean)))`)
- **`B2_property_fuzzer` actual wall-clock:** total `956.3s` | median `6.97s/item` | mean `9.56s/item` (stops early upon finding a 4-check-verified witness)

## 2. Arm Summary

| Arm | Real-Bug `BLOCK` (`N=40`) | Clean Hard FP `BLOCK` (`N=60`) | Downgraded Objections (bug / clean) |
|---|---:|---:|---:|
| `A_strong_plus_witness` | `39/40` (`39/40`) | `2/60` (`1/30`) | `1` / `16` |
| `B1_strong_no_witness` | `40/40` (`1`) | `18/60` (`3/10`) | n/a |
| `B2_property_fuzzer` | `38/40` (`19/20`) | `1/60` (`1/60`) | n/a |

## 3. Pre-Registered Gates (`G0 / K1 / K2 / K3`)

| Gate | Passed | Key Numbers |
|---|---|---|
| `G0` (Integrity) | `PASS` | `100/100` evaluated, `0` `__build_class__` artifacts, `0` `weak_oracle` checkers, `cx` status `{'ok': 100}` |
| `K1` (Clean safety) | `FAIL` | `2/60` clean hard FP (95% CP UB `> 0.05`) |
| `K2` (`A` vs `B2_property_fuzzer` on bugs) | `FAIL` | `A=39` vs `B2=38` (`both=37`, `A_only=2`, `B2_only=1`, `neither=0`, `disc=3`, exact two-sided McNemar `p=1/1` ≈ `1.000000`) |
| `K3` (`A` vs `B1` on clean FP) | `PASS` | `A=2` vs `B1=18` (`both_fp=2`, `saved_by_witness=16`, `a_only=0`, exact two-sided McNemar `p=1/32768` ≈ `0.000031`) |

## 4. Discordant Bug Sets & Clean FP Details

- **`A_only` bugs caught:** `['BG20', 'BG23']`
- **`B2_only` bugs caught:** `['BG40']`
- **`Neither` caught:** `[]`
- **`B1_strong_no_witness` clean hard FPs:** `['CL01', 'CL02', 'CL04', 'CL06', 'CL22', 'CL23', 'CL24', 'CL25', 'CL28', 'CL29', 'CL31', 'CL33', 'CL35', 'CL38', 'CL40', 'CL56', 'CL57', 'CL59']`
- **`A_strong_plus_witness` clean hard FPs:** `['CL01', 'CL04']`

## 5. Declared Caveats & Provenance

- `100%` `external-oss` corpus (zero synthetic toy plants). Q11 `RC05` and `RC10` excluded; `RBV12` (`BG12`) runs cleanly under normal builtins (`__build_class__` enabled).
- Standalone extracted snippets omit multi-file repository context.
- Clean items tagged `upstream_clean_reference` use the canonical upstream function as reference (no crash/type-only `weak_oracle` checkers anywhere).
- Zero paid API spend (`$0.00`); local `cx` CLI subscription and local deterministic fuzzer only.
