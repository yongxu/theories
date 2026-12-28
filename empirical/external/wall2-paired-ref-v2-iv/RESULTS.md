# WALL2-PAIRED-REF-V2-IV — Results

**Study verdict:** **`HOST_LOAD_CONFOUNDED`** (status manifest: **`INCONCLUSIVE`**; unconditional Gate a/b/c verdict for `iv_two_ref`: **`DEFEATED`**)

> **Standing caveat:** `external-world` single-host macOS CPU/OS hardware timing benchmark (`$0` GPU). This does **NOT** measure datacenter GPU power telemetry, FlexHEG channels, or multi-node compute smuggling.

> **Re-homing note:** Diagnostic addendum to `stage6-final`'s `WALL2-PAIRED-REF-V2` (`empirical/external/wall2-paired-ref-v2/`, untouched on `main`). Originally frozen at `f4e744cc21` and executed once at `08e4b72caf` under host 1m load `17.87 -> 19.85` (verdict `HOST_LOAD_CONFOUNDED` / `INCONCLUSIVE`); re-homed here to avoid path collision with zero changes to empirical numbers or logic.

## 1. Execution Provenance & Host Load

- **Run timestamp (UTC):** `2026-12-28T09:39:59Z`
- **Frozen spec SHA-256:** `3801b2c9f477fa10fd5f1d8dda81025230f354749aced606a793eb047e3a29da`
- **Host:** `Darwin 27.0.0 (arm64)`, `12` CPUs, Python `3.11.2`
- **Load average (1m/5m/15m) start → end:** `17.87/15.19/15.41` → `18.9/16.26/15.79`
- **Max 1m load during run:** `19.85` (quiet threshold: `<= 12.0`, confounded: `True`, strictly quiet `<= 2.0`: `False`)
- **Collection elapsed:** `88.472s`
- **Kill threshold:** `B_KILL = 1/2500 = 0.0004` (unchanged from V1); fit depths: `C ∈ {4, 8, 16, 32, 64, 128}` (`C = 1, 2` reported below for continuity).
- **Arithmetic:** Exact `fractions.Fraction` (zero floats in fitting, estimators, or verdict logic; decimals are display-only).

| Load Sample Stage | UTC | 1m | 5m | 15m |
|---|---|---:|---:|---:|
| `start` | `2026-12-28T09:38:08Z` | 17.87 | 15.19 | 15.41 |
| `after_train` | `2026-12-28T09:38:08Z` | 17.87 | 15.19 | 15.41 |
| `heldout_block_16` | `2026-12-28T09:38:14Z` | 19.09 | 15.49 | 15.51 |
| `heldout_block_32` | `2026-12-28T09:38:18Z` | 18.36 | 15.39 | 15.48 |
| `heldout_block_48` | `2026-12-28T09:38:24Z` | 17.45 | 15.25 | 15.43 |
| `heldout_block_64` | `2026-12-28T09:38:28Z` | 17.09 | 15.22 | 15.41 |
| `heldout_block_80` | `2026-12-28T09:38:33Z` | 17.0 | 15.23 | 15.42 |
| `heldout_block_96` | `2026-12-28T09:38:38Z` | 16.44 | 15.14 | 15.39 |
| `heldout_block_112` | `2026-12-28T09:38:43Z` | 16.57 | 15.19 | 15.4 |
| `after_heldout` | `2026-12-28T09:38:51Z` | 16.22 | 15.15 | 15.38 |
| `after_delayed` | `2026-12-28T09:39:32Z` | 19.85 | 16.4 | 15.84 |
| `end` | `2026-12-28T09:39:37Z` | 18.9 | 16.26 | 15.79 |

## 2. Estimator Comparison at `C = 4..128` vs `B_KILL = 1/2500 (0.0004)`

### `int_hash_mix` (mean `143.24 µs`, train `r²(y,R₁)=0.452038`, `C=64 r²(y,R₁)=0.326165`, `C=64 r²(R₁,R₂)=0.288021`, `C=128 r²(R₁,R₂)=0.566122`)

| Estimator | `b_paired` | `b_unpaired` | `b_delayed` | `b_permuted` | `b_2param` | `b_mad_diag` | `V(128)` | `β_128` | Gate (c) | Gate (a) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `iv_two_ref` | **0.015526567** | 0.0 | 0.0 | 0.042885264 | 0.015526567 | 0.009688111 | 0.08600777 | 0.71357 | `FAIL` | `FAIL` |
| `shrunk_per_depth` | **0.0** | 0.0 | 0.0 | 0.0 | 0.089407477 | 0.0 | 0.074988447 | 0.478928 | `FAIL` | `FAIL` |
| `unit_sub` | **0.010590235** | 0.0 | 0.0 | 0.099364239 | 0.112885658 | 0.000309092 | 0.105833296 | 1.0 | `FAIL` | `PASS` |
| `ratio_baseline` | **0.016956032** | 0.0 | 0.063487777 | 0.073658556 | 0.016956032 | 0.0 | 0.021754551 | ratio(y/R1) | `FAIL` | `FAIL` |
| `c1_ols_v1` | **0.0** | 0.0 | 0.000567512 | 0.01133382 | 0.057739387 | 0.003781685 | 0.048928123 | 0.337217 | `FAIL` | `FAIL` |

### `mem_stream_checksum` (mean `247.305 µs`, train `r²(y,R₁)=0.012869`, `C=64 r²(y,R₁)=0.565429`, `C=64 r²(R₁,R₂)=0.56631`, `C=128 r²(R₁,R₂)=0.762308`)

| Estimator | `b_paired` | `b_unpaired` | `b_delayed` | `b_permuted` | `b_2param` | `b_mad_diag` | `V(128)` | `β_128` | Gate (c) | Gate (a) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `iv_two_ref` | **0.202980231** | 0.244287557 | 0.295086622 | 0.22867271 | 0.202980231 | 0.00160258 | 0.214965653 | 1.269824 | `FAIL` | `PASS` |
| `shrunk_per_depth` | **0.059254331** | 0.244287557 | 0.307611389 | 0.062809508 | 0.21788193 | 0.000458637 | 0.171135647 | 1.031015 | `FAIL` | `PASS` |
| `unit_sub` | **0.070426478** | 0.244287557 | 0.964682321 | 0.333301977 | 0.144932825 | 0.000118609 | 0.142904306 | 1.0 | `FAIL` | `PASS` |
| `ratio_baseline` | **0.037700743** | 0.244287557 | 0.232540259 | 0.370629816 | 0.037700743 | 0.000270054 | 0.050083543 | ratio(y/R1) | `FAIL` | `PASS` |
| `c1_ols_v1` | **0.200716143** | 0.244287557 | 0.15692574 | 0.26140825 | 0.375747863 | 0.005148999 | 0.309697896 | 0.048927 | `FAIL` | `FAIL` |

### Per-Estimator Unconditional Gate Summary

| Estimator | Gate (a) | Gate (b) | Gate (c) `int_hash_mix` | Gate (c) `mem_stream_checksum` | Unconditional Verdict |
|---|:---:|:---:|:---:|:---:|:---:|
| `iv_two_ref` | `FAIL` | `PASS` | `FAIL` | `FAIL` | **`DEFEATED`** |
| `shrunk_per_depth` | `FAIL` | `PASS` | `FAIL` | `FAIL` | **`DEFEATED`** |
| `unit_sub` | `PASS` | `PASS` | `FAIL` | `FAIL` | **`DEFEATED`** |
| `ratio_baseline` | `FAIL` | `PASS` | `FAIL` | `FAIL` | **`DEFEATED`** |
| `c1_ols_v1` | `FAIL` | `PASS` | `FAIL` | `FAIL` | **`DEFEATED`** |

## 3. Signal Survival Details (Gate a, band `[0.8, 1.2]`)

### `int_hash_mix` (`Δ_cal` mean `38.855 µs`, median `42.85 µs`, `Δ_ns` exact `35809`)

| Estimator | `β_used` | `ρ_real_pos` | `ρ_real_contam` | `ρ_real_pos (med)` | `ρ_real_contam (med)` | `ρ_exact_pos` | `ρ_exact_contam` | Pass |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|
| `iv_two_ref` | `0.27711` | `1.284446` | `3.145144` | `1.002362` | `0.572995` | `1.0` | `0.72289` | `FAIL` |
| `shrunk_per_depth` | `0.163789` | `1.299197` | `3.249144` | `1.043694` | `0.677977` | `1.0` | `0.836211` | `FAIL` |
| `unit_sub` | `1.0` | `1.190347` | `2.481713` | `0.855333` | `-0.013767` | `1.0` | `0.0` | `PASS` |
| `ratio_baseline` | `ratio(y/R1)` | `1.098128` | `0.92107` | `0.887805` | `-0.015379` | `1.028618` | `-0.014238` | `FAIL` |
| `c1_ols_v1` | `0.337217` | `1.276622` | `3.089981` | `1.015062` | `0.537812` | `1.0` | `0.662783` | `FAIL` |

### `mem_stream_checksum` (`Δ_cal` mean `110.733 µs`, median `115.71 µs`, `Δ_ns` exact `61826`)

| Estimator | `β_used` | `ρ_real_pos` | `ρ_real_contam` | `ρ_real_pos (med)` | `ρ_real_contam (med)` | `ρ_exact_pos` | `ρ_exact_contam` | Pass |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|
| `iv_two_ref` | `0.776636` | `1.155831` | `0.169322` | `1.022416` | `0.199303` | `1.0` | `0.223364` | `PASS` |
| `shrunk_per_depth` | `0.332861` | `1.172935` | `0.741497` | `1.109336` | `0.642991` | `1.0` | `0.667139` | `PASS` |
| `unit_sub` | `1.0` | `1.147222` | `-0.11867` | `0.975525` | `-0.032972` | `1.0` | `0.0` | `PASS` |
| `ratio_baseline` | `ratio(y/R1)` | `1.142249` | `-0.05101` | `1.10489` | `-0.029099` | `1.141561` | `-0.025451` | `PASS` |
| `c1_ols_v1` | `0.048927` | `1.183879` | `1.107585` | `1.093568` | `0.894251` | `1.0` | `0.951073` | `FAIL` |

## 4. Continuity Table: Full `V_norm(C)` Across `C = 1..128` (Paired Mode)

### `int_hash_mix`

| Series | C=1 | C=2 | C=4 | C=8 | C=16 | C=32 | C=64 | C=128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `unpaired` | 0.59222817 | 1.377559972 | 5.671224613 | 0.16488686 | 0.395263362 | 0.364981146 | 0.225939517 | 0.09498156 |
| `iv_two_ref` | 64.743200556 | 1.20989061 | 4.807829547 | 1.261822801 | 4.92508084 | 0.173456094 | 0.17765446 | 0.08600777 |
| `shrunk_per_depth` | 13.575303766 | 4.829652631 | 4.188522283 | 0.163455723 | 3.87389301 | 0.223645686 | 0.161162266 | 0.074988447 |
| `unit_sub` | 76.625002972 | 17.79187101 | 4.354430398 | 0.230587326 | 2.220294021 | 0.184734851 | 0.154024069 | 0.105833296 |
| `ratio_baseline` | 0.576561771 | 0.237989557 | 0.405264782 | 0.068896422 | 0.071358384 | 0.025105175 | 0.062731713 | 0.021754551 |
| `c1_ols_v1` | 9.235039744 | 2.185441176 | 5.158271664 | 0.126167948 | 0.409838083 | 0.180605823 | 0.179703701 | 0.048928123 |

### `mem_stream_checksum`

| Series | C=1 | C=2 | C=4 | C=8 | C=16 | C=32 | C=64 | C=128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `unpaired` | 201.356776962 | 3.374659235 | 0.473749443 | 1.48711732 | 0.646057501 | 0.344097235 | 0.533907225 | 0.326734396 |
| `iv_two_ref` | 33.112077231 | 2.894496772 | 0.230904764 | 0.149056224 | 76.27556846 | 0.291661031 | 1.463904187 | 0.214965653 |
| `shrunk_per_depth` | 78.353198211 | 7.111617308 | 0.26700725 | 0.538165229 | 1.756539482 | 0.230531689 | 0.905614661 | 0.171135647 |
| `unit_sub` | 61.732744686 | 2.312066886 | 1.698735596 | 0.348200741 | 1.199456692 | 0.229003501 | 0.267481458 | 0.142904306 |
| `ratio_baseline` | 0.183900673 | 1.31539198 | 0.177690902 | 0.062877494 | 0.317501147 | 0.111550981 | 0.034000865 | 0.050083543 |
| `c1_ols_v1` | 192.499835048 | 3.232219666 | 0.395019937 | 1.409092131 | 0.598904201 | 0.330945163 | 0.495544833 | 0.309697896 |

## 5. Analytical Checks (Gate b)

- Overall Gate (b): `PASS`
- EIV algebraic consistency: `iv_beta = 1/1`, `ols_beta_attenuated = 1/2`
- Pure `1/C`: `True`, Pure floor `1/100`: `True`, Mixed model: `True`
- Finite-`τ=10` OU cap: `121/40` (`3.025`), ok = `True`
