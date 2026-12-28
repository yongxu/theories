# WALL2-PAIRED-REF-V1 — Results

**Overall verdict:** **`DEFEATED`**

> **Standing caveat:** `external-world` single-host macOS CPU/OS hardware timing pilot (`$0` GPU). This does **NOT** measure datacenter GPU power telemetry, FlexHEG channels, or multi-node compute smuggling.

## 1. Execution Provenance

- **Run timestamp (UTC):** `2026-12-28T08:30:48Z`
- **Frozen spec SHA-256:** `3c8917e3a1324f510b058735f5a9d9203ca6642547de284a4fef90cf8cc38f76`
- **Host:** `Darwin 27.0.0 (arm64)`, `12` CPUs, Python `3.11.2`
- **Load average at start:** `[23.57, 19.8, 17.45]`
- **Collection elapsed:** `31.411s`
- **Arithmetic:** Exact `fractions.Fraction` (zero floats in fitting or verdict logic; decimal columns are display-only).

## 2. Gate Summary

| Gate | Result | Criterion |
|---|---|---|
| **(a) Signal survival** | `FAIL` | Both workloads: `real_pos`, `exact_pos` in `[4/5, 6/5]`; contaminated-ref controls rejected |
| **(b) 3-param non-false-kill** | `PASS` | `θγ=0.01`, AR(1) vs indep repeats, pure `1/C`, pure floor `1/100`, mixed exact recovery |
| **(c) macOS `int_hash_mix`** | `FAIL` | `b_paired < min(b_unpaired, b_delayed, b_permuted)` and `b_paired <= 1/2500` |
| **(c) macOS `mem_stream_checksum`** | `FAIL` | `b_paired < min(b_unpaired, b_delayed, b_permuted)` and `b_paired <= 1/2500` |
| **(d) Finite-`τ` OU collapse cap** | `PASS` | Exact cap `121/40` (`3.025`), `J_var(C) < 121/40`, `J_static(73) > 121/40` |

## 3. Signal Survival Checks (Gate a)

| Workload | `Δ_cal` (µs) | `ρ_real_pos` | In `[4/5,6/5]` | `ρ_real_contam` | Rejected | `ρ_exact_pos` | `ρ_exact_contam` |
|---|---:|---:|:---:|---:|:---:|---:|---:|
| `int_hash_mix` | 32.607 | `2.528383` | `False` | `2.792464` | `True` | `1.0` | `0.818645` |
| `mem_stream_checksum` | 177.412 | `0.772466` | `False` | `0.339272` | `True` | `1.0` | `0.578886` |

## 4. Real macOS Paired-Reference Fits (Gate c, `b_kill = 1/2500 = 0.0004`)

### `int_hash_mix` (mean latency `182.277 µs`, train `r² = 0.109536`, held-out `C=64` `r² = 0.722842`)

| Mode | `β_hat` | `V(64)` (`CV²`) | `R_old=V(64)/V(4)` | `a` | `s` | `κ` | **`b` (3-param)** | `b_2param` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `unpaired` | 0.0 | 0.038858898 | 0.189275 | 0.507105593 | 0.0 | 0.01 | **0.021140094** | 0.021140094 |
| `paired` | 0.181355 | 0.028172131 | 0.175576 | 0.344995882 | 0.0 | 0.01 | **0.014593957** | 0.014593957 |
| `delayed` | -0.009725 | 0.039129848 | 0.191651 | 0.507511219 | 0.0 | 0.01 | **0.021410049** | 0.021410049 |
| `permuted` | -0.025241 | 0.038928462 | 0.190378 | 0.507338061 | 0.0 | 0.01 | **0.021248145** | 0.021248145 |
| `naive_unit_sub_diag` | 1.0 | 0.011619543 | 0.10381 | 0.104653357 | 0.188209995 | 0.25 | **0.0** | 0.004390345 |
| `lag_shifted_diag` | -0.036094 | 0.038935702 | 0.191165 | 0.497247369 | 0.0 | 0.01 | **0.021065256** | 0.021065256 |

- `b_paired < b_unpaired`: `True`, `b_paired < b_delayed`: `True`, `b_paired < b_permuted`: `True`, `b_paired <= b_kill`: `False`
- Raw `V(64)` strictly lower than unpaired/delayed/permuted: `True` / `True` / `True`

### `mem_stream_checksum` (mean latency `284.348 µs`, train `r² = 0.23742`, held-out `C=64` `r² = 0.659334`)

| Mode | `β_hat` | `V(64)` (`CV²`) | `R_old=V(64)/V(4)` | `a` | `s` | `κ` | **`b` (3-param)** | `b_2param` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `unpaired` | 0.0 | 0.047959291 | 0.284086 | 0.632287346 | 0.0 | 0.01 | **0.035157078** | 0.035157078 |
| `paired` | 0.421114 | 0.020387087 | 0.17216 | 0.500514351 | 0.0 | 0.01 | **0.010849696** | 0.010849696 |
| `delayed` | 0.002003 | 0.048129769 | 0.284338 | 0.633445953 | 0.0 | 0.01 | **0.035185777** | 0.035185777 |
| `permuted` | -0.011162 | 0.047825333 | 0.283492 | 0.6323023 | 0.0 | 0.01 | **0.035053596** | 0.035053596 |
| `naive_unit_sub_diag` | 1.0 | 0.025051002 | 0.174148 | 0.481222507 | 0.0 | 0.01 | **0.009480229** | 0.009480229 |
| `lag_shifted_diag` | -0.06332 | 0.049660001 | 0.296103 | 0.626985012 | 0.0 | 0.01 | **0.036617952** | 0.036617952 |

- `b_paired < b_unpaired`: `True`, `b_paired < b_delayed`: `True`, `b_paired < b_permuted`: `True`, `b_paired <= b_kill`: `False`
- Raw `V(64)` strictly lower than unpaired/delayed/permuted: `True` / `True` / `True`

## 5. Analytical Checks (Gates b & d)

### Shock residual `V(C) = 1/(1 + θγC)` (no false kill under 3-param model)

| `θγ` | `R_old` (exact) | False kill (`>1/2`)? | Fitted `b` | `weighted_sse` |
|---|---:|:---:|---:|---:|
| `1/1` | `1/13` | `False` | `0/1` | `0/1` |
| `1/10` | `7/37` | `False` | `0/1` | `0/1` |
| `1/20` | `2/7` | `False` | `0/1` | `0/1` |
| `1/100` | `26/41` | `True` | `0/1` | `0/1` |

### AR(1) contiguous bin averaging vs independent repeats

| `φ` | `R_AR1(64)/R_AR1(4)` | Exceeds `1/2`? |
|---|---:|:---:|
| `9/10` | `0.287112` | `False` |
| `19/20` | `0.458753` | `False` |
| `97/100` | `0.596746` | `True` |
| `99/100` | `0.826394` | `True` |

- Independent repeats: `R_indep = 1/16`, fitted `b = 0/1`.
- Pure floor control (`b = 1/100`): fitted `b = 1/100`, killed = `True`.
- Finite-`τ=10` OU cap: exact `K_0 = 121/40` (`3.025`). Variational upper bound stays strictly below `121/40` up to `C=10^9`, while static bias (`τ→∞`, `A=1, F=2`) crosses `121/40` at `C = 73` (`J_static(73) = 73/24`).
