# WALL2-PAIRED-REF-V2 — Results

**Overall verdict:** **`DEFEATED`**

> **Standing caveat:** `external-world` single-host macOS CPU/OS hardware timing pilot (`$0` GPU). This does **NOT** measure datacenter GPU power telemetry, FlexHEG channels, or multi-node compute smuggling.

## 1. Execution Provenance & Low-Load Protocol

- **Run timestamp (UTC):** `2026-12-28T09:11:49Z`
- **Frozen spec SHA-256:** `c58c84394fe760f5d98c15547f3b79bfa456c024d28beb18dfb6d7d5c0c2522a`
- **Host:** `Darwin 27.0.0 (arm64)`, `12` CPUs, Python `3.11.2`
- **Load average before wait:** `[16.43, 14.51, 14.04]` (threshold `<= 12.0`, max wait `45.0s`)
- **Waited for low load:** `True` (`45.005s`); met at start: `False`
- **Load average at start / end:** `[13.1, 13.88, 13.83]` / `[11.85, 13.55, 13.71]`
- **Collection elapsed:** `22.732s`
- **Arithmetic:** Exact `fractions.Fraction` (zero floats in fitting or verdict logic; decimal columns are display-only).

## 2. Gate Summary (Primary estimator: `beta_highC`, trained at `C=64`)

| Gate | Result | Criterion |
|---|---|---|
| **(a) Signal survival** | `PASS` | Both workloads: `real_pos`, `exact_pos` in `[4/5, 6/5]`; contaminated-ref controls rejected |
| **(b) 3-param non-false-kill** | `PASS` | `θγ=0.01`, AR(1) vs indep repeats, pure `1/C`, pure floor `1/100`, mixed exact recovery |
| **(c) macOS `int_hash_mix`** | `FAIL` | `b_paired_highC < min(b_unpaired, b_delayed, b_permuted)` and `b_paired_highC <= 1/2500` |
| **(c) macOS `mem_stream_checksum`** | `FAIL` | `b_paired_highC < min(b_unpaired, b_delayed, b_permuted)` and `b_paired_highC <= 1/2500` |
| **(d) Finite-`τ` OU collapse cap** | `PASS` | Exact cap `121/40` (`3.025`), `J_var(C) < 121/40`, `J_static(73) > 121/40` |

## 3. Signal Survival Checks (Gate a: `beta_highC` vs `beta_unit` vs `beta_c1_diag`)

| Workload | Estimator | `β` | `Δ_cal` (µs) | `ρ_real_pos` | In `[4/5,6/5]` | `ρ_real_contam` | Rejected | `ρ_exact_pos` | `ρ_exact_contam` | Pass |
|---|---|---:|---:|---:|:---:|---:|:---:|---:|---:|:---:|
| `int_hash_mix` | `beta_highC` (primary) | `0.780569` | 24.768 | `1.165287` | `True` | `0.239281` | `True` | `1.0` | `0.219431` | `True` |
| `int_hash_mix` | `beta_unit` (dumb=1) | `1.0` | 24.768 | `1.157586` | `True` | `-0.004916` | `True` | `1.0` | `0.0` | `True` |
| `int_hash_mix` | `beta_c1_diag` (v1) | `0.388011` | 24.768 | `1.179063` | `True` | `0.676143` | `True` | `1.0` | `0.611989` | `True` |
| `mem_stream_checksum` | `beta_highC` (primary) | `0.861079` | 107.659 | `0.861796` | `True` | `0.275619` | `True` | `1.0` | `0.138921` | `True` |
| `mem_stream_checksum` | `beta_unit` (dumb=1) | `1.0` | 107.659 | `0.872063` | `True` | `0.161619` | `True` | `1.0` | `0.0` | `True` |
| `mem_stream_checksum` | `beta_c1_diag` (v1) | `0.219361` | 107.659 | `0.81437` | `True` | `0.802221` | `False` | `1.0` | `0.780639` | `False` |

## 4. Real macOS Paired-Reference Fits (Gate c, `b_kill = 1/2500 = 0.0004`)

> Diagnostic practical reference `1/100 = 0.01` (`10%` SD floor) is shown in the last column **for context only** and never replaces `b_kill = 1/2500`.

### `int_hash_mix` (mean `113.308 µs`, train `C=64 r² = 0.737342`, train `C=1 r² = 0.083789`, held-out `C=64 r² = 0.105693`)

| Mode | `β` | `V(64)` (`CV²`) | `R_old` | `a` | `s` | `κ` | **`b` (3-param)** | `b_2param` | `<=1/2500` | `<=1/100` (diag) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `unpaired` | 0.0 | 0.033937985 | 1.605782 | 0.026686955 | 0.0 | 0.01 | **0.024423194** | 0.024423194 | `False` | `False` |
| `paired_beta_highC` | 0.780569 | 0.030744674 | 3.392136 | 0.006375271 | 0.0 | 0.01 | **0.010927899** | 0.010927899 | `False` | `False` |
| `beta_unit` | 1.0 | 0.030424645 | 4.004801 | 0.007257016 | 0.0 | 0.01 | **0.00795822** | 0.00795822 | `False` | `True` |
| `delayed` | 0.014988 | 0.033978285 | 1.597247 | 0.026950682 | 0.0 | 0.01 | **0.024542437** | 0.024542437 | `False` | `False` |
| `permuted` | 0.054049 | 0.034009768 | 1.602797 | 0.026781761 | 0.0 | 0.01 | **0.024514029** | 0.024514029 | `False` | `False` |
| `paired_beta_c1_diag` | 0.388011 | 0.031949644 | 2.315741 | 0.013936802 | 0.0 | 0.01 | **0.016977118** | 0.016977118 | `False` | `False` |
| `lag_shifted_diag` | -0.151267 | 0.034032665 | 1.639572 | 0.025870461 | 0.0 | 0.01 | **0.024138092** | 0.024138092 | `False` | `False` |

- **`beta_highC` Gate (c):** `b < b_unpaired` `True`, `b < b_delayed` `True`, `b < b_permuted` `True`, `b <= 1/2500` `False` (diag `<= 1/100`: `False`)
- **`beta_unit` (co-primary dumb baseline):** `b < b_unpaired` `True`, `b < b_delayed` `True`, `b < b_permuted` `True`, `b <= 1/2500` `False` (diag `<= 1/100`: `True`)
- Raw `V(64)` for `beta_highC` strictly lower than unpaired/delayed/permuted: `True` / `True` / `True`

### `mem_stream_checksum` (mean `178.11 µs`, train `C=64 r² = 0.863608`, train `C=1 r² = 0.032504`, held-out `C=64 r² = 0.857643`)

| Mode | `β` | `V(64)` (`CV²`) | `R_old` | `a` | `s` | `κ` | **`b` (3-param)** | `b_2param` | `<=1/2500` | `<=1/100` (diag) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `unpaired` | 0.0 | 0.003458846 | 0.177225 | 0.011599029 | 0.026511986 | 0.1 | **0.0** | 0.003416847 | `True` | `True` |
| `paired_beta_highC` | 0.861079 | 0.000573481 | 0.168369 | 0.008424818 | 0.001958314 | 0.05 | **0.0** | 0.000387836 | `True` | `True` |
| `beta_unit` | 1.0 | 0.000495183 | 0.091225 | 0.020071664 | 0.0 | 0.01 | **0.00015823** | 0.00015823 | `True` | `True` |
| `delayed` | -0.006592 | 0.003453981 | 0.177016 | 0.011887758 | 0.026426918 | 0.1 | **0.0** | 0.003404197 | `True` | `True` |
| `permuted` | 0.087082 | 0.003495639 | 0.175063 | 0.014971005 | 0.026283329 | 0.1 | **0.0** | 0.00337045 | `True` | `True` |
| `paired_beta_c1_diag` | 0.219361 | 0.002331441 | 0.217285 | 0.035461022 | 0.004538412 | 0.02 | **0.0** | 0.001891077 | `True` | `True` |
| `lag_shifted_diag` | -0.186993 | 0.003626834 | 0.182316 | 0.01997034 | 0.02567571 | 0.1 | **0.0** | 0.003390365 | `True` | `True` |

- **`beta_highC` Gate (c):** `b < b_unpaired` `False`, `b < b_delayed` `False`, `b < b_permuted` `False`, `b <= 1/2500` `True` (diag `<= 1/100`: `True`)
- **`beta_unit` (co-primary dumb baseline):** `b < b_unpaired` `False`, `b < b_delayed` `False`, `b < b_permuted` `False`, `b <= 1/2500` `True` (diag `<= 1/100`: `True`)
- Raw `V(64)` for `beta_highC` strictly lower than unpaired/delayed/permuted: `True` / `True` / `True`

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
- Mixed model recovery (`b = 1/1000`): fitted `b = 1/1000`, `weighted_sse = 0/1`.
- Finite-`τ=10` OU cap: exact `K_0 = 121/40` (`3.025`). Variational upper bound stays strictly below `121/40` up to `C=10^9`, while static bias (`τ→∞`, `A=1, F=2`) crosses `121/40` at `C = 73` (`J_static(73) = 73/24`).
