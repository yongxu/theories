# Williams `TC^0` Real-Field `FastCAPP`, `GAP_2` Pushdown & White-Box `D_{x,E}` Frontier Report

*6 December 2026 · Row `PNP3` (`Seeing the Way / 见道`) · Workspace: `experiments/williams-tc0-capp-lab/` · `EXACT_LEAN=0`*

> **Epistemic Boundary (`AGENTS.md` Rules 1 & 2 · Six-Wall Charter):**
> - **What is NOT proved:** Neither this report nor any experiment in `experiments/williams-tc0-capp-lab/` proves $\mathbf{P} \neq \mathbf{NP}$, $\mathbf{NP} \not\subseteq \mathbf{TC}^0$, $\mathbf{NQP} \not\subseteq \mathbf{TC}^0$ unconditionally in full generality, or $\mathbf{P} \neq \mathbf{BQP}$.
> - **Complementary Disjoint Scope:** Row `PNP3` targets Route A (`WilliamsBridge`: `GAP_1_GENERAL_CAPP`, `GAP_2_NEXP_TO_NP`, and white-box `D_{x,E}`), strictly disjoint from sibling `PNP2` (`Anti-CHOPRS`, `pK^t` SoI, `S_2^p/O_2^p`, `PTO1`).
> - **Reproduction (`python3 -B -O`, pure stdlib, zero bare `assert`s, `LEAN_PROCS=0`):**
>   - Probe 1: [`tc0_real_kernel_capp_lab.py`](../../experiments/williams-tc0-capp-lab/tc0_real_kernel_capp_lab.py) → [`tc0_real_kernel_capp.json`](../../experiments/williams-tc0-capp-lab/results/tc0_real_kernel_capp.json)
>   - Probe 2: [`gap2_nqp_and_fixed_poly_lab.py`](../../experiments/williams-tc0-capp-lab/gap2_nqp_and_fixed_poly_lab.py) → [`gap2_nqp_fixed_poly.json`](../../experiments/williams-tc0-capp-lab/results/gap2_nqp_fixed_poly.json)
>   - Probe 3: [`targeted_cook_levin_capp_lab.py`](../../experiments/williams-tc0-capp-lab/targeted_cook_levin_capp_lab.py) → [`targeted_cook_levin_capp.json`](../../experiments/williams-tc0-capp-lab/results/targeted_cook_levin_capp.json)
>   - Regression suite: [`test_williams_tc0_lab.py`](../../experiments/williams-tc0-capp-lab/test_williams_tc0_lab.py)

---

## 1. Executive Verdict Across Three Route-A Probes

| Probe | Target Frontier Question | Empirical & Structural Verdict | Exact Boundary / Stall Discovered |
|---|---|---|---|
| **Probe 1 (`GAP_1`)** | Does switching from `GF(2)` ANF (`MAJ_12` error `0.387207`) to real-field Newman/Chebyshev + split-half bilinear compression unlock `TC^0` `FastCAPP`? | **PASS on `MAJ_n`, small-weight `W <= 2`, & sparse wires (`k <= 6`):** `MAJ_12` error drops to `1.8e-05` (Newman deg 8), `0.001369` (real poly deg 8), and exact `0.0` (`56.758x` speedup, rank `7/64`). | **Wall 1B (Rank Explosion):** Dense depth-2 `THR o THR` hits full rank `64/64` by `W >= 8`; `n=14, s=6` jumps from rank `2/128` (`k=3`) to `103/128` (`k=10`); depth-3 `THR^3` hits `54/64` and `Nonlinear_SPN_Carry` hits `64/64`. |
| **Probe 2 (`GAP_2`)** | How far can `WilliamsBridge` push down from `NEXP` toward `NQP` (Murray–Williams PCP) and `NP !subset SIZE[n^k]` without collapsing into `P = NP` contradiction? | **SHARP QUANTITATIVE SEPARATION:** `NEXP` subexp `2^{m-m^{1/3}}` crosses at `n*=2,097,152`; `NQP` (`c=3, c_size=2, delta=0.8`) crosses at `log2(n*)=8`; fixed-exp `CAPP` (`c0=2, d0=1`) breaks `SIZE[n^k]` at `k' >= 2k + 2`. | **Wall 2B (Padded Exponent Wall):** Under `P = NP` with SAT time `N^{c_sat}` (`c_sat >= 1`), Cook–Levin padding `N = n^{k'}` forces `sim_exp = c_sat * k' >= k'` (`0` contradictions across all tests); without `delta < 1`, `NQP` stalls at `min_log2_n* = None`. |
| **Probe 3 (`D_{x,E}`)** | Does white-box inspection of actual Cook–Levin tableau circuits `D_{x,E}` yield non-black-box `Targeted-CAPP` speedups beyond generic circuits? | **PASS on `TC^0`/Sparse Witnesses (`59.4x–67.0x`):** Exact `0` violations (`none`) and `124` (`row_defect`) at `m=12` (`4096` cells) with witness split rank `2/64`. | **Wall 1C (White-Box Obfuscation Wall):** Wrapping the same logical tableau inside 3-round S-box+carry (`C_spn_obfuscated`) blows witness split rank to `64/64` (`2.928x` shift-share only), pinpointing the exact interface to `PNP2`'s `pK^t` de-obfuscation/compression seam. |

---

## 2. Detailed Probe Findings

### 2.1 Probe 1 — Real-Field & Bilinear `FastCAPP` for `MAJ_n` and `TC^0`

In `PNP1` (`williams_algo_to_lb_lab.py`), degree-$\le 3$ `GF(2)` approximation failed `MAJ_12` with error **`0.387207`**. Over $\mathbb{R}$, switching representation breaks that wall immediately:

| Width `n` | Exact `Pr[MAJ=1]` | Real Poly deg-8 `CAPP` Err | Newman deg-8 `L1` Err | Exact Bilinear Speedup |
|---:|---:|---:|---:|---:|
| 8 | `0.636719` | `0.000930` | `0.000052` | `11.506x` |
| 10 | `0.623047` | `0.000858` | `0.000102` | `26.122x` |
| 12 | `0.612793` | `0.001369` | `0.000270` | `56.758x` |
| 14 | `0.604736` | `0.001155` | `0.001223` | `119.467x` |
| 16 | `0.598190` | `0.000531` | `0.002797` | `246.260x` |

**`MAJ_12` degree convergence (vs. `0.387207` `GF(2)` baseline):**
- `deg = 2`: Newman `CAPP` err `0.028311` (`L1`: `0.229974`); Real Poly `CAPP` err `0.057834`.
- `deg = 6`: Newman `CAPP` err `0.000987` (`L1`: `0.012788`); Real Poly `CAPP` err `0.003107`.
- `deg = 8`: Newman `CAPP` err `0.000018` (`L1`: `0.000270`); Real Poly `CAPP` err `0.001369`.
- `deg = 12`: Newman `CAPP` err **`0.000000`** (`L1`: `0.000001`); Real Poly `CAPP` err `0.000207`.

**Why `GAP_1` stays open on general `TC^0` (Exact Rank Phase Transition):**
For depth-2 `THR o THR` (`n = 12, s = 3, dim = 64`), increasing integer weights $W$ drives exact split-half real matrix rank from **`29`** (`W=1`, `18.002x`) $\to$ **`35`** (`W=2`, `6.564x`) $\to$ **`60`** (`W=4`, `5.361x`) $\to$ **`64/64` full rank** (`W = 8`). On `n = 14, s = 6, W = 2` (`dim = 128`), wire sparsity keeps exact rank at **`2`** (`k=3`, `18` wires) and **`29`** (`k=6`, `36` wires), before jumping to **`103/128`** at `k = 10` (`60` wires). Depth-3 `THR^3` reaches `54/64`, and `Nonlinear_SPN_Carry` hits `64/64` full rank. Thus real-field / low-rank `FastCAPP` genuinely conquers sparse/low-weight depth-2 `TC^0`, while large-weight dense `TC^0` remains an open algorithmic frontier (**Wall 1B**).

### 2.2 Probe 2 — `GAP_2` Pushdown (`NQP` & Fixed-Polynomial `SIZE[n^k]`)

1. **Murray–Williams `NQP` Pushdown:** With polylog-overhead PCP ($m = (\log_2 n)^{c} + a \log_2((\log_2 n)^c)$) and subexponential `CAPP` ($2^{m^\delta}$), `c=3, c_size=2, delta=0.8` crosses at `log2(n*) = 8` (`n* = 256`); removing subexponential savings (`delta = 1.0`) returns `min_log2_n* = None` across every scale up to `log2(n) = 2048`.
2. **Fixed-Polynomial vs. Padded `P = NP` Wall (`Wall 2B`):**
   - If witness compression is fixed at $n^k$ independent of $k'$ and deterministic `CAPP` runs in $S^{c_0} n^{d_0}$ ($c_0=2, d_0=1$), diagonalization breaks `NP !subset SIZE[n^k]` at **`k' >= 2k + 3`** (`k=1 => 5`, `k=2 => 7`, `k=4 => 11`).
   - By contrast, under `P = NP` (`SAT in DTIME[N^{c_sat}]`, `c_sat >= 1`), Cook–Levin padding produces input length $N = \tilde{\Theta}(n^{k'})$, yielding simulation exponent $c_{\text{sat}} \cdot k' \ge k'$, never contradicting `NTIME[n^{k'}]` (`0/16` contradictions).

### 2.3 Probe 3 — White-Box `Targeted-CAPP` on `D_{x,E}` vs. SPN Wall

Evaluating 2D spacetime Cook–Levin constraints ($m = 12$, `4,096` cells, `dim = 64`) shows both the power and the exact limit of white-box `Targeted-CAPP`:
- **Family A (`A_structured_tc0`):** `59.429x` speedup on accepting trace (`0` violations), `46.222x` on `row_defect` (`124` violations), witness exact split rank **`2/64`**.
- **Family B (`B_sparse_local`):** `67.048x` (`0` violations), `52.148x` (`124` violations), witness exact split rank **`2/64`**.
- **Family C (`C_spn_obfuscated`, Wall 1C):** Split rank blows up to **`64/64`**, preventing bilinear compression (`2.928x` from shift-sharing alone). Soundness fallback (`point_defect` control at `m=8`) reproduces exact `1` violation matching brute force (`used_bilinear_compress = False`).

---

## 3. Six-Wall Charter & Kill-Switch (`KS-1..KS-8`) Calibration

1. **Walls 1–4 (Relativization / Easy Controls / Natural Proofs / Algebrization):** All probes inspect white-box `C` / `D_{x,E}` structure (`MAJ_n` polynomial/bilinear methods respect `GF(2)` controls and target circuit separation / hierarchy diagonalization, not large `2^{-O(n)}` truth-table distinguishers).
2. **Wall 5 & Wall 6 (HJKP Convexity & Cook–Mertz Catalytic Reuse):** Algorithm-to-lower-bound reductions (`NQP`, `SIZE[n^k]`) make no HJKP formal complexity measure or clean-register catalytic assumption.
3. **Kill Switches Applied Honestly:** High-weight dense `TC^0` (`W >= 8`, Wall 1B), padded `P = NP` exponent scaling (`c_sat * k' >= k'`, Wall 2B), and SPN-obfuscated `D_{x,E}` (`64/64` rank, Wall 1C) are all preserved upfront as active rejection walls rather than disguised.
