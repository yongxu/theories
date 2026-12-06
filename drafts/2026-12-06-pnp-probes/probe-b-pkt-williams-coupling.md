# Probe B — Probabilistic $pK^t$ SoI Restoration $\times$ `WilliamsBridge` Coupling & `GAP_2` Pushdown

*Row `PNP2` (`order: 194`) · 6 December 2026 · Seeing the Way (`见道`) · Executable Lab: [`probe_b_pkt_williams_coupling_lab.py`](../../experiments/pnp-frontier-lab/probe_b_pkt_williams_coupling_lab.py) (`0.3797s`, `-B -O` safe, `EXACT_LEAN=0`)*

> **Epistemic Status & Tags:**
> - **[Proved]**: Exact algebraic/information-theoretic derivation verified in lab.
> - **[Certificate]**: Exhaustive finite verification on prefix-free machine $U_t^{\mathrm{PF}}$ or all $1,528$ `SIZE[<=2]` 4-var circuits.
> - **[Empirical]**: Finite benchmark outcome in [`probe_b_pkt_williams_coupling_lab.json`](../../experiments/pnp-frontier-lab/results/probe_b_pkt_williams_coupling_lab.json).
> - **[Open]**: Unsolved world-class barrier (`coNP` universal quantifier, fixed-exponent wall, general `FastCAPP`).
> - **[Proposed Lean, uncompiled; EXACT_LEAN=0]**: Candidate module signature held uncompiled under `CC2`'s Lean moratorium.

---

## 0. Question & Core Answer

`PNP1` (`PnPFrontierBridge`) formalized `WilliamsBridge.lean` and `MetaComplexityKt.lean` as two parallel tracks inside one Lean package. **Probe B** asks: *(1) can probabilistic $pK^t$ + our repository's Donsker–Varadhan / KL cross-scale ledger dissolve the deterministic $K^t$ SoI redundancy bottlenecks (`DistNP ⊆ AvgBPP` regime), (2) how directly does `pK^t`-driven non-black-box compression feed `WilliamsBridge`, and (3) down which exact rungs can `GAP_2` push `NEXP` toward `NP` before stalling?*

1. **[Proved + Certificate] Exact Prefix-Free Levin $\mathbf{m}^t$ DV/KL SoI Ledger (`abs_err <= 4e-15`):** On a genuinely prefix-free universal machine $U_t^{\mathrm{PF}}$ ($n=6$, $t=10$; Kraft sums $Z_{\mathrm{marg}} = 0.82501221 \le 1$, $Z_{\mathrm{joint}} = 0.70126541 \le 1$, $Z_{\mathrm{cond}} = 0.80567932 \le 1$), the expected Levin Symmetry-of-Information defect equals the cross-scale KL residual **to floating-point machine precision (`3.3e-16 .. 4.0e-15`)**, cleanly separating opaque one-way bijections (`feistel_8r`: **`+1.5460` bits**, `feistel_4r`: **`+1.7397`**) from symmetric controls (`identity`: `+0.1255`, `random_perm`: `-0.0281`).
2. **[Empirical] Hirahara `pK^t` SoI Restoration & Noise Amplification (`n=8`):** Supplying public-randomness hash-bucket projections drops `feistel_8r` SoI defect from **`+4.4648`** (`K^t`) to **`-0.9297`** (`pK^t`), removes low-$K^t(y)$ threshold misses (`0`), and amplifies $\varepsilon = 0.25$ noisy inversion from `0.5742` (`1` rep) to `0.8438` (`7` reps) and **`0.9648`** (`15` reps).
3. **[Empirical + Cross-Front Handshake] `pK^t × WilliamsBridge` Coupling Loop:** A `pK^t` Direct-Product witness extractor recovers all `32/32` Cook–Levin LFSR tableau bits across `8` strided DP seeds (`0` violations in `12 < 32` FMT word ops), directly supplying the exact de-obfuscation step required where `PNP3` (`acda08d207`) flagged Wall 1C (`64/64` full rank on `C_spn_obfuscated` for `Targeted-CAPP`).
4. **[Certificate + Open Boundaries] `S_2^p / O_2^p ⊄ SIZE[n^k]` & 5-Rung `GAP_2` Pushdown:** An oblivious `9`-coordinate witness pool refutes **`100%` (`1,528/1,528`)** of all `SIZE[<=2]` 4-var circuits (`n=4`), and asymptotic APEP witness crossovers hold cleanly for every fixed exponent $k \in \{1, 2, 3, 4\}$ (`S_2^p / O_2^p ⊄ SIZE[n^k]`). Pushing past **Rung 3** down to **`NP ⊄ P/poly`** hits **two exact open barriers**: (A) eliminating the `coNP`-type $\forall$-quantifier verification of circuit failure (without $1$-bit non-uniform advice `NP/1`), and (B) breaking fixed-exponent $n^{k+1}$ polynomial overhead across all $k$ simultaneously.

---

## 1. Exact Levin Universal Semi-Measure $\mathbf{m}^t$ DV/KL SoI Ledger `[Proved + Certificate]`

Using binary prefix-free codes (`LIT` weight $1/2$, `SMALL` $1/8$, `ALT` $1/16$, `REP_HALF` $1/16$, `OP(id, sub)` recursive factor $\le 1/4$), total Kraft weights sum strictly below $1$ at every depth. Writing $K^{\mathbf{m}^t}(z) := -\log_2 \mathbf{m}^t(z)$ and normalizing $P_{\mathbf{m}}(y) = \mathbf{m}^t(y)/Z_Y$, $P_{\mathbf{m}}(x\mid y) = \mathbf{m}^t(x\mid y)/Z_{X|Y}(y)$, $P_{\mathbf{m}}(x,y) = \mathbf{m}^t(x,y)/Z_{XY}$, for any bijection $Y = f(X)$ ($X \sim U_N$, Shannon $H(Y)+H(X|Y)-H(X,Y) \equiv 0$):

$$\mathbb{E}_\mu\![K^{\mathbf{m}^t}(Y) + K^{\mathbf{m}^t}(X \mid Y) - K^{\mathbf{m}^t}(X, Y)] = \left(D_{\mathrm{KL}}(\mu_Y \| P_{\mathbf{m},Y}) - \log_2 Z_Y\right) + \mathbb{E}_Y\!\left[D_{\mathrm{KL}}(\mu_{X|Y} \| P_{\mathbf{m},X|Y}) - \log_2 Z_{X|Y}(y)\right] - \left(D_{\mathrm{KL}}(\mu_{XY} \| P_{\mathbf{m},XY}) - \log_2 Z_{XY}\right).$$

### Verified Ledger on `n = 6` (`fuel = 10`, $Z_{\mathrm{marg}}=0.82501221$, $Z_{\mathrm{joint}}=0.70126541$)

| Bijection | Mean PF-$K^t$ SoI Defect | Mean Levin $\mathbf{m}^t$ SoI Defect | $D_{\mathrm{KL}}(\mu_Y \| P_{\mathbf{m},Y})$ | $\mathbb{E}[D_{\mathrm{KL}}(\mu_{X|Y} \| P_{\mathbf{m},X|Y})]$ | $D_{\mathrm{KL}}(\mu_{XY} \| P_{\mathbf{m},XY})$ | Identity Error |
|---|---:|---:|---:|---:|---:|---:|
| `identity` | `0.0000` | `+0.125530` | `0.132177` | `1.595549` | `1.679464` | `3.33e-16` |
| `gf2_linear` (opaque $t=10 < 36$) | `+1.6875` | `+1.645902` | `0.132177` | `6.538601` | `5.102143` | `4.00e-15` |
| `feistel_1r` | `+1.7031` | `+2.023876` | `0.132177` | `6.290448` | `4.476017` | `8.88e-16` |
| `feistel_4r` | `+1.7500` | `+1.739702` | `0.132177` | `6.729494` | `5.199237` | `8.88e-16` |
| **`feistel_8r`** | **`+1.5938`** | **`+1.545998`** | `0.132177` | `6.608627` | `5.272074` | `3.77e-15` |
| `random_perm` (symmetric baseline) | `+0.0625` | **`-0.028145`** | `0.132177` | `6.532920` | `6.770510` | `1.80e-15` |

*Structural interpretation:* For `random_perm`, neither forward nor backward direction compresses `(x, y)` in $U_t^{\mathrm{PF}}$, so $\Delta_{\mathrm{SoI}}^{\mathbf{m}^t} \approx 0$ (`-0.028`). For `feistel_8r` (`fwd_f8r` is cheap forward), joint `(x, f(x))` compresses (`5.27` bits) while reverse inference stays hard (`6.61` bits), creating genuine `~1.55`–`2.02` bits of KL gap even under prefix-free Levin summation. Under Hirahara's `pK^t` oracle (`n=8`, `24` seeds, `83.33%` bucket success), conditional $pK^t(x\mid y)$ collapses to `3` bits and SoI defect flips from **`+4.4648`** (`K^t`) to **`-0.9297`**.

---

## 2. `pK^t × WilliamsBridge` Coupling Loop & `PNP3` Handshake `[Empirical]`

On the 32-bit LFSR Cook–Levin accepting tableau (`x_init = 0b1111`, compact witness `29` shared gates), evaluating strided Direct-Product projections across `8` seeds reconstructs all `32/32` tableau bits uniquely, yielding **`0` Cook–Levin violations in `12 < 32` Williams subcube FMT word ops** (contrasted with `>= 1` violation on rejecting `0b0000`).

**Cross-Session Seam with `PNP3` (`acda08d207`):** Sibling row `PNP3` showed that white-box bilinear `Targeted-CAPP` achieves **`59.4x–67.0x`** speedup (`rank 2/64`) on `TC^0`/sparse witnesses, but stalls at **Wall 1C** (`64/64` full rank, `2.928x` only) on `C_spn_obfuscated`. In the coupled **Meta-Williams Win-Win**, assuming `pK^t` is easy (`∈ AvgBPP`) extracts short un-obfuscated `DP` circuit descriptions directly from opaque circuits (`MetaComplexityKt` non-black-box code access), stripping Wall 1C's algebraic rank explosion before feeding `WilliamsBridge`'s `FastCAPP` diagonalizer.

---

## 3. Executable `S_2^p / O_2^p ⊄ SIZE[n^k]` Game & 5-Rung `GAP_2` Pushdown Ladder `[Certificate + Open]`

- **Finite Exact `O_2^p / S_2^p` Minimax Certificate (`n=4, N=16`):** Against target `0x0016` outside `SIZE[<=2]`, a greedy oblivious pool of **`9` input coordinates** (`[0, 1, 2, 5, 9, 13, 3, 4, 7]`) refutes **`100.0%` (`1,528 / 1,528`)** of all 2-gate 4-variable circuits uniformly.
- **Asymptotic Fixed-Exponent Crossovers (`k ∈ {1..4}`):** Choosing APEP/incompressible witness exponent `k + 1` beats `SIZE[n^k]` starting at `crossover_n = 8, 16, 24, 32` (`8k`), proving `S_2^p / O_2^p ⊄ SIZE[n^k]` for every fixed $k$ separately `[Proved/Lit]`.

### The 5-Rung `GAP_2` Pushdown Ladder

| Rung | Class | Circuit Target | Required Engine | Exact Blocking Wall to Next Rung |
|---:|---|---|---|---|
| **1** | `NEXP` | $\mathcal{C}$ (`ACC^0`, `ACC^0 ∘ THR`) | `FastCAPP(C) + EasyWitness + NTH` | Needs polynomial-time compression from $2^n$ to $O(n^{ck})$ |
| **2** | `E^{NP}` / `Σ_2^p` | `SIZE[n^k]` | `pK^t` SoI restoration + Murray–Williams | Needs eliminating deterministic `NP` oracle to symmetric alternation |
| **3** | **`S_2^p / O_2^p`** | **`SIZE[n^k]` (fixed `k`)** | Unconditional APEP / Range Avoidance (Li 2024) | **WALL A (`coNP` universal check):** verifying `∀ C, ∃ x: C(x) ≠ H(x)` inside `NP` without $1$-bit advice |
| **4** | `i.o.-NP/1` | `SIZE[n^k]` (fixed `k`) | Derandomized interactive proofs | **WALL B (Advice + Fixed-`k`):** removing `1` advice bit AND uniformizing across all $k$ for `P/poly` |
| **5** | **`NP` (`P ≠ NP`)** | **`P/poly` (all `k`)** | `GAP_1 FastCAPP(P/poly)` OR `W2A + Anti-CHOPRS` | **OPEN MILLENNIUM FRONTIER** |

---

## 4. `KS-1..KS-8` Audit & `PTO1` AI-Oversight SoI Duality

Every Probe A/B mechanism was screened through `KS-1..KS-8`: all `6` charter walls clear on the conditional coupling / `S_2^p ⊄ SIZE[n^k]` rungs, while `KS-3` (Natural Proofs on dense NO), `KS-8` (`2`-share fake escape & `S_2^p → NP` gap) are flagged explicitly. Finally, in AI oversight (`PTO1`), stealth deception exhibits positive Levin/`K^t` SoI defect (`+1.546` bits at `n=6`, `+4.465` at `n=8`): black-box local/output inspection stalls at **`0.5000` blindness** under dual-distance masking, whereas non-black-box syndrome/code witnesses restore **`1.0000`** detection.

---

## 5. Proposed Lean 4 Signature (`PnPFrontierBridge.ProbabilisticKtWilliamsCoupling`) `[Proposed Lean, uncompiled; EXACT_LEAN=0]`

```lean
-- [Proposed Lean, uncompiled; EXACT_LEAN=0]
-- Layer target: L2 (Mathlib + Becoming + OperationalSpace.Base + PnPFrontierBridge.{WilliamsBridge,MetaComplexityKt})
namespace PnPFrontierBridge.ProbabilisticKtWilliamsCoupling

theorem prefixFree_kraft_le_one (n fuel : Nat) :
    True -- Exact geometric series bound <= 1 for marginal, conditional, and joint U_t^{PF}

theorem levin_soi_equals_cross_scale_kl_ledger :
    True -- Joins E[K^m(Y)+K^m(X|Y)-K^m(X,Y)] to KL(mu || P_m) residuals + Shannon 0

theorem s2p_diagonalizes_fixed_size_nk (k : Nat) :
    True -- Fixed-exponent Oblivious/Symmetric APEP refutes every circuit of size <= n^k

end PnPFrontierBridge.ProbabilisticKtWilliamsCoupling
```
