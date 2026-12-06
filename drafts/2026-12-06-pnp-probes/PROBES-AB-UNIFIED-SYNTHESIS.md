# Probes A & B Unified Synthesis: Anti-CHOPRS & `pK^t` $\times$ `WilliamsBridge`

*Row `PNP2` (`order: 194`) · 6 December 2026 · Seeing the Way (`见道`) · All tests verified under `python3 -B -O` (`14/14 OK`, `EXACT_LEAN=0`)*

---

## 1. Executive Summary (双语结论总览)

| Probe | Question Tested | Positive Mechanism Proved / Verified | Exact Honest Wall / Negative Control |
|---|---|---|---|
| **Probe A (`Anti-CHOPRS`)** | Can we escape CHOPRS $m$-local kernelization in `GapMCSP` while keeping global circuit-witness recovery? | **`Perm_RM(2,5)` `[32,16,8]` & `Perm_RM(1,4)` `[16,5,8]`:** exact **`0.5000` Bayes local blindness** (`TV = 0.0` for all $|S| < d^\perp$) paired with **`1.0000` global syndrome separation** and **`1.0000` `{tt,~tt}` witness recovery**; GV feasibility confirmed for $N \ge 1024$. | **Theorem A1:** All 4 deterministic bijections (`raw`, dense GF(2), global Möbius ANF, `feistel_8r`) fail (`acc = 0.9387–0.9908` at $N=16, m=10$). **Fake escape:** `2`-share `(r, r⊕tt)` fails matched-pair oracle (`0.9601`). **Theorem A3:** Linear masking pushes global checking to $\oplus\mathbf{L}/\mathbf{NC}^1$ rather than $\mathbf{AC}^0$, and aligned `RM(2,4)`/`RM(2,5)` collapse `deg<=2` circuits to `1` syndrome. |
| **Probe B (`pK^t × Williams`)** | Does probabilistic $pK^t$ + DV/KL close the SoI gap into `WilliamsBridge`, and how low can `GAP_2` push `NEXP`? | Exact prefix-free Kraft (`Z_marg = 0.8250`, `Z_joint = 0.7013`) + exact Levin DV/KL SoI ledger (`err <= 4e-15`); `pK^t` hash oracle collapses `feistel_8r` SoI (`+4.465 → -0.930`) & boosts $\varepsilon=0.25$ inversion (`0.574 → 0.965`); `pK^t` DP reconstructs `32/32` Cook–Levin tableau bits (`0` viols in `12` FMT ops, addressing `PNP3` Wall 1C); `O_2^p` `9`-coord pool refutes `1,528/1,528` `SIZE[<=2]` circuits (`S_2^p ⊄ SIZE[n^k]`); `PTO1` non-black-box oversight (`0.50 → 1.00`). | **5-Rung `GAP_2` Pushdown stalls honestly at Rung 3 → 5:** pushing past `S_2^p / O_2^p ⊄ SIZE[n^k]` down to `NP ⊄ P/poly` hits **(A) `coNP` universal verification quantifier (`NP/1` barrier)** and **(B) fixed-`k` polynomial overhead** (`P/poly` uniformity). |

---

## 2. Reproducible Artifacts & Verification Matrix

- **Labs & Regression Suite (all `-B -O`-safe, zero bare `assert`s, zero absolute home paths):**
  - [`probe_a_choprs_escape_lab.py`](../../experiments/pnp-frontier-lab/probe_a_choprs_escape_lab.py) → [`probe_a_choprs_escape_lab.json`](../../experiments/pnp-frontier-lab/results/probe_a_choprs_escape_lab.json) (`0.9946s`, exit `0`)
  - [`probe_b_pkt_williams_coupling_lab.py`](../../experiments/pnp-frontier-lab/probe_b_pkt_williams_coupling_lab.py) → [`probe_b_pkt_williams_coupling_lab.json`](../../experiments/pnp-frontier-lab/results/probe_b_pkt_williams_coupling_lab.json) (`0.3797s`, exit `0`)
  - [`test_pnp_probes_ab.py`](../../experiments/pnp-frontier-lab/test_pnp_probes_ab.py) + [`test_pnp_frontier_lab.py`](../../experiments/pnp-frontier-lab/test_pnp_frontier_lab.py): **`14/14 OK`** (`0.028s`)
- **Full Technical Reports & Uncompiled Lean Blueprints:**
  - [Probe A Report (`probe-a-anti-choprs-locality.md`)](./probe-a-anti-choprs-locality.md)
  - [Probe B Report (`probe-b-pkt-williams-coupling.md`)](./probe-b-pkt-williams-coupling.md)

---

## 3. Concrete Recommendation: What Should Enter Lean 4 Later vs. Stay Open Research

1. **Worth Formalizing in Lean 4 (when `CC2`'s Lean queue reopens):**
   - **Module 1 (`AntiChoprsLocality`, `0`-axiom L1 + L2 GF(2)):** Theorems **A1** (bijective projection cardinality conservation under `Becoming.Kernel.FiniteCounting`) and **A2** (full-column-rank below $d^\perp$ $\implies$ exact `Kernel.Modal.Closed` local indistinguishability + syndrome invariance `H(c ⊕ tt) = H(tt)`). Completely settled algebra with zero open-math risk.
   - **Module 2 (`ProbabilisticKtWilliamsCoupling`, L2 Mathlib + `ProbabilityCore` + `WilliamsBridge`):** Exact Kraft bound for `PrefixFreeLevinMachine`, exact Levin-DV SoI identity joining `MetaComplexityKt` directly into `CrossScaleUnification` / `OperationalSpace`, and unconditional `S_2^p / O_2^p ⊄ SIZE[n^k]` for fixed exponent $k$, paired with explicit `coNP` & fixed-`k` non-entailment walls.
   - **Runtime / AI Alignment (`用 ▷`, `PTO1`):** Wire non-black-box syndrome / witness commitment probes directly alongside `K^t` SoI monitoring so oversight detectors avoid both local-window blindness (`0.5000`) and single-bit MI blindness.
2. **Keep Out of Lean (Open World-Class Mathematics):**
   - Bypassing CHOPRS $\oplus\mathbf{L}/\mathbf{NC}^1$ parity overhead inside `NP ⊄ P/poly` hardness magnification (Theorem A3);
   - Removing the `1`-bit advice / `coNP` quantifier (`S_2^p → NP`) and uniformizing fixed-$k$ (`SIZE[n^k] → P/poly`) without `GAP_1` general `FastCAPP(P/poly)`.
