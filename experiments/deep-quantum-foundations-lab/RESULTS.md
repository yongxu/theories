# Deep Quantum Foundations Lab (`CFP7` · `QuantumDeepFoundations`)

Boundary-trial empirical lab (`-B -O` safe, zero bare `assert`s) paired with the Lean 4.30 package [`QuantumDeepFoundations`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-deep-foundations/QuantumDeepFoundations.lean) (`#124`), probing sharp countermodels and parameter-exclusion walls across all three foundational pillars.

## Summary Outcome (`18/18` `-B -O` Tests PASS, `NEVER_CERTIFIED_BY_FINITE_LOGS`)

All 18 `-B -O` unit tests pass across three labs: single-copy [0, 1] epistemic overlap measures 0.5000000000000003 while product overlap decays 0.5^n and an n=2 FGM copula cuts 4-way overlap to 0.109375 (extremal 0.0); 726-point Jordan grid selection isolates r=2 with two-qubit gaps (1, 0, -8), d=3..4 purities in [1/d, 1], and Y x Y blindness; and a 375-point spatial CSL exclusion scan confirms coupled visibility/heating ratios alongside rk4_err=6.93e-14, ns2_sig_err=0.00e+00, and instantaneous collapse signaling delta 1.00.

## Lab Ledger

1. **Continuous PBR & Correlated-Preparation Boundary (`measure_pbr_lab.py`, `5/5` PASS):**
   - Uniform Lebesgue densities on `[0, 2/3]` and `[1/3, 1]` reproduce single-copy `(Z, X)` Born statistics on `|0⟩` and `|+⟩` with `single_copy overlap: 0.5000000000000003`.
   - Multi-copy product overlap decays as `0.5^n` (`0.500`, `0.250`, `0.125` for `n = 1, 2, 3`), while general-angle PBR across `t in {1.0, 0.7, 0.45, 0.25}` drives multi-copy antidistinguishability overlap upper bounds below `1e-5`.
   - Violating `Measure.pi` preparation independence at `n = 2` via an FGM copula (`theta = (-1, 1, 1, -1)`) preserves single-copy marginals (`marginal_max_err_fgm = 2.8866e-15`) while lowering the 4-way overlap from `0.25` to `0.109375` (`7/64`), and an extremal Fréchet–Hoeffding construction drops it to `0.0`.
2. **Arbitrary-Dimension Complex Tomography & Busch Born (`highdim_recon_lab.py`, `6/6` PASS):**
   - Verifies exact local-tomography identity `K_r(d_1 d_2) - K_r(d_1) K_r(d_2) = 0` across `726` `(r, d_1, d_2)` grid points (`r = 1..6`, `d_1, d_2 = 2..12`) iff `r = 2` (two-qubit gaps `(r=1, 2, 4) = (1, 0, -8)`).
   - Verifies two-qubit `(I ± Y⊗Y)/4` indistinguishability on all `9` real local product correlators and vanishing single-`Y` marginals despite `Tr(rho_± (Y⊗Y)) = ±1`, Gell-Mann Bloch purity bounds (`d=3: [0.3333, 1.0000]`, `d=4: [0.2500, 1.0000]`), and `d = 3, 4` Busch POVM reconstruction vs. the `d = 2` projective non-Born wall.
3. **Coupled Spatial CSL, `ℓ²` Bridge & Multi-Qubit Microcausality (`spatial_csl_microcausality_lab.py`, `7/7` PASS):**
   - Scans `375` `(r_C, lam)` points against interferometric visibility and calorimetric heating ceilings (`excluded_both_ceilings=57`, `excluded_interferometry=0`, `excluded_heating=78`, `excluded_macro_floor=77`, `unexcluded_window=163`), demonstrating the Rule 2 `Firewall 1` undetectability window whenever `(lam, r_C)` lies inside arbitrary `(eps_v, eps_P) > 0` floors.
   - Verifies coupled RK4 Lindblad spatial-momentum second moments (`rk4_err=6.93e-14`), truncated `N = 8` `ℓ²` pointer dephasing matching `exp(-Γ t)`, `n = 2, 3, 4` diamond-net Kraus no-signaling (`ns2_sig_err=0.00e+00`) alongside Bell CHSH `2√2`, and instantaneous spacelike collapse signaling `collapse_wall_delta=1.00`.

## Local Reproduction (`EXACT_LEAN=0`, `AGENTS.md` Rule 7)

```bash
python3 -B -O -m unittest discover -s experiments/deep-quantum-foundations-lab -p 'test_*_lab.py' -v
python3 -B -O experiments/deep-quantum-foundations-lab/measure_pbr_lab.py
python3 -B -O experiments/deep-quantum-foundations-lab/highdim_recon_lab.py
python3 -B -O experiments/deep-quantum-foundations-lab/spatial_csl_microcausality_lab.py
```
