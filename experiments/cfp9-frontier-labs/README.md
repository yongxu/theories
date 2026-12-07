# CFP9b Frontier Boundary-Trial Laboratories

Pure Python standard-library, `python3 -B -O` safe (zero bare `assert` statements, zero third-party dependencies) numerical boundary-trial laboratories for `CFP9b`.

## Laboratories

1. **[`dynamic_causal_gravity_lab.py`](dynamic_causal_gravity_lab.py)** ([tests](test_dynamic_causal_gravity_lab.py))
   - Rideout–Sorkin Classical Sequential Growth (CSG): exact stem weights $\alpha(m,r)/\lambda_n$, probability normalization $\sum_S P(S) = 1$, and Bell causality ratio verification.
   - Alexandrov intervals $I(x,y)$, Hasse causal links, and Myrheim–Meyer dimension estimator $\hat{d}(C)$ benchmarked on $d \in \{2, 3, 4\}$ Minkowski causal-diamond sprinklings.
   - Coupled state $\leftrightarrow$ geometry backreaction loop vs. blind fixed-background breakdown countermodel.
   - Finite-horizon cutoff / prefix-agreement wall (`t <= H` identical, diverging for `t > H`).

2. **[`lattice_ym_gribov_2dym_lab.py`](lattice_ym_gribov_2dym_lab.py)** ([tests](test_lattice_ym_gribov_2dym_lab.py))
   - Finite $a > 0$ $SU(2)$ and $U(1)$ lattice Wilson action, exact local gauge invariance, Osterwalder–Schrader reflection-positivity Gram matrix and positive transfer-matrix mass gaps $\Delta E(a) > 0$.
   - Strong-coupling rectangular Wilson-loop area-law decay $\langle W(R \times T) \rangle \le \exp(-\sigma R T)$ verified via exact Bessel character expansion and Metropolis Monte Carlo.
   - Gribov copy multiplicity on a single periodic lattice gauge orbit and 2-patch / 3-patch bundle transition cocycle gluing obstruction (Dirac/Chern seam defect).
   - Exact 2D continuum $SU(2)$ Yang–Mills Migdal–Witten heat-kernel partition function, subdivision invariance, and planar area law with exact Casimir scaling ($\sigma_{j=1} / \sigma_{j=1/2} = 8/3$).

3. **[`holographic_jt_powers_lab.py`](holographic_jt_powers_lab.py)** ([tests](test_holographic_jt_powers_lab.py))
   - Powers $R_\lambda$ Type $\mathrm{III}_\lambda$ finite-cylinder KMS strip balance ($\beta = 1$), linear divergence of finite-slice tracial entropy vs. $n$-independent Araki relative entropy and strict CPTP Data Processing Inequality (DPI) contraction.
   - 1+1D JT gravity Hawking vs. replica-wormhole island saddle Page curve $S_{\text{gen}}(t) = \min(S_{\text{Hawking}}(t), S_{\text{island}}(t))$ with exact $t_{\text{Page}}$ crossover, finite-$S_0$ replica smoothing, and perturbative Hawking runaway countermodel.
   - Min-cut Ryu–Takayanagi Strong Subadditivity (SSA) on a hyperbolic bulk network, 3-qutrit holographic QEC code (`[[3,1,2]]_3`) 1-site blindness vs. 2-site entanglement wedge recovery, and CLPW crossed-product observer clock shift invariance.

## Verification Commands

```bash
python3 -B -O -m py_compile \
  experiments/cfp9-frontier-labs/dynamic_causal_gravity_lab.py \
  experiments/cfp9-frontier-labs/test_dynamic_causal_gravity_lab.py \
  experiments/cfp9-frontier-labs/lattice_ym_gribov_2dym_lab.py \
  experiments/cfp9-frontier-labs/test_lattice_ym_gribov_2dym_lab.py \
  experiments/cfp9-frontier-labs/holographic_jt_powers_lab.py \
  experiments/cfp9-frontier-labs/test_holographic_jt_powers_lab.py

python3 -B -O -m unittest discover -s experiments/cfp9-frontier-labs -v
```

## Explicit Boundary (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

Every lab exports `NEVER_CERTIFIED_BY_FINITE_LOGS` (Rule 2):
- Finite causal-set trajectories, bounded-horizon backreaction runs, and finite Minkowski sprinklings do **not** certify eternal premise satisfaction or continuum manifold emergence.
- Finite $a > 0$ lattice Osterwalder–Schrader positivity, strong-coupling Monte Carlo trials, and exact 2D Migdal–Witten continuum Yang–Mills do **not** prove or certify the 4D $a \to 0$ continuum limit or the 4D Yang–Mills mass gap.
- Finite Powers $R_\lambda$ slices, 1+1D JT saddle models, finite tensor-network cuts, and truncated CLPW quadratures do **not** certify full 4D non-perturbative curved-spacetime quantum gravity.
