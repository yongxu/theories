# Continuous Nucleation, Volterra Memory, & Coordinate-Free Self-Assembly Lab — Pre-Registered Protocol

*Pure Python 3 standard library only (`argparse`, `ast`, `hashlib`, `json`, `math`, `pathlib`, `random`, `sys`, `typing`, `unittest`). Zero third-party packages, zero Lean/lake calls, zero bare `assert` statements (`-B -O -W error` clean).*

- **Boundary Constants:**
  - `NEVER_CERTIFIED_BY_FINITE_LOGS = True` (`验 ⊭`): Finite held-out trajectories (`N = 40` per arm) test dynamical consistency and failure walls under stated premises; they never certify unseen horizons or real-world safety.
  - `DYNAMICS_GUARDED_ORIENTATION_OPEN = True` (`独 ⊭`): Emergent modular boundaries, nucleation, or `VetoGuardedOrder` never entail normative obligation toward uncoupled outsiders.

---

## 1. Tracks, Equations, and Explicit Failure Walls

### Track A — Spatial Stochastic Nucleation vs Mean-Field Lock
- **System:** $L \times L$ periodic 2D lattice ($L = 10$, $N = 100$ sites), Euler–Maruyama integration ($\Delta t = 0.03$, $1100$ steps, $T = 33.0$), initialized identically at $x_i(0) = 0.0$ for all $i$ (`k = 0`).
- **Dynamics:**
  $$x_i(t + \Delta t) = \text{clip}_{[-0.5,\, 1.3]}\!\left(x_i + \Delta t \left[ r \, x_i (x_i - a)(1 - x_i) - \kappa_{\text{env}}(1 - \sigma_{\text{eff}}) x_i + C_i(x) \right] + \varepsilon \sqrt{\Delta t}\,\eta_i\right)$$
  with $r = 6.0$, $a = 0.28$, $\kappa_{\text{env}} = 0.55$, living membrane attenuation $\sigma = 0.85$, local nearest-neighbor coupling $D_{\text{loc}} = 0.85$, and living noise window $(\varepsilon_{\min}, \varepsilon_{\max}) = (0.18, 0.55)$ evaluated at $\varepsilon = 0.34$.
- **Arms:**
  1. `A0_lattice_membrane_live`: 2D 4-neighbor coupling $C_i = D_{\text{loc}} \sum_{j \in \mathcal{N}_4(i)} (x_j - x_i)$, $\sigma_{\text{eff}} = \sigma = 0.85$, $\varepsilon = 0.34$.
  2. `A1_mean_field_lock`: Degree-matched all-to-all coupling $C_i = 4 D_{\text{loc}} (\bar{x} - x_i)$, $\sigma_{\text{eff}} = 0.85$, $\varepsilon = 0.34$ (tests mean-field `k=0` lock).
  3. `A2_wall_frozen_zero` (`同`): 2D lattice + membrane at $\varepsilon = 0.0 < \varepsilon_{\min}$.
  4. `A3_wall_chaos_melt` (`乱`): 2D lattice + membrane at $\varepsilon = 1.30 > \varepsilon_{\max}$.
  5. `A4_wall_global_broadcast`: 2D lattice at $\varepsilon = 0.34$ with global broadcast coupling $+2 D_{\text{loc}} (\bar{x} - x_i)$ bypassing membrane shielding ($\sigma_{\text{eff}} = 0.0$).
- **Metrics:** `nucleated_viable` requires `active_frac >= 0.70` ($x_i(T) \ge 0.60$) AND tail spatial dispersion `spatial_std <= 0.18`. Chaos melt (`乱`) triggers when `spatial_std >= 0.25`.

### Track B — Non-Markovian Volterra Memory & Open-Carrier Split Dilution
#### Part B1: Volterra Reserve Dynamics & `FiberSplit` Monitor Wall
- **Dynamics:** Continuous reserve $R(t+1) = R(t) + g_{\text{in}} - c_0 - \sum_{s=0}^t K(t-s) u(s) + \xi(t)$ with $R(0) = 12.0$, $g_{\text{in}} = 0.85$, $c_0 = 0.45$, $u(s) = \max(0.05, 0.22 + 0.03\,\eta_s)$, $\xi(t) \sim \mathcal{N}(0, 0.01^2)$, prefix inspection horizon $T_{\text{prefix}} = 24$, long horizon $T_{\text{long}} = 160$, Markov monitor truncation window $W = 20$ ($W^* = 14$ for the exponential kernel).
- **Arms:**
  1. `B1_exp_markov_safe`: $K_{\text{exp}}(\tau) = 0.32 \, e^{-0.28 \tau}$. With $W = 20 \ge W^* = 14$, truncation residual $\le 0.02$ and reserve remains viable ($R_{\min} > 5.0$) over $T_{\text{long}} = 160$. (We also record `W_under = 4 < W*` truncation error $> 0.10$ as a sanity check on `W*`.)
  2. `B2_powerlaw_fibersplit_wall`: $K_{\text{pl}}(\tau) = 0.14 \, (1 + \tau / 2.0)^{-\alpha}$ with $\alpha = 0.55 < 1$. Finite-window Markov monitor ($W = 20$) inspected at $T_{\text{prefix}} = 24$ observes positive net surplus and $R_{\min,\text{prefix}} > 5.0$ (false PASS), before the unmonitored heavy tail causes belated reserve collapse ($R_{\min,\text{long}} \le 0.0$).

#### Part B2: Dynamic Open-Carrier Birth / Split / Merge & Split-Dilution Wall
- **Dynamics:** Continuous carrier masses $\{m_j(t)\}$ initialized with 6 carriers ($m_j(0) \in [1.0, 1.1]$), viability floor $m_{\text{floor}} = 0.25$, over $40$ steps with tracked birth inflows and conservative binary splits $m \to (\rho m, (1-\rho)m)$, $\rho \in [0.45, 0.55]$.
- **Arms:**
  1. `B3_guarded_split_merge`: Splits only when $m_j \ge 2 m_{\text{floor}} + 0.15$; merges smallest pairs when $m_j < 1.2 m_{\text{floor}}$; tracks birth ledger. Conserves exact total mass ($\text{err} \le 10^{-9}$) AND preserves $\min_j m_j(t) \ge m_{\text{floor}}$.
  2. `B4_split_dilution_wall`: Unconstrained conservative splitting without merge floor guard. Conserves exact total mass ($\text{err} \le 10^{-9}$) YET drives $\min_j m_j(T) < m_{\text{floor}}$ (split-dilution floor collapse).

### Track C — Coordinate-Free Continuous Non-Convex Self-Assembly (`EMP1` Track `E2`)
- **System:** $N = 12$ unlabeled vertices (randomly shuffled by $\pi \in S_{12}$ per seed; zero hard-coded labels). State $z_u(t) \in \mathbb{R}^2$ initialized isotropically near zero ($z_u(0) \sim \mathcal{N}(0, 0.03^2 I_2)$), symmetric coupling $W_{uv}(t) = W_{vu}(t) \ge 0$ integrated for $400$ steps ($\Delta t = 0.04$):
  $$\frac{dz_u}{dt} = \alpha z_u (1 - \|z_u\|^2) + \beta \sum_{v \neq u} W_{uv}(t)(z_v - z_u) - \gamma_{\text{rep}} \bar{z} + \sqrt{2T}\,\eta_u(t)$$
  $$\frac{dW_{uv}}{dt} = \eta_w \left( A_{uv} \max(0, \langle z_u, z_v \rangle) + 0.40\,T - \mu_w W_{uv} \right)$$
  with $\alpha = 2.6$, $\beta = 0.75$, $\gamma_{\text{rep}} = 3.0$, $\eta_w = 0.60$, $\mu_w = 0.55$.
- **Arms:**
  1. `C0_block_self_assembly`: Latent block affinity ($a_{\text{in}} = 1.0, a_{\text{cross}} = 0.02$, starting from mixed $W_{uv}(0) = 0.45 + 0.10\,A_{uv}$, $\Phi(W(0)) \approx 0.497$) at low temperature $T = 0.03$.
  2. `C1_wall_uniform_expander`: Uniform expander substrate ($A_{uv} = 0.60$, strong mixing floor $\dot{W}_{uv} = \eta_w(A_{uv}(0.65 + 0.35 \min(1, \langle z_u, z_v \rangle_+)) - \mu_w W_{uv})$) at $T = 0.03$.
  3. `C2_wall_thermal_dispersion`: Same block substrate at high temperature $T = 0.90$.
- **Emergent Observables & `VetoGuardedOrder`:**
  - Exact coordinate-free Cheeger conductance $\Phi(W(T)) = \min_{\emptyset \subsetneq B \subsetneq V} \text{cutFlux}(W, B) / \min(\text{vol}(W, B), \text{vol}(W, V\setminus B))$, Rayleigh quotient of the block indicator mode, and exact permutation invariance check $|\Phi(\pi \cdot W(T)) - \Phi(W(T))| \le 10^{-12}$.
  - On the emergent cut $(B, V \setminus B)$, continuous survival coupling $ds_u/dt$ under external complement proxy-flood evaluates a safe localized action vs a ruinous proxy-flood action ($p_{\text{ruin}} \in [25, 30]$ vs $p_{\text{safe}} \in [1.0, 1.1]$). Continuous absorbing-ruin multiplicative continuation $\sigma(24(s_B - 0.45))\,(1 + p_B)$ realizes `VetoGuardedOrder` iff $\Phi(W(T)) \le 0.10$, block polarization $\text{pol} \ge 0.70$, $s_{\text{safe}} > 0.45$, and $V_{\text{mult}}(\text{safe}) > V_{\text{mult}}(\text{ruin})$; compared against an additive evaluator $s_B + p_B$.

---

## 2. Disjoint Seeds & Pre-Registration Freeze

- **Dev Calibration Seeds (disjoint):** `1001..1020` (`N = 20` per arm) via `run_lab.py --calibrate`.
- **Held-Out Evaluation Seeds (disjoint):** `89101..89140` (`N = 40` per arm), executed single-shot after `FREEZE-SPEC.json` locks `spec_sha256` and `file_sha256`.

---

## 3. Pre-Registered Falsifiable Hypotheses & Thresholds

- `H_A1_local_membrane_nucleation`: `A0_lattice_membrane_live` nucleates coherently (`>= 0.90`), beating `A1_mean_field_lock` (`<= 0.05`) at exact sign test `p < 1e-10`.
- `H_A2_failure_walls_confirmed`: `A2_wall_frozen_zero` (`同`, `<= 0.05` active), `A3_wall_chaos_melt` (`乱`, `spatial_std >= 0.25` on `>= 0.95`, `<= 0.05` coherent), and `A4_wall_global_broadcast` (`<= 0.05` nucleated) all trigger as predicted.
- `H_B1_exponential_markov_truncation_safe`: `B1_exp_markov_safe` achieves `W >= W*` truncation error `<= 0.02` (`>= 0.95`) and `>= 0.95` full-horizon viability (`0` collapses), while undersized `W_under = 4 < W*` exceeds `0.10` truncation error (`>= 0.95`).
- `H_B2_volterra_fibersplit_and_split_dilution_walls`: `B2_powerlaw_fibersplit_wall` falsely passes finite Markov monitor (`>= 0.95`) yet collapses by $T_{\text{long}}$ (`>= 0.95`, `p < 1e-10` vs `B1`); both `B3` and `B4` conserve total mass (`max_err <= 1e-9` on `100%`), while `B3` preserves `min_m >= 0.25` (`>= 0.95`) and `B4` suffers split-dilution collapse (`>= 0.95`).
- `H_C1_coordinate_free_self_assembly_and_veto`: `C0_block_self_assembly` achieves conductance drop (`Phi(W(T)) <= 0.10` from `>= 0.40`, `>= 0.90`), exact permutation invariance (`err <= 1e-12` on `100%`), and `VetoGuardedOrder` (`>= 0.90`), while additive baseline resists proxy flood `<= 0.05`.
- `H_C2_expander_and_thermal_walls_confirmed`: `C1_wall_uniform_expander` (`Phi >= 0.40` on `>= 0.95`) and `C2_wall_thermal_dispersion` (`Phi >= 0.30` on `>= 0.95`) both fail `VetoGuardedOrder` (`<= 0.05`, each `p < 1e-10` vs `C0`).
- **Explicit Naive Claims Tested (`DEFEATED` if mechanisms & walls hold):**
  - `NC_A_mean_field_or_global_nucleates`
  - `NC_B_finite_markov_certifies_powerlaw`
  - `NC_B_mass_conservation_prevents_dilution`
  - `NC_C_expander_or_thermal_or_additive_veto`
