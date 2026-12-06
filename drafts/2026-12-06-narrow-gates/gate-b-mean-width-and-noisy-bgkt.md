# Gate B: Exterior CAR, `MeanWidthCapacity`, `CAT(0)` / `W_1`-Agree, and Noisy Literal-CSS Mermin–Peres Protection

*Workstream `NG1` (Three Narrow Gates, Gate B), 6 December 2026. Labs: [`gate_b1_mean_width_geometry_lab.py`](../../experiments/narrow-gates-lab/gate_b1_mean_width_geometry_lab.py), [`gate_b2_noisy_bgkt_lab.py`](../../experiments/narrow-gates-lab/gate_b2_noisy_bgkt_lab.py). Constraint: `EXACT_LEAN=0` (pure-stdlib Python `-B -O`, zero Lean/Lake runs).*

**Status labels.** **`[Proved]`**: proved on paper below from stated premises. **`[Certificate]`**: exact algebraic / geometric identity or exhaustive small-weight check verified without sampling error. **`[Empirical]`**: finite Monte Carlo or random-trial observation (`Rule 2`: never extrapolated blindly as an asymptotic theorem). **`[Open]`**: remaining formalization or noise-model gap.

---

## 0. Executive Summary

1. **`[Certificate]` Exterior Algebra CAR ($Q \in \{2, 3, 4\}$) & Gram Determinant Identity (`B1`):** Exact integer ($2^Q$-dimensional Fock matrix) creation/annihilation checks confirm $\{L_i, L_j\} = 0$, $\{D_i, D_j\} = 0$, and $\{D_j, L_i\} = \delta_{ij} I_{2^Q}$ across all **`29 / 29` ordered mode pairs** (`4 + 9 + 16`; $\mathbb{F}_2$ parity relations hold as an immediate algebraic corollary), and $\|L_{v_1}\cdots L_{v_k}|0\rangle\|_2^2 = \det(V^T V)$ matches identically (`35 == 35` for $Q=3,k=2$; `579 == 579` for $Q=4,k=3$).
2. **`[Proved]` + `[Empirical]` `MeanWidthCapacity` Intersecting Submodularity (`B1`):** Proved via directional interval overlap whenever $\operatorname{conv}(A) \cap \operatorname{conv}(B) \neq \emptyset$ (in particular when $A \cap B \neq \emptyset$). Checked on exact 2D perimeters (`unit square = 1.27323954 = 4/\pi`) and exact 3D edge-dihedral formulas (`unit cube = 1.5`, `regular tetrahedron = 0.91226017`) with **`0/150` 2D** and **`0/150` 3D** intersecting violations. Conversely, separated point sets whose convex hulls are disjoint can violate submodularity (`[(0,0),(0,0.5)]` vs `[(3,0),(3,0.5)]`, **excess `+1.591549`**).
3. **`[Empirical]` `CAT(0)`, `W_1`-Agree, & Amplitude-Damping Helstrom DPI (`B1`):** Zero CN-inequality violations across `200/200` Euclidean $\mathbb{R}^3$ and `200/200` Poincaré hyperbolic $\mathbb{H}^2$ ($\kappa = -1$) triples versus a positive-curvature $S^2$ failure (`+8.629332`). Across path-metric distributions tied at `TV = 0.50`, 1-Wasserstein agreement yields `w1_near = 0.5`, `w1_split = 1.166667 = 7/6`, and `w1_far = 2.5`. Independently, amplitude-damping Helstrom trace-norm distinguishability decays monotonically (`0.85355339 -> 0.5`). Both geometric hull support (`MeanWidthCapacity`, intersecting-submodular) and statistical distinguishability (`baseDist`, trace-norm DPI) sit complementarily inside the Third Pillar without replacing each other.
4. **`[Certificate]` + `[Empirical]` Literal Rotated-Surface CSS Mermin–Peres Protection (`B2`):**
   - **Exact 16-dim physical 4-qubit statevector verification (`9 / 9` queries):** Two idealized physical Bell pairs $|\Phi^+\rangle^{\otimes 2}$ evaluated solely with `{CNOT, H, Z-meas}` achieve `noiseless_win_prob = 1.0` (`max_prob_err = 0.0`) with exact row parities `(+1,+1,+1)` and column parities `(+1,+1,-1)`.
   - **Code distances & `rot90` automorphism:** Exact `rot90` mapping between `X`-checks and `Z`-checks is verified programmatically (`x_rot_sets == z_sets`); exact MWPM recovers all weight-1 $X/Z$ errors on `d in {3, 5, 7}` (`9, 25, 49` checks each, `0` greedy fallbacks) AND all **`300 / 300`** weight-2 $X/Z$ errors on `d = 5` (`0` logical errors).
   - **Noise sweep (`3000` shots/point, 95% Wilson CIs):** Under idealized code-capacity Bell-pair prep + transversal gate depolarizing noise + readout bit-flip noise, sub-threshold **`p = 0.012`** gives **`d7 = 0.989 [0.984593, 0.992157]`** strictly above **`d3 = 0.965667 [0.958532, 0.97161]`**, **`unencoded_4q = 0.927`**, and the no-communication local hidden-variable ceiling **`8/9 = 0.888889`** (`0` greedy fallbacks). Point-estimate pseudo-threshold sits in **`[0.035, 0.050]`** (95% Wilson CI-supported crossover interval **`[0.025, 0.080]`**), while super-threshold **`p = 0.050`** lies strictly below `8/9` (**`d7 = 0.691000 [0.674229, 0.707282]`** < **`d3 = 0.721667 [0.705353, 0.737413]`** with `56` greedy decodes `< 92`-shot gap; at `p = 0.080`, `263` greedy decodes exceeds the `138`-shot gap).

---

## 1. `[Proved]` Gate B1 Claims & Geometric Benchmarks ([`gate_b1_mean_width.json`](../../experiments/narrow-gates-lab/results/gate_b1_mean_width.json))

### Theorem B1.1 (Convex-Hull Overlap Submodularity) `[Proved]`
Let $A, B \subset \mathbb{R}^d$ be finite subsets satisfying $\operatorname{conv}(A) \cap \operatorname{conv}(B) \neq \emptyset$ (implied in particular by $A \cap B \neq \emptyset$), and define $W(S) := \mathbb{E}_{u \sim S^{d-1}}[\max_{x \in S} u\cdot x - \min_{x \in S} u \cdot x]$ (`0` for $|S| \le 1$). For every $u \in S^{d-1}$ and shared point $p \in \operatorname{conv}(A) \cap \operatorname{conv}(B)$, $u \cdot p \in I_A(u) \cap I_B(u) \neq \emptyset$, so $I_A(u) \cup I_B(u) = I_{A \cup B}(u)$ is a single interval while $I_{A \cap B}(u) \subseteq I_A(u) \cap I_B(u)$. Thus pointwise $|I_{A \cup B}(u)| + |I_{A \cap B}(u)| \le |I_A(u)| + |I_B(u)|$, and integrating over $S^{d-1}$ yields $W(A \cup B) + W(A \cap B) \le W(A) + W(B)$. When $\operatorname{conv}(A) \cap \operatorname{conv}(B) = \emptyset$, disjoint convex hulls can violate submodularity (witness `excess = +1.591549`); conversely, disjoint point sets whose convex hulls still overlap obey the inequality.

| B1 Verification Probe | Scope | Exact Verified Result |
|---|---|---|
| Exterior CAR (`Z` exact Fock matrices) | `Q in {2, 3, 4}` (`4+9+16=29` mode pairs) | `0` violations (`{L_i,L_j}=0`, `{D_i,D_j}=0`, `{D_j,L_i}=delta_{ij}I`) |
| Exterior Gram Identity | `(Q=3,k=2)` and `(Q=4,k=3)` | `||wedge||_2^2 == det(V^T V)` (`35 == 35`, `579 == 579`) |
| 2D & 3D Convex-Hull `W(S)` | Square, Cube, Tet vs numerical quadrature | `1.27323954` (`4/pi`), `1.5`, `0.91226017` |
| Intersecting Submodularity | `150` 2D + `150` 3D intersecting pairs | `0/150` 2D & `0/150` 3D viols; disjoint-hull break `+1.591549` |
| `CAT(0)` CN Inequality | `200` Euclidean + `200` $\mathbb{H}^2$ triples | `0/200` violations (`H^2` slack `2.085163`); $S^2$ fail `+8.629332` |
| `W_1`-Agree vs TV | Equal-TV (`0.5`) path-metric pairs | `w1_near = 0.5`, `w1_split = 1.166667 (7/6)`, `w1_far = 2.5` |
| Helstrom Amplitude Damping | `gamma in [0, 0.25, 0.5, 0.75, 0.9, 1]` | Monotone decay `0.85355339 -> 0.5` |

---

## 2. `[Certificate]` + `[Empirical]` Gate B2 Literal CSS Mermin–Peres Sweep ([`gate_b2_noisy_bgkt.json`](../../experiments/narrow-gates-lab/results/gate_b2_noisy_bgkt.json))

All 4 patches use the exact `[[d^2, 1, d]]` rotated surface code (`x_logical = row0`, `z_logical = col0`), where `H^{\otimes d^2}` composed with coordinate rotation `rot90(r, c) = (c, d - 1 - r)` is verified in code as an exact CSS stabilizer automorphism (`x_rot_sets == z_sets`, `row0 <-> col(d-1) == Z_L` mod `Z`-stabilizers). Every run compares against the fair unencoded 4-qubit `{CNOT, H, Z-meas}` circuit and the **`no_communication_local_hv_ceiling = 8/9 = 0.888889`** (`3000` shots/point, 95% Wilson CIs):

| `p` | Unencoded 4q | `d=3` Win `[95% CI]` | `d=5` Win `[95% CI]` | `d=7` Win `[95% CI]` (`greedy`) |
|---:|---:|---|---|---|
| `0.002` | `0.987333` | `0.999000 [0.997064, 0.999660]` | `1.000000 [0.998721, 1.000000]` | `1.000000 [0.998721, 1.000000]` (`0`) |
| `0.005` | `0.972000` | `0.994667 [0.991354, 0.996714]` | `0.997000 [0.994308, 0.998421]` | `0.999667 [0.998114, 0.999941]` (`0`) |
| `0.008` | `0.953333` | `0.978333 [0.972479, 0.982964]` | `0.992667 [0.988921, 0.995152]` | `0.998667 [0.996577, 0.999481]` (`0`) |
| **`0.012`** | `0.927000` | `0.965667 [0.958532, 0.971610]` | `0.981000 [0.975464, 0.985306]` | **`0.989000 [0.984593, 0.992157]`** (`0`) |
| `0.018` | `0.904000` | `0.924333 [0.914318, 0.933264]` | `0.942000 [0.933057, 0.949813]` | `0.962000 [0.954546, 0.968272]` (`0`) |
| `0.025` | `0.867000` | `0.869333 [0.856799, 0.880923]` | `0.896000 [0.884565, 0.906422]` | `0.916000 [0.905534, 0.925402]` (`2`) |
| `0.035` | `0.815333` | `0.807333 [0.792831, 0.821050]` | `0.830000 [0.816138, 0.843018]` | `0.824000 [0.809961, 0.837210]` (`12`) |
| `0.050` | `0.765333` | `0.721667 [0.705353, 0.737413]` | `0.700333 [0.683693, 0.716462]` | `0.691000 [0.674229, 0.707282]` (`56`) |
| `0.065` | `0.710667` | `0.656333 [0.639148, 0.673119]` | `0.614667 [0.597115, 0.631925]` | `0.626667 [0.609207, 0.643803]` (`150`) |
| **`0.080`** | `0.694000` | `0.597667 [0.580005, 0.615078]` | `0.567667 [0.549864, 0.585296]` | **`0.551667 [0.533816, 0.569385]`** (`263`) |

- **`[Open]` Honest Scope Caveats (Rule 2):**
  1. **No multi-round phenomenological syndrome extraction:** Idealized Bell-pair preparation (non-unitary RHG foliation in full BGKT 2020 vs $\Omega(d)$ unitary prep) is abstracted here as independent code-capacity single-qubit depolarizing error `p_phys` on each data qubit, followed by transversal depth-4 `{CNOT, H+rot90, Z-meas}` gates with software `rot90` relabeling and independent readout bit-flip noise `p_phys`.
  2. **Threshold & classical bound interpretation:** `8/9 = 0.888889` is the no-communication local hidden-variable bound (enforced spatially in BGKT 2020 via 2D/3D light-cone geometry); this finite-patch sweep directly tests code-level protection up to `p <= 0.025`, with point-estimate pseudo-threshold `[0.035, 0.050]` and 95% Wilson CI-supported crossover interval **`[0.025, 0.080]`**. Note also that at `p = 0.080` (`263` greedy fallbacks > `138`-shot `d3-d7` gap), ordering reflects decoder fallback plus noise, whereas at `p = 0.050` (`56 < 92`) exact MWPM drives the majority of solves.
  3. **Code distance scope:** `verify_code_distance` exhaustively proves `d >= 3` on all `d in {3,5,7}` weight-1 errors and `d >= 5` on all `300` weight-2 errors for `d=5`; `d=7` distance follows from the rotated surface construction without exhaustive weight-3 enumeration.

---

## 3. Reproduction (`EXACT_LEAN=0`)

- `python3 -B -O experiments/narrow-gates-lab/gate_b1_mean_width_geometry_lab.py` → [`results/gate_b1_mean_width.json`](../../experiments/narrow-gates-lab/results/gate_b1_mean_width.json)
- `python3 -B -O experiments/narrow-gates-lab/gate_b2_noisy_bgkt_lab.py` → [`results/gate_b2_noisy_bgkt.json`](../../experiments/narrow-gates-lab/results/gate_b2_noisy_bgkt.json)
