# Gate A: `Λ_lin` Unconditional Leaf Bounds vs. `Λ_spec` Depth Bounds and the `88`-Leaf Refutation

*Workstream `NG1` (Three Narrow Gates, Gate A), 6 December 2026. Lab: [`gate_a_recursive_lambda_spec_lab.py`](../../experiments/narrow-gates-lab/gate_a_recursive_lambda_spec_lab.py). Reads landed [`kw_solver.py`](../../experiments/krw-frontier-lab/kw_solver.py) and Phase-1 [`instances.py`](../../experiments/krw2-o1st-lab/instances.py) read-only under `EXACT_LEAN=0`.*

**Status labels.** **`[Proved]`**: proved theorem below. **`[Certificate]`**: exact matrix norms over a given finite protocol tree (`InnerLeavesOracle` upper bound checked against `solve_exact_demorgan_leaves` at root). **`[Empirical]`**: stress sweep across `28` compositions. **`[Open]`**: asymptotic `m, k -> infty` and non-convex outer measures.

---

## 0. Executive Summary

Testing the spectral edge-weight power family $W_R^{(\alpha)}[a, b] := w((a, b), R)^\alpha$ (`w(e, R) = max_W w_ub(U_W, V_W)`) and $\Lambda^{(\alpha)}(R) := \frac{1}{\alpha}\log_2 \|W_R^{(\alpha)}\|_2$ across $\alpha \in \{1.0,\ 0.5,\ 1/3\}$ on **`28` protocols** (`m <= 5`, `k <= 4`, including Phase-1 killers, equality gadgets, skewed outer functions `OR_3, OR_4, Tribes_{2x2}, MUX_3, MAJ_3`, and `XOR_4, XOR_5`) cleanly separates **leaf-count** vs. **depth** bounds:

1. **`[Proved]` `α = 1.0` (`Λ_lin`) gives an unconditional LEAF-COUNT lower bound:** Since $0 \le W_R^{(1)} \le W_{R_0}^{(1)} + W_{R_1}^{(1)}$ entrywise, triangle inequality + nonnegative spectral monotonicity give $\|W_R^{(1)}\|_2 \le \|W_{R_0}^{(1)}\|_2 + \|W_{R_1}^{(1)}\|_2$, i.e. worst-case step loss **`<= 1.0` bit**, `minimax c0 = 0.0` across **all `28/28` instances**, and an unconditional leaf-count bound $L_{\text{KW}}(f \diamond g) \ge \|M_f\|_2 \cdot L(g)$ (`root_bound <= true_leaves` on all `28/28`).
2. **`[Proved]` + `[Certificate]` `α = 1/2` (`Λ_spec`) proves a DEPTH bound and is REFUTED as an unconditional leaf bound (`90 > 88`):** Subadditivity of $\sqrt{w}$ gives $\|W_R^{(1/2)}\|_2 \le \|W_{R_0}^{(1/2)}\|_2 + \|W_{R_1}^{(1/2)}\|_2$, hence step loss **`<= 2.0` bits**. A worst-case 2-bit step loss supports only a **depth** lower bound $D_{\text{KW}}(f \diamond g) \ge \frac{1}{2}\Lambda_{\text{spec}}(R_{\text{root}}) = \log_2(\|M_f\|_2 \sqrt{L(g)})$ (strictly weaker than `Λ_lin` on leaves). Indeed, on **`Parity_3<>Parity_3/88leaf_P5xP4`**, `2^{Lambda_spec(root)} = 90.0 > 88` true leaves — an explicit counterexample refuting $L \ge 2^{\Lambda_{\text{spec}}}$ as an unconditional leaf theorem!
3. **`[Empirical]` `α = 1/3` sweep across `28` instances:** Worst-case step loss rises to **`3.0` bits**, producing positive `minimax c0` on **`15/28` instances** (`2.0` on `XOR_4<>Parity_2/canonical`, `0.965784` on `XOR_5<>Parity_2/canonical`, `0.816444` on `88leaf_P5xP4`, `0.754888` on `canonical_100leaf`) and `0.0` on **`13/28` instances** (`gadget_*`, `adv_E0`, and `MAJ_3<>Parity_3/canonical`).
4. **`[Open]` Outer spectral aggregation ceiling & finite oracle scope (Rule 2):** For any outer bipartite spectral norm, $\|M_f\|_2^2 \cdot L(g) \le m^2 \cdot L(g)$ (e.g., `<= m^2 k^2` for quadratic `L(g)`). Moving beyond that requires a non-convex outer hardness functional outside bilinear spectral matrices (`Wall 5`). Independently, finite `c0 = 0` checks on `28` trees never prove asymptotic `c0 = O(1)` (`Rule 2`).

---

## 1. `[Proved]` Exact Bounds in `W_R^{(α)}`

### Theorem A.1 (`α = 1.0`, Unconditional `Λ_lin` Leaf Bound) `[Proved]`
For any partition $R = R_0 \sqcup R_1$, subadditivity of leaf counts on every slice gives $0 \le W_R^{(1)} \le W_{R_0}^{(1)} + W_{R_1}^{(1)}$. By spectral monotonicity and triangle inequality,
$$\|W_R^{(1)}\|_2 \le \|W_{R_0}^{(1)}\|_2 + \|W_{R_1}^{(1)}\|_2.$$
Summed inductively over all protocol leaves $L$, $\|W_{R_{\text{root}}}^{(1)}\|_2 \le \sum_{\ell \in L} \|W_\ell^{(1)}\|_2 \le |L|$ (since each valid KW leaf matrix is a partial matching of norm $\le 1$). At root, every outer edge carries weight $L(g)$, yielding the unconditional leaf lower bound $|L| \ge \|M_f\|_2 \cdot L(g)$ and per-step contraction $\le 1$ bit (`0` violations across `28/28`).

### Theorem A.2 (`α = 1/2`, Depth vs. Leaf Separation) `[Proved]`
By concavity of $\sqrt{\cdot}$, $\|W_R^{(1/2)}\|_2 \le \|W_{R_0}^{(1/2)}\|_2 + \|W_{R_1}^{(1/2)}\|_2 \le 2 \max_c \|W_{R_c}^{(1/2)}\|_2$. Squaring yields $\Lambda_{\text{spec}}(R) \le 2 + \max_c \Lambda_{\text{spec}}(R_c)$ (where $\Lambda_{\text{spec}} = 2\log_2 \|W_R^{(1/2)}\|_2$). This forces protocol depth $D \ge \frac{1}{2}\Lambda_{\text{spec}}(R_{\text{root}}) = \log_2(\|M_f\|_2 \sqrt{L(g)})$, **not** leaf count $|L| \ge 2^{\Lambda_{\text{spec}}(R_{\text{root}})}$, as witnessed concretely by `Parity_3<>Parity_3/88leaf_P5xP4` (`90.0 > 88`). More generally, for any $\alpha \in (0, 1]$, worst-case step loss is bounded by $1/\alpha$ bits, while on disjoint outer splits $A = A_0 \sqcup A_1$ orthogonality gives a single-step loss upper bound of $\frac{1}{2\alpha}$ bits.

---

## 2. `[Empirical]` + `[Certificate]` Verification Ledger (`results/gate_a_recursive_lambda_spec.json`)

- **Inner oracle cross-checks (`InnerLeavesOracle` vs `solve_exact_demorgan_leaves` at root):** Exact match on all five `k <= 4` inner functions (`Parity_3 = 10`, `MAJ_3 = 5`, `NAE_3 = 6`, `IP_4 = 8`, `Res1_4 = 12`). Note: `InnerLeavesOracle` searches 1-bit coordinate splits everywhere, arbitrary bipartitions on sides with `<= 6` elements, and 2-bit Boolean gate splits when `|U| + |V| > 12` (so sides `> 6` yield an admissible upper bound rather than exhaustive enumeration).
- **`88`-leaf consistency check:** Product-prior outer rectangles hit false-block edges in **`40 / 88` leaves**, whereas $S_c$-coupled pairs at valid KW leaves have **`0 / 3072`** false-block pairs by definition of $S_c$.

| Instance | `(m, k, N)` | Leaves | `α=1` root / loss / `c0` | `α=1/2` root / loss / `c0` | `α=1/3` loss (`outer`) / `c0` |
|---|---|---:|---|---|---|
| `Parity_3<>Parity_3/88leaf_P5xP4` | `(3,3,9)` | `88` | `30.0` / `1.0` / `0.0` | **`90.0 (> 88!)`** / `1.459416` / `0.0` | `2.057222` (`1.5`) / `0.816444` |
| `Parity_3<>Parity_3/canonical_100leaf` | `(3,3,9)` | `100` | `30.0` / `1.0` / `0.0` | `90.0` / `1.0` / `0.0` | `1.5` (`1.5`) / `0.754888` |
| `XOR_4<>Parity_2/canonical` | `(4,2,8)` | `64` | `16.0` / `1.0` / `0.0` | `64.0` / `1.0` / `0.0` | `1.5` (`1.5`) / **`2.0`** |
| `XOR_5<>Parity_2/canonical` | `(5,2,10)` | `112` | `20.0` / `1.0` / `0.0` | `100.0` / `1.0` / `0.0` | `1.5` (`1.5`) / `0.965784` |
| `OR_3<>Parity_3/canonical` | `(3,3,9)` | `30` | `17.3205` / `1.0` / `0.0` | `30.0` / `1.0` / `0.0` | `1.5` (`1.5`) / `0.377444` |
| `OR_4<>Parity_2/canonical` | `(4,2,8)` | `16` | `8.0` / `1.0` / `0.0` | `16.0` / `1.0` / `0.0` | `1.5` (`1.5`) / `1.0` |
| Full Suite (`28/28`, `14.645s`) | `m<=5, k<=4` | `16..112` | `max_loss=1.0`, `max_c0=0.0` | `max_loss=2.0`, `max_c0=0.0` | `15/28 c0>0`, `13/28 c0=0.0` (`max=2.0`) |

---

## 3. Reproduction (`EXACT_LEAN=0`)

- `python3 -B -O experiments/narrow-gates-lab/gate_a_recursive_lambda_spec_lab.py` → [`results/gate_a_recursive_lambda_spec.json`](../../experiments/narrow-gates-lab/results/gate_a_recursive_lambda_spec.json)
