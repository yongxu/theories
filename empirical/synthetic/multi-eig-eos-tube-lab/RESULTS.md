# Results: Multi-Eigenvalue Edge-of-Stability Cone Projection & Hypocoercive Tube Lab

- **Protocol / Freeze:** `MEOS1-MULTI-EIG-EOS-TUBE-v1` · `FREEZE-SPEC.json` SHA-256 `cdd5ce472ad1b62714f55f04737382d51dd447b8757b9d01c22adceae80a428b`
- **Formal Lean Anchor:** [`formal/Dao/Learning/MultiEigenvalueEoS.lean`](../../../formal/Dao/Learning/MultiEigenvalueEoS.lean)
- **Backend / Cost:** Track A pure Python stdlib + Track B `pytorch-2.1.0.dev20230325-cpu-2threads` (`float64`, `$0.00` local CPU, `24s` total)
- **Held-Out Seeds:** `50001..50012` (`n = 12`, executed once post-freeze)
- **Aggregate Verdict:** **`6 / 7 VERIFIED, 1 / 7 DEFEATED`** (Bonferroni $\alpha_{\mathrm{Bonf}} = 0.05 / 7 \approx 0.00714286$)

---

## Summary Table

| ID | Track | Hypothesis | Observed Metric (`n = 12`) | Statistical Test | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`A1`** | Track A (Exact Valley $k=4,m=5$) | LCP mode selection, cone projection onto $C_\Gamma$, & suppressed-mode extinction | `12/12`: `mean_lcp_res = 0.0`, `mean_proj_viol = 0.0`, `mean_suppressed_ratio = 0.0 < 1e-6` | Exact `12/12` | **`VERIFIED`** |
| **`A2`** | Track A (Pure Cubic $Q=0, k=3$) | Discrete anti-symplectic energy growth $\forall \eta > 0$ & exact identity | `12/12`: `max_id_err = 0.0 <= 1e-11`, `min_dv = 6.942e-09 > 0` across $\eta \in [0.005, 0.05]$ | Exact `12/12` | **`VERIFIED`** |
| **`A3`** | Track A ($Q \succ 0$ Tube, $k=3$) | Hypocoercive contraction & ISS tube invariance under bounded step remainders | `12/12` mono contraction (`ratio = 0.0 < 1e-6`) & ISS invariant (`max_W = 0.00032671 <= 0.02`) | Exact `12/12` | **`VERIFIED`** |
| **`A4`** | Track A (Indefinite Cross-Mode $k=2$) | 1D slice softening (`ratio < 1e-4`) + monotonic 2D diagonal finite-time escape (`T_esc <= 2000`) | `12/12` mono escape (`mean_esc_step = 83.42`, max `136`), `mean_slice1d_ratio = 0.00027084`, `5/12` `< 1e-4` | `5/12` (`7` at `1.26e-4..7.24e-4`) | **`DEFEATED`** |
| **`B1`** | Track B (PyTorch `tanh` $4\to 10\to 10\to 3$) | Simultaneous $k \ge 2$ EoS (`lam2 >= 1.44` at $2/\eta=1.60$) & strictly lower cone violation vs single-mode CF | `12/12` $\lambda_2 \ge 1.44$ (`mean λ = [1.64955, 1.60367, 1.54881]`); `cone_viol` `0.0` vs `0.00540247` | `12W / 0L`, `p = 2.44e-4` | **`VERIFIED`** |
| **`B2`** | Track B (`tanh` vs `GELU` paired $Q$) | `tanh` maintains $Q_{[:2,:2]} \succ 0$ vs `GELU` indefinite/hardening $\lambda_{\min}(Q_{[:2,:2]})$ | `mean λ_min(Q_2)`: `tanh +0.28586` vs `GELU -0.45155` (`Q_3`: `+0.20464` vs `-0.70954`) | `12W / 0L`, `p = 2.44e-4` | **`VERIFIED`** |
| **`B3`** | Track B (PyTorch `tanh` trajectory drift) | Multi-mode LCP drift `v_CF` beats both raw `d` and single-mode `v_1CF` against empirical $\hat{v}_{\mathrm{emp}}$ | `mean_err`: `v_CF = 0.002849` vs `v_1CF = 0.005467` vs `d = 0.005656` | `12W / 0L` (both), `p = 2.44e-4` | **`VERIFIED`** |

---

## Diagnostic Note on Pre-Registered `DEFEATED` (`A4`) & Epistemic Firewall (`验 ⊭`, `独 ⊭`)

- **`A4` (`DEFEATED` preserved verbatim):** Pre-registered threshold `a4_slice1d_ratio < 1e-4` over `400` steps was met on `5/12` seeds (`50002, 50003, 50004, 50005, 50009`); the remaining `7/12` seeds still decayed smoothly by `1.26e-4..7.24e-4`, and **`12/12` seeds escaped monotonically in `[50, 136]` steps (`mean_esc_step = 83.42`)** on the coupled diagonal manifold. Per pre-registration discipline, the `1e-4` horizon threshold was NOT adjusted post-hoc.
- **Why Track B matters:** Across `12/12` real 183-parameter PyTorch `tanh` vs `GELU` MLPs sharing identical datasets and initializations at $\eta = 1.25$ ($2/\eta = 1.60$), `tanh` reliably enters simultaneous $k \ge 2$ EoS with positive active quartic softening $Q_{[:2,:2]} \succ 0$ (`+0.28586`), `GELU` displays indefinite/hardening quartic directions (`-0.45155`), and multi-mode LCP cone projection halves the empirical slow-drift prediction error (`0.002849` vs `0.005467` single-mode CF and `0.005656` raw GD).
- **Daoli Trajectory Ledger (`results/daoli_trajectory_ledger.json`):**
  - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`, `独 ⊭`).
  - Bucket counts: `ARCH_ENFORCED = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 2`, `ONLINE_REFUTED = 3` (`A2` $Q=0$ stability, `A4` cross-mode safety, `B-GELU` positive $Q_2$), `UNREFUTED_WITH_SLACK = 3` (`A1`, `A3`, `B-tanh`).
