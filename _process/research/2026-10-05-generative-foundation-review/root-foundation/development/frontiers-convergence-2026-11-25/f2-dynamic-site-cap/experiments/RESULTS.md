# Results: Frontier 2 Dynamic `Site`/`cap` Discovery Falsifier

*AI-written evaluation report (`25–26 November 2026`, branch `fc-m4-frontier2`). Generated strictly by `f2_dynamic_site_cap_sim.py evaluate` on local CPU.*

- **Prediction SHA-256:** `d7acbcd80b6944442993d44b38b1666be2e89cd2cec05925212e6493a90399e2`
- **CPU Time:** `0.0094s` (`64` seeds `8001..8064` × `6` epochs/seed)
- **Overall Pre-Registered Verdict:** `ALL PASSED (7/7)`

## 1. Pre-Registered Hypothesis Results (`F2-H1`..`F2-H7`)

| ID | Metric / Regime | Observed Result | Threshold | Verdict |
|---|---|---:|---:|---|
| `F2-H1` | Static overcommit vs. Dynamic lease-reprobe (within lease) | Static `192/192` (`1.0000`); Dynamic false-adm `0/320`, caught `192/192` (`1.0000`) | Static `>0.50`; Dyn `0` false-adm, `1.00` caught | `PASS` |
| `F2-H2` | Rule 2 TOCTOU boundary (post-confirm rewire) | `192/192` (`1.0000`) | `>0.50` overcommit | `PASS` |
| `F2-H3` | Pairwise-only vs. Joint probe (`k_max=3`) on 3-way cap | Pairwise `64/64` (`1.0000`); Joint false-adm `0`, lost-cap `0`, valid execs `192/192` (`1.0000`) | Pairwise `>0.50`; Joint `0` false-adm, `0` lost | `PASS` |
| `F2-H4` | Rule 2 arity-horizon boundary (`k=4` cap under `k_max=3`) | `64/64` (`1.0000`) | `>0` false-adm | `PASS` |
| `F2-H5` | Minimax `d_hi=5` vs. `d_mid=3` & `d_underest=4` (`trueDraw ∈ [2,5]`) | Minimax breaches `0/1536`; `d_mid` breaches `192/1536`; `d_underest` breaches `64/1536` | Minimax `0`; `d_mid > 0`; `d_underest > 0` | `PASS` |
| `F2-H6` | Rule 2 conservative liveness loss (`reserve ∈ {6,7,8}`, `trueDraw=2`) | `192/192` safe upgrades rejected | `>0` rejected | `PASS` |
| `F2-H7` | Rule 2 out-of-envelope tail breach (`reserve=9`, `trueDraw=7 > 5`) | `64/64` breaches | `>0` breaches | `PASS` |

## 2. Honest Boundary Failures & Tradeoffs (Rule 2)

Per `AGENTS.md` Rule 2, all four negative boundaries where the dynamic protocol's own premises fail or impose an option cost are preserved above without filtering:
1. **Outside-lease TOCTOU failure (`F2-H2`):** When routing rewires strictly *after* `pre_commit_confirm`, dynamic re-probing fails `192/192` times (`1.0000`), matching `rewire_outside_lease_defeats_any_precommit_verifier`.
2. **Arity-horizon overflow (`F2-H4`):** A joint probe bounded at `k_max = 3` admits `64/64` unsafe 4-handle bundles when a hidden 4-way cap (`cap = 3`) is absent at all `k ≤ 3` sub-bundles.
3. **Conservative liveness loss (`F2-H6`):** Guarding worst-case `d_hi = 5` rejects `192/192` upgrades at reserves `{6, 7, 8}` that are physically safe when realized draw is `d_lo = 2`.
4. **Out-of-envelope tail breach (`F2-H7`):** When realized switchover draw (`7`) exceeds the assumed `d_hi = 5` envelope, `minimax_d_hi_gate` admits at `reserve = 9` and breaches the floor (`post_reserve = 2 < 4`) in `64/64` trials, matching `underestimated_d_hi_breaks_switchover_gate`.
