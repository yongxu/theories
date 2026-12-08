# Path B Results: SPC4 Combinatorial Probe Lab

*Empirical ledger for [README.md](README.md). All numbers below come directly from running the compiled C++20 engines (`bin/khovanov_engine`, `bin/ac_search`) and `src/zero_surgery_probe.py`; raw artifacts live in [outputs/probe_results.json](outputs/probe_results.json) and [outputs/ac_search_results.jsonl](outputs/ac_search_results.jsonl).*

---

## 1. Calibration Ledger (`zero_surgery_probe.py --calibrate`)

All **11/11** calibration benchmarks (plus `mirror(5_2)` mirror-symmetry check) passed **100%** with exact $\Delta_K(t)$ palindromic symmetry, exact $\dim H^0_{\mathrm{Lee}} = 2$ and $s_{\max} - s_{\min} = 2$, exact Bar-Natan $\mathbb{F}_2[H]$ persistence pairing ($d^2 = 0$ invariant + 2 unpaired $i=0$ classes), and exact agreement with published KnotInfo / Bar-Natan tables:

| Knot | Crossings | $\det(K)$ | $\mathrm{Arf}$ | $\Delta_K(t)$ symmetric coeffs | $s_{\mathbb{Q}}$ | $s_{\mathbb{F}_3}$ | $s_{\mathbb{F}_2}$ | $H$-torsion summands ($\max k$) | Time (ms) | Status |
|---|---|---|---|---|---|---|---|---|---|---|
| `0_1` | 0 | 1 | 0 | `[1]` | 0 | 0 | 0 | 0 (`k=0`) | 0.35 | PASS |
| `3_1` | 3 | 3 | 1 | `[-1, 1]` | +2 | +2 | +2 | 2 (`k=1`) | 0.14 | PASS |
| `mirror(3_1)` | 3 | 3 | 1 | `[-1, 1]` | -2 | -2 | -2 | 2 (`k=1`) | 0.14 | PASS |
| `4_1` | 4 | 5 | 1 | `[3, -1]` | 0 | 0 | 0 | 4 (`k=1`) | 0.29 | PASS |
| `5_1` ($T(2,5)$) | 5 | 5 | 1 | `[1, -1, 1]` | +4 | +4 | +4 | 4 (`k=1`) | 0.65 | PASS |
| `5_2` | 5 | 7 | 0 | `[-3, 2]` | -2 | -2 | -2 | 6 (`k=1`) | 0.54 | PASS |
| `6_1` (Stevedore) | 7 | 9 | 0 | `[5, -2]` | 0 | 0 | 0 | 8 (`k=1`) | 8.18 | PASS |
| `8_19` ($T(3,4)$) | 8 | 3 | 1 | `[1, 0, -1, 1]` | +6 | +6 | +6 | 4 (`k=2`) | 10.54 | PASS |
| `8_20` | 8 | 9 | 0 | `[3, -2, 1]` | 0 | 0 | 0 | 8 (`k=1`) | 142.16 | PASS |
| `9_46` | 9 | 9 | 0 | `[5, -2]` | 0 | 0 | 0 | 8 (`k=1`) | 737.62 | PASS |
| `10_124` ($T(3,5)$) | 10 | 1 | 0 | `[-1, 1, 0, -1, 1]` | +8 | +8 | +8 | 6 (`k=2`) | 212.46 | PASS |

- **Non-scalar $\mathbb{F}_2[H]$ torsion calibration highlight:** `8_19` ($T(3,4)$) and `10_124` ($T(3,5)$) cleanly exhibit order-2 Bar-Natan torsion $\mathbb{F}_2[H]/(H^2)$ (`max_k = 2`), whereas `0_1`–`6_1`, `8_20`, and `9_46` have `max_k <= 1`.

---

## 2. Probe Suite A: Pretzel & Akbulut-Trace Building Blocks

| Knot | Crossings | $\det(K)$ | $\mathrm{Arf}$ | $\Delta_K(t)$ symmetric coeffs | $s_{\mathbb{Q}}$ | $s_{\mathbb{F}_3}$ | $s_{\mathbb{F}_2}$ | $H$-torsion ($\max k$) | Time (ms) |
|---|---|---|---|---|---|---|---|---|---|
| `P(3,-3,-1)` | 7 | 9 | 0 | `[5, -2]` | 0 | 0 | 0 | 8 (`k=1`) | 17.2 |
| `P(3,-3,-2)` | 8 | 9 | 0 | `[3, -2, 1]` | 0 | 0 | 0 | 8 (`k=1`) | 119.1 |
| `P(3,-3,-3)` (`9_46`) | 9 | 9 | 0 | `[5, -2]` | 0 | 0 | 0 | 8 (`k=1`) | 728.6 |
| `P(3,-3,-4)` | 10 | 9 | 0 | `[3, -2, 1]` | 0 | 0 | 0 | 8 (`k=1`) | 3949.1 |
| `P(3,-3,-5)` | 11 | 9 | 0 | `[5, -2]` | 0 | 0 | 0 | 8 (`k=1`) | 23811.7 |
| `P(3,-3,-6)` (`--fast-f2`) | 12 | 9 | 0 | `[3, -2, 1]` | n/a | n/a | 0 | 8 (`k=1`) | 14345.0 |
| `P(2,-3,7)` (`--fast-f2`) | 12 | 13 | 1 | `[1, -1, 2, -2, 1]` | n/a | n/a | +4 | 12 (`k=1`) | 28745.6 |

- **Exact $2^c$ full-cube scaling ceiling:** Because `P(3,-3,-6)` (12 crossings) took `14.35 s` even under bitset-accelerated `--fast-f2` (and `P(2,-3,7)` took `28.75 s`), `P(3,-3,-8)` (14 crossings, part of Akbulut's classic exotic trace pair with `-5_2`) was skipped by the `< 1.5s` scaling gate. Breaking past 12–14 crossings (and into cabled 2-braids/3-braids for skein lasagna modules) requires replacing the full $2^c$ cube with **Bar-Natan local tangle scanning + delooping**.
- **Structural constancy across $P(3,-3,-n)$:** Every member tested for $n = 1 \dots 6$ stabilizes at $s_{\mathbb{F}_2} = 0$ and **exactly 8** Bar-Natan $\mathbb{F}_2[H]/(H^1)$ torsion summands (`det = 9`, `Arf = 0`).

---

## 3. Probe Suite B: Mutant Pair & Alexander/Jones Fiber-Split Scan

### 3.1 Classic Mutant Pair (`11n34` Conway vs. `11n42` Kinoshita–Terasaka)

| Invariant | `11n34_conway` (Non-slice, Piccirillo 2020) | `11n42_kt` (Slice) | Identical? |
|---|---|---|---|
| Crossings | 11 | 11 | Yes |
| $\det(K)$ / $\mathrm{Arf}$ / $\Delta_K(t)$ | `1` / `0` / `[1]` | `1` / `0` / `[1]` | **Yes** |
| Jones polynomial $V_K(q)$ | `q^-12 - 2q^-10 + 2q^-8 - 2q^-6 + q^-4 + 2q^2 - 2q^4 + 2q^6 - q^8` | identical | **Yes** |
| Scalar $s$ ($s_{\mathbb{Q}}, s_{\mathbb{F}_3}, s_{\mathbb{F}_2}$) | `0, 0, 0` | `0, 0, 0` | **Yes** |
| Full $Kh^{i,j}$ (`F_2`, `F_3`, `Q`) | 306 total dim (`F_2`) | identical across all 3 fields | **Yes** |
| Bar-Natan $\mathbb{F}_2[H]$ torsion spectrum | **32** summands, all `k=1` | identical `(i, j, k, count)` list | **Yes** |

- **Verdict (`P1 FiberSplit` witness):** Even though `11n34` is **not** smoothly slice while `11n42` **is** smoothly slice, **every single-knot Khovanov and Bar-Natan $\mathbb{F}_2[H]$ torsion invariant collapses them into the exact same quotient fiber** (consistent with Wehrli / Bloom $\mathbb{F}_2$-mutation invariance). Distinguishing them requires either a 2-handle trace invariant (Piccirillo 2020) or **cabled / skein lasagna** invariants.

### 3.2 Alexander-Matching & Jones-Matching Fiber-Split Scan (`<= 11` crossings)

- **Evaluated diagrams:** `37` distinct pretzel & 3/4-braid diagrams (`<= 11` crossings).
- **Multi-characteristic $s$-invariant splits** ($s_{\mathbb{Q}}$ vs. $s_{\mathbb{F}_3}$ vs. $s_{\mathbb{F}_2}$): **`0`** across all evaluated diagrams where all three fields ran (`<= 11` crossings).
- **Alexander-matching / Jones-distinct pairs:** **`31`** pairs (combining mirror pairs with distinct-knot pretzel/braid pairs such as `P(-5,-3,3)` vs. `P(-3,-3,3)` at `Alex=[5,-2]`, and `P(-3,3,-2)` vs. `P(-3,3,4)` at `Alex=[3,-2,1]`). On every non-mirror pair found, both $s_{\mathbb{F}_2} = 0$ and `H-tor = 8 (k=1)` remained blind.
- **Jones + scalar-$s$-matching yet $H$-torsion-distinct pairs:** **`0`** in this `<= 11`-crossing slice.
- **Non-trivial $k=2$ braid witness:** `B3_10_139_like` (`10` crossings, `det=3, Arf=1, s_Q=s_F3=s_F2=+8, H-tor=10, max_k=2`), alongside `8_19` and `10_124`.

**Evaluation of Hypotheses `H1` & `H2`:** Both **`H1`** (no single-knot scalar-$s$ or characteristic-split breakthrough on small `<= 11`-crossing families) and **`H2`** (non-scalar Bar-Natan $H$-torsion cleanly resolves order-$2$ torsion in $T(3,4), T(3,5)$, and `B3_10_139_like`, while remaining completely blind to mutation `11n34` vs. `11n42`) are **confirmed** under this finite-range probe.

---

## 4. Andrews–Curtis Search Ledger (`outputs/ac_search_results.jsonl`)

Beam search (`--depth 10 --beam 2500 --maxlen 26`, exact `ab_det` + $A_5$ quotient guards, every solved path independently replay-verified from unreduced initial relators via elementary `INV` / `MUL` / `CONJ` moves):

| Case | Gens | Init Len | `ab_det` | $A_5$ Quotient | Solved? | Min Len Seen | States Explored | Elementary Moves | Time (ms) |
|---|---|---|---|---|---|---|---|---|---|
| `Control_AK1` | 2 | 9 | -1 | False | **True** | **2** | 24,749 | 17 (verified) | 217.5 |
| `Control_Scramble_Trivial` | 2 | 12 | 1 | False | **True** | **2** | 5,857 | 16 (verified) | 74.4 |
| `Control_NonTrivial_A5_Guard` | 2 | 15 | -5 | True | **False** (guarded) | 15 | 0 | — | 0.0 |
| `AK(2)` | 2 | 11 | -1 | False | **True** | **2** | 308,813 | 47 (verified) | 3163.5 |
| `AK(3)` | 2 | 13 | -1 | False | **False** | **13** | 996,547 | — | 11306.9 |
| `AK(4)` | 2 | 15 | -1 | False | **False** | **15** | 1,108,537 | — | 12240.6 |
| `AK(3)_stabilized_ACprime` | 3 | 14 | -1 | False | **False** | **14** | 1,213,958 | — | 9291.9 |
| `MS(1)` | 2 | 10 | -1 | False | **True** | **2** | 1,374 | 20 (verified) | 9.6 |
| `MS(2)` | 2 | 14 | -1 | False | **True** | **2** | 1,644 | 21 (verified) | 13.6 |
| `MS(3)` | 2 | 18 | -1 | False | **True** | **2** | 3,718 | 26 (verified) | 37.3 |

**Evaluation of Hypothesis `H3`:** **Confirmed.** The beam solver effortlessly finds `Control_AK1` (17 moves), `MS(1..3)` (20–26 moves), and even the 47-move trivialization of `AK(2)` in `3.16 s`, then hits an immediate zero-progress brick wall (`min_len_seen == init_len`) on `AK(3)` (`996,547` states), `AK(4)` (`1,108,537` states), and 1-stabilized `AK(3)` (`1,213,958` states).

---

## 5. Path B Synthesis & Exact Next Bottleneck

1. **All Five Walls Held Firm:**
   - Single-knot invariants (`Alexander`, `Jones`, `Kh`, $s_{\mathbb{Q}}/s_{\mathbb{F}_3}/s_{\mathbb{F}_2}$, and un-cabled Bar-Natan $H$-torsion) hit a sharp `P1` quotient wall (`11n34` = `11n42` identically).
   - Direct handle-cancellation (`Andrews–Curtis`) hits a sharp combinatorial explosion right at `AK(3)` (length 13).
2. **Concrete Engineering & Mathematical Gap to Penetrate Further:**
   - **Computational ceiling:** Replace full-$2^c$ cube enumeration in `khovanov_engine.cpp` with **Bar-Natan local tangle scanning + delooping** (`JavaKh`/`KnotJob` architecture) so 14–25 crossing knots and 2-cabled / 3-cabled diagrams run in milliseconds instead of minutes.
   - **Invariant ceiling:** Move from single-knot $Kh$ / $H$-torsion to **cabled Khovanov homology & $\mathfrak{gl}_2$ skein lasagna modules** on 0-surgery / trace pairs (and bypass Gluck-twist / $\mathbb{CP}^2$-embeddable traps excluded by MMSW and Nakamura).
