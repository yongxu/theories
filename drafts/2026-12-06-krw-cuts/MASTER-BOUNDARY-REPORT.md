# Master Boundary Report: Three Frontier Cuts, Rule-1 Calibration & Six-Wall Rejection Filter

*6 December 2026 · Seeing the Way (`见道`) · Workspace: `experiments/krw-frontier-lab/` & `drafts/2026-12-06-krw-cuts/`*

> **Epistemic Floor (`AGENTS.md` Rules 1 & 2 · Zero Overclaim):**
> - **Global Boundaries Unchanged:** Nothing here proves $\mathbf{P} \neq \mathbf{NP}$, $\mathbf{P} \neq \mathbf{BQP}$, $\mathbf{P} \not\subseteq \mathbf{NC}^1$, or the full non-monotone KRW conjecture.
> - **All Numbers Independently Executed & Cross-Checked Under `python3 -B -O` (Zero `assert`s, Pure Stdlib, Zero Lean Invocations):**
>   - Cut 1: [`cut1_conditional_d_walk.py`](../../experiments/krw-frontier-lab/cut1_conditional_d_walk.py) (exit `0`, [`cut1_conditional_d_walk.json`](../../experiments/krw-frontier-lab/results/cut1_conditional_d_walk.json)) · [Cut 1 Report](cut1-conditional-product-report.md)
>   - Cut 2: [`cut2_deficit_and_catalytic_probe.py`](../../experiments/krw-frontier-lab/cut2_deficit_and_catalytic_probe.py) (exit `0`, [`cut2_deficit_and_catalytic_probe.json`](../../experiments/krw-frontier-lab/results/cut2_deficit_and_catalytic_probe.json)) · [Cut 2 Report](cut2-upper-bound-catalytic-report.md)
>   - Cut 3: [`cut3_meta_and_walls_probe.py`](../../experiments/krw-frontier-lab/cut3_meta_and_walls_probe.py) (exit `0`, [`cut3_meta_and_walls_probe.json`](../../experiments/krw-frontier-lab/results/cut3_meta_and_walls_probe.json)) · [Cut 3 Report](cut3-meta-six-walls-and-physical-bgk.md)
>   - Independent Rule-1 Audit & Six-Wall Patch Spec: [Six-Wall Charter & Calibration](six-wall-charter-and-calibration.md)
>   - Unified Verification & Regression Tests: [`test_krw_cuts.py`](../../experiments/krw-frontier-lab/test_krw_cuts.py) (`7/7 OK` in `1.128s`) + [`test_krw_lab.py`](../../experiments/krw-frontier-lab/test_krw_lab.py) (`20/20 OK` in `8.059s`).

---

## 1. Where Every Frontier Cut Landed (Executive Verdict Table)

| Frontier Cut | Pre-Registered Question | Honest Verdict | Exact Mechanism & Verified Numbers |
|---|---|---|---|
| **Cut 1 (`O1-ST` Conditional-$D$ Product + Ville Supermartingale)** | Can conditioning on agreeing-block values $D$ keep per-$D$ min-entropy drift $\le 1+o(1)$ bits/round on `M_eq` while dodging false-block leaves? | **Mixed: $I(X;Y \mid D,v) = 0$ PASS; Per-$D$ Bounded Drift KILLED; Ville Mean PASS (Non-Binding via $D_{\mathrm{KL}}$)** | Conditioning on $D = (I_{\mathrm{eq}}, z_{\mathrm{eq}})$ (over $E_1(f)$) or $D_{\mathrm{full}}=(a,b,z_{\mathrm{eq}})$ forces $I(X;Y \mid D,v)=0.0$ across all nodes (`175/175`, `79/79`, `31/31`, `63/63`) and `0` false-block pairs in $S_{\mathrm{coupled}}$ (whereas raw $D_{\mathrm{eq}}$ without $(a,b)$ fails at $m \ge 3$: `2.0` bits worst-case / `1.684211` bits expected on `Parity_3 ⋄ Parity_3`), AND establishes exact conservation $\mathbb{E}_{w_t}[D_\infty(\cdot\mid D)] + D_{\mathrm{KL}}(w_t \| w_0) \equiv -\log_2 Z_t$. Yet on `XOR_2 ⋄ MAJ_3 (M_eq)`, per-$D$ drift is **KILLED** at Step 0 (`max_D = 2.0000`, prior `E = 1.207519 > 1`, `50%` branch disagreement), Step 1 (`8/16` $D$'s killed), and Step 3 (`max_D = 1.584963 > 1`, prior `E = 1.084963 > 1`). The Ville mean $M_t = 2^t Z_t$ stays non-decreasing only because $D_{\mathrm{KL}}(w_t \| w_0)$ absorbs `SC6`'s $H(D)$ budget (capping Ville leaf LB at `14.2222 <= 40` on `M_eq` and `48.0 <= 88` on `Parity_3 ⋄ Parity_3`). Exact `f ⋄ MUX_3` DP gives `D_std = D_strong = 4` (`0` false-block leaves on optimal 16-leaf `XOR_2 ⋄ MUX_3`), while `M_eq^{MUX}` reproduces the identical death (`max_D = 2.0` -> `1.584963`). |
| **Cut 2 (Iterated Deficit & Cook–Mertz Catalytic Reuse `贯`)** | Can `NM4_Sk` / `OR_3 ⋄ NM4_Sk` rebalancing or Cook–Mertz `r <- r + f(·)` reuse produce genuine compounding log-leaf collapse $\Delta_{\log L}(t) = \omega(1)$ on De Morgan formulas? | **KILLED (Strong Hypothesis); Clean Separation of Kraft Imbalance vs. DAG Space** | `OR_m ⋄ NM4_Sk` achieves $\Delta_D = +1$ iff Kraft weight $5m \le 2^{\lceil \log_2(4m)\rceil}$ (`m in {3,5,6}`, failing at `m in {2,4,8}`), with exact `L = 4m` ($\Delta_{\log L} = 0$). Iterated `NM4_Sk^{⋄ t}` (`t=1..5`) locks `W(t) = (4*8^t + 3)/7` (`W/2^{3t} -> 0.571442`), `D_ro = 3t` ($\Delta_{D,\mathrm{ro}} = 0$), `L = 4^t` ($\Delta_{\log L} = 0$); `(OR_3 ⋄ NM4_Sk)^{⋄ t}` (`t=1..4`) locks `D_ro = 4t`, `L = 12^t` ($\Delta_{\log L} = 0$). Balanced-inner `OR_5 ⋄ MAJ_3` ($n=15$) also achieves `Delta_D = +1` (`D=5<6`, `L=25`) purely via Kraft imbalance ($5\cdot 6=30\le 32$). Meanwhile `Parity_3^{⋄ t}` (`t=1..6`, Rychkov `L = 10, 88, 784, 7360, 60544, 595456`) decays at rate `log2(10/9) = 0.152003` solely from arity-3 rounding (`Parity_2^{⋄ t}` has `Delta = 0`). Cook–Mertz 3-register catalytic tree evaluation over $\mathbb{Z}_2, \mathbb{Z}_3$ (`h=2..4`, `3,360` verified runs) uses `3` registers & `0` erasures via $O(6^h)$ leaf reads, whereas unfolding DAG/catalytic reuse (`Parity_m ⋄ NM3_Bal`) into De Morgan trees explodes exponentially (`9*2^m - 12`, `15.667x` at `m=6`) or hits irreducible quadratic $\mathrm{Khr} = 4m^2$. |
| **Cut 3 (`K^t` Asymmetry, Six-Wall Executable Filter & Physical BGK)** | Where does equal-fuel `K^t` asymmetry stall before $\mathbf{P} \neq \mathbf{NP}$, which techniques survive all 6 walls, and what does 2D physical locality add to `BGK1`? | **VERIFIED BOUNDARIES (Zero-Axiom Physical BGK Upgraded to $\Omega(L)$; 9/12 Candidates Rejected)** | Across $n \in \{8,10,12\}$, `gf2_linear` has `max_single_bit_mi = 0.0` yet is inverted `100%` by $\mathbb{F}_2$ Gaussian elimination, while `feistel_8r` suppresses single-bit MI to `0.001456` ($n=12$) and drops 16-seed blind `boundedInverse` recovery to `0.003906` (`16/4096`) at $H(Y\mid X)=H(X\mid Y)=0$—missing 4 intermediate links to $\mathbf{P} \neq \mathbf{NP}$. Executable Six-Wall filter verifies **Wall 5 (HJKP Convexity)** (`Parity_3` `L=10 > N^2=9 > 2N=6`; `Parity_9` `L in [82,88] > 81 > 18`) and **Wall 6 (Cook–Mertz Catalytic $\mathbb{Z}_7$ $h=2..4$)** (`0` extra clean data bits vs naive `6,9,12` clean bits, `100%` garbage restoration). Only `ExactFormulaLeaves` ($\mathbf{NC}^1$ only), `DynamicO1ST` (open $\mathbf{P} \not\subseteq \mathbf{NC}^1$ conjecture), and `ResourceBounded_Kt` ($\mathrm{OWF} \leftrightarrow \mathrm{Avg}\text{-}K^t$ seam) avoid outright rejection. Physical 2D nearest-neighbor BGK gives $|B_1(T)| = 2T^2 + 2T + 1$, forcing physical time **$T \ge L/2 = \Omega(L)$** (`T=64` vs quantum `5`, `12.8x` at $L=128$) to beat $3/4$, while Bekenstein packing blocks $O(1)$ $2^n$-gate brute force but leaves $\mathrm{poly}(n)$ 1D TMs unobstructed. |
| **Audit (`KRW1` Rule-1 Precision + Six-Wall Spec)** | Were any claims in the Dec 5 `KRW1` docs overstated or missing literature attribution? | **CONFIRMED 3 CALIBRATIONS** | (1) Exact KW leaf count $L(R)$ itself is sub-additive and $=1$ on leaves yet hits $\Omega(2^N/\log N)$ (and CKM STACS 2025 breaks $N^2$ without single-trajectory walks); only **convex** measures (HJKP 2010) and our `O1`–`O6`/`SC4`/`H2` families stall at $O(N^2)$. (2) `SC7` (`f ⋄ IP_{2r}`) $N^{3-o(1)}$ exponent comes directly from the $y=1^r \Rightarrow \mathrm{Parity}_r$ restriction + Dinur–Meir 2018 (our contribution is exact $2r^2$ reversible coupling under $\mu^{\otimes r}$). (3) `P1` (`M_compat`) re-derives and formalizes Laplante–Lee–Szegedy (2006) adversary composition inside `DonskerVaradhan` (cf. Filmus–Meir–Tal 2021). Ready-to-apply charter/synthesis diffs written in [six-wall-charter-and-calibration.md](six-wall-charter-and-calibration.md). |

---

## 2. Structural Map of What Actually Works vs. What Collapses

```mermaid
flowchart TD
    Q["Target Separation Question"] --> NC0["Bounded Fan-In / 2D Physical Locality (Light Cone)"]
    Q --> NC1["De Morgan Formula Depth (P vs NC^1 via KW Duality)"]
    Q --> P["General Circuits / Time (P vs NP, P vs BQP)"]

    NC0 --> BGK["BGK1 Lean: O(1) Quantum vs Omega(log L) Abstract NC^0"]
    NC0 --> PHYS["Physical 2D BGK Corollary: O(1) Quantum vs Omega(L) Wall-Clock (T >= L/2)"]

    NC1 --> W5["Wall 5 (HJKP Convexity): Convex/Uniform-Fiber/H2 Measures Cap at N^2"]
    W5 --> DYN["Surviving Crack: Dynamic theta=inf Walk (O1-ST) + Non-Convex 2-Stage Switch"]
    DYN --> CUT1["Cut 1 Diagnosis: Fixed-D Conservation Kills Per-D Drift on M_eq; Needs Resampling or Direct Outer Progress"]
    CUT2["Cut 2 Diagnosis: Rebalancing (OR_3 ⋄ NM4_Sk, OR_5 ⋄ MAJ_3) Gives 0 Log-Leaf Deficit; Catalytic DAG Reuse != Tree Compression"] -.-> W6["Wall 6 (Cook-Mertz Catalytic Mirror): TreeEval in 0 Extra Clean Z_m Bits"]

    P --> KT["Surviving Meta-Complexity Track: Resource-Bounded Kt vs Shannon Symmetry"]
    KT --> MISS["4 Missing Links: Clocked TM Sim -> Prefix Search -> Liu-Pass OWF<->Avg-Kt -> Worst-to-Avg Reduction"]
    W14["Walls 1-4 (BGS, Easy Control 2-SAT/3-XOR/1-in-3, Natural Proofs 74.6%, Grenet det_7=perm_3)"] -.-> P
```

---

## 3. Clean Ledger of Pre-Registered Boundary Rules (`AGENTS.md` Rules 1 & 2)

1. **No False Escalation:**
   - 2D physical light-cone separation ($\Omega(L)$ vs. $O(1)$) and Bekenstein volume/area bounds block sub-linear hardware and $O(1)$-time $2^n$-state brute force, **never** polynomial-time 1D Turing machines solving `SAT`.
   - Cut 2's depth deficits (`OR_3 ⋄ NM4_Sk`, `OR_5 ⋄ MAJ_3`) are strictly 1-shot Kraft tree-imbalance recovery ($\Delta_{\log L} = 0$) and do not challenge KRW or separate $P$ from $NC^1$.
2. **Real Cracks Worth Pursuing (If Reopened Later):**
   - **Short-term Unconditional Quantum Circuit Track:** Extending `BGK1` with the 0-axiom 2D physical light-cone corollary (`T >= L/2` vs quantum `5`) — low cost, pure gain; or attacking `QNC^0` vs. `AC^0` (WKST 2019).
   - **Formula Frontier (`O1-ST`, up to $P \not\subseteq NC^1$):** Any follow-up to Cut 1 must avoid locking into a fixed $w_0(D)$ reservoir (`D_KL` absorbs `H(D)`); it needs dynamic side-block re-randomization or direct outer hardness accounting that passes **Killer Test 2 (`XOR_2 ⋄ MAJ_3` `M_eq`)**.
   - **Long-term $\mathbf{P} \neq \mathbf{NP}$ Track (`ResourceBounded_Kt`):** Explicitly blocked by the 4-link Missing Middle between `CB4`'s finite `boundedInverse` theorem and Liu–Pass / worst-case-to-average-case reductions.
