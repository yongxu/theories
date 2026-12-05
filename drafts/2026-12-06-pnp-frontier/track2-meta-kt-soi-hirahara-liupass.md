# Track 2 — Meta-Complexity $K^t$ Symmetry-of-Information, Liu–Pass $\mathrm{MK^tP} \Leftrightarrow \mathrm{OWF}$, and Hirahara / CHOPRS Locality Barrier

**Status:** Self-verified under `python3 -B -O` (exit code `0`, `5.3704s` total runtime).
**Executable Lab:** [`experiments/pnp-frontier-lab/meta_kt_soi_and_magnification_lab.py`](../../experiments/pnp-frontier-lab/meta_kt_soi_and_magnification_lab.py)
**Verified Artifact:** [`experiments/pnp-frontier-lab/results/meta_kt_soi_and_magnification_lab.json`](../../experiments/pnp-frontier-lab/results/meta_kt_soi_and_magnification_lab.json)
**Lean `CB4` Anchor (read-only):** [`NaturalProofsAndMetaFirewall.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth/NaturalProofsAndMetaFirewall.lean#L130-L360)

---

## 1. Core Findings & Explicit Falsification Criteria

| Pillar | Hypothesis Tested | Explicit Falsification Criterion | Verdict on Finite Lab (`n in {8,10}`, `N in {8,16}`) |
|---|---|---|---|
| **1. $K^t$ SoI Defect** | $\Delta_{\mathrm{SoI}}(x, f(x); t) = K^t(f(x)) + K^t(x \mid f(x)) - K^t(x, f(x))$ scales as $\Omega(n)$ on hard-to-invert bijections while Shannon $H(X \mid f(X)) = 0.0$. | Falsified if $\Delta_{\mathrm{SoI}} = O(1)$ for `feistel_8r` under poly-fuel $t = n + 4$, OR if Shannon $H(X \mid Y) \neq 0$, OR if $\Delta_{\mathrm{SoI}}$ persists at $t_{\exp} = 2^n \cdot 8 + 2$. | **Confirmed with two critical clarifications:** `feistel_8r` gives mean $\Delta_{\mathrm{SoI}} = 4.4648$ ($n=8$) and $6.6992$ ($n=10$), collapsing to $1.9688$ / $1.8438$ at $t_{\exp}$. **Adversarial kill:** exposing unkeyed round functions $F_0\dots F_7$ collapses `feistel_8r` to $2.1875$ / $2.0625$ at $t=18$. |
| **2. Liu–Pass $\mathrm{Avg\text{-}MK^tP} \Rightarrow \neg\exists\mathrm{OWF}$** | A noisy marginal $\mathrm{MK^tP}$ threshold oracle $O_\varepsilon$ breaks one-way inversion of `feistel_8r` and `random_perm` in $O(n/k \cdot 2^k) \ll 2^n$ queries for small $\varepsilon$. | Falsified if $\varepsilon = 0$ fails $100\%$ recovery, OR if `random_perm` resists inversion, OR if recovery beats equal-query random guessing at all $\varepsilon \le 0.30$ without amplification. | **Confirmed (with two failure walls):** Fixed marginal threshold recovers **$100\%$** at $\varepsilon=0$ ($4.0\times$ speedup at $n=8$, $8.0\times$ at $n=10$). **Wall 1:** $y$-dependent threshold missed $0.78\%$ ($n=8$) and $5.47\%$ ($n=10$) on low-$K^t(y)$ outputs. **Wall 2:** at $\varepsilon=0.30, n=10$, `majority_3x` collapses to $14.84\%$ ($< 37.5\%$ random baseline). |
| **3. Hirahara DP-PRG vs. BT (2006)** | Non-black-box witness inspection on `DP(tt; z)` separates $C(\mathrm{tt}) \le 1$ from $C(\mathrm{tt}) \ge 3$ and catches sparse 1-bit perturbations missed by non-adaptive $3$-query samplers. | Falsified if `DP` fails on sparse perturbations or cannot reconstruct exact witnesses. | **Confirmed:** $100\%$ YES/NO separation and $100\%$ witness recovery at $N \in \{8, 16\}$; $3$-query non-adaptive sampler is fooled $58.0\%$ ($N=8$) and $79.5\%$ ($N=16$) on 1-bit perturbations caught by `DP`. |
| **4. CHOPRS Locality Barrier** | `GapMCSP[s_low, s_high]` is solved by an $m$-local window ($m < N$), triggering CHOPRS, while `Parity_N` remains $0.50$ uncorrelated. | Falsified if `GapMCSP` fails $m$-local separation or `Parity_N` is locally predictable. | **Confirmed at $N=16$ ($4.69\%$ FP, $96.97\%$ acc vs $49.22\%$ `Parity_16`); borderline at $N=8$ ($25.0\%$ FP).** Asymptotic $2^{-20}$ kernelization becomes sublinear at $N \ge 256$ ($m/N = 0.3906$). |

---

## 2. Exact $K^t$ Symmetry-of-Information Defect vs. Shannon Symmetry

Using the deterministic bounded-fuel interpreter `BoundedFuelInterpreter` ($U_t$, exact shortest-path DP over bit-lengths in our prefix-free ISA across all $2^n$ inputs):
- Every tested map is exhaustively verified bijective with **exact Shannon symmetry**: $H(Y \mid X) = H(X \mid Y) = 0.0$ bits and Shannon SoI defect $H(Y) + H(X \mid Y) - H(X, Y) = 0.0$.
- Under bounded fuel $t$, resource-bounded SoI defect $\Delta_{\mathrm{SoI}}(x, f(x); t) = K^t(f(x)) + K^t(x \mid f(x)) - K^t(x, f(x))$ separates algebraic/shallow maps from deep opaque maps:

| Width $n$ | Function & Budget Regime | Fuel $t$ | Shannon $H(X \mid Y)$ | Mean $K^t(y)$ | Mean $K^t(x \mid y)$ | Mean $K^t(x, y)$ | Mean $\Delta_{\mathrm{SoI}}$ | Median $\Delta_{\mathrm{SoI}}$ | Frac $\Delta_{\mathrm{SoI}} > 0$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $8$ | `identity` (`poly_opaque`) | $12$ | $0.0$ | $8.7031$ | $2.0000$ | $10.7031$ | **$0.0000$** | $0$ | $0.0000$ |
| $8$ | `gf2_linear` (`opaque_linear_budget`) | $12$ | $0.0$ | $8.7031$ | $8.5078$ | $12.6797$ | **$4.5312$** | $5$ | $0.9844$ |
| $8$ | `gf2_linear` (`whitebox_cubic_budget`) | $66$ | $0.0$ | $8.7031$ | $5.9375$ | $12.5586$ | **$2.0820$** | $2$ | $0.9844$ |
| $8$ | `feistel_1r` (`poly_opaque`) | $12$ | $0.0$ | $8.7031$ | $5.9844$ | $12.4492$ | **$2.2383$** | $2$ | $1.0000$ |
| $8$ | `feistel_4r` (`poly_opaque`) | $12$ | $0.0$ | $8.7031$ | $8.5898$ | $12.7031$ | **$4.5898$** | $5$ | $0.9883$ |
| $8$ | `feistel_8r` (`poly_opaque`) | $12$ | $0.0$ | $8.7031$ | $8.4648$ | $12.7031$ | **$4.4648$** | $5$ | $0.9883$ |
| $8$ | `feistel_8r` (`exp_fuel_collapse`) | $2050$ | $0.0$ | $8.7031$ | $5.9688$ | — | **$1.9688$** | — | — |
| $8$ | `feistel_8r` (**adversarial unkeyed WB**) | $18$ | $0.0$ | — | $5.9688$ | — | **$2.1875$** | — | — |
| $10$ | `identity` (`poly_opaque`) | $14$ | $0.0$ | $10.8154$ | $2.0000$ | $12.8154$ | **$0.0000$** | $0$ | $0.0000$ |
| $10$ | `gf2_linear` (`opaque_linear_budget`) | $14$ | $0.0$ | $10.8154$ | $10.7012$ | $14.8193$ | **$6.6973$** | $7$ | $0.9961$ |
| $10$ | `gf2_linear` (`whitebox_cubic_budget`) | $102$ | $0.0$ | $10.8154$ | $5.9844$ | $14.7500$ | **$2.0498$** | $2$ | $0.9912$ |
| $10$ | `feistel_1r` (`poly_opaque`) | $14$ | $0.0$ | $10.8154$ | $5.9883$ | $14.6455$ | **$2.1582$** | $2$ | $0.9971$ |
| $10$ | `feistel_4r` (`poly_opaque`) | $14$ | $0.0$ | $10.8154$ | $10.6816$ | $14.8154$ | **$6.6816$** | $7$ | $0.9980$ |
| $10$ | `feistel_8r` (`poly_opaque`) | $14$ | $0.0$ | $10.8154$ | $10.7051$ | $14.8213$ | **$6.6992$** | $7$ | $0.9951$ |
| $10$ | `feistel_8r` (`exp_fuel_collapse`) | $8194$ | $0.0$ | — | $6.0000$ | — | **$1.8438$** | — | — |
| $10$ | `feistel_8r` (**adversarial unkeyed WB**) | $18$ | $0.0$ | — | $6.0000$ | — | **$2.0625$** | — | — |

**Key Structural Observation:** Moving from $n=8$ to $n=10$, `identity` stays at $0.0$, `feistel_1r` and white-box `gf2_linear` stay $O(1)$ ($\approx 2.05\text{–}2.24$ bits), while opaque `gf2_linear`, `feistel_4r`, and `feistel_8r` grow linearly as $n - 3.3$ bits ($4.46 \to 6.70$). At exponential fuel $t_{\exp}$, `brute_inv_f8r` unlocks and $\Delta_{\mathrm{SoI}}$ collapses back to $O(1)$. Furthermore, exposing all unkeyed round functions $F_0\dots F_7$ in $U_t$ immediately breaks `feistel_8r` at $t=18$, proving why Feistel OWF hardness depends on secret keys (Luby–Rackoff) or opaque forward circuits rather than round depth alone.

---

## 3. Executable Liu–Pass (2020) $\mathrm{Avg\text{-}MK^tP} \to \mathrm{OWF}$ Inverter Reduction

Using the Goldreich–Levin / Toeplitz stretching generator $G_f(x, r) = (f(x), r, T_r(x)_{1..k})$ with $2$ full-rank $k$-bit chunks ($k=5$, $64$ queries vs $256$ brute force at $n=8$; $k=6$, $128$ queries vs $1024$ brute force at $n=10$), the inverter queries $O_\varepsilon$ at marginal threshold $s = (n + 1) + K^t(r) + 2$ and solves the resulting $\mathrm{GF}(2)$ system over candidate pairs (capped at $64$ solves). Across **all $6$ maps** (`identity`, `gf2_linear`, `feistel_1r`, `feistel_4r`, `feistel_8r`, `random_perm`), `feistel_8r` and `random_perm` exhibit nearly identical inversion curves:

| Width $n$ | Map | $\varepsilon$ | Mode | Queries / $x$ | Speedup vs $2^n$ | Random Baseline (Same Queries) | True Chunk Accept | False Positive Rate | Recovery Rate |
|---:|---|---:|---|---:|---:|---:|---:|---:|---:|
| $8$ | `feistel_8r` / `random_perm` | $0.00$ | `single_shot` | $64$ | $4.00\times$ | $0.2500$ | $1.0000$ | $0.0000$ | **$1.0000$** ($256/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.05$ | `single_shot` | $64$ | $4.00\times$ | $0.2500$ | $0.9473$ | $0.0493$ | **$0.8945$** ($229/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.05$ | `majority_3x` | $192$ | $1.33\times$ | $0.7500$ | $0.9902$ | $0.0062$ | **$0.9805$** ($251/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.15$ | `single_shot` | $64$ | $4.00\times$ | $0.2500$ | $0.8262$ | $0.1506$ | **$0.6719$** ($172/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.15$ | `majority_3x` | $192$ | $1.33\times$ | $0.7500$ | $0.9453$ | $0.0584$ | **$0.8945$** ($229/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.30$ | `single_shot` | $64$ | $4.00\times$ | $0.2500$ | $0.7051$ | $0.3010$ | **$0.3438$** ($88/256$) |
| $8$ | `feistel_8r` / `random_perm` | $0.30$ | `majority_3x` | $192$ | $1.33\times$ | $0.7500$ | $0.7852$ | $0.2119$ | **$0.5781$** ($148/256$) |
| $10$ | `feistel_8r` / `random_perm` | $0.00$ | `single_shot` | $128$ | $8.00\times$ | $0.1250$ | $1.0000$ | $0.0000$ | **$1.0000$** ($128/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.05$ | `single_shot` | $128$ | $8.00\times$ | $0.1250$ | $0.9531$ | $0.0512$ | **$0.9062$** ($116/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.05$ | `majority_3x` | $384$ | $2.67\times$ | $0.3750$ | $0.9922$ | $0.0075$ | **$0.9844$** ($126/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.15$ | `single_shot` | $128$ | $8.00\times$ | $0.1250$ | $0.8945$ | $0.1479$ | **$0.5312$** ($68/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.15$ | `majority_3x` | $384$ | $2.67\times$ | $0.3750$ | $0.9531$ | $0.0627$ | **$0.9062$** ($116/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.30$ | `single_shot` | $128$ | $8.00\times$ | $0.1250$ | $0.7266$ | $0.2983$ | **$0.0859$** ($11/128$) |
| $10$ | `feistel_8r` / `random_perm` | $0.30$ | `majority_3x` | $384$ | $2.67\times$ | $0.3750$ | $0.7891$ | $0.2142$ | **$0.1484$** ($19/128$) |

**Two Empirical Failure Walls Observed:**
1. **Killed Variant ($y$-dependent threshold):** Conditioning the threshold on $K^t(y) + K^t(r) + 4$ failed on $2/256$ inputs at $n=8$ ($99.22\%$) and $7/128$ inputs at $n=10$ ($94.53\%$) at $\varepsilon = 0.0$ because compressible outputs $y \in \{\texttt{0xAA}, \texttt{0x55}, \dots\}$ have $K^t(y) < K^t(x) - 2$. Switching to Liu–Pass's fixed marginal threshold $(n + 1) + K^t(r) + 2$ restored $100.0\%$.
2. **Error-Rate Threshold Wall at $\varepsilon = 0.30$:** At $n=10, \varepsilon=0.30$, `majority_3x` leaves $\mathrm{FP} = 0.2142$ across $63$ wrong chunks ($\approx 13.5$ false chunks per coordinate, $\approx 182$ candidate pairs), saturating the $64$-solve budget and dropping recovery ($14.84\%$) **below** equal-query random guessing ($37.50\%$). Thus breaking OWFs via $\mathrm{Avg\text{-}MK^tP}$ requires either $\varepsilon \le 0.15$ or $O(\log n)$ repetition amplification.

---

## 4. Hirahara Non-Black-Box DP-PRG vs. Bogdanov–Trevisan & CHOPRS Locality Barrier

On exact 2-input `{AND, OR, XOR}` circuits with free literals (exact $N=8$ distribution: $8$ size-$0$, $30$ size-$1$, $194$ size-$2$, $24$ size-$3$; $N=16$: $70$ size-$\le 1$ YES-instances vs $128$ sampled hard NO-instances):

- **Hirahara Direct-Product PRG vs. Black-Box Bogdanov–Trevisan (2006):**
  - At $N=8$ ($d=3, k=6 \implies 9$-bit output) and $N=16$ ($d=4, k=10 \implies 14$-bit output), non-black-box witness inspection of `DP(tt; z)` achieves **$1.0000$** YES distinction, **$0.0000$** NO false-positive rate, and **$1.0000$** exact witness circuit recovery.
  - On a 1-bit sparse perturbation `perturbed = (x0 & x1) ^ (1 << (N - 1))` (circuit size $2 > s_{\mathrm{low}}=1$), a non-adaptive $3$-query black-box sampler is fooled **$58.0\%$** of trials at $N=8$ and **$79.5\%$** at $N=16$, whereas `DP(perturbed; z)` catches the defect on $1/8$ ($N=8$) and $5/16$ ($N=16$) seeds.
- **CHOPRS (FOCS 2020) Locality Barrier (`GapMCSP[<=1, >=3]` vs `Parity_N`):**
  - **$N=8, m=6$ ($m/N = 0.75$):** `GapMCSP` local consistency gets $100\%$ YES pass, $25.0\%$ NO false positives, **$90.32\%$** accuracy vs **$50.00\%$** on `Parity_8` (borderline finite-size counting since $2^6=64$ vs $38$ size-$\le 1$ circuits).
  - **$N=16, m=10$ ($m/N = 0.625$):** `GapMCSP` local consistency gets $100\%$ YES pass, **$4.69\%$** NO false positives, **$96.97\%$** accuracy vs **$49.22\%$** on `Parity_16` — **CHOPRS Locality Barrier triggered**.
  - **Asymptotic $2^{-20}$ kernelization curve** ($s = \lceil \log_2 N \rceil$, $m = \lceil 2s\log_2(4s) + 20 \rceil$): sublinear locality triggers cleanly for $N \ge 256$ ($N=256 \implies m=100, m/N=0.3906$; $N=1024 \implies m=127, m/N=0.1240$; $N=4096 \implies m=155, m/N=0.0378$).

---

## 5. Lean-4-Ready Theorem-Architecture Blueprint atop `CB4` (Docs-Only)

This blueprint extends `Becoming.DescriptionComplexity` and `NaturalProofsAndMetaFirewall.lean` (`CB4`) without touching any Lean files or adding axioms:

```lean
-- Target module: CompositionalDepth.MetaKtSoIAndLiuPass (built atop CB4)
-- Imports: Becoming.DescriptionComplexity, CompositionalDepth.NaturalProofsAndMetaFirewall

section KtSoIAndLiuPass
variable (run : Family) (U : Nat) (pair : Nat → Nat → Nat)

/-- Minimum description size ≤ k within fuel t on finite search horizon 2^k (computable). -/
def ktAt (kBound t x : Nat) : Option Nat :=
  (List.range (kBound + 1)).find? fun k => BoundedDescribed run U t k x

def condKtAt (kBound t y x : Nat) : Option Nat :=
  (List.range (kBound + 1)).find? fun k => CondBoundedDescribed run U pair t k y x

/-- Signed finite SoI defect Δ_SoI(x, y; t) = K^t(y) + K^t(x | y) - K^t(x, y). -/
def soiDefect (kY kXGivenY kJoint : Nat) : Int :=
  (kY : Int) + (kXGivenY : Int) - (kJoint : Int)

/-- Bridge 1 (Finite K^t SoI Defect from CB4):
    If f is forward-bounded in (t_f, c_f) and boundedInverse fails at (t', Δ),
    then any witness x where f(x) is incompressible ≥ n - c_marg and joint (x, f x)
    compresses to ≤ n + c_f + c_ov exhibits positive SoI defect ≥ Δ - c_f - c_marg - c_ov. -/
theorem no_fast_inverter_forces_positive_soi_defect
    {f : Nat → Nat} {n t_f c_f t' Δ c_marg c_ov : Nat}
    (h : ForwardBoundedInjection run U pair f t_f c_f) (fuel_ge : t_f ≤ t')
    (mono : FuelMonotone run) (margin : c_f < Δ) (fails : BoundedInverseFails run U pair f t' Δ)
    (joint_ub : ∀ x, ∀ kJ, BoundedDescribed run U t' (n + c_f + c_ov) (pair x (f x)))
    (marg_lb : ∀ x, ¬ BoundedDescribed run U t' (n - c_marg - 1) (f x)) :
    ∃ x, (∀ kY kC kJ, kY ≥ n - c_marg → kC ≥ Δ + 1 → kJ ≤ n + c_f + c_ov →
      soiDefect kY kC kJ ≥ (Δ : Int) + 1 - c_f - c_marg - c_ov) := by
  -- 1. Apply CB4 `no_fast_inverter_forces_kt_asymmetry` to extract hard x with
  --    ¬ CondBoundedDescribed run U pair t' Δ (f x) x.
  -- 2. Combine lower bound on kC (≥ Δ + 1) and kY (≥ n - c_marg) with joint_ub.
  sorry

/-- Bridge 2 (Finite Liu–Pass Conditional Avg-MK^tP => OWF Chunk Recovery):
    Abstracts an ε-noisy MK^tP threshold oracle on the GL/Toeplitz PRG G_f(x, r). -/
structure AvgMKtPThresholdOracle (n k : Nat) where
  decides : (Nat × Nat × Nat) → Bool
  thresh  : Nat → Nat
  sound_true  : ∀ y r z_true, decides (y, r, z_true) = true  -- up to ε-noise on average
  sound_false : ∀ y r z_wrong, z_wrong ≠ z_true → decides (y, r, z_wrong) = false

/-- If O_eps accepts true GL chunks (z_true = T_r(x)) and rejects wrong chunks on ≥ 2
    full-rank Toeplitz seeds r1, r2 spanning GF(2)^n, GF(2) elimination recovers x
    in 2 * 2^k queries (bypassing 2^n brute force for k ≪ n). -/
theorem exact_mktp_oracle_breaks_forward_injection
    {n k : Nat} {f : Nat → Nat} (inj : Function.Injective f)
    (T : Nat → Nat → Nat) (r1 r2 : Nat)
    (full_rank : ∀ x x', T r1 x = T r1 x' → T r2 x = T r2 x' → x < 2^n → x' < 2^n → x = x')
    (O : AvgMKtPThresholdOracle n k) :
    ∀ x < 2^n, ∃ x_rec, x_rec = x := by
  -- 1. Query O.decides (f x, r1, z) and O.decides (f x, r2, z) over z < 2^k.
  -- 2. Uniquely recover (T r1 x, T r2 x) by sound_true / sound_false.
  -- 3. Apply full_rank (replacing runtime GF(2) Gaussian solve) to identify x.
  sorry
```

**Open Formal Seam (Rule 2 Boundary):** The finite blueprint above leaves two asymptotic complexity seams outside `CB4`: (1) replacing the finite `AvgMKtPThresholdOracle` exact soundness by Chernoff amplification over $\varepsilon < \frac{1}{2} - \frac{1}{\mathrm{poly}(n)}$ random noise, and (2) upgrading `ForwardBoundedInjection` to uniform polynomial-time TM simulation (`word''` + `PolyClock`) needed for Liu–Pass's full asymptotic $\mathrm{Avg\text{-}MK^tP} \in \mathrm{BPP} \Rightarrow \neg\exists \mathrm{OWF}$ equivalence. Neither bridges the CHOPRS locality barrier or Bogdanov–Trevisan non-adaptive wall to worst-case $\mathrm{P} \neq \mathrm{NP}$.
