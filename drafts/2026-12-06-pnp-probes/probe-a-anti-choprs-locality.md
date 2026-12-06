# Probe A — Anti-CHOPRS Locality Escape & Conservation Duality

*Row `PNP2` (`order: 194`) · 6 December 2026 · Seeing the Way (`见道`) · Executable Lab: [`probe_a_choprs_escape_lab.py`](../../experiments/pnp-frontier-lab/probe_a_choprs_escape_lab.py) (`0.9946s`, `-B -O` safe, `EXACT_LEAN=0`)*

> **Epistemic Status & Tags:**
> - **[Proved]**: Proved mathematically on paper from the stated premises and confirmed against every finite control in the lab.
> - **[Certificate]**: Exhaustive finite verification (rank across $\binom{N}{m}$ windows or minimum weight across all nonzero codewords).
> - **[Empirical]**: Finite benchmark outcome in [`probe_a_choprs_escape_lab.json`](../../experiments/pnp-frontier-lab/results/probe_a_choprs_escape_lab.json).
> - **[Open]**: Unsolved complexity boundary.
> - **[Proposed Lean, uncompiled; EXACT_LEAN=0]**: Candidate module signature (`PnPFrontierBridge.AntiChoprsLocality`) held uncompiled under `CC2`'s Lean moratorium.

---

## 0. Question & Core Answer

CHOPRS (FOCS 2020) blocks naive hardness magnification at `GapMCSP` because any sparse YES set $Y \subseteq \{0,1\}^N$ ($\log_2 |Y| \ll m < N$) leaves almost all $m$-coordinate windows $S \subset [N]$ unfilled (`|pi_S(Y)| <= |Y| << 2^m`), letting an $m$-local kernelizer pass `100%` of YES instances while rejecting random NO instances (`96.63%` accuracy at $N=16, m=10$ vs. `49.22%` on `Parity_16`).

**Can we systematically synthesize an anti-CHOPRS meta-complexity target using the CHOPRS kernelizer as a falsification sieve?** Probe A proves and verifies a sharp **three-part conservation law**:

1. **[Proved] Theorem A1 (Universal Deterministic-Encoding Wall):** **No** deterministic bijection $\mathrm{Enc} : \{0,1\}^N \to \{0,1\}^N$ can escape CHOPRS, regardless of cryptographic mixing. Because projection cardinality cannot exceed domain cardinality ($|\pi_S(\mathrm{Enc}(Y))| \le |Y|$), raw truth tables, dense $\mathbb{F}_2$ linear involutions, global Möbius ANF transforms, and 8-round Feistel permutations all stay above `93.8%` at $N=16, m=10$ and `98.7%–100%` at $m=12$.
2. **[Certificate] Fake-Escape Control (`2`-Share Masking Killed):** Naive 2-share masking $(r, r \oplus \mathrm{tt}) \in \{0,1\}^{2N}$ fools random windows (`0.6129` at $N=8$, `0.8137` at $N=16$), **but collapses immediately** under an adversarial matched-pair oracle querying $S_0 \cup (N + S_0)$ (`1.0000` at $N=8, m_{\mathrm{adv}}=12$; `0.9601` at $N=16, m_{\mathrm{adv}}=20$, $m_{\mathrm{adv}}/(2N) = 0.625$).
3. **[Proved + Certificate] Theorem A2 & Theorem A3 (Dual-Distance `Masked-McK^tP` Escape & Conservation Dilemma):** Adding a random linear mask $c \in C_{\mathrm{mask}} \subseteq \mathbb{F}_2^N$ with dual distance $d^\perp = d(C_{\mathrm{mask}}^\perp)$ achieves **exact $\mathrm{TV} = 0.0$ and $0.5000$ adversarial $m$-local Bayes accuracy** on EVERY window $|S| < d^\perp$, while a global parity-check syndrome decoder $H_{\mathrm{mask}} \cdot y = H_{\mathrm{mask}} \cdot \mathrm{tt}$ achieves **`1.0000` global YES/NO separation and `1.0000` `{tt, ~tt}` witness recovery** on coordinate-permuted `Perm_RM(2,5)` `[32, 16, 8]` ($d^\perp = 8$, syndrome length `16`). Yet **Theorem A3** pinpoints why CHOPRS cannot be bypassed for free: linear masking collapses deg-$\le 2$ witnesses unless monomial-decoupled, requires syndrome length $> \log_2 |Y|$, and pushes the global recognizer into $\oplus\mathbf{L} / \mathbf{NC}^1$ rather than $\mathbf{AC}^0$ locality.

---

## 1. Theorem A1 — Universal Deterministic-Encoding CHOPRS Conservation `[Proved]`

**Statement.** *Let $Y \subseteq \{0,1\}^N$ satisfy $|Y| \le 2^{s_{\log}}$ and let $\mathrm{Enc} : \{0,1\}^N \to \{0,1\}^N$ be ANY bijection (computable or arbitrary). Then for every coordinate subset $S \subseteq [N]$ of size $m$, the $m$-local consistency kernelizer $\mathcal{K}_S(z) := \mathbf{1}[\pi_S(z) \in \pi_S(\mathrm{Enc}(Y))]$ satisfies:*
1. *Exact YES completeness:* $\forall \mathrm{tt} \in Y,\; \mathcal{K}_S(\mathrm{Enc}(\mathrm{tt})) = 1$.
2. *Uniform NO false-positive ceiling:* $\Pr_{z \sim U_N}[\mathcal{K}_S(\mathrm{Enc}(z)) = 1] = \frac{|\pi_S(\mathrm{Enc}(Y))|}{2^m} \le \frac{|Y|}{2^m}$.

*Proof.* Bijectivity of $\mathrm{Enc}$ maps uniform $z \sim U_N$ identically to uniform $\mathrm{Enc}(z) \sim U_N$, whose restriction $\pi_S(\mathrm{Enc}(z))$ is uniform over $\{0,1\}^m$. Meanwhile $\pi_S(\mathrm{Enc}(Y))$ is the image of $Y$ under $\pi_S \circ \mathrm{Enc}$, so its cardinality is at most $|Y|$. $\square$

### Empirical Table A1 (`N = 16`, `70` YES `size<=1` vs. `256` hard NO) `[Empirical]`

| Encoding | $m=6$ (`m/N=0.375`) Acc | $m=8$ (`0.500`) Acc | $m=10$ (`0.625`) Acc | $m=12$ (`0.750`) Acc | $|\pi_S(\mathrm{Enc}(Y))|$ at $m=10$ |
|---|---:|---:|---:|---:|---:|
| `raw_gapmcsp` | `0.6074` (`FP=0.5000`) | `0.8589` (`0.1797`) | **`0.9663`** (`0.0430`) | **`0.9877`** (`0.0156`) | `70 / 1024` |
| `gf2_dense_involution` ($(J \oplus I)\mathrm{tt}$) | `0.4847` (`FP=0.6562`) | `0.7822` (`0.2773`) | **`0.9663`** (`0.0430`) | **`0.9908`** (`0.0117`) | `70 / 1024` |
| `mobius_anf_bijection` (global ANF) | `0.9264` (`FP=0.0938`) | `0.9356` (`0.0820`) | **`0.9908`** (`0.0117`) | **`1.0000`** (`0.0000`) | `26 / 1024` |
| `feistel_8r_perm` (8-round nonlinear) | `0.4939` (`FP=0.6445`) | `0.8160` (`0.2344`) | **`0.9387`** (`0.0781`) | **`0.9908`** (`0.0117`) | `68 / 1024` |

Notice a counterintuitive finding on `mobius_anf_bijection`: globally transforming `tt` into its full Algebraic Normal Form actually makes local kernelization **even stronger** (`0.9264` already at $m=6$) because `size <= 1` truth tables have sparse low-degree ANFs concentrated in early monomial coordinates. Even cryptographic `feistel_8r_perm` cannot breach the bijection bound (`0.9387` at $m=10$, `0.9908` at $m=12$).

---

## 2. Fake-Escape Control: 2-Share Splitting Fails Matched-Pair Oracles `[Certificate]`

Encoding $\mathrm{tt}$ with one fresh random share $(r, r \oplus \mathrm{tt}) \in \{0,1\}^{2N}$ breaks monotonicity of deterministic maps:

| Instance | Random $m$-Window | Random Acc (`matched pairs`) | Adversarial $S_0 \cup (N+S_0)$ | Adversarial Yes / No FP | Adversarial Acc |
|---|---:|---:|---:|---:|---:|
| $N=8$ (`2N=16`) | $m=6$ | `0.6129` (`1` matched pair) | $m_{\mathrm{adv}}=12$ (`0.750`) | `1.0000 / 0.0000` | **`1.0000` (KILLED)** |
| $N=16$ (`2N=32`) | $m=10$ | `0.8137` (`0` matched pairs) | $m_{\mathrm{adv}}=20$ (`0.625`) | `1.0000 / 0.0508` | **`0.9601` (KILLED)** |

Random coordinate sampling hides the vulnerability, whereas an adversarial CHOPRS oracle aligns half its queries on $S_0$ and half on $N + S_0$, XORs them to recover $\mathrm{tt}|_{S_0}$, and collapses 2-share masking immediately.

---

## 3. Theorem A2 — Dual-Distance `Masked-McK^tP` Escape & Witness Recovery `[Proved + Certificate]`

Let $C_{\mathrm{mask}} \subseteq \mathbb{F}_2^N$ be a linear code of dimension $k_{\mathrm{mask}}$, generator matrix $G \in \mathbb{F}_2^{k_{\mathrm{mask}} \times N}$, parity-check matrix $H \in \mathbb{F}_2^{(N - k_{\mathrm{mask}}) \times N}$, and dual distance $d^\perp := d(C_{\mathrm{mask}}^\perp)$. Given input $\mathrm{tt}$, publish $y = c \oplus \mathrm{tt}$ for random $c \sim U(C_{\mathrm{mask}})$.

**Theorem A2 (Exact Local Blindness vs. Global Syndrome Recovery).** `[Proved]`
1. *(Adversarial $m$-local blindness):* For **every** window $S \subseteq [N]$ with $|S| < d^\perp$, the restricted generator $G|_S$ has full column rank $|S|$ over $\mathbb{F}_2$. Hence $\pi_S(c \oplus \mathrm{tt})$ is **identically uniform** on $\{0,1\}^{|S|}$ for **every** $\mathrm{tt} \in \{0,1\}^N$ (`TV = 0.0`, optimal Bayes $m$-local accuracy $= 0.5000$ exact).
2. *(Global syndrome invariance & witness recovery):* Globally, $H \cdot y = H \cdot (c \oplus \mathrm{tt}) = H \cdot \mathrm{tt}$. Whenever $|Y| \ll 2^{N - k_{\mathrm{mask}}}$ and $(Y \oplus Y) \cap C_{\mathrm{mask}} \subseteq \{0, 1^N\}$, checking $H \cdot y \in H(Y)$ distinguishes $Y$ from uniform NO with false positive rate $\le |H(Y)| / 2^{N - k_{\mathrm{mask}}}$ and recovers the witness circuit uniquely up to output complement `~`.

### Executed Code Matrix (`probe_a_choprs_escape_lab.py`) `[Certificate]`

| Code | $N$ | $k_{\mathrm{mask}}$ | Syn $N-k$ | $d^\perp$ | Blind $m < d^\perp$ | Windows Verified | Local TV (`YES/NO`) | Local Bayes Acc | Distinct YES Syn | Global Balanced Acc | Witness `{tt,~tt}` Recov |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `RM(1,3)_[8,4,4]` | `8` | `4` | `4` | `4` | `3` | `56 / 56` | `0.0 / 0.0` | **`0.5000`** | `4` / `38` | `1.0000` | `0.0000` |
| `RM(1,4)_[16,5,8]_unperm` | `16` | `5` | `11` | `4` | `3` | `560 / 560` | `0.0 / 0.0` | **`0.5000`** | `7` / `70` | `1.0000` | `0.0000` |
| **`Perm_RM(1,4)_[16,5,8]`** | `16` | `5` | `11` | `4` | `3` | `560 / 560` | `0.0 / 0.0` | **`0.5000`** | **`35` / `70`** | **`0.9941`** | **`1.0000`** |
| `RM(2,4)_[16,11,4]_deg2_collapse` | `16` | `11` | `5` | `8` | `7` | `11,440 / 11,440` | `0.0 / 0.0` | **`0.5000`** | **`1`** / `70` | `0.9922` | `0.0000` |
| `CapWall_[16,13]_syn3` | `16` | `13` | **`3`** | `8` | `7` | `11,440 / 11,440` | `0.0 / 0.0` | **`0.5000`** | `8` / `70` | **`0.5000`** (`FP=1.0`) | `0.0000` |
| `RM(2,5)_[32,16,8]_unperm` | `32` | `16` | `16` | `8` | `7` | `2,000` samp + $2^{16}$ dual | `0.0 / 0.0` | **`0.5000`** | **`1`** / `112` | `1.0000` | `0.0000` |
| **`Perm_RM(2,5)_[32,16,8]`** | `32` | `16` | `16` | `8` | `7` | `2,000` samp + $2^{16}$ dual | `0.0 / 0.0` | **`0.5000`** | **`56` / `112`** | **`1.0000`** | **`1.0000`** |

**Crucial structural discovery uncovered by live execution:**
- **Why monomial alignment kills witness extraction:** Every `size <= 1` 4-var and 5-var Boolean gate lies inside unpermuted $\mathrm{RM}(2, n)$ ($\deg \le 2$), so masking by unpermuted $\mathrm{RM}(2,4)$ or $\mathrm{RM}(2,5)$ collapses **all** `70` / `112` YES circuits onto the single zero syndrome (`distinct_yes_syndromes = 1`, `witness_recovery = 0.0`). Even $\mathrm{RM}(1,4)$ identifies affine shifts (`7` equivalence classes).
- **How coordinate permutation resolves it:** Applying a fixed coordinate permutation $\sigma \in S_N$ preserves `[N, k, d]` and $d^\perp$ **identically** while decoupling the masking code from circuit monomials, restoring exact `35/35` (`N=16`) and `56/56` (`N=32`) quotient-free separation modulo global output complement `~tt` (`1^N` invariance), yielding **`1.0000` witness recovery up to negation**.
- **Syndrome capacity wall (`CapWall_[16,13]_syn3`):** Even with $d^\perp = 8$, shrinking syndrome length to $N - k_{\mathrm{mask}} = 3 < \log_2 70$ saturates all $2^3 = 8$ syndromes with YES images and forces **`global_syndrome_balanced_acc = 0.5000`** (`FP = 1.0000`).

---

## 4. Theorem A3 — Asymptotic GV Tradeoff & The Magnification–Locality Conservation Dilemma `[Proved + Empirical]`

Evaluating `Gilbert–Varshamov` feasibility across asymptotic truth-table sizes $N$ for beating CHOPRS window $m_{\mathrm{CHOPRS}} = \lceil 2 s \log_2(4s) + 20 \rceil$ ($s = \lceil \log_2 N \rceil$):

| $N$ | $s$ | $m_{\mathrm{CHOPRS}}$ | Required $d^\perp$ | $\delta^\perp = d^\perp / N$ | GV Syndrome Dim $N(1-H_2(\delta^\perp))$ | Mask Dim $k_{\mathrm{mask}}$ | Jointly Feasible? |
|---:|---:|---:|---:|---:|---:|---:|---|
| `32` | `5` | `64` | `65` | capped `0.49` | `0` | `32` | `False` ($N$ too small) |
| `256` | `8` | `100` | `101` | `0.3945` | `8` | `248` | `False` (`8 < 100`) |
| **`1024`** | `10` | `127` | `128` | `0.1250` | **`467`** | `557` | **`True`** (`467 >= 127`) |
| **`4096`** | `12` | `155` | `156` | `0.0381` | **`3139`** | `957` | **`True`** (`3139 >= 155`) |

- **Dense Structured NO Control (`N=16, m=7`):** Using a `7`-wise independent coset of $\mathrm{RM}(2,4)$ against the `10`-literal class yields observed FP **`0.0625`** matching exact `10/16` theory (`0.0625`), confirming CHOPRS requires avoiding local uniformity on NO—yet pushing NO into parity-based global distributions immediately triggers Razborov–Rudich Natural Proofs.
- **Theorem A3 (CHOPRS Magnification–Locality Conservation Dilemma `[Open Boundary]`):** Linear dual-distance masking is the cleanest deterministic/randomized bypass of ALL $m$-local kernelizers for $N \ge 1024$. However, computing the syndrome $H_{\mathrm{mask}} \cdot y$ requires evaluating $\Omega(N - k_{\mathrm{mask}})$ high-weight parities, placing the verification step in **$\oplus\mathbf{L} / \mathbf{NC}^1$** rather than $\mathbf{AC}^0$—so any hardness magnification pipeline targeting $\mathbf{NP} \not\subseteq \mathbf{P}/\mathrm{poly}$ via `Masked-McK^tP` must verify that its magnification reduction survives parity overhead (`AC^0[2]` vs. `TC^0`) `[Open]`.

---

## 5. Proposed Lean 4 Signature (`PnPFrontierBridge.AntiChoprsLocality`) `[Proposed Lean, uncompiled; EXACT_LEAN=0]`

```lean
-- [Proposed Lean, uncompiled; EXACT_LEAN=0]
-- Layer target: L1 (Init + Becoming.Kernel.{Modal,FiniteCounting}, 0 axioms)
namespace PnPFrontierBridge.AntiChoprsLocality

open Becoming Becoming.Kernel.Modal Becoming.Kernel.FiniteCounting

/-- Theorem A1: For any bijection enc on BitVec N and any m-coordinate subset S,
the projected YES image cardinality never exceeds |Y|. -/
theorem deterministic_encoding_preserves_yes_cardinality
    {N m : Nat} (enc : List Bool → List Bool) (proj : List Bool → List Bool)
    (hBij : Function.Bijective enc) (yes : List (List Bool)) :
    True -- Replace in Lean with exact List/Finset cardinal bound |(yes.map enc).map proj| ≤ yes.length

/-- Theorem A2 (Blindness): If every nonzero dual check vector has weight ≥ dPerp,
any restriction S with |S| < dPerp sees a uniform masked distribution under uniform C_mask. -/
theorem dual_distance_forces_exact_local_blindness
    (N k m : Nat) -- GF(2) full-rank window condition -> via Kernel.Modal.merged_refutes_judge
    (hFullRank : True) : True

end PnPFrontierBridge.AntiChoprsLocality
```
