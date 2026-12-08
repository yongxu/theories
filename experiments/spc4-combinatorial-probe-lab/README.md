# Path B: SPC4 Combinatorial Probe Lab (`experiments/spc4-combinatorial-probe-lab/`)

*Independent Path B research & computational probe lab for the 4-dimensional Smooth Poincaré Conjecture (SPC4). Strictly local under `experiments/spc4-combinatorial-probe-lab/` (`AGENTS.md` Rules 1, 2, 6, 7).*

> **Epistemic Floor (Rules 1 & 2):** This lab has **not** proved or disproved the 4-dimensional Smooth Poincaré Conjecture ($\text{SPC}^4$), and no theorem in `Becoming.Kernel.*` or `OperationalSpace` entails $\text{SPC}^4$ or $\neg \text{SPC}^4$. Per `验 ⊭` (`FinitePrefixFirewall`), finite combinatorial checks never certify an infinite family of 4-manifolds, and per `Living Lenses`' **Irreducible Carrier Razor**, any genuine resolution of $\text{SPC}^4$ must carry the irreducible 4-dimensional smooth/topological carrier structure (Kirby handlebodies, Khovanov/skein lasagna modules, or gauge-theoretic moduli spaces) rather than abstract relational axioms alone.

---

## 1. Five-Wall Rejection Filter for $\text{SPC}^4$ Approaches

Any candidate argument, invariant, or search heuristic claiming traction on $\text{SPC}^4$ is rejected unless it explicitly confronts these five structural walls:

1. **Wall 1 · Dimensional Crunch ($n = 4$ Whitney & Weyl Gap):**
   - For $n \ge 5$, general-position 2-disks avoid each other ($2 + 2 < n$), enabling Whitney trick and $h$-cobordism. At $n = 4$, $2 + 2 = 4$ creates isolated double points; Casson handles restore topological control (Freedman 1982) only via infinite limits that destroy smoothness.
   - For $n = 3$, Weyl curvature vanishes identically (`weylComponents_three_eq_zero` in `LorentzianSpacetimeGravity.FourDimAndSyntheticTCD`), letting Ricci flow + Perelman's $\mathcal{W}$-entropy control singularities. At $n = 4$, Weyl curvature opens (`weylComponents_four_eq_ten`, $W^+ \oplus W^-$), admitting ALE bubbling and non-canonical Ricci-flow singularities.

2. **Wall 2 · Gauge-Theoretic Blindness at $b_2^+ = 0$ (`P1 FiberSplit`):**
   - Classical smooth 4-manifold invariants (Donaldson polynomials, Seiberg–Witten, Bauer–Furuta, Ozsváth–Szabó mixed invariants) require $b_2^+(X) \ge 1$ to avoid reducible solutions and wall-crossing ambiguity.
   - Every homotopy 4-sphere $X$ satisfies $H_2(X) = 0 \implies b_2^+(X) = b_2^-(X) = 0$, collapsing all standard closed-manifold gauge invariants into a single quotient fiber indistinguishable from $S^4$.

3. **Wall 3 · Wall Stabilization & Scalar-$s$ Kill Obstructions:**
   - Wall (1964) proved any exotic $S^4$ becomes diffeomorphic to $S^4$ after connected sum with finitely many $S^2 \times S^2$.
   - Manolescu–Marengon–Sarkar–Willis (MMSW, *Duke Math. J.* 2023) proved that generalized Rasmussen $s$-invariants in $\#^k(S^1 \times S^2)$ satisfy genus bounds inside Gluck-twisted homotopy 4-balls, killing plain $s$-invariant detection on Gluck twists.
   - Nakamura (2023) proved null-homologous adjunction obstructions in $\#^n \mathbb{CP}^2$ that ruled out the explicit 0-surgery candidate pairs from Manolescu–Piccirillo (2023) that could have been detected via $\mathbb{CP}^2$-trace embeddings and single-knot $s$.

4. **Wall 4 · Proving-True vs. Proving-False Asymmetry & Andrews–Curtis Hardness:**
   - Proving $\text{SPC}^4$ **true** requires canceling *every* homotopy 4-sphere handle diagram, entangled with the open **Andrews–Curtis Conjecture** (specifically $AK(3) = \langle x, y \mid xyx = yxy, x^3 = y^4 \rangle$ at relator length $13$).
   - Proving $\text{SPC}^4$ **false** requires only *one* explicit homotopy 4-sphere $X$ plus *one* smooth invariant penetrating $b_2^+ = 0$ (e.g., knot traces + cabled Khovanov / $\mathfrak{gl}_2$ skein lasagna modules of Morrison–Walker–Wedrich and Ren–Willis, or nonabelian monopoles).

5. **Wall 5 · Formal Statement-Alignment Trap:**
   - Formalizing 4-manifold topology in Lean 4 without full Mathlib Kirby calculus or elliptic PDE moduli infrastructure risks subtle definition drift (proving an easier surrogate statement than standard smooth diffeomorphism to $S^4$).

---

## 2. Pre-Registered Hypotheses & Defeaters

- **H1 (Single-Knot Scalar-$s$ & Characteristic-Split Ceiling):** Across small pretzel families $P(3,-3,-n)$, 3/4-braid ribbon candidates, and classical mutant pairs (`11n34` Conway vs. `11n42` Kinoshita–Terasaka), single-knot scalar Rasmussen invariants ($s_{\mathbb{Q}}, s_{\mathbb{F}_3}, s_{\mathbb{F}_2}$) remain invariant across matching-Alexander / mutant slices and vanish on candidate homotopy-ball slices. *Defeater:* finding any verified 0-surgery pair $(K, K')$ with slice $K$ and $s_{\mathbb{F}}(K') \neq 0$, or any multi-characteristic split $s_{\mathbb{F}_2}(K) \neq s_{\mathbb{Q}}(K)$ that isolates a slice obstruction.
- **H2 (Non-Scalar Bar-Natan $H$-Torsion Richness vs. Mutant Blindness):** The exact Bar-Natan $\mathbb{F}_2[H]$ persistence spectrum cleanly separates $H$-torsion orders ($k = 1$ vs. $k = 2$ knight moves in $T(3,4), T(3,5)$) and exposes higher-order structural complexity missed by scalar $s$, while still testing sharply whether un-cabled single-knot $H$-torsion separates mutant pairs (`11n34` vs. `11n42`) or requires **cabled / lasagna** lifting.
- **H3 (Andrews–Curtis Resistance Frontier):** Beam search over explicit verified elementary AC moves (`INV`, `MUL`, `CONJ`) solves `Control_AK1`, `AK(2)`, and `MS(1..3)` cleanly, while hitting a sharp combinatorial resistance plateau on `AK(3)` (length $13$) and `AK(4)` (length $15$) even under 1-step `AC'` stabilization, confirming Wall 4's asymmetry.

---

## 3. Reproducible Build & Run

```bash
# Build both C++20 engines (zero warnings)
mkdir -p experiments/spc4-combinatorial-probe-lab/bin

clang++ -O3 -std=c++20 -Wall -Wextra -Werror \
  -o experiments/spc4-combinatorial-probe-lab/bin/khovanov_engine \
  experiments/spc4-combinatorial-probe-lab/src/khovanov_engine.cpp

clang++ -O3 -std=c++20 -Wall -Wextra -Werror \
  -o experiments/spc4-combinatorial-probe-lab/bin/ac_search \
  experiments/spc4-combinatorial-probe-lab/src/andrews_curtis_search.cpp

# Run calibration & probe suites
python3 -B experiments/spc4-combinatorial-probe-lab/src/zero_surgery_probe.py --calibrate
python3 -B experiments/spc4-combinatorial-probe-lab/src/zero_surgery_probe.py --run-all

# Run Andrews-Curtis search suite
./experiments/spc4-combinatorial-probe-lab/bin/ac_search --depth 10 --beam 2500 --maxlen 26

# Run Stage 2 Left-Arm Part I exact verifier (pp. 10-28 of Khovanov SPC4 manuscript)
python3 -B experiments/spc4-combinatorial-probe-lab/src/khovanov_part1_verifier.py
```

## 4. Ledgers & Audits

- **Path B Combinatorial & AC Results:** [`RESULTS.md`](RESULTS.md)
- **Stage 2 Left-Arm Part I Computational Audit:** [`PART1-AUDIT.md`](PART1-AUDIT.md)

## 5. Close-Out Status & Reopen Criteria (Paused 2026-12-09)

- **Relation to Landed `TGS1` (`main`):** The general structural mechanisms distilled from the SPC4 audit (`GluingSplit`, `IrreversibleMonoid`, `UnattainedOptimum`, `AntisymmetricProbe`) are already formally proved (`0` axioms `Init`-only, `76` theorems) and empirically validated (`LAB-TGS-v1`) on `main` via [`TRANSITION-GLUING-SPLIT.zh.md`](../../theories/becoming/topics/TRANSITION-GLUING-SPLIT.zh.md) ([English](../../theories/becoming/topics/TRANSITION-GLUING-SPLIT.md)).
- **What This Lab Delivers (`SPC4B`, Archived Cleanly):** (1) The Five-Wall Rejection Filter and exact Path B combinatorial probe ledger ([`RESULTS.md`](RESULTS.md): `11/11` calibration knots, `11n34 = 11n42` mutant blindness across all 9 single-knot invariants including `32` Bar-Natan `H`-torsion summands, and `AK(2)` 47-move solution vs. `AK(3)` resistance plateau); (2) the Stage 2 Left-Arm independent exact verifier for Part I (pp. 10–28) of OpenAI Family 381's 177-page Khovanov manuscript ([`PART1-AUDIT.md`](PART1-AUDIT.md): `5/5` modules `PASS`, reproducing Page 26 mod-101 invariants & Euclidean trace verbatim and verifying $\gcd_{\mathbb{Q}[T]}(i, j_4) = 1$, $\deg j = 36$, and rank-4 matching-pin Jacobian).
- **Consciously Deferred (Reopen Trigger):** Stage 2 Right-Arm (Bar-Natan local tangle delooping in `khovanov_engine.cpp` to push past 14 crossings) and Stage 3 (minimal Lean 4 algebraic bridge for Part I) are intentionally paused here so effort returns to primary alignment and net-subtraction workstreams; reopen only if a primary alignment/foundation question requires 4D trace or lasagna computation directly.


