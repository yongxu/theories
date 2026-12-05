# KRW2 — A PAC-Bayes / Donsker–Varadhan Single-Trajectory Attack on `O1-ST`

*Track B of `GU0` (grand unification), Phase 1, 6 December 2026. Lab: [`experiments/krw2-o1st-lab/`](../../experiments/krw2-o1st-lab/). Target: the open `O1-ST` lemma of [`strong-comp-beyond-cubic.md` §7.3](../2026-12-05-krw-frontier/strong-comp-beyond-cubic.md#73-the-sharpest-open-bottleneck-statement--obstacle-1-single-trajectory-lemma-open-frontier--proved-conditional-reduction).*

**Status labels.** **[Proved]**: proved on paper in this note, from stated premises, and checked on every instance of the lab. **[Lit]**: a published theorem used as an input. **[Certificate]**: an exact finite computation (exhaustive, exact rationals where stated). **[Empirical]**: a finding on the finite suite, kept as a regression test; it says nothing beyond the suite. **[Open]**. **[Proposed Lean]**: a signature written for a later build; nothing here has been compiled (`EXACT_LEAN=0` for this track).

---

## 0. The question and the answer in one page

**Question.** `O1-ST` asks for a single-trajectory invariant that walks down *any* protocol for **standard** composition `KW_{f⋄g}` while (1) paying about one bit of "information cost" per step and (2) never ending in a *false-block* leaf, i.e. a leaf that outputs `(r, j)` with `g(X_r) = g(Y_r)`. Meir's strong-composition walk (FOCS 2023) gets (2) for free because the strong relation forbids false blocks. The PAC-Bayes reading is natural: a protocol node is a *posterior* `Q_v = π(· | R_v)`, its cost is `KL(Q_v ‖ π)`, and Donsker–Varadhan / data processing are the accounting rules. Track B asks how far that accounting goes.

**Answer, in six results.**

1. **The accounting is exact and cheap.** For conditioning posteriors, `KL(Q_v ‖ π) = log₂ 1/π(R_v)` (T2a). Under the *product* fiber prior a heavy-child walk pays ≤ 1 bit per step; under the *coupled* prior (`X_r = Y_r` on agreeing blocks) it also pays ≤ 1 bit per step, never ends on a false block, and converts back to product cost at **rate exactly 2** (T2c, T3).
2. **The coupling has an exact price.** Inside an outer-edge fiber the coupled set has product mass exactly `1/B_diag`, `B_diag = ∏_{r≠i} |g⁻¹(a_r)|` (T2b). A rectangle lying wholly inside it is *rigid* (one common word on every agreeing block) and has product mass ≤ `B_diag⁻²` (T2d). This is the `SC6` diagonal entropy, now as an identity plus a quadratic rigidity bound.
3. **PAC-Bayes alone cannot exclude false blocks, and the third prior just moves the bill.** Let `F_ab` be the prior false-block mass of the edge fiber. Some false-block leaf of a depth-`D` protocol costs ≤ `D + log₂ 1/F_ab` bits (T7a, pigeonhole). On the killers the positive `F_ab` run from `3/16` to `15/16`, so the pigeonhole budget is at most `D + log₂(16/3) = D + 2.415` bits, and a budget of order "depth" never excludes false blocks. Conditioning the prior on the protocol's legitimate leaves (the `λ → ∞` Gibbs prior) removes the false blocks. It costs exactly `log₂ 1/(1 − F_ab)` bits up front. For a root gadget `E[r : J]` with a false-block-free tail, on an edge with `i ≠ r`, that price is the collision entropy `H₂` of the gadget coordinates' law, which is ≤ `|J|`. It **equals `|J|` exactly when that law is uniform on `{0,1}^J`** (T4a's premise; e.g. `Parity_k` with `|J| ≤ k − 1`). Then it is the very bill T4 charges the product prior in one step (T7b). On non-uniform gadgets both bills are smaller: on `MAJ_3`, `F_ab = 5/8`, the price is `log₂(8/3) = 1.415 < |J| = 2`, and the minimax step is `1.0`.
4. **Per-step dodging fails, and so does uniform amortised dodging.** In equality-gadget protocols with uniform `J`-marginals, every path to a legitimate leaf passes one Bob step that costs exactly `|J|` bits (T4a). On the 24-instance suite some legitimate leaf still had fiber mass ≥ `2^{−depth}` on all 128 outer edges (E2), but that was an artefact of `|J| ≤ 3`. **T4d [Proved]**: on `XOR_2 ⋄ Parity_k` with the root gadget `E[b1 : 0..k−2]`, *every* legitimate leaf on the two gadget edges has `KL − length = k − 4` exactly. Bob's "equal" step costs `k − 1` bits in one step, and the canonical tail gives back only its 2 free outer steps. Live DP and exact leaf enumeration give `−1, 0, 1, 2, 3` for `k = 3..7`. So the amortised statement `AD` ("some legitimate leaf has `π_ab ≥ 2^{−d − O(1)}`") is **false** under the product prior, and T3's rate 2 is asymptotically tight for product cost.
5. **A slice-Khrapchenko potential `Γ` has proved one-step and leaf bounds.** `Γ(root) = D(g) + log₂ Khrap(f)`, `Γ(leaf) ≤ 0`, and some child always keeps `Γ ≥ Γ − 3` (T5). The proved corollary, `D ≥ Γ(root)/3`, is weaker than the trivial `max(D(f), D(g))`; what matters is the *rate*. On 19 instances, including both killers, the best path loses ≤ `depth + log₂(9/4)` (E3). The constant-deficit conjecture `Γ-ST` (§4) would give `D(KW_{f⋄g}) ≥ D(g) + log₂ Khrap(f) − O(1)`.
6. **The gap `O1-ST` must close sits in one regime only.** `0 ≤ log₂ L_strong(f,g) − log₂ L_std(f⋄g) ≤ γ₂(f) + γ₂(g)`, with `γ₂(h) = log₂(L(h)/Adv(h)²)` (T6). For parity this is ≤ `2 log₂(9/8) ≈ 0.340` bits. So `O1-ST_bridge` is automatic whenever `γ₂(f) + γ₂(g) = o(k)`. It stays open only where that sum is not `o(k)`, for instance a random `g` with `L(g) ≫ Adv(g)²`, where adversary and spectral methods cannot see the protocol. An exhaustive search of 44 small pairs found **no** strict depth gap among the **27** it decided; the other 17 remain **unknown** (E4).

**Where this leaves `O1-ST`.** Both horns of the §7.2 catch-22 now have exact prices.

- **Branch A (product posterior)** is cheap per step, but a heavy-child walk *can* land on a false block. On the 88-leaf `Parity_3 ⋄ Parity_3` protocol the left-first tie-break walk does so on 4 of 12 edges, at depth 6 with 4 bits of KL; the right-first walk does so on 8 of 12. Yet on all 12 edges some heavy path reaches a legitimate leaf (free dodge 12/12). The protocol therefore certifies that product heavy walks *may* end on false blocks, not that they must.
- **Branch B (coupled posterior)** is safe and costs `log₂ B_diag` up front, then rate 2.
- **A third prior**, conditioned on the protocol's legitimate leaves, is also safe. It costs `log₂ 1/(1 − F_ab)` up front and depends on the protocol.

PAC-Bayes budgets cannot arbitrate between the three (T7). Where per-step accounting breaks, the gadget's bits are paid somewhere: in one step under the product prior, or up front under the other two. They are `|J|` bits under uniform marginals, `H₂ ≤ |J|` otherwise.

T4d closes the amortised escape **for the product prior**. The excess `k − 4` is not recovered later along any path to a legitimate leaf. So no bound of the form "some legitimate leaf has product-prior KL ≤ length + `O(1)`" holds, and T3's factor 2 cannot be lowered to `1 + o(1)` for product cost. The next attack therefore cannot be "amortised product-prior accounting". It needs either the **coupled prior** (Branch B, whose up-front `log₂ B_diag` must then be charged to the outer game), or a **dynamically conditioned prior** (the node-dependent tilt of §4) that switches to coupling exactly where a gadget or a cross-block predicate forces it. The slice potential `Γ` is not a prior-mass count. It has `c₀ = 0` on the `k = 3, 4` members of the T4d family (E3), so on those members the gadget does not defeat it; `k ≥ 5` was not computed.

---

## 1. Setting and dictionary

`f : {0,1}^m → {0,1}`, `g : {0,1}^k → {0,1}`, `N = mk`. Alice holds `X ∈ (f⋄g)⁻¹(1)`, Bob holds `Y ∈ (f⋄g)⁻¹(0)`. A leaf outputs `(r, j)` with `X_{r,j} ≠ Y_{r,j}`. Write `a = g(X) ∈ f⁻¹(1)` and `b = g(Y) ∈ f⁻¹(0)` (blockwise). An **outer edge** is `(a, b, i)` with `b = a ⊕ e_i`. Its **fiber** is `A_a × B_b`, with `A_a = {X : g(X) = a}`. A leaf `(r, j)` is **legitimate** on the edge if `r = i`, and a **false-block leaf** if `r ≠ i` (then `g(X_r) = g(Y_r)`).

| PAC-Bayes / DV object | KW object (lab name) | Lean hook |
|---|---|---|
| prior `π` | `π_ab = U(A_a) ⊗ U(B_b)` (product fiber prior) | `IsFullSupportPrior` ([`WF1.PACBayes`](#6-lean-ready-bridge-notes)) |
| coupled prior | `π^c_ab = π_ab(· ∣ S_c)`, `S_c = {X_{−i} = Y_{−i}}` (P1 `M_compat` domain) | — |
| posterior at node `v` | `Q_v = π(· ∣ R_v)`, `R_v` the transcript rectangle | — |
| `KL(Q_v ‖ π)` | `log₂ 1/π(R_v)` (T2a) | generalises `kl_dirac_eq_log_inv` |
| Dirac posterior on a hypothesis | Dirac on the walk's leaf, prior = leaf law | `kl_dirac_eq_log_inv` (exact) |
| data processing | outer projection `(X, Y) ↦ (g(X), g(Y))`; indicator `1_F` | `WH1.measure_klDiv_markovKernel_dpi` |
| Gibbs posterior `π e^{−λℓ}` | reweighting with `ℓ = 1[false-block]` | `pac_bayes_gibbs_minimizes_bound` |
| false-block risk | `F_ab = Σ_{false leaves} π_ab(R_ℓ)` | — |

Three walks are run on every outer edge ([`pb_trajectory.py`](../../experiments/krw2-o1st-lab/pb_trajectory.py)). **W1 product**: take the child that keeps more of the speaker's fiber. **W2 coupled**: take the child that keeps more coupled mass. **W3 AS-dodge**: product, but prefer a child with no "anti-separation" literal on an agreeing block. An exact DP decides **free dodge**: does a path to a legitimate leaf exist with every step costing ≤ 1 bit? It also returns the minimax step cost and the minimum excess `KL − length`.

---

## 2. Proved results

### T1 [Proved] — Single-prior conditioning ceiling

*For every distribution `μ` on `(f⋄g)⁻¹(1) × (f⋄g)⁻¹(0)` (in particular `π`, `π_ab`, `π^c_ab`), some literal rectangle `{x_c = 1} × {y_c = 0}` or `{x_c = 0} × {y_c = 1}` has `μ`-mass ≥ `1/(2N)`. Hence any lower bound of the form "every leaf rectangle has `μ`-mass ≤ ε, so `L ≥ 1/ε`", equivalently "every Dirac-on-a-leaf posterior has `KL ≥ log 1/ε`", certifies at most `L ≥ 2N`, i.e. `log₂(2N)` bits.*

*Proof.* `X ≠ Y` for every pair, so the `2N` literal rectangles cover the product. Averaging gives one of mass ≥ `1/(2N)`. Literal rectangles are monochromatic, so they are admissible leaves. ∎

*Meaning.* A PAC-Bayes argument with **one** prior and Dirac posteriors is a fooling-distribution argument, and it is capped at `log₂ 2N`. Any useful attack must accumulate cost **along a trajectory** or across priors. That is why `O1-ST` is phrased as a walk. (Checked: `B1_holds` on all 24 instances, [`pb_suite.json`](../../experiments/krw2-o1st-lab/results/pb_suite.json).)

### T2 [Proved] — The conditioning ledger

Fix an edge `(a, b, i)` and a rectangle `R = U × V ⊆ A_a × B_b`. Let `h_c := |g⁻¹(c)|` and `Z := ∏_{r≠i} h_{a_r}` (= `B_diag`).

- **(a) KL identity.** `KL(π(· ∣ R) ‖ π) = log₂ 1/π(R)`. *Proof:* the posterior has density `1/π(R)` on `R`; integrate. This is `kl_dirac_eq_log_inv` with the Dirac point replaced by a set. ∎
- **(b) Coupled mass.** `π_ab(S_c) = 1/B_diag`. *Proof:* a pair is in `S_c` iff `Y_{−i} = X_{−i}`. For each of the `|A_a| = h_{a_i} Z` choices of `X`, exactly `h_{b_i}` choices of `Y` qualify, out of `|B_b| = h_{b_i} Z`. ∎ Hence, writing `Ov(R) = |R ∩ S_c| / |R|`, the **ledger** is
  `log₂ 1/π^c(R) = log₂ 1/π(R) + log₂ 1/Ov(R) − log₂ B_diag` (exact whenever `Ov(R) > 0`, by `π^c(R) = π(R) Ov(R)/π(S_c)`).
- **(c) Cauchy–Schwarz exchange.** `π(R) ≥ π^c(R)²`; equivalently `log₂ 1/π(R) ≤ 2 log₂ 1/π^c(R)`. *Proof:* group `U` and `V` by side vector `z`, with counts `u_z ≤ h_{a_i}` and `v_z ≤ h_{b_i}`. Then `|R ∩ S_c| = Σ_z u_z v_z ≤ (Σ u_z² · Σ v_z²)^{1/2} ≤ (h_{a_i}|U| · h_{b_i}|V|)^{1/2}`. Divide by `|S_c| = h_{a_i} h_{b_i} Z`. ∎
- **(d) Rigidity.** For `U, V ≠ ∅`: `R ⊆ S_c` iff every agreeing block `r ≠ i` carries one common word across `U ∪ V`. Then `π(R) ≤ B_diag⁻²`. *Proof:* if `x, x' ∈ U` and `y ∈ V`, then `x_{−i} = y_{−i} = x'_{−i}`, and symmetrically for `V`. So `|U| ≤ h_{a_i}` and `|V| ≤ h_{b_i}`. ∎

Checked with exact `Fraction`s on 7,769 protocol-node rectangles over 22 instances (the two `IP_6` instances are skipped because `|A| > 512`). The ledger is checked in the form `π^c(R) = π(R) · Ov(R) · B_diag`, with `B_diag` read off `g`'s fiber sizes rather than from `π(S_c)`, so a T2b failure would show as a ledger error. Results: zero ledger error, zero T2b, `(c)` or `(d)` violations. A further 1,600 random rectangles were checked in [`test_krw2_lab.py`](../../experiments/krw2-o1st-lab/test_krw2_lab.py). So were all nodes along mixed Alice/Bob heavy paths on three instances, with pairs enumerated one by one (`test_ledger_on_mixed_alice_bob_paths_by_brute_force`).

### T3 [Proved] — The coupled walk is legitimate and has rate 2

*For one-bit messages, with "depth" read as walk length, on every edge the coupled heavy-child walk W2 (i) loses ≤ 1 bit of `π^c` per step, (ii) ends in a legitimate leaf, and (iii) ends in a rectangle whose product cost is ≤ `2 · depth` bits.*

*Proof.* (i) One child keeps ≥ half the coupled mass. (ii) The leaf rectangle contains a pair in `S_c`, where `X_r = Y_r` for all `r ≠ i`. A valid output `(r, j)` needs `X_{r,j} ≠ Y_{r,j}` on that pair, so `r = i`. (iii) Apply T2c to `π^c(R) ≥ 2^{−depth}`. ∎

So "never a false block" is a **theorem** for coupled walks, not an observation. The price is that `π^c` already discounts `log₂ B_diag` bits (T2b). At the fiber root the coupled law has cross-party mutual information exactly `I(X;Y) = H(X_{−i}) = log₂ B_diag` [Proved], which is the `SC6` diagonal entropy. Along W2 it was never exceeded [Empirical]; the suite maximum is `log₂ 36 = 5.17` bits on `XOR_2 ⋄ IP_6`. The factor 2 in (iii) cannot be lowered to `1 + o(1)` for product cost: on the T4d family every legitimate leaf has product cost / length `= (2k − 2 + d₀)/(k + 2 + d₀) → 2`.

### T4 [Proved mechanism + Certificate] — The equality-gadget per-step wall

The lab's **equality gadget** `E[r : J]` ([`instances.py`](../../experiments/krw2-o1st-lab/instances.py), after Theorem B8) works as follows. Alice announces `X_{r,J}` bit by bit. Bob answers `[Y_{r,J} = X_{r,J}]`. On *no*, Bob names a differing `j ∈ J` and the leaf outputs `(r, j)`.

- **(a) [Proved]** *Take an edge with `i ≠ r`. Suppose that at the gadget node, under the uniform law on Bob's current set `V`, the `J`-marginal of `Y_r` is uniform on `{0,1}^J`. This holds for a gadget at the root (every gadget in the lab is at the root, or after another gadget on a different block) whenever the `J`-marginal of a uniform `Y_r ∈ g⁻¹(b_r)` is uniform: for `Parity_k` with `|J| ≤ k − 1`, and for any `g` whose fibers are `|J|`-wise uniform on `J`. Then every path to a legitimate leaf takes Bob's "equal" branch, and that single step keeps exactly `2^{−|J|}` of `V`, so it costs `|J|` bits.* *Proof:* every leaf below "no" outputs block `r ≠ i`, which is a false block. The step keeps the fraction `Pr_{Y ∼ U(V)}[Y_{r,J} = w] = 2^{−|J|}` of `V`. ∎
- **(b) [Certificate]** The exact minimax per-step cost over legitimate paths is `2.0` bits on `Parity_3`, `Res1_4`, `Res2_5` and the double-`Parity_3` gadget (`|J| = 2`), and `3.0` bits on `Parity_4` (`|J| = 3`). On the non-uniform gadgets it is smaller and depends on the edge. On `MAJ_3` it is `1.0` on every edge, so there is no per-step wall; there Alice's likeliest word `w = 11` has probability `1/2`. On `NAE_3` it is `1.0` or `log₂ 3 = 1.585`. On `IP_4` it is `log₂(5/2) = 1.32` or `log₂ 3`. It is `1.123` on `XOR_2 ⋄ IP_6/xor_flat`. Free dodge fails on **8 of 24** instances.
- **(c) [Proved]** *(Kraft sufficient condition.)* On the fiber-pruned tree, `Σ_ℓ 2^{−d(ℓ)} ≤ 1` and `Σ_ℓ π(ℓ) = 1`. Suppose the fiber has a legitimate leaf at all (T3(ii) guarantees one: the coupled walk reaches it). If `Σ_{legit} π(ℓ) ≥ Σ_{legit} 2^{−d(ℓ)}`, then some legitimate leaf has `π(ℓ) ≥ 2^{−d(ℓ)}`, i.e. a legitimate path with total KL ≤ length. ∎ (The condition holds on 121 of 128 edges. The conclusion holds on all 128: see E2.)
- **(d) [Proved] T4d / O-AD — refutation of uniform-`O(1)` amortised dodging under the product prior.** *Let `k ≥ 2` and `P_k = E[b1 : 0..k−2]` in front of the canonical `XOR_2 ⋄ Parity_k` formula protocol, the composed formula of `XOR_2` with the recursive-splitting (Yablonskii, T6) `Parity_k` formula ([`instances.parity_gadget_family`](../../experiments/krw2-o1st-lab/instances.py)). On each of the two outer edges with `i = 0`, every legitimate leaf `ℓ` has `log₂ 1/π_ab(R_ℓ) − d(ℓ) = k − 4` exactly. Hence `max over edges of min over legitimate leaves of (KL − length) = k − 4 → ∞`.*
  *Proof.* Fix such an edge; block 1 agrees (`a_1 = b_1 = c`), and every leaf below a "no" answer outputs block 1, so it is a false block. A legitimate path therefore takes the following steps. (1) Alice's `k − 1` announcements: each reveals one more coordinate of `X_{1,J}`, which is uniform on `{0,1}^{k−1}` since `Parity_k` fibers are `(k−1)`-wise uniform. Each keeps exactly `1/2` of her fiber; excess 0 each. (2) Bob's "equal": this keeps exactly `2^{−(k−1)}` (T4a); excess `k − 2`. (3) The canonical tail's two outer `XOR_2` steps: Alice names the true disjunct and Bob the false conjunct. Both are fixed by `(a, b)`, so each keeps everything; excess `−1` each. (4) The inner `Parity_k` steps on block 0: each reveals the parity of a proper non-empty sub-block of a set constrained only by the parities of enclosing sub-blocks. That parity is linearly independent of the constraints, hence exactly uniform, and the step keeps `1/2`; excess 0 each. Block 0 is untouched by the gadget. Summing, `k − 4`. ∎
  *Structure-free corollary.* A legitimate leaf on such an edge satisfies `X_{1,J} = Y_{1,J} = w` and `X_{0,j} ≠ Y_{0,j}`, so `π_ab(R_ℓ) ≤ (2^{−(k−1)} · 2^{−1})² = 2^{−2k}`. With `depth(P_k) = k + 2 + 2⌈log₂ k⌉`, this gives excess ≥ `k − 2 − 2⌈log₂ k⌉` with no appeal to the tail's step structure.
  **[Certificate]** [`ad_refutation.py`](../../experiments/krw2-o1st-lab/ad_refutation.py) checks the statement exactly for `k = 3..7`, both by the DP `free_dodge_exists` and by enumerating every leaf rectangle with exact `Fraction`s. Min excess `−1, 0, 1, 2, 3`; every legitimate leaf has `π = 2^{−(d + k − 4)}`; `depth = 9, 10, 13, 14, 15`; on the gadget edges every legitimate leaf has mass ≤ `2^{−2k}` ([`ad_refutation.json`](../../experiments/krw2-o1st-lab/results/ad_refutation.json)). On the `i = 1` edges (gadget block legitimate) free dodge holds, with excess `−1`.
  *Meaning.* The E2 finding (`excess ≤ 0` on all 128 suite edges) was an artefact of `|J| ≤ 3`. T3's factor 2 is asymptotically tight for product cost, because cost/length `= (2k − 2 + d₀)/(k + 2 + d₀) → 2`.

**Consequence for `O1-ST` clause 2.** "At most `1 + o(1)` bits **per step** while preserving anti-false-block" is **false for the product prior** on gadget protocols whose `J`-marginals are uniform (T4a's premise) once `|J| ≥ 2`. `|J|` can be as large as `k − 1` for parity blocks. Without the premise the wall can vanish: the `MAJ_3` gadget's minimax step is `1.0`. By T4d, clause 2 under the product prior also fails in **amortised** form with any `O(1)` slack. It must therefore be read in one of two ways. One is under the coupled prior (T3, with T2b's up-front price `log₂ B_diag`). The other is under a prior conditioned on the protocol or on the node: the legitimate-leaf prior of T7b, whose up-front price on a root gadget is `H₂(Y_{r,J}) ≤ |J|`, or the node-dependent tilt of §4.

### T5 [Proved] — The slice-Khrapchenko potential `Γ`

*Definition* ([`slice_khrapchenko.py`](../../experiments/krw2-o1st-lab/slice_khrapchenko.py), transcribed from the first Fable consult). At a node `R = X × Y`, a **slice** `σ = (i, W)` fixes a shared side vector `W` on blocks `≠ i`. Its rectangle is `U × V`, with `U = {x : W[i ← x] ∈ X}` and `V` defined likewise. A slice counts only when `U ≠ ∅` and `V ≠ ∅` (the lab's convention, and the one T5b needs). Its depth `D_σ` is the exact `KW_g`-depth of `U × V`. Let `E_τ(R)` be the set of outer edges `(a_{−i}, i)` that own a slice with `D_σ ≥ τ`. Then

`Γ(R) = max_τ [ τ + log₂( |E_τ|² / (|g(X)| · |g(Y)|) ) ]`.

- **(a) Root.** `Γ(root) = D(g) + log₂ Khrap(f)`, with `Khrap(f) = |E₁(f)|² / (|f⁻¹(1)| |f⁻¹(0)|)`. *Proof:* at the root every edge owns full slices `g⁻¹(a_i) × g⁻¹(b_i)` of depth `D(g)`, and no slice is deeper. ∎
- **(b) Leaf.** `Γ(leaf) ≤ 0`. *Proof:* take a leaf with output `(r, j)`. A slice with `i ≠ r` has `X_r = Y_r = W_r`, which contradicts `X_{r,j} ≠ Y_{r,j}`. So every slice has `i = r` and `D_σ = 0`. Distinct keys `a_{−r}` determine distinct `a ∈ g(X)`, because `a_r` is forced by `f(a) = 1 ≠ f(b)`, and likewise distinct `b ∈ g(Y)`. So `|E_0| ≤ min(|g(X)|, |g(Y)|)`. ∎
- **(c) One step.** *Some child `c` has `Γ(c) ≥ Γ(R) − 3`.* *Proof:* take the optimal `τ`. Each slice of each edge in `E_τ` splits, and one non-empty half keeps depth ≥ `τ − 1` (at `τ = 0` choose any non-empty half; the loss is then at most 2). Assign the edge to that child. One child receives ≥ `|E_τ|/2` edges, and its own image sets are no larger. So `Γ(c) ≥ (τ − 1) + 2 log₂(|E_τ|/2) − log₂|g(X)| − log₂|g(Y)| = Γ − 3`. ∎
- **Corollary.** `D(KW_{f⋄g}) ≥ (D(g) + log₂ Khrap(f)) / 3`. *Honest note:* this is **weaker** than the folklore `D(f⋄g) ≥ max(D(f), D(g))`, because `log₂ Khrap(f) ≤ D(f)`. `Khrap(f)` can even be below 1 (for `AND_m` it is `m²/(2^m − 1)`), so the bound can fall below `D(g)/3`. The content of T5 is the potential and its per-step rate, not this bound.

Checked: (a), (b) and (c) hold on all 19 instances with `k ≤ 4` ([`slice_khrapchenko.json`](../../experiments/krw2-o1st-lab/results/slice_khrapchenko.json)). The worst best-child loss observed is `1 + log₂(9/4) = 2.17` bits, on the 88-leaf killer, so the loss exceeds 1 bit per step but stays below the proved 3.

### T6 [Proved from Lit] — Sandwich and the parity regime

*For all non-constant `f, g`:* `0 ≤ Δ(f,g) := log₂ L_strong(f,g) − log₂ L_std(f⋄g) ≤ γ₂(f) + γ₂(g)`.

*Proof.* `Δ ≥ 0` because a strong protocol solves the standard game. `L_strong ≤ L(f) L(g)` by `SC1` (substitution). `L_std(f⋄g) ≥ Adv(f⋄g)² ≥ Adv(f)² Adv(g)²` **[Lit]**: the formula-size adversary bound `L ≥ Adv²` (Laplante–Lee–Szegedy 2006) and multiplicative composition of the positive adversary bound (Ambainis 2006 for iterated functions; Høyer–Lee–Špalek 2007 in general). Within the project this is `@dv-theory`'s positive lift `C4`. Divide. ∎

**Parity.** Write `U(n) = 4^t + 3r·2^t` for `n = 2^t + r` (Yablonskii's recursive-splitting upper bound `L(P_n) ≤ U(n)` [Lit]; recursion = closed form checked for `n ≤ 256`) and `Adv(P_n) = n`. With `x = r/2^t`, `U(n)/n² = (1 + 3x)/(1 + x)² ≤ 9/8`, with equality only at `x = 1/3`, which no integer reaches. So `γ₂(P_n) < log₂(9/8)`, and `Δ(P_m, P_k) < 2 log₂(9/8) = 0.340` bits. (Over `n ≤ 256` the largest ratio is `1.1249957`, at `n = 171`. The supremum `9/8` is approached from below; for example `n = 683` gives `1.12499973`.)

**Killers** ([`sandwich_regime.json`](../../experiments/krw2-o1st-lab/results/sandwich_regime.json)): `Δ(P₃, P₃) ≤ log₂(100/82) = 0.286` bits (KRW1's one-step peel gives `L_std ≥ 82`) and `Δ(XOR₂, MAJ₃) ≤ log₂(20/16) = 0.322` bits (`P1 M_compat`).

**Regime map.** `O1-ST_bridge` (`log₂ L_std ≥ log₂ L_strong − o(k)`) holds **unconditionally** whenever `γ₂(f) + γ₂(g) = o(k)`. That covers parity and `IP_{2r}` (`γ₂ < log₂(9/8)` from `SC7`'s `L ≥ 2r²` and `L ≤ 2U(r)`; `γ₂ = 0` at `IP_4`). It can be open only where `γ₂(f) + γ₂(g)` is not `o(k)`: for example `L(g)/Adv(g)² = 2^{Ω(k)}`, or a random outer `f` on `m ≥ k` bits. A random `g` is in that regime: `L(g) ≈ 2^k / log k` [Lit, Riordan–Shannon / Lupanov], while for total functions the positive adversary is at most `√(C₀C₁) ≤ k` [Lit, Špalek–Szegedy 2005]. This is exactly the regime the cubic-barrier chain (§7.3 of the KRW1 draft) needs. So T6 does not weaken the target; it locates it.

### T7 [Proved] — What PAC-Bayes accounting can and cannot exclude

- **(a) Budget is not binding.** *For any posterior `Q ≪ π_ab`, `kl(Q(F) ‖ F_ab) ≤ KL(Q ‖ π_ab)`, where `kl` is binary KL. In particular a posterior wholly on false-block pairs costs ≥ `log₂ 1/F_ab`, and conditioning on a false-block leaf `R ⊆ F` attains `KL = log₂ 1/π(R)` with `π(R) ≤ F_ab`.* *Proof:* the deterministic kernel `1_F` maps both measures to Bernoulli laws; apply data processing. ∎ The DPI gives only a *lower* bound on cost. The upper bound comes from **pigeonhole**: a depth-`D` protocol has at most `2^D` leaves in the fiber, so some false-block leaf has `π(ℓ) ≥ F_ab · 2^{−D}`, i.e. its Dirac/conditioning posterior costs ≤ `D + log₂ 1/F_ab` bits. On the killers `F_ab ∈ {1/4, 1/2}` (88-leaf, `D = 8`) and `F_ab ∈ {3/16, 3/4, 15/16}` (double gadget, `D = 12`; `3/16` on its `i = 1` edges). So **a KL budget of `D + log₂(16/3) = D + 2.415` bits admits a false-block leaf on every killer edge with `F_ab > 0`**. A budget of `D + 2` follows from pigeonhole only where `F_ab ≥ 1/4`, which excludes the double gadget's `i = 1` edges. No budget of order "depth" excludes false blocks. **[Certificate]** The actual cheapest false-block leaves are far below the pigeonhole guarantee: 4 or 6 bits on the 88-leaf protocols, and 3 or 7 bits on the double gadget (7 on the `F = 3/16` edges) (`TestT7aPigeonholeBudget`). The 88-leaf left-first product walk reaches one with 4 bits at depth 6. For conditioning posteriors this DPI bound is implied by the exact count `Q(F) = π(F ∩ R)/π(R)`. PAC-Bayes adds **nothing** over counting there; any gain must come from non-conditioning (tilted) posteriors.
- **(b) Best Gibbs reweighting.** *The `λ → ∞` Gibbs prior against false-block leaves, `q_G^∞ = π(· ∣ legit leaves)`, prices the Dirac posterior on a legitimate leaf `ℓ` at `log₂ 1/π(ℓ) − log₂ 1/(1 − F_ab)`.* *Proof:* T2a with prior `q_G^∞`. ∎ Within the 0/1-loss Gibbs family, then, reweighting saves exactly `log₂ 1/(1 − F_ab)` bits per leaf against the product prior: 1 bit on the 88-leaf protocol and 4 bits on the double gadget. The saving is paid back up front, since `KL(q_G^∞ ‖ π_ab) = log₂ 1/(1 − F_ab)`. **The gadget bill is conserved.** Take a root gadget `E[r : J]` on an edge with `i ≠ r`. Then `a_r = b_r`, so Alice's and Bob's `J`-words have the same law `P` (that of `y_J`, `y` uniform on `g⁻¹(a_r)`). The whole "no" branch is false-block, with mass `Σ_w P(w)(1 − P(w)) = 1 − Σ_w P(w)²`. Hence *`F_ab ≥ 1 − Σ_w P(w)²`, with equality when the tail has no false blocks*, and the up-front price is ≥ `H₂(P) = log₂ 1/Σ_w P(w)²`. By Cauchy–Schwarz, `Σ_w P(w)² ≥ 2^{−|J|}` with equality iff `P` is uniform. So **under T4a's uniform-marginal premise** `F_ab ≥ 1 − 2^{−|J|}` and the price is ≥ `|J|`; without it both can be smaller. The non-uniform gadgets on canonical tails give, exactly, `MAJ_3`: `F = 5/8`, price `log₂(8/3) = 1.415 < 2`; `NAE_3`: `F = 1/2` or `13/18`; `IP_4`: `F = 18/25` or `2/3` (`test_gadget_bill_is_conserved_under_legit_prior`, `test_nonuniform_maj3_gadget_regression`). Under `q_G^∞` Bob's "equal" step then costs 0. On the double gadget the 4 bits are exactly `2 + 2`. T4's per-step wall is therefore specific to the product prior. The legitimate-leaf prior removes it, but only by charging the same bits before the walk starts, and it depends on the protocol.

---

## 3. Empirical findings (finite suite; regression-pinned)

Suite: 24 instances ([`pb_suite.json`](../../experiments/krw2-o1st-lab/results/pb_suite.json), 128 outer edges, 3.9 s). It consists of two killers in five protocols, `XOR_2 ⋄ g` canonical and `xor_flat` for `g ∈ {MAJ_3, NAE_3, IP_4, Res1_4, Res2_5, IP_6}`, and nine equality-gadget protocols.

**E1 — Branch A in numbers** (product walk W1 vs coupled walk W2):

| instance | `L` / `D` | all-pairs false-block fraction | max `F_ab` | W1 false-leaf rate | W2 false-leaf rate | free dodge | minimax step |
|---|---|---|---|---|---|---|---|
| `Parity_3⋄Parity_3` / 88-leaf `P5⊕P4` | 88 / 8 | **5/16 = 0.3125** | 1/2 | **4/12** left-first tie-break (depth 6, KL 4 bits); 8/12 right-first | 0 | 12/12 | 1.0 |
| `Parity_3⋄Parity_3` / canonical | 100 / 8 | 0 | 0 | 0 | 0 | 12/12 | 1.0 |
| `XOR_2⋄MAJ_3` / `M_eq` root | 40 / 6 | 0 | 0 | 0 | 0 | 4/4 | 1.0 |
| `XOR_2⋄IP_4` / xor_flat | 32 / 5 | 0.265 | 1/2 | 1/4 | 0 | 4/4 | 1.0 |
| `XOR_2⋄Res2_5` / xor_flat | 80 / 7 | 0.5 | 1/2 | 2/4 | 0 | 4/4 | 1.0 |
| `XOR_2⋄IP_6` / xor_flat | 80 / 7 | 0.412 | 0.547 | 2/4 | 0 | 2/4 | 1.123 |
| `XOR_2⋄Parity_4` / `E[b1:012]` | 296 / 10 | 0.4375 | 7/8 | 2/4 | 0 | 2/4 | **3.0** |
| `XOR_3⋄Parity_3` / `E[b1:01]+E[b2:01]` | 488 / 12 | 0.469 | 15/16 | 8/12 | 0 | 4/12 | 2.0 |

**The 88-leaf killer, stated exactly.** W1's landings depend on the tie-break between equally heavy children: 4/12 left-first, 8/12 right-first on `P5⊕P4` (4/12 both ways on `P4first`). On 12/12 edges some heavy path, with every step ≤ 1 bit, reaches a legitimate leaf (free dodge). So the 88-leaf protocol is a valid `U(9) = 88`-leaf certificate that a product heavy walk *can* end on a false-block leaf at depth 6 with 4 bits. It is not a certificate that every heavy walk must (`test_false_block_landing_is_a_tie_break_artefact`).

The `xor_flat` construction is the general mechanism behind the 88-leaf killer: flatten `XOR_m ⋄ (⊕ parts)` into one XOR and re-associate across blocks. It produces false-block mass for every XOR-decomposable inner `g` tested. The canonical formulas produce none.

**`XOR_2 ⋄ MAJ_3` rooted at `M_eq` — Step-3 spike, reproduced** (KRW1 walk, `heavy_branch`). Alice's total correlation jumps `1.0 → 1.6226` bits at step 0. At step 3 the per-block min-entropy deficiencies jump **simultaneously** from `[0, 0]` to `[log₂(4/3), 1] = [0.415, 1.0]` on both blocks. The leaf is legitimate, and the protocol has zero false-block mass. So this killer is a cost-accounting failure, not a false-block failure, and the failure is narrow. **[Proved] half-split lemma:** if `S' ⊆ S` and `|S'| ≥ |S|/2^c`, then for every block `r` at once `max_w Pr_{S'}[X_r = w] ≤ 2^c max_w Pr_S[X_r = w]`. So each block's min-entropy deficiency rises by ≤ `c` bits, *simultaneously*. Step 3 costs exactly 1 bit; its rises are `0.415` and `1.0`, each ≤ 1, summing to `1.415 > 1`. The spike therefore breaks **only a naive additive per-step per-block budget** (`Σ_r Δdef_r ≤` step cost). It does not break the per-block budget `Δdef_r ≤` step cost, which the lemma guarantees. Nor does it break the additive budget against Alice's cumulative cost: `Σ_r def_r = 1.415 ≤ 2.415` bits spent by Alice so far [Empirical on this walk] (`test_step3_spike_breaks_only_a_naive_additive_per_step_budget`). *Reading, not proved:* a cross-block predicate spoken by one party charges every block it reads at once, which is how the coupled prior of T2 sees `M_eq`.

**E2 — Amortised dodge.** On **all 128 edges** some legitimate leaf `ℓ` has `π_ab(ℓ) ≥ 2^{−d(ℓ)}` (min excess `KL − length` ≤ 0). The margin is **exactly 0** on `XOR_2⋄Parity_4/E[b1:012]` and on the double-`Parity_3` gadget. The Kraft condition of T4c explains 121 of the 128; the other 7 (on `IP_6/xor_flat`, the `NAE_3` gadget and the double gadget) hold without it. **This finding does not extend beyond the suite:** the suite's gadgets have `|J| ≤ 3`, and T4d's family shows a min excess of exactly `k − 4` (`+1, +2, +3` at `k = 5, 6, 7`). Recomputed live by DP and by exact leaf enumeration in `test_suite_edge_ledger_live`.

**E3 — `Γ` trajectory deficit.** `c₀(P) := min over paths of max over nodes v of [Γ(root) − Γ(v) − depth(v)]`. Then `D(P) ≥ Γ(root) − c₀(P)` exactly. Observed: `c₀ = 0` on 15 of 19 instances, and `log₂(16/9) = 0.83` on the `MAJ_3` gadget, `1.0` on `M_eq`, and `log₂(9/4) = 1.17` on both 88-leaf protocols (certified depth 6 vs. protocol depth 8). Both killers raise `c₀`; neither pushes it above `1.17`.

**E4 — Exhaustive depth search** ([`witness_search.json`](../../experiments/krw2-o1st-lab/results/witness_search.json), 1,438 s). The search covers `{AND_2, XOR_2} × {AND_2, XOR_2}` and all 10 NPN classes of 3-bit functions depending on all inputs, as inner and as outer with a 2-bit partner: 44 pairs, decided by the same exact rectangle-closure procedure for both games. In 21 pairs both depths are exact and equal. In 6 more (`XOR_2⋄g3_2`, `g3_2⋄XOR_2`, `g3_3⋄AND_2`, `XOR_2⋄g3_7`, `g3_7⋄XOR_2`, `AND_2⋄g3_8`) the standard closure hit its size cap, but its decided lower bound already equals the exact strong depth. Since `D_std ≤ D_strong`, these are decided too (`witness_search.bracket_decide`). **27 decided, all with `D_std = D_strong`; 17 unknown.** Rule 2: "no gap among the 27 decided" is not evidence that no gap exists among the 17, or beyond.

**E5 — `γ₂` table** ([`sandwich_regime.json`](../../experiments/krw2-o1st-lab/results/sandwich_regime.json), [`adversary_bracket.py`](../../experiments/krw2-o1st-lab/adversary_bracket.py)). The earlier table divided exact `L` by KRW1's Hamming-1 spectral value, which is **one feasible adversary matrix, hence a lower bound on `Adv²`**. It therefore reported upper bounds on `γ₂` as if they were values: `1.0` for `NAE_3`, `0.612` for `MUX_3`. Now both sides of `Adv²` are certified. The lower bound comes from an optimised non-negative adversary matrix, its norm bounded below by a Rayleigh quotient and each `‖Γ ∘ D_i‖` bounded above by Collatz–Wielandt. The upper bound comes from a Špalek–Szegedy dual weight scheme (group-averaged), and from `L ≥ Adv²` [Lit, Laplante–Lee–Szegedy 2006].

| `g` | `L` (certified) | Hamming-1 spectral `Adv²` (lower bound only) | `Adv²` | `γ₂ = log₂(L/Adv²)` |
|---|---|---|---|---|
| `XOR_2` | 4 | 4 | 4 exact | 0 |
| `AND_2` | 2 | 2 | 2 exact | 0 |
| `MAJ_3` | 5 | 4 | 4 exact | `log₂(5/4) = 0.322` |
| `NAE_3` | 6 | 3 | **`9/2` exact** (hand certificates, below) | **`log₂(4/3) = 0.415`** (was reported as 1.0) |
| `Parity_3` | 10 | 9 | 9 exact | `log₂(10/9) = 0.152` |
| `MUX_3` | 4 | 2.618 | **4 exact** (2×2 all-ones block `{011,100} × {010,101}`; `≤ L = 4`) | **0** (was reported as 0.612) |
| `IP_4` | 8 | 8 | 8 exact (`≤ L`) | 0 |
| `Res1_4` | **12** (no formula ≤ 9 leaves, one with 12, and `L ≥ Adv² > 11`) | 11.657 | `[11.657, 11.675]` (bracket) | `[0.0396, 0.0419]` (bracket) |
| `Parity_4` | 16 | 16 | 16 exact | 0 |

*`NAE_3` certificates.* Primal: `Γ[x, z] = 1` if `|x ⊕ z| = 1` and `1/2` if `|x ⊕ z| = 2`, for `z ∈ {000, 111}`. Then `‖Γ‖² = 3(3/2)² = 27/4` and every `‖Γ ∘ D_i‖² = 1 + 2·(1/2)² = 3/2`, so `Adv² ≥ 9/2`. Dual: put weight `2/3` on the minority coordinate of each non-constant word and `1/6` on the others, uniform on `000` and `111`. Every sensitive pair then sums to `√(2/9)`, so `Adv² ≤ 9/2`. `L(Res1_4) = 12` was **unknown** in the earlier table; the adversary lower bound settles it.

---

## 4. Failure walls and the open statements that remain

| wall | statement | status |
|---|---|---|
| W-cert | one prior + Dirac posteriors certifies ≤ `log₂ 2N` bits | T1 [Proved] |
| W-A | a product heavy walk *can* land on a false block (88-leaf: 4/12 edges left-first, 8/12 right-first; free dodge still 12/12) | E1 [Certificate on the instance] |
| W-B | coupling costs `log₂ B_diag` up front; coupled-pure rectangles have mass ≤ `B_diag⁻²` | T2b, T2d [Proved] |
| W-PB | a budget of `D + log₂ 1/F_ab` bits (killers: ≤ `D + 2.415`) admits a false-block leaf; the legitimate-leaf prior costs `log₂ 1/(1−F_ab)` up front, which on a root gadget is ≥ `H₂(Y_{r,J})`, = `|J|` under uniform `J`-marginals (`MAJ_3`: `1.415 < 2`) | T7 [Proved] |
| W-step | per-step ≤ 1 bit + anti-false-block fails under product prior (gadgets with uniform `J`-marginals: `|J|` bits in one step) | T4a [Proved] + T4b [Certificate] |
| W-AD | amortised dodging with `O(1)` slack fails under product prior: excess `k − 4` on every legitimate leaf of `XOR_2 ⋄ Parity_k` + `E[b1 : 0..k−2]`; T3's rate 2 is tight | T4d [Proved] + [Certificate `k = 3..7`] |
| W-Γ | only a 3-bit per-step loss is proved for `Γ` | T5 [Proved]; rate 1 [Open] |

**Open statements, sharpened by this track.**

- **`AD` (amortised dodge) — [Refuted] by T4d.** *For every protocol `P` solving `KW_{f⋄g}` and every outer edge, some legitimate leaf `ℓ` has `π_ab(R_ℓ) ≥ 2^{−d(ℓ) − O(1)}`.* False: on `XOR_2 ⋄ Parity_k` with root gadget `E[b1 : 0..k−2]` every legitimate leaf on the gadget edges has excess exactly `k − 4`. E2's "no counterexample in 128 edges" held only because the suite's gadgets have `|J| ≤ 3`. What remains open in its place is a **coupled or conditioned amortised dodge**, `AD^c`: *some legitimate leaf has `π^c_ab(R_ℓ) ≥ 2^{−d(ℓ) − O(1)}`*. This is automatic with slack 0 by T3 (the coupled heavy walk), so the substance is no longer the dodge. It is whether the up-front `log₂ B_diag` of Branch B, or the node-dependent coupling of the tilted route below, can be charged to the outer game `KW_f` without loss. That is the precise form in which `O1-ST` survives this track.
- **`Γ-ST` [Open].** *`c₀(P) = O(1)` uniformly in `f, g, P`.* It would give `D(KW_{f⋄g}) ≥ D(g) + log₂ Khrap(f) − O(1)`, a KRW-type bound with the outer complexity measured by Khrapchenko. It was not checked against the literature in this track; it is weaker than `O1-ST_iter`, which needs `D(f)` in place of `log₂ Khrap(f)`. E3 gives `c₀ ≤ log₂(9/4)` on 19 instances with `k ≤ 4`, including `c₀ = 0` on the `k = 3, 4` members of T4d's family. So `Γ` is not fooled at `k ≤ 4` by the gadget that defeats the product prior; `c₀` on `P_k` for `k ≥ 5` was **not computed**. This says nothing about random `g` at large `k`, the regime T6 identifies as the only open one.
- **Tilted-posterior route [Open, proposed].** T7 shows that conditioning posteriors give nothing beyond counting. The family that interpolates SC5's bounded-coupling budget is the Gibbs tilt `π_λ ∝ π_ab · exp(−λ · #{r ≠ i : X_r ≠ Y_r})`, with `π_0 = π_ab` and `π_∞ = π^c_ab`. By DV it is the KL-optimal path between the two horns. Phase 2 should walk with `π_λ` at a **node-dependent** `λ_v`, spending coupling only where a cross-block predicate (like `M_eq`) or a gadget forces it. The quantity to bound is `Σ_v ΔKL(λ_v)`, amortised. T4d is the test any such scheme must pass. At `λ = 0` it pays `k − 4` beyond length. At `λ = ∞` it pays `log₂ B_diag = k − 1` up front (`XOR_2 ⋄ Parity_k`, one agreeing block of `2^{k−1}` words), then nothing extra. A node-dependent scheme must do no worse than the better of the two on this family.

---

## 5. Reproduction

```bash
# from the repository root; pure stdlib, -O safe, no Lean
python3 -B -O experiments/krw2-o1st-lab/run_pb_suite.py          # ~4 s  -> results/pb_suite.json (24 instances)
python3 -B -O experiments/krw2-o1st-lab/slice_khrapchenko.py     # ~50 s -> results/slice_khrapchenko.json (19 rows)
python3 -B -O experiments/krw2-o1st-lab/sandwich_regime.py       # ~35 s -> results/sandwich_regime.json (Adv^2 brackets)
python3 -B -O experiments/krw2-o1st-lab/ad_refutation.py         # ~4 s  -> results/ad_refutation.json (T4d, k = 3..7; --k8 adds k = 8, ~1 min)
python3 -B -O experiments/krw2-o1st-lab/witness_search.py        # ~24 min -> results/witness_search.json
python3 -B -O experiments/krw2-o1st-lab/witness_search.py --resummarise   # re-decide stored rows (no rerun)
python3 -B -O -m unittest discover -s experiments/krw2-o1st-lab -v   # 47 tests, ~1 min, all recomputed live
```

The lab imports the landed KRW1 lab ([`experiments/krw-frontier-lab/`](../../experiments/krw-frontier-lab/): `kw_solver`, `deficit_atlas`, `single_trajectory_walk`, `two_phase_probe`) **read-only**. Logs of the runs that produced the stored JSON sit beside it in `results/*.log`. The tests recompute every reported quantity from the lab modules. A stored JSON is only ever compared *against* a live recomputation, never read as evidence. The one exception is E4's 24-minute search: its stored rows are re-decided by `bracket_decide`, and two pairs are recomputed live.

---

## 6. Lean-ready bridge notes

**Hooks read** (fork `theories-fork-20261205-1625`, read-only):

- `StatisticalLearningBounds.PACBayes` (`WF1`): `pac_bayes_catoni_high_prob`, `pac_bayes_gibbs_minimizes_bound` (gap `= lam⁻¹ · klDiv S q q_G`), `kl_dirac_eq_log_inv` (`klDiv S δ_{h*} π = Real.log (1/ε)`), and the walls `dv_fails_without_full_support` and `kl_blows_up_as_prior_vanishes`.
- `InfiniteDimOperational.MeasureDonskerVaradhan` (`WH1`): `measure_klDiv_markovKernel_dpi` (`klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν` for any Markov kernel, no `StandardBorelSpace`), `measure_dv_gap_eq_kl`, and `measure_dv_recovers_finite`, which joins the measure-level `klDiv` back to `ProbabilityCore.klDiv` on finite simplices.

**`CrossScaleUnification`** was **not found** in this worktree or in the fork read. The names below are a *proposed* home (`CrossScaleUnification.KRW2Bridge`, Mathlib tier, Extended Domains), for the owner of `GU0` to accept or rename. None of it has been compiled.

```lean
-- [Proposed Lean, uncompiled]  Mathlib tier; imports WF1.PACBayes, WH1.MeasureDonskerVaradhan
namespace CrossScaleUnification.KRW2Bridge
open ProbabilityCore

/-- T2a. Conditioning a full-support prior on a set `R` costs `log (1 / π R)`;
generalises `StatisticalLearningBounds.PACBayes.kl_dirac_eq_log_inv` (R = {h*}). -/
theorem kl_condition_eq_log_inv {H : Type*} [DecidableEq H] (S R : Finset H) (hR : R ⊆ S)
    (π : H → ℝ) (hπ : IsFullSupportPrior S π) (hne : R.Nonempty) :
    klDiv S (fun h => if h ∈ R then π h / ∑ h' ∈ R, π h' else 0) π
      = Real.log (1 / ∑ h ∈ R, π h)

/-- T7a / outer-projection DPI: a deterministic kernel is a Markov kernel, so
`measure_klDiv_markovKernel_dpi` applies; with `φ = (g × g)` this bounds outer progress
by total cost, with `φ = 1_F` it gives `kl(Q F ‖ π F) ≤ KL(Q ‖ π)`. -/
theorem klDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hφ : Measurable φ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (μ.map φ) (ν.map φ) ≤ klDiv μ ν
-- proof route: rewrite `μ.map φ = Kernel.deterministic φ hφ ∘ₘ μ` (Mathlib's
-- deterministic-comp/map lemma; exact name to confirm at build) and apply
-- `InfiniteDimOperational.measure_klDiv_markovKernel_dpi`.

/-- T2c. Cauchy–Schwarz exchange on a finite fiber: words are (inner word, side vector);
the coupled pairs are those with equal side vectors.  Dividing by `|A_a||B_b| = ha·hb·Z²`
and `|S_c|² = (ha·hb·Z)²` gives `π(R) ≥ π^c(R)²`. -/
theorem coupled_exchange {ha hb Z : ℕ} (U : Finset (Fin ha × Fin Z)) (V : Finset (Fin hb × Fin Z)) :
    ((U ×ˢ V).filter (fun p => p.1.2 = p.2.2)).card ^ 2 ≤ U.card * V.card * (ha * hb)

-- T5 (Γ potential) is not given a signature yet: it needs a `KWDepth` of sub-rectangles
-- and a rectangle-split interface to be agreed with the GU0 owner first.
end CrossScaleUnification.KRW2Bridge
```

**How the joins read.**

1. **PAC-Bayes → KW leaves.** Take `H` = the leaves of `P` meeting the fiber, `π(ℓ) = π_ab(R_ℓ)` (full support on `H`), and `q = δ_ℓ`. Then `kl_dirac_eq_log_inv` *is* T2a at a leaf, with no new proof needed. `kl_condition_eq_log_inv` extends it to internal nodes.
2. **Gibbs → anti-false-block reweighting.** With loss `ℓ(h) = 1[h false-block]` (a deterministic loss, so `empRisk` is the same for every sample), `pac_bayes_gibbs_minimizes_bound`'s gap identity is the finite-`lam` version of T7b, and T7b is its `lam → ∞` limit. This is a reading, not yet a Lean corollary. The Catoni *high-probability* statement is not used: the walk has no samples. This is recorded so no later telling claims a generalisation bound was applied here.
3. **DV-DPI → outer progress and false-block cost.** `klDiv_map_le` (from `measure_klDiv_markovKernel_dpi`) with `φ = outer` says a walk's progress on `KW_f` is paid for out of its total KL. With `φ = 1_F` it gives T7a. Both are finite instances; `measure_dv_recovers_finite` carries them back to `ProbabilityCore.klDiv`.
4. **Into `CrossScaleUnification`.** The outer projection `X ↦ g(X)` is a cross-scale coarse-graining, from inner blocks to outer bits. T7a/`klDiv_map_le` is the statement that **coarse-grained progress never exceeds fine-grained cost**. That is the KW instance of the data-processing inequality already proved in `OperationalSpace` (base-norm DPI) and `Becoming.Kernel.Enriched` (`V`-enriched DPI). T2c/T2d price the **reverse** direction: re-coupling the fine scale (`X_r = Y_r`) to protect the coarse answer costs `log₂ B_diag`, with quadratic rigidity. The join to propose is a single statement: one DPI covers both the KW outer projection and the existing `OperationalSpace` channel DPI. It should be made only after `klDiv_map_le` compiles.

The walls are stated, too. `dv_fails_without_full_support` is why `π_ab` must be restricted to leaves that **meet** the fiber: leaves outside it have prior mass 0. `kl_blows_up_as_prior_vanishes` is T1 seen from the other side: the cost of a Dirac posterior is only large when the prior mass of the leaf is small, and T1 says some leaf always has mass ≥ `1/(2N)`.

---

## 7. Provenance

- The lab scripts `instances.py`, `pb_trajectory.py`, `slice_khrapchenko.py`, `sandwich_regime.py`, `witness_search.py` and `run_pb_suite.py` were written for this track before this note. The tests, this note, the full-suite rerun (it supersedes an earlier small-suite `pb_suite.json`) and the first `slice_khrapchenko.json` are from this session.
- The definition of `Γ` and the conjecture `c₀ = O(1)` are transcribed from the first Fable 5.2 consult (as recorded in the `slice_khrapchenko.py` docstring). The proofs of T5a–c in §2 and of T2, T3, T4a, T4c and T7 were written here and checked against the lab.
- A second Fable 5.2 consult refereed §2 by hand; nothing was run. It found all of T1–T6 correct up to stated premises, and those premises are now in the text: `Ov > 0`, non-empty `U, V`, the slice convention, the `τ = 0` case, `Khrap < 1`, and `γ₂(f)` in the regime map. It corrected three things. T4a's premise is now about Bob's current set. T7a's "budget" conclusion is now proved by pigeonhole rather than by the DPI. And T7b's last sentence was wrong: the legitimate-leaf prior repays the gadget's `|J|` bits exactly, so the gadget bill is conserved, not unpayable. The conservation is pinned in `test_gadget_bill_is_conserved_under_legit_prior`.
- A **third** Fable 5.2 referee audit (on commit `0db78dd7e4`) found one P0 and several P1 errors, all fixed in this revision. **P0:** T7b's `F_ab ≥ 1 − 2^{−|J|}` and "price ≥ `|J|`" reversed the Cauchy–Schwarz inequality `Σ_w P(w)² ≥ 2^{−|J|}`; they hold only under T4a's uniform-marginal premise, now stated, with `MAJ_3`, `NAE_3` and `IP_4` as regressions. **P1:** (i) the open statement `AD` is refuted by T4d; the referee's `k − 4` arbitrage is now a proved theorem with a live certificate. (ii) T7a's "`D + 2`" became `D + log₂ 1/F_ab ≤ D + 2.415`. (iii) The 88-leaf, `M_eq` and E5 overstatements were corrected. (iv) E4 decides 27 pairs, not 21. (v) The tests now recompute everything live, and the T2 ledger check now substitutes T2b, so it can fail. One referee suggestion was checked and **corrected**: "only the left-first walk lands on false blocks" is false, since the right-first walk lands on 8/12. What holds is that landings depend on the tie-break while a free dodge exists on 12/12.
- Inputs from the KRW1 draft: `SC1`, `SC5`, `SC6`, the 88-leaf killer, `M_eq`, `P1 M_compat`, and the P3 one-step peel `L_std(P₃⋄P₃) ≥ 82`.
