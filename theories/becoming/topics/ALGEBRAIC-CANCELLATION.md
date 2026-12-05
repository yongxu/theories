# What cancellation changes in a circuit and at a beamsplitter

[Home](../../../README.md) · [中文](ALGEBRAIC-CANCELLATION.zh.md) · [Formal kernel](../KERNEL.md) · [CB3 filing](../../../sources/15-codex-theory-conversations/2026-12-03-algebraic-cancellation-vp-vnp-bridge.md) · [Reproduce](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/README.md)

## 1. The three axes

Take a matrix whose entries are all 1. Every permutation contributes the same product. The permanent over the natural numbers counts all $n!$ permutations. In the determinant, exchanging two rows pairs terms of opposite sign, giving zero for $n\ge2$. Which part of this difference survives a change of coefficients, gates, or order of multiplication?

```mermaid
flowchart TD
    P["One product per permutation"]
    P --> S["1 · Coefficients and signs"]
    S --> C["Characteristic 2: permanent = determinant"]
    S --> D["2 ≠ 0: entrywise scaling works at n = 2, fails at n ≥ 3"]
    D --> G["Change dimension: det₇ represents perm₃"]
    P --> M["2 · Allow only monotone gates, keep commuting variables"]
    M --> J["Permanent needs at least 2^⌊n/3⌋ registers for n ≥ 3"]
    P --> W["3 · Keep signed coefficients, retain word order"]
    W --> N["Ordered ABPs need total width ≥ 2ⁿ for both polynomials"]
    P --> O["Exchange two particles: symmetric or antisymmetric amplitude"]
```

**Entrywise scaling.** Over a commutative ring, the determinant survives adding a multiple of another row. This is the same cancellation used to preserve row equations during field elimination. For the permanent there is a counterexample in every dimension $n\ge2$ when $2\ne0$. At size two, negating the upper-right entry converts $ad-bc$ into $ad+bc$. Pólya’s obstruction allows arbitrary fixed entry multipliers. From size three onward, no single scaling works for every input when $2\ne0$. Grenet changes the representation itself. An explicitly affine $7\times7$ matrix map of a $3\times3$ input has determinant equal to its permanent. Under `CharP R 2`, the sign disappears and the two matrix functions agree at every size.

**Monotone arithmetic.** In a straight-line DAG over $\mathbb N$, every monomial that reaches the output survives addition. Trace a permutation monomial back to a register of balanced degree. Its possible completions restrict which row and column sets it can use. Counting how many permutations each such register covers gives a Jerrum–Snir-style exponential lower bound for total registers, $\binom n{\lfloor n/3\rfloor}\le C.\mathrm{size}$ and hence $2^{\lfloor n/3\rfloor}\le C.\mathrm{size}$ for $n\ge3$. Here $C.\mathrm{size}$ counts every register, including constants and inputs. Jerrum–Snir (1982, §4.3) give the tight bound $n(2^{n-1}-1)$ for multiplications. The theorem `permPoly_eq_matrix_permanent` identifies the formal polynomial used in the register bound with the permanent of the matrix of indeterminates.

**Noncommutative arithmetic.** A layered algebraic branching program (ABP) assigns coefficients to ordered words. At the cut after letter $k$, its coefficient matrix factors through the vertices of layer $k$. For both `ncPerm` and `ncDet`, subsets of $k$ columns give a diagonal minor with nonzero entries. Thus layer $k$ needs width at least $\binom nk$, and summing the widths gives Nisan’s $2^n$ over any field. The count is of vertices across layers. A lower bound for general commutative circuits would require a different argument.

## 2. The linear-optical BosonSampling bridge

Choose injections $S,T$ of $n$ particles into $m$ input and output modes. For the same one-particle matrix $U$, expand the normalized transition amplitude under $U^{\otimes n}$. In the symmetric state the exchange weights are all $+1$, yielding $\operatorname{perm}(U_{T,S})$. In the antisymmetric state parity supplies the signs of the Slater determinant $\det(U_{T,S})$. The injections specify collision-free occupations at both ends. These identities hold for every complex matrix $U$. Interpreting $U$ as lossless linear optics adds unitarity.

For the balanced Hadamard beamsplitter $U_H=\frac1{\sqrt2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, the two exchange paths contribute $-1/2$ and $+1/2$ to the bosonic coincidence amplitude. They sum to zero (Hong–Ou–Mandel bunching). Fermionic exchange changes the second sign, giving amplitude $-1$ and coincidence probability one (anti-bunching). The same $U_H$ induces a one-particle channel preserving trace distance for every pair of density states. The proof joins the OperationalSpace data-processing inequality (DPI) to the reverse inequality from unitarity. This is an amplitude calculation. A sampling-complexity result would also need a distributional and computational argument.

**Rule 2 in the laboratory.** The prediction concerns indistinguishable particles, the specified balanced unitary and the coincidence observable. A reproducible residual coincidence rate beyond the measurement uncertainty would count against that joint description. Calibration of mode overlap, loss and detector response is independent evidence needed to locate the discrepancy.

## 3. Premise–theorem–boundary ledger (Stratum 1)

| Module | Theorems / declarations / headlines | Premise | Theorem | Boundary |
| --- | --- | --- | --- | --- |
| [ArithmeticCircuits](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/ArithmeticCircuits.lean) | 13 / 28 / 11 | Commutative ring, distinct rows | Row addition preserves the determinant. The all-ones permanent is $n!$. | A permanent counterexample to row invariance needs $n≥2$ and $2≠0$. |
| [SignImpossibilityAndLowerBounds](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/SignImpossibilityAndLowerBounds.lean) | 47 / 81 / 16 | Fixed entry multipliers, monotone DAGs, or layered ABPs | Pólya scaling obstruction, Jerrum–Snir-style total-register bound, Nisan layer and total-width bounds. | The larger Grenet representation and the characteristic-two identity delimit the scaling claim. Each size bound names its circuit model. |
| [BosonSamplingPermanent](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/BosonSamplingPermanent.lean) | 17 / 25 / 9 | Injective input and output ports | Unit norms (`bosonicState_norm_one`, `fermionicState_norm_one`) and exchange laws (`bosonicState_exchange_symm`, `fermionicState_exchange_antisymm`) hold for every injection. Submatrix permanent and determinant amplitudes. At the Hadamard beamsplitter the induced channel preserves trace distance. | The theorem computes collision-free amplitudes. A physical device must realize the specified state, unitary and measurement. |
| [AlgebraicBooleanFirewall](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/AlgebraicBooleanFirewall.lean) | 6 / 16 / 6 | Satisfying dynamics and a freely varying evaluation, or equal formal views | ParamIndep refutes universal evaluative entailment. ProjectionAudit rules out exact semantic classification from the machine view. | The machine view retains the formal statement and verdict label. The intended predicate can vary within one fiber. |
| [AlgebraicCancellation](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation.lean) | 2 / 7 / 2 | Any finite prefix of exact minimum-size observations in AlgebraicBenchmark | The same observations admit opposite classifications of polynomial growth and of class equality in the model. | The model supplies its size profiles and witnessed families. Identifying actual circuit minima needs separate evidence. |

The receipt counts **85 theorems, 62 definitions (including abbreviations) and 10 types**, giving 157 authored declarations. All 44 headline contracts and 22 named controls passed. Generated constants have separate audit entries.

A finite list of exact gate counts admits two continuations in the root model. One is eventually zero. The other grows as $(n+1)^{n+1}$. No exact classifier of superpolynomial growth can read only their common prefix. Firewall 2 fixes the dynamics. At dimension three and $U_H$, all the system-law clauses hold and the evaluation $t\ne0$ fails at time zero. Reducing the dimension to two violates the dimension clause. Replacing the beamsplitter by the identity changes its determinant to $+1$. [Headline contracts](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/HeadlineContracts.lean) · [Verification receipt](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/algebraic-cancellation-verification.json)

## 4. What the November 2026 proofs establish

**Standing on 3 December 2026.** Anthropic released a roughly 70-page paper and roughly 73,000 lines of Lean 4. Its statement gives a superpolynomial circuit lower bound for Hamiltonian cycle over every field and for the permanent outside characteristic two. The published checks use Lean 4 and the independent kernel `nanoda`. OpenAI independently released an exact VP–VNP separation and a Euclidean tensor geometry framework in Strassen’s asymptotic spectrum. Its Lean catalogue specifies where the CAT(0) nonpositive-curvature hypothesis and convexity give the mean-width formula, and separately states the arithmetic hierarchy theorem. Both developments are machine-checked against their formal definitions. As of 3 December 2026, no published independent human peer review of the top-level semantic alignment was found (while an independent kernel replay in PR #51 and statement-equivalence comparisons such as issue #63 were public). For Anthropic a reviewer can inspect `Statement.lean` directly, including what counts as a gate, how degree is bounded and how Boolean witnesses are summed. CB3 imports neither development. [Anthropic paper](https://github.com/anthropics/formal-math/blob/main/vp-vnp/paper.pdf) · [Lean and nanoda checks](https://raw.githubusercontent.com/anthropics/formal-math/main/vp-vnp/README.md) · [PR #51 · kernel replay](https://github.com/anthropics/formal-math/pull/51) · [Issue #63 · statement comparison](https://github.com/anthropics/formal-math/issues/63) · [Statement.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) · [OpenAI release](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/README.md) · [OpenAI Lean catalogue](https://github.com/openai/math/blob/main/lean/docs/379.md)

Bürgisser’s 2000 implication gives $\mathrm{GRH}\land\mathrm{NP}\nsubseteq\mathrm{P/poly}\Rightarrow\mathrm{VP}_{\mathbb C}\ne\mathrm{VNP}_{\mathbb C}$. Under GRH the algebraic separation is **necessary** for that nonuniform Boolean lower bound. The implication supplies no sufficient condition in the reverse direction. [Bürgisser, *Cook’s versus Valiant’s hypothesis*](https://www.sciencedirect.com/science/article/pii/S0304397599001838)

The semantic question has a separate witness. Fix an interpretation `semantics` and a point `i` where it makes the statement true. Two `FormalProofArtifact` records carry the same statement and positive verdict label. One takes the statement’s interpretation as its intended predicate, the other takes its complement. `IsFaithful semantics` requires pointwise equivalence with the intended predicate, and `interpretedTruth semantics i` also requires that predicate to hold at `i`. Only the first record meets both conditions. `ProjectionAudit` therefore rules out an exact classifier from the shared machine view, and `FinitePrefixFirewall` extends the result to any classifier closed under equality of that view. [AlgebraicBooleanFirewall](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/AlgebraicCancellation/AlgebraicBooleanFirewall.lean)

## 5. Complexity and causal-flow trilogy map

| Row | Question handed to the reader |
| --- | --- |
| [CB1 · ComplexityBarriers](../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md) | Which proof methods encounter Boolean complexity barriers? |
| [CB2 · ComputationalArrow](../../../sources/15-codex-theory-conversations/2026-12-03-computational-arrow-np-hardness-postulate.md) | How does the Second Arrow depend on the NP-hardness physical postulate? |
| [CB3 · AlgebraicCancellation](../../../sources/15-codex-theory-conversations/2026-12-03-algebraic-cancellation-vp-vnp-bridge.md) | Which arithmetic restrictions force large circuits or branching programs, and what carries into a transition amplitude? |
| [CFP1 · CausalFlowPhysics](CAUSAL-FLOW-PHYSICS.md) | How does a reversible joint evolution give a local thermodynamic arrow under marginal observation? |
| [CFP3 · InevitableLaws](../../../sources/15-codex-theory-conversations/2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md) | What limits on simultaneous observations or horizon information follow from a chosen physical model? |

CB1, CB2 and CFP3 are concurrent sibling rows outside the CB3 import graph. CFP1 supplies the First Arrow reading and the concrete firewall pattern. The shared formal dependencies for the optical calculation are the operational and quantum layers. Each row’s premises stay at its own handoff. [Package inventory and reproduction commands](../../../experiments/integrated-correction/general-framework/generative-basis/lean/algebraic-cancellation/README.md)
