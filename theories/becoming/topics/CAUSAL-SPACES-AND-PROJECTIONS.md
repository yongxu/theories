# Complex spaces, discriminating situations, and five kinds of projection

[Home](../../../README.md) · [中文](CAUSAL-SPACES-AND-PROJECTIONS.zh.md) · [Paper 11][paper] · [Causal-flow physics](CAUSAL-FLOW-PHYSICS.md) · [Kernel](../KERNEL.md) · [Canonical map](CANONICAL-MAP.md) · [Immanent causal chain](IMMANENT-CAUSAL-CHAIN.md) · [Tests](../../../TESTS.md)

## 1. Four questions in one panorama

**Which differences become visible when we change how systems compose or how we observe them?**
The `CausalSpaceProjection` package (workboard row `CFP2`) joins Ren’s four questions inside *Seeing the Way* (见道), mapping 道理 / wisdom.
The common mathematical question is whether distinct preparations remain distinguishable through a specified interface.

| Core question | Short answer | Read next |
|---|---|---|
| Why complex numbers? | Real matrices simulate finite single-system experiments and attain CHSH $2\sqrt2$. Composite tomography and independent-source networks distinguish the theories. | Paper 11 §2; `ComplexNecessity`, `RenouNetwork` |
| How do the spaces relate? | Causal relations need additional mixing, effects, and composition data to become operational models. Hilbert vectors represent pure states; density operators include mixtures; wavefunctions are chosen coordinates. | §3; `SpaceHierarchy` |
| Which six situations discriminate models? | Keep the restricted observation fixed, then identify an intervention, joint test, or complementary readout that separates the alternatives. | §4; `SituationalDiscrimination` |
| Where do five projection stages arise? | At coordinates, subsystem restriction, decoherence, outcome conditioning, and macroscopic/model/report summaries. These maps have different domains and losses. | §5; `ProjectionTaxonomy` |

```mermaid
flowchart TD
    C["Causal unfolding: possible transitions"] -->|"add mixtures, effects, composition"| O["Operational state space: positive cone and discard"]
    O --> R["Real quantum model"]
    O --> Q["Complex quantum model"]
    O --> G["Classical simplex and post-quantum GPTs"]
    R --> T["Q1: tomography and independent-source network tests"]
    Q --> T
    Q --> D["Q2: density operators"]
    D -->|"pure states or purification on a larger system"| H["Hilbert vectors"]
    H --> P1["Stage 1: wavefunction coordinates (lossless unitary map)"]
    D --> P2["Stage 2: subsystem restriction (partial trace)"]
    P2 --> P3["Stage 3: decoherence (exact pinching under zero overlaps)"]
    P3 -.->|"retain an outcome record"| P4["Stage 4: conditional branch (positive Born weight)"]
    P4 -.->|"change scale and model"| P5["Stage 5: statistic, model, and report"]
    T --> S["Q3: six situations and their separating tests"]
    P5 --> S
    S --> F["Firewall 1: empirical correspondence; Firewall 2: evaluative independence"]
```

The arrows organize representations and experimental access; they do not derive all models from a causal relation.
In particular, conditioning needs a record from the instrument, and the spin model has its own Hamiltonian.

## 2. Why composition matters

For a complex matrix $A+iB$, realification uses blocks $\left(\begin{smallmatrix}A&-B\\B&A\end{smallmatrix}\right)$.
Encoding a density matrix with an additional factor $1/2$ preserves normalization and the single-system trace probabilities.
This encoding does not supply an independent tensor-product simulation for separately prepared laboratories.

In the finite complex model, all Hermitian product observables determine the joint Hermitian matrix, and physical product effects suffice. Two states of a rebit pair agree on every real symmetric product observable. A normalized joint POVM separates them with probabilities $1$ and $0$, giving base distance one (P1.8–P1.11).

The dimension comparison assumes composite size $d_A d_B$, with $d_A,d_B\ge2$; its quaternionic count does not construct a quaternionic composite.

In the Renou network, two normalized positive source states are independent, Bob has a complete four-outcome POVM, and Alice and Charlie have fixed Hermitian contractions.
Summing Bob's subnormalized branches gives $\rho_A\otimes\rho_C$.
Saturation of three CHSH pairs forces a triple-product correlation incompatible with this factorization over the reals.
The finite-dimensional algebraic result is $\mathcal T<6\sqrt2$ for every such real strategy; an explicit four-qubit complex strategy attains $6\sqrt2$.

The machine-checked proof handles the contractions directly through their positive deficits in the CHSH sum of squares. A dimension-uniform noise margin requires a further estimate. Renou et al. give the external numerical NPA bound $\mathcal T\lesssim7.66$. A shared reference across sources can invalidate the independence premise. [Paper 11 §2.3][paper]

## 3. The six-module reading guide

The five subject modules and the root share one [verification receipt][receipt]. Each row below identifies the assumptions behind a result. Exact declaration lines and axiom profiles appear in [Paper 11 §6.2][paper] and the [citation manifest][citations].

| Module | Exact premises to retain | Machine-checked result | Boundary |
|---|---|---|---|
| [`ComplexNecessity`][complex] | Finite matrices; normalized positive state; unitary and valid effect for probability bounds. Product effects suffice for complex tomography; dimension separation needs both sizes ≥2. | Realification identities, real CHSH attainment, real/complex coordinate dimensions, complex product tomography, real product-blind pair with joint separation. | Neither single-system statistics nor CHSH alone forces complex scalars; quaternionic result concerns the stated dimension formula. |
| [`RenouNetwork`][renou] | `RealNetworkModel`: finite index types, two positive trace-one sources, four positive Bob effects summing to identity, three Alice and six Charlie Hermitian contractions. | `renou_real_network_lt_six_sqrt_two`; `renou_complex_network_attains_six_sqrt_two`; strict comparison with the explicit complex witness. | No formal NPA bound near 7.66; no uniform gap inferred from strict inequality. |
| [`SpaceHierarchy`][spaces] | Positive normalization-preserving local channel and `ActsLocallyOnRight`; add `MarginalCompatibleLeft` to identify the supplied marginal. Purification uses finite complex states; uniqueness uses two normalized kets with the same marginal on one common environment. | No-signaling, purification with an environment of system dimension, environmental-unitary uniqueness, no pure finite-classical extension of a mixed state, unitary coordinate isometry, Hadamard and coupling witnesses. | Causal reachability alone gives no quantum reconstruction. Continuum position representations and Type II/III QFT remain outside these finite theorems. |
| [`ProjectionTaxonomy`][projections] | Stage 1 unitary; stage 2 product preparation plus final bath support contained in initial bath support; stage 3 controlled unitaries plus zero weighted overlaps for exact pinching; stage 4 a finite complete orthogonal projector family (`IsOrthoProjFamily`) and strictly positive selected Born weight; stage 5 zero-field Curie–Weiss, with $\beta>0$ and $\beta J>1$ for the combined ordered-regime result and each fixed $h>0$ for the eventual-in-$N$ lower bound. | Lossless coordinates, marginal collision and entropy balance, idempotent pinching versus biased-bath attenuation, selective Lüders branches, interpretation-label independence, hidden macroscopic distinctions and two-map obstruction. | Zero bath overlap need not make the bath alone a readable record. Conditioning does not derive a single-outcome ontology; ordered-regime bounds do not prove a switching time. |
| [`SituationalDiscrimination`][situations] | `OperationalSituationSplit`: equal coarse observations, opposite target truth values, unequal widened readings; each physical instance retains its own state, effect, and network assumptions. | A coarse-only classifier cannot be both sound and complete; the six situations below reuse the sibling and upstream results. | Separating one pair is weaker than tomography; the situations do not form one dynamical trajectory. |
| [`CausalSpaceProjection` root][root] | Firewall 1: arbitrary finite horizon and refuter sound on `AlwaysProductIsolated`, meaning compatibility of the observed local trace with eternal isolated local unitary evolution of $I/2$ (an unreleased Bell pair has the same local trace). Firewall 2: an explicit law witness $L(d,v)$ for `CausalSpaceProjectionLaw`, evaluation independence, and an explicit parameter $v_0$ at that same $d$ with $\neg T(d,v_0)$. | Bell-release prefix obstruction; an explicit Hadamard/mixed-bath configuration; non-entailment of unrestricted evaluation and of any target with a counter-parameter. | Finite agreement does not certify eternal compatibility with that isolated evolution; physical equations do not choose an ethical target. |

## 4. Six situations: retain an agreement, find a separating test

Rungs 1, 3a (real local tomography), 5, and 6 instantiate single-carrier `OperationalSituationSplit` witnesses. Rungs 2 and 4 compare distinct operational interfaces alongside shared local agreements or constraints. The binary SCM supplies its passive and intervention tables directly.

| Situation | What agrees | What separates |
|---|---|---|
| 1. Passive observation and causal intervention | Two binary causal directions have the same passive joint law; isolated and Bell-release histories share a finite prefix. | `do(X=false)` distinguishes the causal models; a later joint release distinguishes the quantum histories. |
| 2. Classical and quantum | Fair classical bit and $\lvert+\rangle$ have the same Z probabilities. | Effect compatibility, readout disturbance, CHSH locality, and universal broadcasting distinguish the model interfaces. |
| 3. Real and complex | Single-system simulation and real CHSH attainment. | Real product-blind pair versus complex tomography; independent-source Renou score. |
| 4. Quantum and post-quantum | No-signaling and base-norm contraction do not select a unique composite. | Quantum CHSH ceiling $2\sqrt2$ versus PR-box value 4. |
| 5. Pure superposition and open mixture | $\lvert+\rangle\langle+\rvert$ and $I/2$ share pointer populations. | X-plus probability 1 versus 1/2; entropy 0 versus log 2; specified joint preparation exposes correlations. |
| 6. Coordinate symmetry and selected pointer basis | Z-pinching and X-pinching both fix $I/2$. | On $\lvert0\rangle\langle0\rvert$, Z-pinching fixes the state while X-pinching returns $I/2$. |

## 5. Five projections, two firewalls

1. **Coordinates:** retain complex amplitudes and transform observables consistently; unitary basis change is invertible.
2. **Subsystem:** discard the environment; different joint states can have the same marginal.
3. **Decoherence:** retain pointer populations; exact pinching is idempotent, whereas the biased-bath witness retains coherence 1/4, then 1/8 with a fresh bath.
4. **Conditioning:** For a finite complete orthogonal projective measurement (`IsOrthoProjFamily`), a branch of weight $p_k>0$ lies at trace distance $1-p_k$ from the unread state. The states coincide iff $p_k=1$. Measuring $Z$ on $\lvert+\rangle$ gives distance $1/2$ for either branch.
5. **Macroscopic/model/report:** a zero mean can hide different distributions. A distinction lost in the model stays lost in every report computed only from that model. At $\beta>0$ and $\beta J>1$, P5.11 checks the $N=2$ central-mode collision and suppression of a central band. Its order-of-limits bound holds for each fixed $h>0$ eventually in $N$; it does not locate exact limiting maximizers.

**Firewall 1:** before applying the network or pointer theorem, specify source independence, accessible effects, bath preparation, and tolerated error.
Cross-source correlation challenges factorization; residual coherence beyond the declared error challenges exact pinching.
A finite passing prefix still leaves later release undecided.

**Firewall 2:** both an explicit satisfying law witness $L(d,v)$ and an explicit counter-evaluation $v_0$ at the same dynamics $d$ with $\neg T(d,v_0)$ are required. If $L$ is independent of evaluation, these premises refute entailment of that target. A tautology has no counter-evaluation: P6.4 requires `hFail : ¬ target v₀`, whereas P6.3 constructs an adverse `Becoming.Unrestricted` evaluation from `p, f`. This is an elementary logical underdetermination check.
The measurement-label application likewise leaves single-outcome ontology open; it does not equate all interpretations' possible predictions.
[生生](../../../THEWAY.md) remains an explicit normative offer alongside the physics.

## 6. Read and verify

The [package receipt][receipt] records 151 authored theorems, 92 definitions, and 7 types across six modules, 56 verified standalone headline contracts, and 21/21 passing tamper controls. [Paper 11 §6.2][paper] gives 57 verified anchors, including the general Lüders formula at P5.8.

From the repository root, run the [citation checker][verifier] against the frozen receipt and current sources.

```sh
python3 -B -O papers/complex-spaces-situations-and-projections/verify_citations.py --strict-lines
```

[paper]: ../../../papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md
[citations]: ../../../papers/complex-spaces-situations-and-projections/citations.json
[verifier]: ../../../papers/complex-spaces-situations-and-projections/verify_citations.py
[complex]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean
[renou]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean
[spaces]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SpaceHierarchy.lean
[projections]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean
[situations]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/SituationalDiscrimination.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection.lean
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/causal-space-projection-verification.json
