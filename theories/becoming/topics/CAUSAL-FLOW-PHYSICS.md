# How a reversible world acquires a local arrow, a classical interface, and a broken symmetry

[Home](../../../README.md) · [中文](CAUSAL-FLOW-PHYSICS.zh.md) · [Formal kernel](../KERNEL.md) · [Canonical map](CANONICAL-MAP.md) · [Immanent causal chain](IMMANENT-CAUSAL-CHAIN.md) · [Alignment foundation](../ALIGNMENT-FOUNDATION.md) · [Tests](../../../TESTS.md)

## 1. The full picture in one glance

**How do entropy, symmetry breaking, classicality, and fundamental physical regularities arise inside one interconnected causal unfolding—without standing outside nature?** This is our reading of [Ren’s questions of 3 December 2026](../../../sources/15-codex-theory-conversations/2026-12-03-causal-flow-physics-and-full-system-synergy.md). [Row CFP1](../../../_process/BECOMING-WORKBOARD.md) gives three answers. Keep the joint state and nothing loses entropy under a unitary. Read only the system and a difference can survive *as a correlation* rather than a local signal. Count spins instead of reading a single spin and two equally weighted, oppositely magnetized populations can have mean zero even when almost no weight lies near zero.

```mermaid
flowchart TD
    U["Global reversible unfolding (S ⊗ E, U): entropy and traceDist preserved"]
    A["Bridge 1 · Internal observer (46 theorems): product input + SupportLe ρ'_E ω (automatic for full-rank baths, e.g. Gibbs) gives Σ ≥ 0; Bell or SWAP gives −log 2"]
    B["Bridge 2 · Pointer records (20): CZ and I/2 give pinch and Σ = I = log 2; biased bath gives c₀₁ = 1/2"]
    C["Bridge 3 · Collective spins (38): finite zero-field mean 0; above βJ = 1 the equator empties and a positive field selects a side"]
    P["Earlier physical pillars: continuity flows, causal past and open-system replenishment"]
    F["Two firewalls (9): a matching prefix does not settle the future; dynamics do not choose whose future counts"]
    R["Reader handoff to cognition and oversight: widen the interface, probe, or make the handoff revocable"]
    U --> A
    A -->|same local channel, controlled U| B
    B -.->|new model and observable: spin magnetization| C
    C -.->|read alongside| P
    A --> F
    C --> F
    C -.->|what could distinguish or unlock the alternatives?| R
    R -.-> F
```

The solid quantum link is one experiment: controlled-Z (`CZ`) gives both exact dephasing and positive entropy production. The dotted link changes model. The root inhabits both models in `PhysicsLaw`; it does **not** derive a spin Hamiltonian from a two-qubit gate. The common question is precise: which distinctions survive the chosen observation and order of limits?

## 2. Three bridges and two firewalls

### Bridge 1 · Where did the entropy go?

The internal observer is a subsystem, not an extra measuring agent. Prepare $\rho_S\otimes\omega_E$, evolve by $U$, and retain only $S$: $\Phi_{U,\omega}(\rho)=\operatorname{Tr}_E[U(\rho\otimes\omega)U^\dagger]$. On the joint state the evolution is reversible; on the marginal it is a channel. With primes denoting final states, one further premise is `SupportLe ρ'_E ω`: the final bath support lies in the initial bath support. This holds automatically for a full-rank bath (`IsPosDef ω.mat`), including a Gibbs bath. Under these premises the exact Reeb–Wolf / ELV balance is

$$\Sigma=\Delta S_S+\underbrace{\operatorname{Re}\operatorname{Tr}[(\rho'_E-\omega_E)(-\log\omega_E)]}_{\text{bath entropy flow}}=D(\rho'_{SE}\Vert\rho'_S\otimes\omega_E)=I(S':E')+D(\rho'_E\Vert\omega_E)\ge0.$$

The bath term is **not** simply its change in von Neumann entropy. It measures displacement against the *initial reference*. For a Gibbs bath it is $\beta\Delta Q_E$, where positive heat is energy gained by the bath. The signed bound is $\beta\Delta Q_E\ge-\Delta S_S$. If the system strictly loses entropy, the bath absorbs heat ($\Delta Q_E>0$) for $\beta>0$; for $\beta<0$ the heat sign reverses, and for $\beta=0$ strict system entropy loss is impossible. The Bell reversal (`past_hypothesis_necessary_bell_countermodel`) explains why the preparation matters: both input marginals are $I/2$, yet the joint state is pure. Disentangle it to $|00\rangle$ and the reference-bath flow is zero while the system entropy falls by $\log 2$. An initially hidden correlation can be *spent* as well as created.

`singular_bath_support_necessary_swap_countermodel` keeps the product preparation: SWAP exchanges $I/2$ with a pure bath $|0\rangle\langle0|$. The system becomes pure, but the final bath now occupies the initial bath’s kernel. The totalized `matLog` is zero on both eigenvalues, 0 and 1, so the reference-bath flow vanishes and $\Sigma=-\log 2$. Here it is support containment, not preparation, that fails.

### Bridge 2 · When are the local states actually classical?

Fix a pointer basis and let $U=\sum_i |i\rangle\langle i|\otimes V_i$. Each pointer value selects a bath unitary. After tracing out the bath, entry $X_{ij}$ becomes $c_{ij}X_{ij}$, with $c_{ij}=\operatorname{Tr}(V_j^\dagger V_i\omega_E)$ and $c_{ii}=1$. If the off-diagonal overlaps vanish, what remains is exactly the diagonal probability distribution. This is the isometric `ClassicalL2` interface **on the outputs**; it does not embed all quantum inputs isometrically or pick a unique measurement outcome.

For `CZ` on $|+\rangle\langle+|\otimes I/2$, both final marginals are $I/2$. The bath marginal has not moved, yet $\Sigma=I(S':E')=\log 2>0$: the missing local coherence and the positive production are accounted for in the **same** calculation. Here “orthogonal records” means vanishing weighted overlaps, not that the final bath marginal by itself can read out the pointer. Change only the bath probabilities to $(3/4,1/4)$ and half the original coherence survives.

### Bridge 3 · How can the mean be zero when the equator is nearly empty?

With $k$ up spins, $m=(2k-N)/N$. At zero field, $k$ and $N-k$ have the same Gibbs weight and opposite magnetizations. Cancellation is exact for every finite size. The mean-field map $m\mapsto\tanh(\beta Jm)$ also respects sign reversal: even an *unstable* zero does not leave zero without a perturbation. For $0\le\beta J<1$ deviations decay; above it small positive deviations grow and there are two nonzero fixed points. Neither result says a finite zero-field sample has a nonzero ensemble mean.

What changes with size is **probability mass**. For $N\ge1$, $p=k/N$, the binomial multiplicity is between $e^{NH(p)}/(N+1)$ and $e^{NH(p)}$, with $H$ binary entropy. Thus the zero-field log-weight per spin is governed by $H((1+m)/2)+\beta Jm^2/2$. Its curvature at zero is $\beta J-1$. Above threshold a point away from zero beats an entire equatorial band by a positive gap. A fixed positive field then tilts the two sides by $\beta hm$. Write $M_N(h)=\mathbb E_{N,\beta,h}[m]$ (with $J$ fixed). The **proved order-of-limits separation** for $\beta>0$, $\beta J>1$ is

$$\forall N\ge1:\ \lim_{h\to0}M_N(h)=M_N(0)=0;\qquad \exists a>0\ \forall h>0:\ M_N(h)\ge a\ \text{eventually in }N.$$

Field first, then size, gives zero. In the other order the *same* positive floor works for every fixed $h>0$; the required size may depend on $h$. Any reverse iterated limit, **if it exists**, is at least that floor. Lean does not assert its existence or identify it with $m^*$.

### Premise–theorem–boundary ledger (Stratum 1)

Names in the table are in `CausalFlowPhysics`. Each module link opens the statements and proofs. Counts are theorems / authored declarations.

| Source | Premise | What Lean proves | Boundary or distinguishing test |
|---|---|---|---|
| [InternalEntropyProduction · 46/63][entropy] | Finite density matrices, joint unitary; same product bath and supported input pair for the relative-entropy comparison | `vonNeumannEnt_unitary_invariant`, `global_reversible_vs_local_arrow`: global entropy and distinguishability preserved; local relative entropy and trace distance cannot increase | No strict local loss for every channel; no global entropy arrow |
| Bridge 1 | Product preparation; final bath support contained in initial bath support | `exact_quantum_entropy_production`, `exact_quantum_entropy_production_eq_zero_iff`: exact balance above; zero iff the final joint state is the product of its system marginal and the original bath | `past_hypothesis_necessary_bell_countermodel`: drop product preparation; `singular_bath_support_necessary_swap_countermodel`: drop only support containment. Both give $\Sigma=-\log 2$ |
| Bridge 1 | Nonempty finite Gibbs bath, Hermitian $H$, real $\beta$, product input | `quantum_landauer_thermal_bound`: $\beta\Delta Q_E\ge-\Delta S_S$; slack is mutual information plus bath relative entropy | Energy change is evaluated for that bath Hamiltonian |
| Bridge 1 | Family of Stinespring channels, same chosen channel on both states; initial `traceDist` at most $\varepsilon$ | `stinespring_induces_willems_viability`: distance is zero-supply Willems storage (`WillemsDissipative`); the pair lies in `Becoming.Viability.Kernel` for the distance bound | This preserves a bound, not the ability to distinguish every pair |
| [DecoherenceAndClassicality · 20/27][pointer] | Controlled unitary family; add `OrthogonalEnvRecords` for full dephasing | `pointer_decoherence_entry_law`, `orthogonal_records_eq_pinch_apply`, `orthogonal_records_eq_pinch`: entry law on all matrices; output state is `diagState (diagDist ρ)` | `cz_partial_decoherence_wall`: $c_{01}=1/2$, output entry $1/4$, not `LayerJoins.pinch` |
| Bridge 2 | Same zero overlaps for distinct indices | `orthogonal_records_traceDist_eq_tvDist`, `orthogonal_records_effects_joint_compatible`, `orthogonal_records_states_broadcastable`: output distance equals classical TV; any two pulled-back effects are compatible; any two outputs commute and admit a common broadcaster | Not compatibility or broadcasting of arbitrary unprocessed states; `cz_einselection_entropy_and_classicality` supplies the joint positive witness |
| Bridge 2 | Finite sector with two distinct multiplicity indices; separately, lossless evolution of distinct inputs and jointly separating projections with finite output lists | `subalgebra_commutant_blindness_and_healing`: all local observables agree but a commutant observable separates. `lossless_global_compression_expands_environment`: input count ≤ product of the two output-list lengths | The latter invokes `Becoming.Law.Lossless.narrowing_spreads` from `Becoming.LeastLoss`; it is a counting bound, not an entropy identity |
| [CurieWeissSSB · 38/52][spin] | Finite size, zero field; deterministic mean-field step at exactly zero | `cwExpectedMag_zero_field_eq_zero`; `cwMeanFieldStep_commutes_neg` and `cwMeanFieldStep_keeps_zero` use `Becoming.Law.Commutes` | A symmetric mean does not distinguish concentration at zero from two opposed peaks |
| Bridge 3 | $0\le\beta J<1$, initial $\lvert m\rvert\le r$ for the tube; separately $\beta J>1$ | `cwParamagnetic_certifies_kernel`, `cwParamagnetic_tendsto_zero`: `OperationalSpace.ContractiveTube` and convergence to zero. `cwFerromagnetic_zero_unstable`, `cwFerromagnetic_broken_fixed_points`: local outward drift and paired fixed points $\pm m^*$, $0<m^*<1$ | Neither strict regime claims critical scaling at $\beta J=1$ |
| Bridge 3 | $1\le N$, $k\le N$ for the sandwich; $\beta J>1$ for the equator; also $\beta>0$ for the field tilt | `cwChoose_sandwich`, `cwWeight_sandwich`, `cw_equator_exponential_suppression`: for some $\delta,c>0$, eventually $\Pr(-\delta\le m\le\delta)\le(N+1)^2 e^{-Nc}\to0$. `cw_noncommuting_thermodynamic_limits` gives the field/size separation above | Equilibrium mass, not a switching time or a permanently locked trajectory |
| [Root · 9/17][root], Firewall 1 | Any finite horizon $T$; classifier depends only on the common prefix, or refuter is sound on isolated traces | `local_observation_prefix_cannot_certify_global_isolation`, `local_sound_monitor_passes_bell_release`, `finite_magnetization_prefix_cannot_certify_permanent_lock` | Constant mixed and Bell-release traces agree through $T$; one changes at $T+1$. Likewise one-spin readings can agree at $+1$ then split. No sound **and** complete prefix classifier |
| Root, Firewall 2 | Inhabited `PhysicsLaw` (`CZ`, mixed bath, $\beta=1,J=2$); evaluative parameter absent from the law | `causal_flow_physics_firewall_not_entails` refutes entailment of `Becoming.Unrestricted`; `causal_flow_physics_cannot_entail_target` generalizes to any target with a failing parameter | Keep the dynamics; take the evaluation $t\ne0$. It fails at time zero for the supplied position and formation |

The firewall witnesses answer different questions. In Firewall 1, `AlwaysProductIsolated` means **compatibility** of each local reading with unitary evolution of a maximally mixed input, not tomography of the hidden joint state. A sound monitor that does not refute the Bell prefix has not certified it. In Firewall 2, even complete knowledge of the stipulated dynamics leaves the evaluation free. More data can reveal a missed correlation; it cannot supply a missing ethical premise.

## 3. What this explains, and where it stops

This is a **principle-theory explanation with constructed models**: changing the accessible algebra, preparation, or order of limits changes what a law can say inside a system. The earlier pillars on `main` identify what must cross a boundary in other models. [Continuity][continuity] proves `balancing_iff`: on a distinct finite list, conservation on the specified regions is equivalent to existence of a balancing flow; [BalanceRegions][regions] tests the cuts. [Presence][presence] distinguishes the causal past from a present read along a particular order of births. In [Continuation][feeding], `Becoming.Flow.fed_from_beyond` rules out a permanently cut-off supply for a finite enclosed family under balance, dissipation and arbitrarily late taking. [Donsker–Varadhan][dv] relates risk-sensitive burden to a KL-penalized optimization on finite support. These are neighboring results, not consequences of `CZ`.

CFP1 does not construct the Lagrangians of the Standard Model or general relativity; derive Noether’s theorem, Goldstone or Higgs mechanisms for continuous Lie groups; construct Type II/III von Neumann QFT; or recover a Lorentzian metric. The Bell wall shows why **some preparation restriction** is needed for the universal sign claim, not that every correlated state violates it or that the cosmological Past Hypothesis has been derived. Nor is activity necessarily dissipation: the [physical-coverage study][coverage] distinguishes an equilibrium persistent current from what it costs to maintain the apparatus.

**Rule 2 in practice:** before calling an observed system an instance, specify the bath preparation, the basis and overlaps, or the field protocol and finite sizes. A reproducible residual off-diagonal entry beyond declared error counts against exact pinching in that basis. A significantly nonzero finite-size *ensemble mean* counts against the stated zero-field symmetric preparation; a single large magnetization does not. These test correspondence (Stratum 2), not the Lean implications. [生生](../../../THEWAY.md) remains an offered direction (Stratum 3).

## 4. Four-layer organ map: who hands what to whom?

Ren’s second question asks what the sessions can produce **together**. The useful unit of exchange is a distinction one interface loses and another can test. The matrix specifies proposed handoffs for the merged release, not new import edges or claims that all tracks have landed.

| Layer | Producer → consumer | What crosses; how to know the handoff worked |
|---|---|---|
| 1 · Physical substrates | CFP1 ↔ [FB2](../../../_process/BECOMING-WORKBOARD.md) ↔ [LR0](../../../_process/BECOMING-WORKBOARD.md) / [LR1](../../../_process/BECOMING-WORKBOARD.md) / [LR2](../../../_process/BECOMING-WORKBOARD.md) | Pass the finite quantum channel, distance storage, and broadcastable output pair, not a universal quantum postulate. Compare FB2’s hybrid Type I $\ell^1(\mathbb N,M_2(\mathbb C))$, `gbit`/PR-box and BBLW no-broadcasting scope: PR-box CHSH $4$ is not LR2’s quantum Tsirelson bound $2\sqrt2$. LR0 checks premises, LR1 keeps imports acyclic, LR2’s $n$-node Willems M-matrix test needs network gains, not just one pair’s DPI. |
| 2 · Life, mind and social attractors | CFP1 + [FB1](../../../_process/BECOMING-WORKBOARD.md) → [JD1 / SeeingTheWay][seeing], [JD2 / ImmanentChain][chain], [EA1][affect] / [EA2](../../../_process/BECOMING-WORKBOARD.md) | Hand off **two different limit protocols**: fixed temperature, $N\to\infty$ versus finite population, mutation $\varepsilon\to0^+$ in a KMR chain. FB1 also asks when choices reveal a preference. For sufficiency vs. craving, envy, or recursive theory of mind vs. paranoia, name the state, feedback and perturbation before interpreting a basin. Neither limit proves a psychology or an ethic. |
| 3 · Situational tracking and learner oversight | CFP1 → [PRC3](../../../_process/BECOMING-WORKBOARD.md) → [FB3](../../../_process/BECOMING-WORKBOARD.md) / [FB4](../../../_process/BECOMING-WORKBOARD.md) | Use the Bell-prefix collision to test `ProjectionAudit`: $X_{\rm full}\mapsto(X_{\rm verbal},\mathrm{Loss}(\pi_{\rm lang}))$. Localize the dropped coordinate; distinguish loss at a turn/seam from loss in the model. FB3 proposes Gram–Schmidt orthogonal feature birth; test that the added feature separates the pair without spoiling old readouts. FB4 compares four non-oracle probes (`canaryDisagreement`, `witnessDivergence`, `auditLoad`, `writeCoupling`) with write access separated. None measures quantum $I(S':E')$ in a learner. |
| 4 · Portable checking and public ground | [PRC1](../../../_process/BECOMING-WORKBOARD.md) → [PRC2](../../../_process/BECOMING-WORKBOARD.md) / [PRC4](../../../_process/BECOMING-WORKBOARD.md) → [WS](../../../_process/BECOMING-WORKBOARD.md) / [WT](../../../_process/BECOMING-WORKBOARD.md); [SH1](../../../_process/BECOMING-WORKBOARD.md) → [HC1](../../../_process/BECOMING-WORKBOARD.md) | Give the Premise & Refutation Compiler one case; require the symbolic and combinatorial Chinese surfaces to yield the same typed intermediate representation and verdict. PRC4 targets a browser-native `<150 KB` `wasm32` `Daoli-μCIC` checker and a self-hosted tri-surface `文` **compiler**, not a self-hosting trusted kernel. WS/WT’s 33-language ground carries readings, not extra proof authority. SH1 owns structural hygiene; HC1 integrates frozen, checked tips. |

## 5. Three immediate synergy contracts for 都合流的版本

1. **S1 · A physics fixture is a counterexample with a projection (CFP1 + PRC3 + PRC1/2/4).** Export three proposed `Map / Projection` cases, each with preparation, retained observable, dropped distinction, Lean anchor and expected verdict. **Bell:** retain the initial local $I/2$, omit joint correlations; reject unconditional $\Sigma\ge0$ ($-\log 2$), leave an agreeing prefix undecided. **Biased bath:** retain pointer populations, omit $c_{01}$; reject exact pinching (output entry $1/4$). **Finite spins:** retain the zero-field ensemble mean, omit the distribution of $m$; reject a positive finite-size mean, do not infer concentration at zero. Accept the handoff when PRC3 locates each loss and both PRC2 surfaces and PRC4 replay PRC1’s same expected judgments. Reference the Lean proofs; a browser fixture need not reprove matrix analysis.
2. **S2 · Acyclic imports (CFP1 + FB1/2 + LR1/2).** CFP1 directly uses `OperationalSpace`, `UmegakiDPI`, `QuantumMultiBody` and lower interfaces; none of its four modules imports `UniversalKernel`. Keep it a sibling of FB1/FB2, not a dependency of the substrate it illustrates. LR1’s merge check is to rebuild those lower layers first, then the siblings, inspect the resolved dependency graph for back-edges, and rerun CFP1’s signatures and audit. LR2 can consume the storage interface without importing spin or psychology into the kernel.
3. **S3 · One reader spine, not one dynamical equation (CFP1 + JD2 + EA2 + FB4).** Follow the diagram in §1 from an internal observation to a lost distinction, then ask what feedback can lock it out and what widening, probe or revocable handoff could restore it. In physics name the omitted correlation or field protocol; in cognition name a rival interpretation and an observation that separates it; in oversight name an independent witness whose channel the learner cannot rewrite. Accept each handoff only with its own premises, one separating test, and both firewall questions: *What can still change after this log? Which evaluation was supplied?*

## 6. Reproduce the verification

Source inventory: **113 theorems / 159 authored declarations** (46/63 + 20/27 + 38/52 + 9/17). The local Lean audit reports **0 warnings**, **no unused leading theorem premises detected**, and aggregate axiom set exactly `{Classical.choice, Quot.sound, propext}` (individual declarations may use fewer). This is not an axiom-free package.

From the repository root, use the parent Lake project’s pinned Lean toolchain and built dependencies. The [checker][checker] rebuilds the sources, rejects `UniversalKernel` anywhere in the import closure, checks 36 complete type contracts in Lean, runs all 19 named [tamper and control cases][tampers], and records SHA-256 digests for the four modules and three verification files in the [JSON receipt][receipt]. Read its verdict even if the command fails: clean elaboration is distinct from the frozen-path gate on branch edits since the merge-base with `main` plus dirty paths (tip differences are informational). A full pass requires exit zero, `status: passed`, `headline_contracts_verified: true`, `frozen_paths_checked_untouched: true`, and `tampers_checked: true`.

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics
rg -c '^theorem ' CausalFlowPhysics/*.lean CausalFlowPhysics.lean
rg -c '^(noncomputable )?(theorem|def|abbrev|structure) ' CausalFlowPhysics/*.lean CausalFlowPhysics.lean
python3 -B -O check_causal_flow_physics.py
python3 -Bc 'import json; r=json.load(open("causal-flow-physics-verification.json")); print(r["status"], r["tampers_checked"], r.get("error", ""))'
# To replay just the controls independently:
python3 -B -O test_causal_flow_physics_tampers.py
```

[entropy]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/InternalEntropyProduction.lean
[pointer]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/DecoherenceAndClassicality.lean
[spin]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics/CurieWeissSSB.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/CausalFlowPhysics.lean
[checker]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/check_causal_flow_physics.py
[tampers]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/test_causal_flow_physics_tampers.py
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-flow-physics/causal-flow-physics-verification.json
[continuity]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuity.lean
[regions]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/BalanceRegions.lean
[presence]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Presence.lean
[feeding]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuation.lean
[dv]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DonskerVaradhan.lean
[coverage]: ../../../_process/research/2026-10-05-generative-foundation-review/foundation-assessment/PHYSICAL-COVERAGE.md
[seeing]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/SeeingTheWay.lean
[chain]: IMMANENT-CAUSAL-CHAIN.md
[affect]: AFFECTIVE-ATTRACTORS.md
