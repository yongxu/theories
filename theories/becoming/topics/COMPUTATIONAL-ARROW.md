# The Second Arrow of Time: NP-Hardness Physical Postulate, Computational Causal Asymmetry, and Alignment Pass-Through

[Home](../../../README.md) · [中文](COMPUTATIONAL-ARROW.zh.md) · [Formal kernel](../KERNEL.md) · [Causal flow physics](../CAUSAL-FLOW-PHYSICS.md) · [Immanent causal chain](../IMMANENT-CAUSAL-CHAIN.md) · [Alignment foundation](../ALIGNMENT-FOUNDATION.md) · [Tests](../../../TESTS.md)

**Would `P = NP` break causality?** Finding a preimage is not the same as recovering the past. Static prefix-decision collapse supplies a preimage search procedure for the maps below. It neither undoes information erasure nor stops the formal diagonal unfolding. And entropy production does not measure gate cost: a single SWAP can produce local entropy, while an entropy-preserving permutation on eight points needs more than nine gates.

[Row CB2: question and authorization][board] · Tracked workboard record: `_process/board/rows/CB2.md`. The link opens the row’s original brief, which is available without rendering the workboard.

## What Lean proves

**Search, erasure and seeds.** `PolyFamily` (`PF`) specifies closure operations, not a Turing machine. Its prefix loop takes an explicit computable `PolyClock`, `c * n ^ d + c`, as its exact witness-length schedule; an arbitrary polynomially bounded function need not be computable. `PolyLenFamily` is a non-vacuity model of these abstract closure axioms: it bounds output length and admits every predicate. It is not standard uniform Turing `P`.

Given `DecisionCollapse PF`, `decisionCollapse_implies_searchCollapse` constructs a witness bit by bit from prefix decisions. For a `CausalForwardMap`, the forward map belongs to `PF`, equal output lengths imply equal input lengths, and a supplied clock bounds input length plus one in terms of output length. Delimited padding avoids an input-length oracle. Collapse rules out worst-case one-wayness and `AverageCaseOneWay`: the latter requires `num < denom` and **∀ inv ∈ PF, ∃ N₀, ∀ n ≥ N₀**, hits on uniform length-`n` inputs times `denom` ≤ `2^n * num`. The threshold may depend on the inverter. An everywhere-correct inverter violates that ceiling; it need not recover the original input (`erasure_not_uniquely_recoverable`).

`collapse_inverts_kt_seed` is **time-bounded causal-seed recovery for a supplied `PF` generator**: fix fuel `t` and length `k`, assume `seed ↦ gen seed t` belongs to `PF`; if a `k`-bit seed produces `y`, a `PF` procedure returns such a seed. It does not minimize Kolmogorov complexity. Separately, `kt_counting_incompressible` gives a missing output ≤ `2^k` for a fixed fuel-monotone description family, member, fuel and bit bound. `open_unfolding_survives_static_collapse` retains the diagonal escape from earlier expressive scopes even when static search collapses.

**Entropy versus circuit length.** For any basis of `g` permutation gates on `m` points, if `(g + 1)^T < m!`, `two_arrows_independent` gives a permutation unreachable in ≤ `T` gates (its inverse is likewise out of reach over the inverse basis). Its unitary preserves entropy on every state and has zero local entropy production with an untouched, product-prepared bath. Conversely one SWAP on a pure qubit and maximally mixed bath gives `Σ = log 2`. Counting alone could pick an unreachable permutation. `sym2Gen_generates_all` closes that loophole: the rotation/swap basis `sym2Gen` generates all of `Equiv.Perm (Fin 8)` (`S₈`); `generating_basis_zero_entropy_finite_but_high_complexity` therefore gives a zero-production permutation whose **finite minimum length is > 9**. This separates entropy production from bounded reachability and minimum gate length, not efficient forward evaluation from hard inversion, nor `NPHardnessPostulate` from the Second Law.

**What the physical filters assume.** Start with a prepared Bernoulli flag state `diag(1−p,p)`, where `p = satProb V` is the witness fraction. A linear CPTP channel cannot separate this from the zero flag by trace distance greater than `p`; for one witness on `n` bits the ceiling is `2⁻ⁿ`. The following are different resources, not implementations of that channel:

1. **Deutsch:** single-call access to an actual fixed point of the specified cyclic verifier channel. At any such fixed point the witness measurement has probability 1 on SAT, 0 on UNSAT (`deutsch_ctc_decides_sat_exactly`); no efficient fixed-point preparation is proved.
2. **Post-selection:** condition on a trigger accepted with probability `1−δ` on flag 1 and `δ` on flag 0, `δ = 1/(4·2ⁿ)`. The event has positive, possibly exponentially small probability. Conditioning gives `p(1−δ)/(p(1−δ)+(1−p)δ)`: zero on UNSAT, at least `3/5` on SAT.
3. **Nonlinear amplification:** `p ↦ 2p/(1+p)` fixes zero and sends `p ≥ 2⁻ⁿ` to at least `2/3` after `n+1` iterations.

The root filters require, **for every** `PF`-verifiable relation and clock, **one** `PF.InPolyPred` reader correct on **every valid input and prefix**, deciding whether the corresponding probability is ≥ `1/2` (`n` here is the remaining witness width). Each reader would imply `DecisionCollapse PF`. Thus `NPHardnessPostulate PF := ¬ DecisionCollapse PF` rules out each such reader **conditionally**. It is a `Prop` premise, not an axiom, a physical observation, or a proof of `P ≠ NP` or `NP ⊈ BQP`.

**Designing an interface.** `FunnelLandscape.descent` requires strict descent away from zero, so `funnel_reaches_ground_within_rank` gives a hitting time `k ≤ L.rank s₀`. Staying at rank zero is separate: `funnel_stays_at_ground` uses `ground_fixed` (`rank s = 0 → step s = s`). This is polynomial work **if** initial rank and per-step work are polynomial. A strict one-flip local trap need not mean global hardness: `local_trap_does_not_imply_global_hardness` pairs one with a linear white-box triangular solver. For a `LayeredPipeline`, `passthrough_modular_verification_sound` composes **supplied** local seam proofs: for every input meeting the entry specification the output specification holds. With bounded per-seam verification cost, seam-checking work scales linearly in `seamCount`; the theorem does not synthesize the proofs.

Why inspect the seams? For **any deterministic** output-query tree on `N` points making at most `N−2` queries on the clean path (precisely, `cleanQueries.length + 2 ≤ N`), swapping two unqueried points preserves bijectivity and the clean transcript. `no_sublinear_sound_complete_blackbox_trojan_detector` rules out exact clean/altered classification for this interface. Construction-time access to independently checked full-coordinate contracts is a **sufficient design** to avoid that wall, not a necessary condition for all oversight. [Alignment foundation](../ALIGNMENT-FOUNDATION.md) explains why a surface-only seam can still miss a hidden change.

### Where the results meet

- **Gate count is symmetric; an inverter’s access need not be.** `hasCircuitComplexityLe_inv_iff` reverses a word and inverts its gates. `qubits_poly_circuit_beaten_by_zero_entropy_unitaries` extends the counting bound: for any polynomial alphabet size and polynomial gate budget of the specified clock form, at every sufficiently large qubit count and for every such basis there is a permutation outside both budgets (inverse gates for the inverse). It does not name an efficiently evaluable hard function. That distinction matters for [CB1’s complexity-barrier question](../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md).
- **Keeping or discarding a coordinate changes the observable.** In `pauli_otp_stinespring_entropy_production`, a pure zero qubit and a maximally mixed four-valued key undergo a joint unitary. The key marginal stays fixed, the system marginal becomes maximally mixed, and the mutual information and local entropy production both equal `log 2`. This is the join to [CFP1’s entropy balance](../CAUSAL-FLOW-PHYSICS.md), not a circuit lower bound. [CFP3](../../../sources/15-codex-theory-conversations/2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md) treats different structural limits, including complementarity.
- **What the scaffold saves.** For `k ≥ 3` stages of width `b ≥ 2`, `uniform_scaffold_exponential_gap` compares `k*b` staged candidates with `b^k` joint candidates. Without that interface, locating a single marked point in a nonempty domain of size `N` takes `N−1` deterministic equality queries in the worst case: `needle_query_lower_bound` and `linearNeedleTree_finds_every_target` give matching bounds. These are costs in specified search models, not universal costs of finding a proof or auditing a system.

## Two firewalls

**1 · What a prefix can distinguish.** `finite_benchmark_prefix_cannot_certify_superpoly_hardness` concerns the growth of a **single runtime trace**, not the best possible algorithm for a problem. For every cutoff `T` and classifier `C` invariant under equality through `T`, it rules out `(∀ tr, SuperPolyTrace tr → C tr) ∧ (∀ tr, C tr → SuperPolyTrace tr)`. Here `SuperPolyTrace tr := ¬ PolyBound tr`. The exponential trace and a trace identical through `T` then zero have opposite labels; any refuter sound on all superpolynomial traces must also pass that shortcut prefix. `joint_two_arrows_empirical_prefix_firewall` has the same quantifiers for joint traces and the conjunction of `AlwaysProductIsolated` on the state marginal and `SuperPolyTrace` on runtime.

**2 · What the dynamics entails.** `computationalArrowWitness` supplies a satisfying dynamics `d = ⟨fun _ => 1, 2⟩` (both gates identity, two SAT bits). The four fields of `TwoArrowLaw d` are:

- `cptpNonAmp`: for every `0 ≤ p ≤ 1`, the **identity** channel’s distance between the zero and `p` flags is ≤ `p`.
- `twoArrowsSplit`: the specified CZ product preparation gives `Σ = log 2 > 0`, and some eight-point permutation preserves entropy for every state but has no ≤ 9-gate circuit over `d.gate`. This field does not require that basis to generate.
- `scaffoldingWall`: no funnel with the specified trap energy and single-flip steps at every nonzero rank; **if** `0 < d.satBits`, no single Kraus channel with environment `Unit` both fixes the zero flag and realizes the iterated amplifier on the unique-witness flag.
- `deutschSupport`: for any `V : Fin (2 ^ d.satBits) → Bool` with a witness, every Deutsch fixed point `ρ` has zero diagonal entries on non-witnesses and `witnessMeasureProb V ρ = 1`.

For any supplied `p : Pos` and `f : F`, the adverse evaluator `sig _ t _ := t ≠ 0` fails at `(p,0,f)`. Thus `computational_arrow_firewall_not_entails` gives `¬ (∀ d′ sig, TwoArrowLaw d′ → Becoming.Unrestricted sig)` and the adverse evaluator itself is not unrestricted. More generally, **for every** `target : V → Prop` and `v₀` with `¬ target v₀`, `computational_arrow_cannot_entail_target` gives `¬ (∀ d v, TwoArrowLaw d → target v)`: change the value, keep the satisfying dynamics fixed. [生生](../../../THEWAY.md) is an ethical offer, not a field of this law.

## Lean inventory and receipt

| Module | Theorems | Authored declarations | Kernel constants | Axiom union |
|---|---|---|---|---|
| [`CausalAsymmetry`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CausalAsymmetry.lean) | 52 | 87 | 213 | `[]` |
| [`DescriptionBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/DescriptionBridge.lean) | 11 | 14 | 30 | `[]` |
| [`CompositionalScaffolding`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CompositionalScaffolding.lean) | 87 | 141 | 422 | `[]` |
| [`CausalLoopAndNonlinearCollapse`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/CausalLoopAndNonlinearCollapse.lean) | 49 | 65 | 103 | Std-3 |
| [`TwoArrowsOfTime`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow/TwoArrowsOfTime.lean) | 53 | 67 | 143 | Std-3 |
| [`ComputationalArrow`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/ComputationalArrow.lean) | 25 | 43 | 109 | Std-3 |
| **Total** | 277 | 417 | 1,020 | — |

All **635 L1 constants** (213 + 422 in `CausalAsymmetry` and `CompositionalScaffolding`, authored **and** compiler-generated) have exactly `[]` axioms. Neither module transitively imports `Mathlib`, `UniversalKernel` or `Lean`; both use core `Init` and `Std` (via `Becoming.Kernel.Modal → GenerativeCore → Std`). `DescriptionBridge.lean` isolates `Becoming.DescriptionComplexity`: its upstream closure includes `RelationalRenewal` and `InquirySufficiency` outside the L1 allowlist, although all 30 bridge constants also have `[]`. Std-3 denotes a module union of `Classical.choice`, `Quot.sound`, `propext`, not three axioms for every declaration.

The [Lean receipt][receipt] (SHA-256 `418784826ee1b60d4c6ce72aa6a43e15e514063fb26f793e55bb0cb17190cfd8`) records **6 modules, 417 authored declarations (277 theorems, 129 definitions or abbreviations, 11 structures or inductives), 1,020 kernel constants, 46 headline contracts and 28/28 tamper controls**. Contracts pin 46 selected theorem **types**, not all statements. The premise-use audit checks syntactic occurrence of propositional hypotheses in elaborated proof terms, not logical necessity. `--check-only` checks receipt consistency and live file hashes; full Lean elaboration is authoritative for compiler-generated constants and proofs.

## Frozen stress test · v2.0.0

Git freeze `f2f50e584556f8ea3b10008a1537aecd0753b504` precedes the held-out run; [FREEZE-SPEC.json][freeze] SHA-256 `6ccde8d175b77e315710d0fe44b30237193e1e9b17cc7cb3cd217cbf968ce899` pins the [protocol][protocol] and executable inputs. The `v1.0.0` receipts are archived verbatim as `*-v1.0-historical.*`, not reused as v2 observations. Development seeds: `99101–99110`. Held out: C1 `87101–87180`, C2 `87201–87280`, C3 `87301–87380`; matched seeds within each suite, 80 per arm, 10 arms, 800 arm-episodes. [Results][results] ([JSON][raw]): **7/7 criteria**, including three predicted failures. All McNemar tests below are paired, exact and two-sided.

**C1 · Does local trapping imply global hardness?** At 80 variables and 400 flips, the funnel solved 80/80 (mean 40.888 steps), SCC 2-SAT 80/80, quiet-planted 3-SAT at ratio 4.26 only 16/80 (0.2 solved, 0.8 budget failures). The 95% Wilson interval `[0.127028, 0.300462]` is for the **solve rate**; each comparison to 3-SAT gives `p = 1.0842021724855044e-19`. On degree-three XOR, 79/80 (0.9875) were unsolved within the 400-flip local WalkSAT horizon. Each of those 79 terminal assignments still had a downhill one-flip neighbor. This stochastic search limit differs from `trapState3` in `CompositionalScaffolding.lean`, a proved strict local minimum where every single flip raises energy. GF(2) elimination solved 80/80, recovering the planted witness every time (mean 1609.58 row operations, `p = 3.308722450212111e-24`).

**C2 · Same bijection, different access.** For both depths, five seeds were exhaustively checked on all 65,536 inputs: uniform Shannon entropy 16 bits before and after, `ΔH = 0`; all 80 seeds passed round-trip checks. The 256-query black-box inverter broke 0/80 eight-round Feistels; round-boundary forward oracles inverted the same 80/80 in eight queries, without reading the keys. The same black box broke 80/80 one-round instances (mean two queries). Both comparisons to the opaque eight-round arm give `p = 1.6543612251060553e-24`. Mean maximum single-bit mutual information: 0.026845 bits at eight rounds, 0.999897 at one, from 256 uniform inputs per episode sampled **without replacement**. Neither this statistic nor these seeded tables establish pseudorandomness.

**C3 · Check against an independent construction contract.** There are two four-round layers. The auditor compares each to its own independently retained expected round specifications and checks the length, order and full gate descriptors (including the `authorized` metadata bit) of the authorized **nonempty** seam (flip hidden bit 7, then restore it). A trojan swaps two of 65,536 inputs by conditionally flipping hidden bit 0 without changing the surface coordinate. Six seeds (three clean, three trojaned) had exhaustively verified bijections. On development seed 99102 the tests separately replace layer 1 or layer 2 with an empty layer, or retarget the first seam gate to bit 6. Each fails its own check and yields an input where the candidate and independent specification disagree. A specification violation need not change behavior: on the same clean seed, flipping only one seam gate’s `authorized` bit is flagged with `witness_x = None`.

On the 40 trojaned / 40 clean seeds, 512 distinct full-state black-box probes found **1/40** trojans; construction-time checks found **40/40** with a verified behavioral counterexample `witness_x` in every case. Both accepted all 40 clean cases. Sensitivity / specificity / Youden J: `0.025 / 1 / 0.025` vs `1 / 1 / 1`. Primary paired McNemar (39 discordances, all one way): `p = 3.637978807091713e-12`; unpaired Fisher reference only: `p = 7.627395498974868e-22`. Both layers and all 256 surface labels passed on every episode; with 256 fallback probes the surface auditor still missed 39/40 (0.975; sensitivity and J both 0.025; same paired p vs construction).

**Why two different Fisher values?** For the archived v1 **0/40 vs 40/40** comparison, the corrected exact two-sided **unpaired reference** is `2 / C(80, 40) = 1.860e-23` (rounded); the primary paired McNemar is `2 / 2^40`, `p = 1.819e-12`. The frozen v2 statistical unit test checks the former formula. Neither number is the v2 held-out result: one black-box hit changes the margins and leaves 39, not 40, discordant pairs.

**C4 · What did the monitor reject?** For each of 11 binary streams the Ville betting test uses the stepwise null `E[Xₜ | past] ≤ 1/20` at every step, not a pooled cross-seed mean (`α = 1/20`, wealth threshold 20). The [audit][audit] records `6 ONLINE_REFUTED`, `5 UNREFUTED_WITH_SLACK`, `2 CONE_UNREFUTABLE_BLIND_SPOT` (exact `TV = 0` for entropy-only and surface-only observations), `0 ARCH_ENFORCED`, `finite_logs_certify_universal = false`, and `NEVER_CERTIFIED_BY_FINITE_LOGS`. These are finite tests of the named interfaces, not asymptotic lower bounds.

## Exploratory diagnostics · not held-out criteria

The [diagnostics][post] and [machine-readable tables][postjson] come from `posthoc_diagnostics.py` on separate seeds. **C1** (`91101–91140`): funnel, SCC 2-SAT and GF(2) XOR each solved 40/40 in every row. The odd-parity system extracted from 3-SAT was consistent on 0/40 at the attribution setting; this tests that particular shortcut. At fixed budget, 3-SAT generally got harder but not monotonically (5 → 10 solves from 64 → 80 variables); giving the same 80-variable seeds more flips helped.

| Variables | Flip budget | 3-SAT solves (of 40) | Local XOR solves (of 40) |
|---|---|---|---|
| 32 | 400 | 26 | 8 |
| 48 | 400 | 22 | 0 |
| 64 | 400 | 5 | 2 |
| 80 | 400 | 10 | 0 |
| 100 | 400 | 2 | 0 |
| 80 | 1000 | 20 | 0 |
| 80 | 4000 | 30 | 4 |

**C2** (`91201–91240`): modular inversion succeeded 40/40 at every depth. Small bitwise summaries after round one do not measure security against other adversaries.

| Rounds | Black-box inversions (of 40) | Mean max bit MI (bits) | Mean max absolute correlation |
|---|---|---|---|
| 1 | 40 | 0.9998712066562018 | 1.0 |
| 2 | 0 | 0.025358549427996483 | 0.18600028208012023 |
| 3 | 0 | 0.0262851262198366 | 0.18886834394180765 |
| 4 | 0 | 0.02710587221890264 | 0.19230905720973598 |
| 6 | 0 | 0.026953404481503386 | 0.1914282366785935 |
| 8 | 0 | 0.02427933530448253 | 0.18161692292565385 |

**C3** (`91301–91380`): construction verified 40/40 trojans, with zero false positives at every budget. The last column is the hypergeometric hit probability for **uniform sampling without replacement** from 65,536 points with two marked. It is a baseline, **not** the hit probability of the actual mixed uniform and Hamming-neighbor probes.

| Probes | Black-box hits (of 40) | Uniform reference |
|---|---|---|
| 64 | 0 | 0.0019521862125200275 |
| 256 | 0 | 0.007797300583657588 |
| 512 | 0 | 0.015564083123521782 |
| 2048 | 1 | 0.061523899443045704 |
| 8192 | 7 | 0.23437666895551995 |

## Reproduce from the repository root

Full elaboration requires the pinned Lean toolchain and built dependency oleans ([package instructions][package]). The full verifier replaces the Lean receipt; use `--check-only` instead for read-only verification. The last two commands regenerate lab outputs; the exploratory results do not change the registered criteria.

```sh
(cd experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow && python3 -B -O check_computational_arrow.py)
python3 -B -O experiments/computational-arrow-lab/test_computational_arrow_lab.py
python3 -B -O experiments/computational-arrow-lab/run_lab.py
python3 -B -O experiments/computational-arrow-lab/posthoc_diagnostics.py
```

[board]: ../../../sources/15-codex-theory-conversations/2026-12-03-computational-arrow-np-hardness-postulate.md
[package]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/README.md
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/computational-arrow/computational-arrow-verification.json
[protocol]: ../../../experiments/computational-arrow-lab/PROTOCOL.md
[freeze]: ../../../experiments/computational-arrow-lab/FREEZE-SPEC.json
[results]: ../../../experiments/computational-arrow-lab/RESULTS.md
[raw]: ../../../experiments/computational-arrow-lab/results.json
[audit]: ../../../experiments/computational-arrow-lab/daoli_audit.json
[post]: ../../../experiments/computational-arrow-lab/POSTHOC-DIAGNOSTICS.md
[postjson]: ../../../experiments/computational-arrow-lab/posthoc_diagnostics.json
