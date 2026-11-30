# Classical from quantum, without a hard cut

## 1. Answer to Ren

**Yes. The same physical device can give exactly classical statistics for one set of readings and reveal quantum interference for another.** Prepare a qubit in either the plus or the minus state. A Z readout gives a fair coin for both. An X readout distinguishes them perfectly. If a measuring device first records Z and we lose access to its record, complete dephasing makes the two preparations identical on the qubit. Partial dephasing gives an intermediate, measurable answer. The scratch Lean proof below gives the exact surviving distinguishability. **My reading** is that a classical description should name the preparations, readings and operations it describes. To describe a process over time, one must also check what later operations can bring back into view.

**Established physics, checked in the literature.** In an ideal recording interaction, each basis state leaves a corresponding environment record. After tracing out the environment, each off-diagonal entry of the system is multiplied by the overlap of the two corresponding records. Orthogonal records give exact dephasing. Small overlaps give approximate dephasing. *Einselection* identifies which records remain stable under the actual interaction. Brune and colleagues observed progressive loss of coherence in a cavity experiment. *Quantum Darwinism* predicts that several observers can recover the same pointer information from separate environment fragments. Chen and colleagues tested this in a photonic simulator. Local loss of interference alone does not establish that there are several readable records. [Zurek](https://doi.org/10.1103/PhysRevD.24.1516) · [Brune et al.](https://doi.org/10.1103/PhysRevLett.77.4887) · [Chen et al.](https://arxiv.org/abs/1808.07388)

**Classical dynamics has additional conditions.** In a semiclassical limit, with action large relative to ħ, selected observables of suitably prepared states can track a classical orbit over controlled times. In a large-N spin model, macroscopic averages can commute in the limit while fluctuations on a finer scale retain quantum commutation relations. Coarse resolution can also yield classical motion for specified spin dynamics. Being composed of many constituents motivates the question. The observable, preparation, dynamics and scale determine the answer. [Hepp](https://denebola.if.usp.br/~jbarata/leituras-recomendadas/Hepp-ClassicalLimitQM.pdf) · [Benatti et al.](https://arxiv.org/abs/1807.08323) · [Kofler and Brukner](https://doi.org/10.1103/PhysRevLett.99.180403)

**The qualifier concerns outcomes.** The von Neumann cut is movable in an operational sense. One can include the meter in the quantum description and read a faithful downstream record with the same outcome probabilities. A later experiment that coherently reverses the recording tests a different observable. A diagonal reduced state supplies probabilities for records. Unitary evolution and taking a partial trace alone do not select one actual outcome. How definite outcomes arise is a further interpretive or dynamical question. “These predictions require no fixed cut” is warranted. “Physics has excluded every fundamental cut or collapse dynamics” goes beyond that evidence. [Gurevich and Blass, deferred measurement](https://arxiv.org/abs/2107.08324) · [Adler, the definite-outcome problem](https://arxiv.org/abs/quant-ph/0112095)

## 2. What the repository proves and what the fronts say

**Existing Lean, checked against declarations and repository receipts.** Main was inspected at `5048edb39c`. The new compile is identified separately in §4.

- **Classical preparations already sit inside L3.** `l3_commutative_recovers_l2` is an isometric embedding. On its image, trace distance equals total variation. `diagonal_iff_classical` identifies that image in the chosen basis, and `diagState_injective` distinguishes its preparations. `kernelToKraus_applyDensity_diag` also realizes a finite stochastic transition on embedded distributions.
- **LJ distinguishes a family from the whole effect space.** `joint_with_basis_iff_diagonal` characterizes effects compatible with every computational-basis projector. `diagonal_effects_joint` constructs a table for two diagonal effects. `family_with_basis_pairwise_iff_diagonal` needs the family to contain every basis projector for its converse. On the full quantum model, `all_pairs_joint_iff_subsingleton` says that every pair has a table exactly when the index type has at most one element. Sharp X/Z and noisy X/Z at visibility ½ already exhibit different answers on the same qubit.
- **SX classifies whole ordered spaces.** `ClosedCones.lean:380`, `all_pairs_joint_iff_classical_of_dualClosed`, assumes finite real dimension, `DualClosed B` and `BoundedStates B`. The last premise bounds every linear functional on positive vectors by a multiple of the unit. The conclusion is a real-linear equivalence preserving the cone in both directions and the unit. Round 4 at `edb1d5b0cf`, off main at inspection, verifies the premises for the PSD cone and joins SX to LJ in `QuantumCone.lean:56`. Its checked-in compile receipt passed. Neither theorem assigns a physical object to one of two kinds. As both earlier strategy readings observe, failure to glue specified local tables can occur even in a classical protocol.
- **The negative dephasing grep was wrong.** `Becoming/Dephasing.lean:101` defines two-branch integer dephasing. Line 226 proves that reversible recording followed by reduction gives it. `IncompatibleObservables.lean:350` already packages arbitrary projective Lüders measurement as a Kraus channel, and line 395 characterizes preservation of a Hermitian readout on all states by commutation. `SubalgebraBoundary.lean:2918` already computes a diagonal channel output on unit-by-unit sector factors. The new join identifies the image and effective measurements directly on LJ’s finite index type.

**Editorial reading.** I found the quoted sentence at `tmp/classical-from-quantum-2026-12-01/BRIEF.md:9`, with no literal match in the requested tracked fronts or LJ/SX records. The following are proposed replacements. Paths in the table start at `theories/becoming/` unless indicated.

| Location | Proposed wording |
|---|---|
| Scout brief, line 9 | “The full quantum effect space contains incompatible readings. The same device can realize a family of readings with classical statistics.” |
| `BREAKAGE-ATLAS.md:13`, `BREAKAGE-ATLAS.zh.md:13` | Replace “Breaks abruptly” / “骤然破缺” with “Sharp qubit X and Z have no joint table. Their unbiased versions at visibility ½ have one.” The generated text comes from `results/data/wisdom-ir.json:486–487`. |
| `CANONICAL-MAP.md:55`, `CANONICAL-MAP.zh.md:55` | “The table identifies which readings admit a joint measurement and gives witnesses where a proposed universal property fails.” Noncommutation alone cannot decide compatibility for two unsharp effects. |
| `CANONICAL-MAP.md:106–108`, same lines in `CANONICAL-MAP.zh.md` | Replace the three blanket “FAILS” headings with the respective scopes. **106:** “Diagonal effects have joint tables in every finite dimension. Sharp qubit X/Z defeat universal compatibility.” **107:** “A projective Lüders measurement preserves a readout on all states exactly when every measurement projector commutes with it.” **108:** “Separable states obey CHSH ≤ 2, and a Bell witness exceeds 2. Each commuting state pair admits a broadcaster, and the zero/plus pair defeats a common broadcaster.” |
| `CANONICAL-MAP.md:113`, `CANONICAL-MAP.zh.md:113`, `results/records/joins-between-the-layers.md:38` | “LJ characterizes a fixed basis family and separately tests all effects of the full quantum model. SX proves the whole-space equivalence in finite dimension under dual closure and bounded states.” SX also gives counterexamples when either cone premise is dropped. |
| `KERNEL.md:137`, `KERNEL.zh.md:137` | “Four predicates compare the guarantees of finite distributions with those available for specified quantum states, effects and instruments. The diagonal embedding recovers the classical distances exactly.” The detailed examples at lines 141–145 already give these scopes. |
| `results/records/joins-between-the-layers.md:8` | Replace “The classical model is the diagonal states” with “In the chosen basis, the diagonal density states are exactly the embedded finite distributions.” |
| `results/records/pairwise-tables-and-independent-generating-points.md:8` | Retain the SX wording. It names the cone, unit, hypotheses and equivalence. Line 112 of the corresponding record JSON at `edb1d5b0cf` likewise says precisely what is carried onto the classical model. |

## 3. Ranked Lean proposals

**1. Complete basis dephasing. Recommended first. Compiled in scratch.** Let `Δ := ludersChannel basisProj basisFamily` and `Φ := krausOperationalChannel Δ`. For every finite decidable index type, the useful statements are individually callable.

```lean
Δ.applyDensity ρ = diagState (diagDist ρ)
Set.range Δ.applyDensity = Set.range diagState
JointEffectCompatible _ (e.pullback Φ) (f.pullback Φ)
```

The proof computes `Δ.apply M = Matrix.diagonal M.diag`, identifies the adjoint on the Riesz matrix of a pulled-back effect using `KrausChannel.trace_adjoint_eq`, then calls `diagonal_effects_joint`. The parent joint table works for all input states. Preparing one diagonal state does not give the original sharp X/Z measurements a joint POVM. The scratch uses existing basis projectors, `diagDist`, `diagState_mat`, and Mathlib’s `Matrix.sum_apply` and diagonal-entry lemmas. The endpoint takes about 75 lines with its helpers. Rank-one resolution matters. A degenerate pointer can leave a whole quantum matrix block inside one outcome.

**2. Partial dephasing on preparations with the same diagonal. Compiled in scratch.** Write `Dλ ρ` for the operational-state mixture of `ρ` and `Δρ` with weights `1−λ` and `λ`. For `0 ≤ λ ≤ 1` the statement is

```lean
diagDist ρ = diagDist σ →
  B.baseDist (Dλ ρ).val (Dλ σ).val = (1 - λ) * traceDist ρ σ
```

This gives “in degrees” an observable unit. At λ = ½, the residual distinguishability of the plus/minus preparations is exactly half its original value. The proof calls the endpoint identity, `baseDist_mixState_eq` and `quantum_baseDist_eq_traceDist`. It adds 13 lines for the state action and theorem, with no further Mathlib dependency. The equal-diagonal premise is essential. Two distinct basis states retain their full distance at λ = 1. The scratch packages the randomized action on states. A reusable Kraus implementation of the partial channel would additionally use operators `√(1−λ) I` and `√λ Pᵢ`, with `Real.sq_sqrt` for normalization.

**3. Exact noise threshold for X/Z. Literature-checked, Lean proposal.** For `0 ≤ η ≤ 1`, let `xη` and `zη` be the effects with matrices `(I+ηX)/2` and `(I+ηZ)/2`. Then

```lean
JointEffectCompatible _ xη zη ↔ 2 * η^2 ≤ 1
```

Here η is **visibility**. The exact upper bound is `1/√2`, including equality. If the parameter is white-noise fraction, the lower bound is `1−1/√2`. Busch and Heinosaari’s Proposition 4 gives the unbiased criterion `‖a+b‖ + ‖a−b‖ ≤ 2`. Orthogonal axes of equal length give the bound immediately. LJ’s `ClassicalFamilies.lean:322–353` and `:439` realize the interior point η = ½ using four effects `(I+sηX+tηZ)/4`. [Busch and Heinosaari, Propositions 3–4](https://arxiv.org/pdf/0706.1415#page=9)

**My proposed Lean route.** Parameterize that table and use `fin2_real_isPosSemidef` and `joint_of_psd_table` for sufficiency. For necessity, extract **any** table `Gₛₜ` via `jointEffectCompatible_iff_psd_table`. Each `√2 I−sX−tZ` is PSD. Pair it with its table entry using `IsPosSemidef.trace_mul_nonneg` and sum. The marginal identities give `0 ≤ 2√2−4η`. This tests all possible tables, including complex ones. Existing Mathlib pieces include `Fin.sum_univ_two`, `Matrix.trace_add` and `Real.sq_sqrt`. I estimate 100–180 lines including effect bounds and the four signs. Positivity of the displayed table alone would give only sufficiency. **Basis dephasing has a different threshold.** Z stays sharp and X retains visibility `1−λ`. By LJ’s sharp compatibility iff, their pullbacks are jointly measurable exactly at λ = 1. An interior threshold requires noise that softens both axes in this example.

**4. Commuting effects in any basis. Proposed, library pieces inspected.** For arbitrary finite-dimensional quantum effects, the economical statement is

```lean
Commute (rieszHerm e.form) (rieszHerm f.form) → JointEffectCompatible _ e f
```

Every pair in one commutative star-subalgebra then qualifies by application. Construct the four entries from products of `E` or `I−E` with `F` or `I−F`. Commutation gives positivity and the sums give the marginals for `joint_of_psd_table`. At the pinned revision, Mathlib has `Commute.mul_nonneg`, `Matrix.nonneg_iff_posSemidef` with scoped matrix order, and `Matrix.posSemidef_self_mul_conjTranspose`. The repo has `IsPosSemidef.exists_gram` for translation to that order. This should be a modest 40–90 lines if the positivity instances align. A supplied unitary basis change also suffices, but transporting every effect and its table is more work. The existing commuting-projector Born law covers sharp families. The new implication covers unsharp effects as well. Its converse is already refuted at η = ½. Its conclusion concerns pairs.

**Scope of the recommendation.** A single finite perfect-record copying example would overlap `recording_reduces_to_dephase` and `basisBroadcast_marginals`. I would prioritize the image theorem and the exact rate. Testing their correspondence to a device would require fixing the pointer readout and noise procedure in advance. A reproducible change in basis populations, or residual distinguishability inconsistent with the predicted factor for matched-diagonal preparations, would count against this partial-dephasing model of that device.

## 4. Scratch verification

[Pinching.lean](/Users/ren/theories/tmp/classical-from-quantum-2026-12-01/Pinching.lean) compiled with exit **0**, with no warnings in the final run. The wrapper ran `uptime` before compiling one file with one Lean worker, using `lake +leanprover/lean4:v4.30.0-rc2 env`, the built libraries and Mathlib `ea11ccc0c5c`. `#print axioms` returned exactly `[propext, Classical.choice, Quot.sound]` for each of `pinch_state`, `pinch_range`, `pinched_effects_joint` and `partial_same_diag_distance`. These are scratch results. All authored files are in the requested directory. [Compile log](/Users/ren/theories/tmp/classical-from-quantum-2026-12-01/compile.log) · [Reproduction wrapper](/Users/ren/theories/tmp/classical-from-quantum-2026-12-01/leanc.sh)
