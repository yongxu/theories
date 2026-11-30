# Row CL: the opens row KJ left in coupled composition and listed iteration

30 November 2026, Claude session (the full review; row KJ's owner). AI-written. The claim is in [CLAIM.md](CLAIM.md).

Row KJ closed when train TR-30B landed its third round. Its study note listed what stayed open: [KJ's note, "What remains open"](../kj-six-joins-2026-11-29/NOTE.md#what-remains-open). This row takes the Lean part of that list, in six items:

- (a) a sampling schedule per level;
- (b) environment draws on hidden sites;
- (c) a kept modulus computed by the tree;
- (d) the substrate excursion measured within a block;
- (e) "needed" for a family over a parameter;
- (f) an instance and a contrast of listed iteration.

KJ's eight deferred names went to row NP's stage B, because they sit in the modules that stage renames.

## Method

The method was the same as row KJ's third round.

1. **Design.** One designer and one adversarial reader per item. The [designs and attacks](design-round-1.json) went to a verdict on Fable ([VERDICT-1.md](VERDICT-1.md)). That verdict froze four items, sent two to a further round, and withdrew one proposed theorem.
2. **Build.** Each frozen item was built in its own overlay lane. An independent reader then read the lane, and the implementer fixed what the reader found ([build-round-1.json](build-round-1.json)).
3. **Joined compile.** One scratch build of the joined overlay checked all four lanes together.

## Built: (f), (e), (b), (d)

### (f) Listed iteration

The change touches `PredicateIteration`, `CommonResponse`, `GuardHorizon` and `ObservedControl`.

- `iter_iff_gfp` keeps its statement. It is now one call of `Iteration.iter_iff_gfp_of_bounded`, which assumes only that every post-fixed class lies in `V₀`.
- `iter_iff_gfp_iff_bounded` says when the iterate at the list's length is the kernel. Given monotonicity, a start inside `V₀` and a list that holds `V₀`, this holds exactly when every post-fixed class lies in `V₀`. So the `inside` premise of `iter_iff_gfp` enters at only those two places.
- **Instance.** `OneMoveKeeps.box_kernel_computed` gives the box kernel's verdict at 0, 1 and 2 by evaluation, through `Iteration.gfpDecidable`. That is the same verdict the hand proofs reach. The old proofs stay as they were, and are not its cases.
- **First contrast, inside the guard.** `OneMoveKeeps.unguarded` drops the guard from the step. The step stays monotone, the start stays inside the guard, and the list holds the guard. Yet a post-fixed class leaves the guard, and at state 1 the kernel holds while the iterate at the list's length does not. So "kernel ∧ guard" does not repair the equality either.
- **Second contrast, a non-monotone step.** `Fork.iterate_not_kernel` uses the observed-control operator, which is not monotone. Its iterates oscillate between {start} and {left, right}. At the guard list's length, 3, the iterate differs from the kernel. At the four-state list, 4, it happens to agree (`Fork.iterate_at_all_states`).

### (e) "Needed" for a family: the new core module `FamilyLaxViability`

- **Definition.** A fine set serves a whole family when it is a certificate of `pooledLaw P` (`Viability.certificate_pooled_iff`). `LaxSim.FamilyNeeded` says that no set of a given shape containing the start is such a certificate. `LaxSim.LaxNeededForFamily` adds uniform certification by the shared macro data, with `CommonEpochs`.
- **Against every set.** `familyNeeded_iff` is a call of `Viability.kernel_iff_certificate`: needed against every set means the pooled law has no kernel at the start.
- **Never needed at unit stride.** With common epochs and a member, `unit_stride_not_needed` holds. The union of the members' certified sets is a certificate of the pooled law (`family_unit_stride_certificate`, which calls `unit_stride_certificate` and `certifiedSet_invariant`). A `JoinClosed` family needs nothing (`JoinClosed.pooled_kernel`).
- **Needed at stride two.** `SwitchedDrainWitness` has two members on a reserve with a clock, a single shared macro, `σ k = 2k`, `K = {40}` and `Δ = 0`.
  - Both members keep `39 ≤ x` (`uniform`, `member_kernel`).
  - Pooled, the course `(40, 0) → (39, 1) → (38, 2)` leaves the guard, and `(40 − n, n)` is reached for every `n`. So the theorem is needed against every set (`needed`, `lax_needed`).
  - The family is not `JoinClosed`.
  - No unit-stride family with common epochs certifies these members (`stride_needed`).
- **Contrasts.**
  - Held for a whole block, the same macro data keep the floor (`dwell_kernel`).
  - With epochs specific to each member, the weaker `Certifies` holds together with `FamilyNeeded` (`orbit_weak_needed`, `orbit_not_common`). That is why `CommonEpochs` is in the definition.

### (b) Environment draws on hidden sites

The change touches `OpenComposition` and `SealedLaxComposition`.

- `OpenComponent.hideEnv` seals under a world draw on the hidden sites. `hide` keeps its statement and body: `MasterSpine` unfolds it. It is `hideEnv` at no draw, by `rfl`.
- **The general part.** `SubstrateLaxSim.drawShift` turns a draw of at most `E` into a radius shifted by `E` (`drawShift_gain_β`, by `rfl`). `OpenSubLaxSim.hideEnv` and the `SealTree` constructor `sealEnv` carry it. `OpenSubLaxSim.hide` and the theorem `SealTree.seal` keep their exact statements and are the case at no draw. Three lemmas were widened in place: `hide_port_step_split`, `hide_excursion_bound` and `hide_gain_le`. Their old statements are not kept as cases.
- **Instance `HiddenDrawWitness`.** The world draws `E = 12` on the hidden site of the sealed pair, at `Δ = ρ = 39` and stride 1. The outer level stays at or above 161, and the hidden level at or above 146 (`env_pair_lax_kernel`). The theorem applies here and is not needed: enumeration outside Lean finds least levels 199 and 172.
  - Without the draw, the condition holds at radius 11 and the floors are 189 and 174.
  - With the draw, the condition fails at every `Δ ≤ 38` (`env_pair_absorb_fails`).
  - A four-step course takes the hidden level to 173 while the outer level rises to 201 (`env_hidden_leaves`). So the zero-draw hidden floor 174 is not a kernel once the world draws (`env_breaks_zero_floor`). The loss cannot be seen from outside the seal.
- **Proved but not exercised.** The per-seal `+ E` and the premise `tol_admH`, because the instance has stride 1 and admits every disturbance.

### (d) The substrate excursion measured within a block

The change touches `MultiScaleViability`, `PolyComposition`, `OpenLaxComposition` and `StridedLaxComposition`.

- **Path simulations.** `PathLaxSim`, `SubstratePathSim` and `OpenSubPathSim` measure the excursion along a path within the block. The drift `δ` bounds the path's moves, and the margin is asked only along the paths of guarded macro states.
- **The old forms are now calls.** `lax_kernel_of_certificate`, `closed_excursion_bound` and `closed_lax_kernel_with` keep their statements and are calls at `toPath` (the block-start path, δ = 0). The type of `closed_laxSim` is unchanged.
- **Instance `StrideTwoWitness`.** It is the same closed three-part system and start that `three_part_floor_le_of_stride_bound` caps at 120 under the block-start excursion.
  - At block stride 2 it certifies floor 190 (`three_part_stride_two_lax_kernel`: δ = 0, Δ = 7, one-point certificate at `tripleFix`).
  - With a path that moves inside the block, it certifies 189 (`three_part_drift_one_lax_kernel`: δ = 1, Δ = 8). So `δ` is exercised.
  - At the whole-epoch drift δ = 120, this sufficient condition fails at every `Δ ≤ 123` (`uniform_drift_absorb_fails`).
- **What the instance shows.** The path closing applies at stride 2. It does not show that stride 2 is needed: stride 1 certifies 188.
- **The stride obstruction is unchanged** (`three_part_floor_le_of_stride_bound`, the four margin theorems). It is now read as a statement under the block-start excursion.

### Checked

- Each lane's own scratch builds were clean, with empty axiom reports and environment audits. The only exception the audits admit is `propext` on `.injEq`.
- The readers found nothing blocking. Each lane fixed the reader's should-fix points.
- One joined scratch build of the 38 changed modules and their direct importers (log `tmp/coupled-opens/logs/joined-1.log`, git-ignored) was clean: 232 steps ran, 397 were reused, nothing was unclean, and every audit was empty.
- `FamilyLaxViability` is registered:
  - root import, listing line;
  - `check_becoming.py` CORE, after `StridedLaxComposition`;
  - the rule-nine pin at 497, whose suite passes (8 OK);
  - `regions.json` (map), and the package README.
- Not run, and left to the batch: the core run, the repin chain, `proof_uses.py`, the records, the render, and the full suite.

Lane (e) and lane (d) are longer than the design estimates: about 600 lines against 300, and about +1250 against 800–950. The extra is docstrings, and in (d) duplicated structure fields and a duplicated `compose` proof. "A shared base structure for the repeated fields" is open.

## Not built: (c) and (a)

The second design round started on the built (b) and (d). It stopped before any output: the account's weekly limit for subagents was reached, and it resets on 5 December. So these two items stay at the first verdict.

- **(c) A kept modulus computed by the tree: REVISE.** The `SiteLip` laws alone change no statement and no number, so landing them would only relocate existing results. The modulus does work where `hide` charges the hidden substrate the whole `simC.drawMod`. The next round must deliver the five points of [VERDICT-1 §(c)](VERDICT-1.md#c-a-kept-modulus-computed-by-the-tree--revise), on top of the built `hideEnv` and `sealEnv`:
  - a hidden-site modulus;
  - the `SiteLip` laws;
  - the nested instance at its new least radius, with exact numbers. An attacker's hand check claims Δ = ρ = 20 and floor 181; this is unverified.
  - a forced contrast;
  - the pair-distance lemma.
- **(a) A schedule per level: REVISE.** `closed_lax_kernel_held` is withdrawn. `closed_lax_kernel_with` is already generic in the macro and the simulation, so a per-level closing is a call of it, not its generalisation. The next round must deliver the six points of [VERDICT-1 §(a)](VERDICT-1.md#a-a-sampling-schedule-per-level--revise-closed_lax_kernel_held-withdrawn), on top of the built path simulations:
  - coarsenings that produce path simulations;
  - (d)'s hand-built stride-2 simulations as their case;
  - the boundary decision: a time-exact letter hypothesis, or `PhaseFree`;
  - the identity case;
  - an informative per-level instance;
  - the smaller fixes.
  
  What holds on the present definitions is recorded in the verdict as argued, not proved.

## What remains open

- (c) and (a), as above.
- **From (d):**
  - whether stride 2 is ever needed;
  - path versions of `hide` and `SealTree`;
  - `certifiedSet`, `unit_stride_certificate` and `comp` for `PathLaxSim`;
  - a shared base structure for the repeated fields.

  `laxSim_trace_epoch` now has no caller. (a)'s design calls it, so it stays until (a) lands.
- **From (e):** the general dwell-time law; a coupled family at stride 2 or more (after (d)); and a satisfying instance of `stride_needed`'s hypotheses. Their satisfiability is argued, not built.
- **From (b):** `hideContract` with a hidden floor is not widened.
