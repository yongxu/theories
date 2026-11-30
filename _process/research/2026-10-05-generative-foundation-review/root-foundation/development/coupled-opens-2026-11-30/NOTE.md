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

## Second round: (c) and (a), built by hand

The second design round started with subagents. It stopped before any output when the account's weekly limit for subagents was reached. At the user's word ("Let's do it now. Keep pushing frontier.") this session did the round itself, following the first verdict's specification for each item. Every number below that Lean does not prove was checked by a short computation outside Lean. An independent read was then done on Codex (gpt-6.2-astra, high effort, read-only); see "Checked, second round".

### (c) The hidden substrate charged the hidden sites only

Changed: `SealedLaxComposition`.

- **The charge.** `hide` charges the hidden substrate the cluster's whole draw modulus `simC.drawMod`, which also counts the kept sites. This round lets it be charged a modulus of the cluster's draws on the hidden sites only.
  - `hideOneStepGainWith` takes `drawModHide` as a number function. `hide_excursion_bound`, `OpenSubLaxSim.hideEnv`, `hide_gain_le` and the `SealTree` constructor `sealEnv` take it together with its Lipschitz premise on the hidden sites (`draw_lip_hide`).
  - The new `OpenSubLaxSim.hideWith` and `SealTree.sealWith` carry it at no world draw.
  - `hideOneStepGain`, `OpenSubLaxSim.hide` and the theorem `SealTree.seal` keep their statements. They are the case at `simC.drawMod`, by their proof terms.
- **The nest.** `NestedCellsWitness` charges each sealing the nest's draw on the sealed site (`nestHideMod`, `nestHide_lip`, `nestCellHide_lip`). At depth 0 that draw is the leaf cell's `u / 3 + u / 20`. Above it, the draw is the top cell's `u / 3` plus the inner nest's kept draw on its parent. For every depth the nest closes at Δ = ρ = 20 and keeps every level at or above **181** (`nest_lax_kernel`; it was 39 and 162).
- **Contrast.** Charged the whole modulus, as `SealTree.seal` charges it, the top hidden term fails at every Δ ≤ 38 from 2 cells (`whole_hidden_absorb_fails`). Outside Lean, the least closing radius is then 39 at depths 1 to 6 (2 to 7 cells), against 20 with the hidden-site charge. At depth 0 (one cell) both close at 20.
- **The leak contrast.** Its outside-Lean radii were recomputed for the hidden-site charge: 20, 36, 53, 69, 86, 102, 117 for 1 to 7 cells, where they had been 20, 39, 57, 75, 93, 111, 129. `leak_absorb_fails` and `leak_leaves` are unchanged.
- **What (c) does not do.** The verdict asked for a modulus computed by the tree. Here the hidden-site modulus is still supplied per sealing. For the nest it is proved by hand (`nestHide_lip`), by the same recursion a tree-level law would carry: compose adds per site, and a sealing passes kept draws outward. The general per-site laws (`SiteLip`) that would compute it from the leaves are not built. Those laws alone change no number, which is why the verdict did not freeze them by themselves. The pair-distance lemma question does not arise.

### (a) A stride-1 simulation read in blocks

Changed: `StridedLaxComposition`.

- **The coarsenings.** `SubstrateLaxSim.coarsenPath` and `OpenSubLaxSim.coarsenPath` take a lax simulation at unit stride whose macro is a deterministic step (`det`) that keeps the macro epoch (`epochQ_step`). Time is moved only where the proofs need it. The substrate construction needs a macro epoch that does not read time. The open construction needs this for its own macro epoch and for the substrate's fine and macro epochs. The simulated system's own fine epoch may read time. They give a path simulation at block stride `n + 1`, onto that step held under one draw (`heldMacro`) or held at one substrate macro value (`heldMacroOpen`).
  - A block is within the `(n+1)`-th iterate of `r ↦ gain r _ + ε` (`held_chain`, one `sim_block` per fine step).
  - One step along the path is within `max r (gain r _) + ε`.
  - At block length 1 the gain is the fine gain (`coarsenPath_gain_one`, `rfl`).
- **(d)'s instance as a case.** `StrideTwoWitness.simX240x2` and `partPathSim`, hand-built in (d), are now the coarsenings at `n = 1` of the stride-1 simulations `simX240` and `partSim`, by their proof terms. The stride-2 kernel (floor 190) and the drift-1 kernel (189) check through them unchanged. So parts simulated at stride 1 close together at a coarser common stride, and that closing beats the block-start form's 120. This is the per-level instance the verdict asked for, and per-level here means coarsened to a common stride, as the verdict said it must.
- **The boundary decision.** Time-free epochs settle which substrate epoch an open component reads at a fine step. The coarsening needs `EpochX` at the exact time, and the letter carries `∃ t`. Neither a time-exact letter hypothesis nor `PhaseFree` was added to the structures. The premise is on the epochs, every instance built meets it, and it is stated on the theorems.
- **What (a) does not do.**
  - Coarsenings for simulations whose macro is relational (not deterministic), or whose required epochs (as listed above) read time.
  - The verdict's general schedule `σ ∘ ρ`. Only `id` coarsened to `k ↦ (n + 1) k` is built.
  - Step-equivalence of the macro at block length 1, both ways. `det` allows a disabled transition, while `heldMacro` always has a successor, so only the gain identity is proved (`coarsenPath_gain_one`). The two concrete macros are total and satisfy the identity.
  - Path versions of `hide` and `SealTree`, so a sealed level is not coarsened.
  - A closing where levels keep different strides without a common coarsening.
  - The withdrawn `closed_lax_kernel_held` stays withdrawn.

### Checked, second round

- A scratch build of `SealedLaxComposition` and its importer `StridedLaxComposition`: nothing unclean, empty axiom reports. `SealedLaxComposition` has 80 theorems and 177 declarations; `StridedLaxComposition` has 44 and 62.
- The environment audit: the only axiom is `propext` on `NestOuter.mk.injEq`, as before.
- No module was added, so CORE and the rule-nine pin are unchanged.
- **An independent read, on Codex** (gpt-6.2-astra, high effort, read-only, session `01a22beb`), of the two commits and this note. It found no unsound step. The three promised signatures are byte-identical, both stride-2 witnesses call the coarsenings, and the stride-2 fields agree with the hand-built ones after unfolding. Its own searches reproduced every outside-Lean figure. It found seven tellings that said more, or other, than the Lean: a depth range for the whole-modulus radius, docstrings still naming the whole-modulus charge, the coarsenings' premises stated too broadly, two names (`hide` / `seal` for `hideWith` / `sealWith`), the step-equivalence and `σ ∘ ρ` gaps against the verdict, and "all declarations have empty axiom reports" beside a `propext` `.injEq`. All are fixed in the commit after its read.
- Not run: the core run, `proof_uses.py`, the records ([record-drafts-2.md](record-drafts-2.md)), the render.

## Third round: the dwell law, and stride 1 at its least radius

At the user's word "Continue, keep pushing the frontier". Built by hand in this session, commit `9403087555` on `claude/cl-round3-20261130`, above round two's frozen `a8f34579c`.

### The dwell law (`FamilyLaxViability`)

Round one's (e) left "a general dwell-time law" open: that switching members cannot hurt uniform certification when switches fall only at block starts. This round proves it.

- **The law.** `dwellLaw P σ` carries the fine state, a clock and the active member. A step is always the current member's step, and the member may change only on arriving at a block start `σ k`. At `σ k = k` it is not the pooled law: there a step can be any member's.
- **One member per block.** A dwell trace with no block start strictly inside is one member's trace (`dwell_held_trace`). Under `Strict σ`, no block start lies inside a block (`no_start_inside`).
- **One simulation for the law.** The members' lax simulations, with common epochs and common bounds `α`, `β`, `ε`, `η`, give one lax simulation of the dwell law (`LaxSim.dwellSim`).
- **The kernel.** One macro certificate, with common absorbing bounds and a common margin, keeps the guard under every choice of members at the block starts (`LaxSim.dwell_lax_kernel`, one call of `lax_kernel_of_certificate`). This asks more than `UniformlyCertifies`, which lets each member absorb with its own `α` and `ε`.
- **The witness.** `SwitchedDrainWitness.dwell_kernel` is now its case. The hand-built `Dwell`, `dwellStep` and `dwellSim` were retired.
- **The pair.** On the same two-member family, the dwell law at `σ k = 2k` keeps `39 ≤ x` (`dwell_kernel`), while the pooled law, which may switch at any step, can drain (`drain`, `needed`).
- **Not covered.** A coupled family at stride 2 or more. A minimum time between switches that is not aligned with a schedule of block starts: a prescribed coarser schedule is again a `dwellLaw`, but no theorem here moves a simulation or certificate to it.

### Stride 1 at its least radius (`StridedLaxComposition`)

Rounds one and two compared the stride-2 closing's 190 with "stride 1 certifies 188". But 188 is only the stride-1 instance's radius 10. The stride-1 condition holds already at Δ = 7.

- `three_part_stride_one_seven`: the three-part system keeps the substrate at or above **191** at stride 1.
- `triple_absorb_fails_six`: below 7 the stride-1 condition fails for every ρ ≥ Δ.

So on this system the coarser stride certifies 1 less than the finest one. "Is a coarser stride ever needed?" stays open, and this instance does not show it. The docstrings that compared against 188 now compare against 191. The stride-2 condition also fails below 7 (`StrideTwoWitness.triple2_absorb_fails_six`, by `decide`). At 7 its path radius is 8, against stride 1's 7. So at Δ = 7 the stride-1 certificate gives 191 and the stride-2 certificate gives 190, and neither condition holds below 7. That no larger radius does better with this certificate is an argument outside Lean: the margin radius grows with Δ.

### Checked, third round

- A scratch build of `StridedLaxComposition` and `FamilyLaxViability`: nothing unclean, empty axiom reports.
- The environment audit: no axioms at all. A first draft used core `Nat.add_sub_of_le`, which brought in `propext`. It was replaced by `Naturals.add_sub_of_le`.
- An independent read on Codex (gpt-6.2-astra, high effort, read-only, session `01a22bfc`). It found no unsound step and confirmed the block endpoints, the premises and the "case of" claim. It flagged three tellings that said more than the Lean: "the pooled law with a clock" at `σ k = k`; "uniform certification is kept", where the theorem needs common absorbing bounds; and "certifies 1 less" before the stride-2 table existed. It also flagged four smaller points: the floor caps as an argument outside Lean, "drains" for "can drain", a stale 188 in the package listing, and "held for several blocks". All are fixed. The unused member component of the dwell law's action was removed, so the action is the members' own.

## What remains open

- **From (c):** the per-site laws that compute a sealing's hidden and kept moduli from the leaves. The hidden-site modulus is supplied per sealing.
- **From (a):** coarsenings for relational macros and for epochs that read time; path versions of `hide` and `SealTree`; levels that keep different strides without a common coarsening.
- **From (d):**
  - whether stride 2 is ever needed (on the three-part system it is not: stride 1 certifies 191, stride 2 190);
  - `certifiedSet`, `unit_stride_certificate` and `comp` for `PathLaxSim`;
  - a shared base structure for the repeated fields.

  `laxSim_trace_epoch` has no caller; it was kept for (a)'s first design, which this round did not use. It can be retired with the next change to `PolyComposition`.
- **From (e):** a coupled family at stride 2 or more (now in reach through the coarsenings); a satisfying instance of `stride_needed`'s hypotheses. The general dwell-time law is proved (third round).
- **From (b):** `hideContract` with a hidden floor is not widened.
