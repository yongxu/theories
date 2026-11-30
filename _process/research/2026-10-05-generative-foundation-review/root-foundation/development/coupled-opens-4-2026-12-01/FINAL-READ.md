# Row CL4: the final independent read (Fable)

Read-only, on the joined result before it was frozen; the reader ran no builds. All eight findings were applied as written (the optional heading at `StrideTube.lean:898` was left: its body is exact). The four modules were rebuilt clean afterwards (`tmp/cl4/joined/build-2.log`).

**Verdict: fix.** The Lean is sound as read and I found no vacuity or false "call" claim, but eight wording defects should be corrected before the freeze; all are in prose, none needs a rebuild of statements. I ran no builds or tests; I relied on `tmp/cl4/joined/build-1.log` for the empty axiom reports and did not open `envaudit-1.log`.

Paths are relative to `/Users/ren/theories/.claude/worktrees/full-review-20261129/`, with `B = experiments/integrated-correction/general-framework/generative-basis/lean/becoming`.

## Findings

**1. `B/README.md:538` (StrideTube row): false as worded, and a typo.**
- Current: "`stride_needed_for_swap_step`).; a unit-stride lax simulation onto a deterministic step keeps the reading tube from every reached state (`LaxSim.restart_tube`), and with every reached state live a unit lax closing exists exactly when a monotone absorbing gain, the cross-restart bound and the orbit margin hold (`unitCertifiesAt_iff_crossRestart`); on `PhaseWitness` stride two closes onto a held coarse macro that no unit step agreeing with it at the start gives a unit lax closing onto, while the floor step closes at unit stride (`stride_needed_for_macro`). |"
- Why:
  - "agreeing with it at the start" reads as `stepQ 40 = stepR 40`. The premise of `root_unit_never_closes` is `iterMap stepQ 2 (π₀ s₀) = stepR (π₀ s₀)`, the second iterate.
  - The closing is onto a process stepping by `stepQ`, not onto the coarse macro.
  - `restart_tube` has no radius without `epoch₀` and `absorb`.
  - ".;" is a typo.
- Replace with: "`stride_needed_for_swap_step`); a unit-stride lax simulation onto a deterministic step, with the start in its epoch and absorbing `Δ`, keeps the reading tube at radius `Δ` from every reached state (`LaxSim.restart_tube`), and onto a deterministic step with every reached state live a unit lax closing exists exactly when a monotone absorbing gain, the cross-restart bound and the orbit margin hold (`unitCertifiesAt_iff_crossRestart`); on `PhaseWitness` stride two closes onto the held coarse macro `stepR`, no unit step whose second iterate agrees with `stepR` at the start's reading gives a unit lax closing (`root_unit_never_closes`), and the floor step closes at unit stride (`stride_needed_for_macro`): needed relative to the held coarse macro, not to the process. |"

**2. `theories/becoming/results/data/regions.json:6485`: `live` dropped.**
- Current: "a unit lax closing onto a deterministic step exists exactly when a cross-restart bound, absorption and the orbit margin hold, and for a held coarse macro the stride can be needed while the process alone closes onto a floor (row CL4)"
- Why: VERDICT's falsifier is "`live` must stay a visible premise, never silently dropped"; `unitCertifiesAt_iff_crossRestart` takes `live`.
- Replace with: "when every reached state has a step, a unit lax closing onto a deterministic step exists exactly when a cross-restart bound with a monotone absorbing gain and the orbit margin hold; on PhaseWitness stride two closes onto a held coarse macro, no unit step whose second iterate agrees with it at the start's reading gives a unit lax closing, and the process closes at unit stride onto a floor (row CL4)"

**3. `B/Becoming.lean:5661` (StrideTube bullet): three spots.**
- (a) Current: "A unit-stride lax simulation onto a deterministic step keeps the reading tube from every reached state (`LaxSim.restart_tube`)".
  - Why: premises `epoch₀` and `absorb : α Δ + ε ≤ Δ` are dropped, and so is the radius.
  - Replace with: "A unit-stride lax simulation onto a deterministic step, with the start in its fine epoch at `0` and absorbing `Δ`, keeps the reading tube at radius `Δ` from every reached state (`LaxSim.restart_tube`)".
- (b) Current: "With the macro free, a floor the fine process keeps closes at radius `0` (`LaxSim.floor_unitCertifies`)."
  - Why: `floorSim` is over `SlackDist.drop` and the theorem takes `margin : ∀ u, g ≤ π u → G u`.
  - Replace with: "With the macro free, under the drop distance, a floor of a reading in `Nat` that the fine process keeps closes at unit stride at radius `0` onto the constant step, for every guard holding wherever the reading is at least the floor (`LaxSim.floor_unitCertifies`)."
- (c) Current: "no unit step agreeing with `stepR` twice iterated at the start's reading gives a unit lax closing".
  - Why: it parses as agreeing with (`stepR` iterated twice), which is `40` at `40`; the identity-like steps that meet that reading are not excluded by anything proved.
  - Replace with: "no unit step whose second iterate agrees with `stepR` at the start's reading gives a unit lax closing".
- The same shorthand sits in headings at `B/Becoming/StrideTube.lean:898` and in the titles of `root_unit_never_closes` and `stride_needed_for_macro`. Their bodies are exact, so this is optional. For line 898: "a held coarse macro value that no unit step whose second iterate agrees with it at the start closes".

**4. `B/Becoming.lean:5659` (StridedLaxComposition bullet, sealed sentence): three spots.**
- (a) Current: "(`sealTree_coarsened_absorb_iff`; one direction at every drift, `sealTree_coarsened_absorb_unit`, `sealTree_coarsened_closing`)".
  - Why: the two theorems are opposite directions at different `ρ`. `absorb_unit` is coarse to tree at `ρ = Δ` with the gaps; `closing` is tree at `ρ ≥ Δ + δ` to coarse, with no gaps.
  - Replace with: "(`sealTree_coarsened_absorb_iff`; at every drift the coarse absorption gives the premise at `ρ = Δ` under the gaps, `sealTree_coarsened_absorb_unit`, and the premise at `ρ ≥ Δ + δ` gives the coarse closing at drift `δ`, `sealTree_coarsened_closing`)".
- (b) Current: "determinism composes through sealed and paired macros (`sealedMacroProcess_det`, `pairPortProcess_det`), the epoch premises do not."
  - Why: that is a negative no theorem states. No law was built, and `sealedRoot_epochStep` is proved by hand at the instance.
  - Replace with: "…(`sealedMacroProcess_det`, `pairPortProcess_det`); no law composing `coarsenPath`'s epoch premises is built (they are proved at the instance)."
- (c) Current: "The sealed pair read in blocks absorbs at `11` and fails at `10`, and with phase weight `30` fails at every `Δ ≤ 77` and absorbs at `78`, at every block length".
  - Why: both absorptions are at drift `0` only (`n 0 11 11`, `n 0 78 78`); the failures are at every drift.
  - Replace with: "The sealed pair read in blocks absorbs at `11` at drift `0` and fails at `10` at every drift, and with phase weight `30` fails at every `Δ ≤ 77` at every drift and absorbs at `78` at drift `0`, at every block length".

**5. `B/Becoming/StridedLaxComposition.lean:144-147` (module header, sealed bullet): same drift omission.**
- Current: "the sealed pair read in blocks absorbs at `11` with radius `11` and fails at `10` at every drift (`sealed_pair_coarse_closing`); with hidden phase weight `30` it fails at every `Δ ≤ 77` at every drift and absorbs at `78` (`heavy_phase_coarse_threshold`), at every block length."
- Replace with: "the sealed pair read in blocks absorbs at `11` with radius `11` at drift `0` and fails at `10` at every drift (`sealed_pair_coarse_closing`); with hidden phase weight `30` it fails at every `Δ ≤ 77` at every drift and absorbs at `78` with radius `78` at drift `0` (`heavy_phase_coarse_threshold`), at every block length."

**6. The threshold `78`: "proved as" overstates, in two places.**
- `B/Becoming/SealedLaxComposition.lean:1712-1714`
  - Current: "The condition at `ρ = Δ` first holds at `Δ = 78`, where the hidden floor `185 - Δ` is `107` (proved in `StridedLaxComposition` as `SealedStrideWitness.heavy_phase_coarse_threshold`)."
  - Why:
    - `heavy_phase_coarse_threshold` states the coarse closings' absorption. The stride-1 evaluations are `have`s inside its proof (`table`, `at78`), recoverable from the statement only through `sealTree_coarsened_absorb_iff`.
    - The hidden floor `107` is in no theorem; no kernel at weight `30` exists, and `heavy_phase_leaves` goes the other way.
  - Replace with: "The condition at `ρ = Δ` fails at every `Δ ≤ 77` and holds at `78`: `SealedStrideWitness.heavy_phase_coarse_threshold` in `StridedLaxComposition` states this for the closing read in blocks at every block length, which at drift `0` is the same condition by `sealTree_coarsened_absorb_iff`. From computation, not Lean: the hidden floor `185 - Δ` there would be `107`; no kernel at weight `30` is built."
- `B/Becoming/StridedLaxComposition.lean:2777-2778`
  - Current: "So the threshold `78` of the stride-`1` premise at `ρ = Δ`, given as computation in `heavy_phase_absorb_fails`, is proved here."
  - Why: same overstatement, and the cross-reference goes stale once the other docstring no longer says "from computation".
  - Replace with: "So the threshold `78` of the stride-`1` premise at `ρ = Δ` (named in the docstring of `heavy_phase_absorb_fails`) is evaluated inside this proof and follows from the statement at drift `0` by `sealTree_coarsened_absorb_iff`; it is not stated as a separate theorem."

**7. `B/Becoming/StrideTube.lean:1124-1125`: an unproved fact stated bare.**
- Current: "at `D ≥ 2` the tube may hold (it does for `rootQ`) but the margin reaches `(38, 0)`."
- Why: no theorem gives the tube for `rootQ`. By hand it holds at `D = 2` (orbit `40, 39, 41, 42`, course `40, 39, 41, 40`, drops `0, 0, 0, 2`).
- Replace with: "at `D ≥ 2` the tube may hold (argued, not stated in Lean: it does for `rootQ` at `D = 2`) but the margin reaches `(38, 0)`."

**8. `B/Becoming/FamilyLaxViability.lean` and its root bullet: small misattribution and dropped qualifiers.**
- Line 130.
  - Current: "(on this family: `ModeMenuWitness.menu_on_grid_kept`, `ModeMenuWitness.members_not_menu`)".
  - Why: "this family" in that paragraph is `SwitchedDrainWitness`.
  - Replace with: "(on `ModeMenuWitness`: `menu_on_grid_kept`, `members_not_menu`)".
- Lines 108-109.
  - Current: "yet no certificate of the pooled macro of all three contains `40`".
  - Why: the conjunct is for certificates inside `guardQ`.
  - Replace with: "yet no certificate inside `39 ≤ q` of the pooled macro of all three contains `40`".
- `B/Becoming.lean:5662`.
  - Current: "every sample-and-hold controller choosing from it on a sub-grid of the block starts keeps the guard (`menu_on_grid_kept`)".
  - Why: `σ' 0 = 0` and the start are dropped.
  - Replace with: "every sample-and-hold controller choosing from it on a sub-grid of the block starts with first sample `0` keeps the guard from `(40, 0)` (`menu_on_grid_kept`)".
- Lines 1327-1328.
  - Current: "undoes that at the odd clock and then applies its own macro map `g i`".
  - Why: with truncated subtraction a down-first block from `x = 0` ends at `g i 1` (`le_block`).
  - Replace with: "returns at the odd clock to a point no lower than the start (the start itself unless `x = 0`) and then applies its own macro map `g i`".

## What I checked and found right

- **The two "becomes a call" claims hold.**
  - `restart_defect` is one application of `restart_tube` at `[a]`.
  - `swap_unit_never_closes` is one application of `restart_margin` plus a closed `decide`.
  - `coarsened_closing_of_unit` is one call of `coarsened_closing_of_coarseLe`.
  - `triple2_absorb`, `triple2_radius`, `pair2_absorb` and `pair2_radius` are projections of the two closings.
  - The evaluation moved to `triple_absorb_seven` and `triple_absorb_seven_drift_one`, as the docstrings say.
- **Restart (a).**
  - `unitCertifiesAt_iff_crossRestart` carries unit stride, `detProcess stepQ` and `live` in the statement and in both in-file tellings.
  - "Does not measure contraction" is marked argued everywhere, and the `α'` construction checks by hand.
  - `root_unit_never_closes` needs agreement only at `π₀ s₀`.
  - "Needed" is everywhere relative to the held coarse macro, with the floor conjunct beside it.
  - The cycle, `rootQ`, `stepR`, the defect `41 - 39 = 2` and the three cases of `root_iter_never_closes` check by hand.
- **Domination (b).** Forward direction only; the converse is said to be unproved for `CoarseLe` parts. The stale "not covered" and "stays a `decide`" sentences were all updated.
- **Menu (c).** No necessity claim; "No converse of `aligned_kernel` is proved here" is stated; the stride and slack sentence is marked argued; the `κL` course `40, 39, 39, 38, 38, 37` checks by hand.
- **Sealed (d).** Statements are about the absorption premise, and "no kernel built" is said. The arithmetic at `77` and `78` checks with the cluster draw modulus `76` at both.
- **Stale docstrings.** Beyond the cross-reference in finding 6, I found none left in the four modules.
