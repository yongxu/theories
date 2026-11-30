# Row CL3: the final independent read (Fable)

Read-only, on the joined result before it was frozen; the reader ran no builds. All ten findings and both optional tightenings were applied; for finding 9 the system is named from the STRIDED lane's own checks (the parts-first closing is that of `tripleCoarse` on the three-part witness). The changed modules were rebuilt clean afterwards (`tmp/cl3/joined/build-2.log`).

**Verdict: fix.** The Lean itself reads sound and its docstrings hold against the statements; the faults are in the listings you wrote and one docstring left inconsistent. Findings 1–5 are false or misleading as written, and 6–10 are precision fixes.

I read the full diff, all of `StrideTube.lean`, the VERDICT and the two logs; nothing was built or run. Paths are relative to `/Users/ren/theories/.claude/worktrees/full-review-20261129/`, with `B = experiments/integrated-correction/general-framework/generative-basis/lean/becoming`.

## Findings

**1. Stale and now false: `B/README.md:536`.**
- Current: "…measured along a path within the block, the same system closes at stride `2` with floor `190` (`StrideTwoWitness`)"
- Why: `three_part_stride_two_lax_kernel` now has `fun _ => 191`; nothing certifies 190 any more.
- Replace `floor `190`` with `floor `191``.

**2. Stale and now false: `theories/becoming/results/data/regions.json:6120`** (the `Becoming.StridedLaxComposition` note).
- Current: "…measured along a path within the block the same system closes at stride 2 with floor 190"
- Why: same as finding 1.
- Replace `floor 190` with `floor 191`.

**3. Misdescribes the theorem: `B/Becoming.lean:5660`** (LaxCoarsening bullet).
- Current: "The iterates of a monotone step from a point it keeps are their own peak (`iterMap_eq_peakIter`)."
- Why: the theorem has no "point it keeps" premise and is not about the iterates of `f`. It says that for monotone `f` and `g x = max x (f x)` pointwise, `iterMap g n r = peakIter f n r` for every `n` and `r`.
- Replacement: "Iterating `x ↦ max x (f x)`, for a monotone `f`, gives the peak of the iterates of `f` (`iterMap_eq_peakIter`)."

**4. Half of an "exactly when" dropped: `regions.json:6467–6470`** (the `Becoming.StrideTube` note).
- Current: "path closings along the iterates of a held macro step exist exactly when the fine courses stay in a reading tube around the orbit, at every stride; for one held fine step no unit-stride lax simulation closes while stride two does (row CL3)"
- Why: `iterCertifies_iff_tube` has `ReadingTube ∧ OrbitMargin` on the right; the tube alone is not equivalent. "at every stride" also reads as attached to the tube.
- Replacement: "path closings along the iterates of a held macro step exist exactly when the fine courses stay in a reading tube around the orbit and every state within that radius of the orbit meets the guard; neither condition mentions the stride, so closability in this class is the same at every stride; on SwitchedDrainWitness, for the held fine step swapQ no unit-stride lax simulation closes (LaxSim.UnitCertifiesAt) while stride two certifies (row CL3)"

**5. Contradicts the changed docstring beside it: `B/Becoming/StridedLaxComposition.lean:1581–1583`** (`triple2_absorb_fails_six`).
- Current: "The closed stride-`1` simulation read in blocks of two certifies `191` with the same certificate (`three_part_coarsened_certifies_191`)."
- Why: `three_part_coarsened_certifies_191` now says "the two use different macro processes and certificates (`tripleCert2` against held inputs, `tripleCert` against the iterated closed step)". With both at 191 the old contrast is also gone.
- Replacement: "The closed stride-`1` simulation read in blocks of two also certifies `191`, with the one-point certificate at the same fixed point but of a different macro process (`tripleCert`; `three_part_coarsened_certifies_191`)."

**6. The closing notion of the negative result is not named: `B/Becoming.lean:5661`, `B/README.md:538`, `StrideTube.lean:53–55` and `:477–478`.**
- Current (root bullet): "no unit-stride lax simulation stepping by `swapQ` closes at any radius with any epochs and gains"
- Why: `swap_unit_never_closes` refutes `LaxSim.UnitCertifiesAt` (margin at `Δ` itself) for member `true`, while the positive sides use `LaxSim.Certifies`. The result is the stronger one, since `LaxSim.unitCertifiesAt_of_closing` turns the usual premises into `UnitCertifiesAt`, but the text should say which notion and which member.
- Root bullet replacement: "for member `true` and the held fine step `swapQ` (whose square is the macro there) a stride-two simulation certifies and no unit-stride lax simulation onto a process stepping by `swapQ` closes in the sense of `LaxSim.UnitCertifiesAt` (which the premises of `lax_kernel_of_certificate` at unit stride give, `LaxSim.unitCertifiesAt_of_closing`), at any radius with any epochs and gains"
- `StrideTube.lean:53–54`: after "closes," insert "in the sense of `LaxSim.UnitCertifiesAt`,".
- README row replacement for the last clause: "for member `true` and the held fine step `swapQ` no unit-stride lax simulation onto a process stepping by `swapQ` closes (`LaxSim.UnitCertifiesAt`) while stride two certifies; with the identity as the fine step the unit stride closes (`swap_unit_never_closes`, `stride_needed_for_swap_step`)". This also puts `narrow_unit_certifies`' content beside the name "needed", as the VERDICT asks.

**7. Premise dropped: `B/README.md:538`.**
- Current: "a unit-stride lax simulation must restart from every fine reading (`LaxSim.unit_restart_defect`)"
- Why: `det` is a premise; the root bullet has it.
- Replacement: "a unit-stride lax simulation onto a deterministic step must restart from every fine reading (`LaxSim.unit_restart_defect`)"

**8. Peak clause imprecise: `B/Becoming.lean:5659`** (Strided bullet).
- Current: "the iterates of the closing's path gain over two coarsened parts are the peak of the iterates of the parts' one-step gains (`closePathStepGain_coarsenPath_eq_peakIter`)"
- Why: the theorem's `F` is one map, the larger of the two parts' fine one-step gains each with its slack `ε`, at drift `δ`; not each part's iterates separately, and not without slack.
- Replacement: "the iterates of the closing's path gain over two coarsened parts are the peak of the iterates of the larger of the two parts' fine one-step gains with their slacks (`closePathStepGain_coarsenPath_eq_peakIter`)"
- Optional, same bullet: after "(`close_coarsen_absorb_iff`)" add ", evaluated at `Δ = 7` on the three parts read as one part (`StrideTwoWitness.three_part_close_coarsen_seven`)". The retained "no `Δ` exhibited" clause is still true for the `simX240`/one-`partSim` pair, but a reader will otherwise think no coarse absorption is exhibited at all.

**9. Out-of-Lean arithmetic names no instance, inside a general theorem's docstring: `StridedLaxComposition.lean:86–87` and `:1307–1308`.**
- Current: "(outside Lean: at `δ = 120`, `Δ = 7` the closed-first reading absorbs and the parts-first closing does not)"
- Why: `close_coarsen_absorb_iff` is general, and `δ = 120`, `Δ = 7` mean nothing without a system. I could not confirm from the VERDICT which simulation the arithmetic was done on.
- Replacement, if it was the three-part witness: "(outside Lean, on `StrideTwoWitness`'s three-part system: at `δ = 120`, `Δ = 7` the closed-first reading absorbs and the parts-first closing does not)". If it was `tripleCoarse` or `tripleSim2` specifically, name that.

**10. A sentence with no status: `StridedLaxComposition.lean:82–83` and `:1303–1304`.**
- Current: "At drift `0` the parts-first data feed `closed_path_lax_kernel` only for certificates whose states one fine macro step fixes."
- Why: no theorem states this; it is a reading of the kernel's drift premise.
- Replacement: "At drift `0` the parts-first data feed `closed_path_lax_kernel` only for certificates whose states one fine macro step fixes (read off that kernel's drift premise; not a Lean statement)."

Lower, optional: the `B/Becoming.lean:5662` bullet gives `aligned_kernel` as "one certificate of the pooled menu macro keeps…" without absorption, margin or the start's epoch, and the `:5652` bullet gives `compPath` "with a placement premise" without `comp`'s own premises. Both match the existing style of those bullets and the module docstrings carry the premises. If you tighten, add "(with absorption `α Δ + ε ≤ Δ`, the margin, and the start in the fine epoch at `σ 0`)" and "under `comp`'s premises and".

## What I checked and found sound

- **(a) Slack inside the max.**
  - Both `coarsenPath` bodies have `β = max r (gain + ε)`, `η = 0`.
  - The eight changed `StrideTwoWitness` statements agree with each other and with every docstring in the module.
  - No stale 190/189/8/9/123 remains in the five modules or `Becoming.lean`; the only leftovers are findings 1 and 2.
  - `triple2_radius` and `pair2_radius` are real calls of `closePathStepGain_iterMap_eq_of_le`.
  - `coarsened_closing_absorb_iff` is `coarsened_closed_absorb_unit` at `δ = 0` one way and `coarsened_closing_of_unit` the other.
  - `three_part_close_coarsen_seven` meets the gap premises non-vacuously (`1 ≤ 1`, `1 ≤ 2`), and the text does not claim `tripleSim2` is a case of the iff.
  - "Commute" appears nowhere.
- **(b) StrideTube.**
  - `IterCertifies` is described exactly, and "does not depend on the stride" is always scoped to the class with the constant-gains caveat.
  - `certifiesAt_tube`'s premises are orbit-only as told.
  - `unit_step` is one call of `unit_chain`.
  - `swap_unit_never_closes` quantifies over `R₁`, `sim₁` and `Δ` as told.
  - "Needed" always stands beside `narrow_unit_certifies` and "for the held fine step `swapQ`".
  - "A coarser stride is never needed" does not appear; the only "never needed" hits are the existing `unit_stride_not_needed` family sentence.
- **(c) Aligned controllers.**
  - `aligned_kernel` is one call each of `dwell_lax_kernel`, `dwell_kernel_of_starts` and `kernel_of_stepMap`.
  - `on_grid_not_off_grid` goes through `sampled_kernel`.
  - The old transfers are said not to be cases, and both exist under those names.
  - The "follows from the older transfer" slice is marked argued, and "on this family" / "can drain" are kept.
  - The text admits no intervention-dependent instance (`lcW`'s macro is constant). `scheduled_kernel` has no instance, and none is claimed.
- **(d) Vertical composition.**
  - `compOf` and `compAdditive` do route through `PathLaxSim.compOf` via `compOfPath`.
  - `comp_toPath` is stated as `rfl` at `sim₂.toPath`, constant path, `ρ = 0`.
  - Placement is told as a premise of this formulation.
  - `tower_certifies` is told as stride 4, `Δ = 0`, monotonicity alone, not showing a tower is needed, with the one-level alternative marked argued.
- **Vacuity and re-packing.** No premise set that cannot hold together, and nothing old is claimed to become a call that does not.
- **Evidence.** `build-1.log` shows `unclean []`; `envaudit-1.log` shows only the three `.injEq` on `propext`; CORE has 539 unique entries, and its order is immaterial since compile order comes from imports.
