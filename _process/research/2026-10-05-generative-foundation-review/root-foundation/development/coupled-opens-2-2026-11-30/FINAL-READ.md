# Row CL2: the final independent read (Fable)

Read-only, on the joined result before it was frozen; no builds were run by the reader. All seven findings were applied as written, and the optional vacuity sentence on `part_coarsened_closed_absorb_unit` was added; the four modules were rebuilt clean afterwards (`tmp/cl2/joined/build-2.log`).

**Verdict: fix.** The Lean is ready; seven tellings need small rewording, and four of them are in the integrator's sentences. I read the diff, the new module and the frozen design, and ran no builds.

Paths below are relative to `/Users/ren/theories/.claude/worktrees/full-review-20261129/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/`.

## What holds as stated

- **(a) Coarsening iff.** `LaxSim.coarsen_certifiesAt_iff` takes `det` and global `live`. `mp` is `coarsen_certifiesAt_unit` (only `det`, block orbit as certificate, absorption by `iterMap_absorb_iff.mp`). `mpr` is `coarsen_closes`. The docstrings say "in the sense of `LaxSim.UnitCertifiesAt` (a margin at `Δ` itself; the source's own `β` and `η` are not used)" and close with "it says nothing about simulations given directly at a coarser stride".
- **(b) Block set.** `blockSet_certificate` uses only `sim_block` at `Δ`, `absorb`, `excursion`, `epoch_step` and `strict`. `path_lax_kernel_of_certificate` is `(blockSet_certificate …).kernel (certifiedSet_sub_blockSet … (certifiedSet_start …))` with its statement unchanged. "neither `α_mono` nor `β_mono`" is true of that route.
- **(c) Alignment, not duration.** `min_dwell_leaves` is a real course: member `true` is held `2τ + 1 ≥ τ` steps, the switch is admitted by `τ ≤ 2τ + 1`, and member `false` goes down at the odd clock to 38. The scope "shown on this family, not in general" is present in both the module docstring and the theorem docstring.
- **(d) Epoch domain.** `unit_wide_epochs_never_absorb` is not vacuous: such simulations exist (for example `α r = r + 1`), and they never absorb. `narrowSim` certifies at `Δ = 1` (`α 1 + 0 ≤ 1`, margin `floor` at radius 1, start `rfl`). "at stride two the same wide epochs certify (`sim`, `uniform`)" checks against `sim`'s `Epoch t s := s.2 = t`, `EpochQ := True`.
- **(e) 191 at stride 2.** `three_part_coarsened_certifies_191` is `.mpr` of the iff on `unitCertifiesAt_of_closing tripleClosedSim tripleCert 7 …`. Its docstring ends "It does not say what causes the `190` there."
- **(f) Closing corollary.** The conclusion of `coarsened_closed_absorb_unit` is the stride-1 `closeBlockGain` form. `gapX` and `gapC` are used exactly as `c ≤ 1` in the two `coarsenPath_absorb_slack` calls. The docstring excludes `composeListPathSim` and `tripleSim2` and says "about absorption only".
- **Forbidden phrase.** "A coarser stride is never needed" appears nowhere. The only "never needed" is the existing family-at-unit-stride theorem.
- **Calls.** Every old theorem the design said must become a call is one: the three `LaxSim` unit-stride theorems at `toPath`, the `epoch_step`, `sim_block` and `excursion` fields of `LaxSim.dwellSim`, `held_chain` through `block_chain` and `heldRel_step_heldMacro`, and `certifiedSet_invariant` through the two inclusions.
- **Counts.** `CORE` has 537 distinct entries, matching the test.

## Findings

1. **`Becoming.lean:5643`, StridedLaxComposition bullet (integrator): "evaluated" overstates.**
   - Current: "and in a closing whose parts' `ε` are within `1` of the larger the coarse block absorption gives the stride-`1` one (`coarsened_closed_absorb_unit`, evaluated at `part_coarsened_closed_absorb_unit`)."
   - Why: `part_coarsened_closed_absorb_unit` still carries the hypothesis `absorb`. It discharges only the gap premises (`Nat.le_refl 1`, `Nat.le_succ 1`). No `Δ` is exhibited at which that pair's coarse absorption holds; the only evaluated `closePathBlockGain` facts are for `tripleSim2`, which the corollary does not cover. "In a closing" also hides that it is one substrate and one open part, both from `coarsenPath` at a common `n`.
   - Replace with: "and for one substrate and one open part both read in blocks by `coarsenPath` at a common `n`, when the closing slack `max εX εC` is within `1` of each part's own `ε`, the coarse block absorption gives the stride-`1` one at the same `Δ` (`coarsened_closed_absorb_unit`; its gap premises are met by `simX240` and one `partSim`, `StrideTwoWitness.part_coarsened_closed_absorb_unit`, with no `Δ` exhibited at which that pair's coarse absorption holds; the three-part closing by `composeListPathSim` is not covered). This is about absorption only."

2. **`Becoming.lean:5636`, MultiScaleViability bullet (integrator): premises dropped; "its case" is more than the proof.**
   - Current: "What is reached inside a block from a certified block start (`PathLaxSim.blockSet`) is a fine certificate at every stride (`PathLaxSim.blockSet_certificate`) and lies inside every fine invariant containing the certified set (`blockSet_least`); `path_lax_kernel_of_certificate` is its kernel at the start and the unit-stride certificate its case (`PathLaxSim.unit_stride_certificate`, `blockSet_unit`), with neither `α_mono` nor `β_mono` used."
   - Why: the block set is a certificate only given a macro certificate, `α Δ + ε ≤ Δ` and the path margin. `unit_stride_certificate` is not a call of `blockSet_certificate`: its invariance half is the block set's, but its `within` half is the separate `certifiedSet_within`, with a margin at `mid q 0` only.
   - Replace with: "What is reached inside a block from a certified block start (`PathLaxSim.blockSet`) lies inside every fine invariant containing the certified set (`blockSet_least`) and, from a macro certificate, absorption `α Δ + ε ≤ Δ` and the margin along the path, is a fine certificate at every stride (`PathLaxSim.blockSet_certificate`); `path_lax_kernel_of_certificate` is its kernel at the start, with neither `α_mono` nor `β_mono` used. At unit stride the block set is the certified set (`blockSet_unit`), whose invariance is then the block set's (`PathLaxSim.certifiedSet_invariant`); with `certifiedSet_within` this gives `PathLaxSim.unit_stride_certificate`, and the `LaxSim` forms are its calls at `toPath`."

3. **`Becoming.lean:5645`, FamilyLaxViability bullet (integrator): three clauses.**
   - (i) Current: "for path simulations too (`PathLaxSim.dwell_lax_kernel`, with `LaxSim.dwellSim` its constant-path case)".
     - Why: the common-path premise `hmid` is dropped, and `LaxSim.dwell_lax_kernel` is not a call of the path theorem; only the fields of `LaxSim.dwellSim` are delegated.
     - Replace with: "for path simulations that share one macro path too (`PathLaxSim.dwell_lax_kernel`, premise `hmid`; the step, block and excursion fields of `LaxSim.dwellSim` are those of `PathLaxSim.dwellSim` at constant paths; no family with non-constant paths is exhibited)".
   - (ii) Current: "a kernel of the dwell law is one of each held member (`kernel_of_dwell`)".
     - Why: `kernel_of_dwell` gives member `m` only, from the state `(s, n, m)`.
     - Replace with: "a kernel of the dwell law at `(s, n, m)` is a kernel of the member `m` at `s` (`kernel_of_dwell`)".
   - (iii) Current: "for member `true` alone, wide epochs absorb no radius at unit stride (`unit_wide_epochs_never_absorb`) while epochs narrowed to its orbit certify the same guard at `Δ = 1` (`narrow_unit_certifies`), so the stride is needed there only relative to the epoch domain."
     - Why: both theorems hold with the identity macro `R`, reading `π₀` and drop metric `M` fixed, and "wide" has an exact meaning; the bullet drops both.
     - Replace with: "for member `true` alone, with the identity macro, reading and drop metric held, a unit-stride lax simulation whose fine epoch at `0` holds `(1, 0)` and whose macro epoch at `0` holds every value absorbs no radius (`unit_wide_epochs_never_absorb`), while epochs narrowed to its orbit certify the same guard at `Δ = 1` (`narrow_unit_certifies`): there the stride is needed only relative to the epoch domain."
   - Also add "from first member `true`" after "leaves the guard for every `τ`" (see finding 5).

4. **`Becoming/StridedLaxComposition.lean:1243–1244`, old docstring of `triple2_absorb_fails_six`: made ambiguous by the new result.**
   - Current: "So with the certificate at `tripleFix` the stride-`2` path closing certifies no floor above `198 - 8 = 190`".
   - Why: a stride-2 path closing with the same one-point certificate now certifies 191 (`three_part_coarsened_certifies_191`, where `coarsen_closes` keeps `tripleCert`'s `K`). The sentence is true only of the closing of the coarsened parts.
   - Replace with: "So with the certificate at `tripleFix` the stride-`2` path closing of the coarsened parts (`closed_path_lax_kernel` at `tripleSim2`) certifies no floor above `198 - 8 = 190`", and append after the closing parenthesis: " The closed stride-`1` simulation read in blocks of two certifies `191` with the same certificate (`three_part_coarsened_certifies_191`)."

5. **`Becoming/FamilyLaxViability.lean:757–761` and `:56–59`: the negative half is shown from first member `true` only.**
   - Current (757–761): "…while under a minimum dwell `τ` whose switches are not tied to those starts (`minDwellLaw P τ`) the guard is not kept, for every `τ` (`min_dwell_leaves`)."
   - Why: the statement is `¬ Kernel (minDwellLaw P τ) … (s₀, 0, true)`, while the positive half says "whatever the first member". A reader takes the negative half the same way; it is not proved from first member `false`.
   - Replace (757–761) with: "…the guard is not kept from `(40, 0)` with first member `true` and count `0`, for every `τ` (`min_dwell_leaves`)."
   - Replace (58) "does not keep the guard, for every `τ`" with "does not keep the guard from first member `true`, for every `τ`".

6. **`Becoming/FamilyLaxViability.lean:697–699`, `stride_needed` docstring: loose object, dropped premises.**
   - Current: "What is excluded is epochs common to both members: for member `true` alone, unit-stride epochs narrowed to its orbit certify the guard (`narrow_unit_certifies`), while wide epochs absorb no radius (`unit_wide_epochs_never_absorb`)."
   - Why: what is excluded is unit-stride certification with common epochs, not the epochs. The two cited theorems fix the macro, reading and metric, while this theorem's own scope is "whatever its macro process, reading and metric".
   - Replace with: "What it excludes is unit-stride certification with epochs common to both members. For member `true` alone, with the identity macro, `π₀` and the drop metric held, unit-stride epochs narrowed to its orbit certify the guard (`narrow_unit_certifies`), while epochs holding `(1, 0)` and every macro value at `0` absorb no radius (`unit_wide_epochs_never_absorb`)."

7. **`README.md:536` and `theories/becoming/results/data/regions.json:6465` (integrator): the iff's premise and sense are dropped.**
   - README current: "closes at a radius exactly when its source closes there (`LaxSim.coarsen_certifiesAt_iff`; `coarsen_certifiesAt_unit` needs only `det`, `coarsen_closes` liveness on the certificate)".
   - README replace with: "closes at a radius exactly when its source closes there in the sense of `LaxSim.UnitCertifiesAt` (`LaxSim.coarsen_certifiesAt_iff`, under liveness of the step; `coarsen_certifiesAt_unit` needs only `det`, `coarsen_closes` liveness on the certificate)".
   - regions current: "a unit-stride lax simulation read in blocks closes at a radius exactly when its source does; the threshold law for iterated monotone gains (row CL2)".
   - regions replace with: "a unit-stride lax simulation with a deterministic, live macro step, read in blocks, closes at a radius exactly when its source does; the threshold law for iterated monotone gains (row CL2)".

## Checked and not a finding

- **Vacuity.** The only conditional "instance" is `part_coarsened_closed_absorb_unit` (finding 1). Its own docstring is accurate ("wherever their coarse block absorption … is at most `Δ`"). Optionally append: "No `Δ` at which the hypothesis holds for this pair is exhibited here."
- **"188".** "188 at `Mstride = 1`" and "radius `10` … certifies `188`" refer to `three_part_lax_kernel` and are still true. No "dwell ≥ stride" wording remains.
- **`Becoming.lean:5644`, LaxCoarsening bullet.** Accurate as written.
- **Old README and regions rows** for StridedLaxComposition, FamilyLaxViability and MultiScaleViability are unchanged and still true. They do not mention the new results.
