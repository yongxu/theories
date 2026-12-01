**Verdict: fix**

1. **`polynomial-dynamic-interfaces-and-coupled-laxity.json:491` — zero drift does not imply a fixed point.**  
   **Current:** “At drift 0 the parts-first data feed closed_path_lax_kernel only for certificates whose states one fine macro step fixes (read off that kernel's drift premise; not a Lean statement).”  
   **Why:** `closed_path_lax_kernel` bounds two **directed distances** for each `q ∈ KQ` and each `i < Mstride`. `SlackDist` does not require distance zero to imply equality. At stride bound one, offset one is outside the premise altogether.  
   **Replace with:** “At drift zero, `closed_path_lax_kernel` requires that, from each macro state in the certificate set and at every offset `i < Mstride`, the held substrate and component path values each have directed distance zero to their respective block-start values.”

2. **`polynomial-dynamic-interfaces-and-coupled-laxity.json:491` — the drift-120 comparison has Lean support, and `tripleCoarse` is the coarsened open composite.**  
   **Current:** “On the three-part system at δ = 120 and Δ = 7, the closed system read in blocks absorbs and the parts-first closing of tripleCoarse does not (arithmetic outside Lean).”  
   **Why:** `three_part_close_coarsen_seven` gives absorption of the coarsened closed system at seven. Its bound has no drift parameter. `uniform_drift_absorb_fails` gives failure for `tripleSim2` at drift 120, and `three_part_routes_absorb_iff` transfers that failure to `tripleCoarse`.  
   **Replace with:** “At stride two and radius seven, the coarsened closed system absorbs (`three_part_close_coarsen_seven`). At drift 120 the closing with the separately coarsened open parts fails (`uniform_drift_absorb_fails`), and so does the closing with their coarsened open composite `tripleCoarse` (`three_part_routes_absorb_iff`).”

3. **`KERNEL.md:168`, `KERNEL.zh.md:170`, `Becoming.lean:5663` — the phase obstruction is witness-specific, and the cited conjunction proves a narrower claim.**  
   **Current EN:** “where a reading recurs at two phases with different block outcomes, no unit step whose second iterate agrees with the held coarse macro at the start gives a unit lax closing while stride two closes, though the process alone closes at unit stride onto a floor (`PhaseWitness.stride_needed_for_macro`)”  
   **Current ZH:** “而当一个读数在两个相位上重现且块结果不同时，没有任何二次迭代在起点处与所固定的粗宏观过程一致的单位步给出单位步长松弛闭合，步长 2 却闭合，尽管该过程本身在单位步长下以一个底线闭合（`PhaseWitness.stride_needed_for_macro`）”  
   **Current `Becoming.lean`:** “No unit step whose square agrees with the held macro at the initial reading gives a unit lax closing there, while the constant floor step does (`PhaseWitness.stride_needed_for_macro`).”  
   **Why:** Recurrence with different outcomes alone does not establish the obstruction. The proof uses this witness’s restart defect and a fine state violating its guard. `root_unit_never_closes` quantifies over all agreeing steps. The negative conjunct of `stride_needed_for_macro` names only `rootQ`.  
   **Replace the English kernel clause with:** “on `PhaseWitness`, stride two closes onto `stepR`, every unit step whose square sends the initial reading 40 to 41 fails to give a unit lax closing, and the constant floor step 39 closes at unit stride (`PhaseWitness.root_unit_never_closes`, `PhaseWitness.stride_needed_for_macro`)”  
   **Replace the Chinese clause with:** “而在 `PhaseWitness` 中，步长 2 对 `stepR` 闭合；凡二次迭代把初始读数 40 送到 41 的单位步，都不能给出单位步长松弛闭合；常值底线步 39 则在单位步长下闭合（`PhaseWitness.root_unit_never_closes`、`PhaseWitness.stride_needed_for_macro`）”  
   **Replace the `Becoming.lean` sentence with:** “On this witness every unit step whose square sends 40 to 41 fails to give a unit lax closing (`PhaseWitness.root_unit_never_closes`), and the constant floor step 39 closes at unit stride (`PhaseWitness.stride_needed_for_macro`).”

4. **`KERNEL.md:168`, `KERNEL.zh.md:170` — the path-closing radius and tube radius have separate existential quantifiers.**  
   **Current EN:** “For path closings pinned to the iterates of a held step, a closing exists at some radius exactly when the fine courses stay in a reading tube around the initial orbit with a guard margin at that radius.”  
   **Current ZH:** “对块内路径取固定步之迭代的路径闭合，存在某个闭合半径，当且仅当细层轨迹始终留在初始宏观轨道周围的读取管道内，且守卫在同一半径内成立。”  
   **Why:** From a given closing at `Δ`, the proof obtains the tube and guard margin at `D = β Δ + η`. The tube and margin share `D`. The theorem does not identify `D` with the given closing’s `Δ`.  
   **Replace EN with:** “For paths pinned to the iterates of a held step, a closing exists at some boundary radius iff there is a radius `D` such that every fine course stays within `D` of the initial orbit at its corresponding time and the guard holds within `D` of every point of that orbit.”  
   **Replace ZH with:** “对块内路径取固定步之迭代的情形，存在某个边界半径使路径闭合，当且仅当存在半径 `D`，使每条细层轨迹的读数在各自时刻距初始轨道不超过 `D`，且初始轨道上每一点周围 `D` 以内的细层状态都满足守卫。”

5. **`lax-multi-scale-viability.json:331` — the restart bound needs an epoch premise, and one proof dependency is wrong.**  
   **Current:** “A unit-stride lax simulation onto a deterministic step must restart from every fine reading (LaxSim.unit_step, a call of unit_chain; unit_restart_defect; UnitCertifiesAt.restart_defect).” Also “restart_defect and swap_unit_never_closes are its calls”.  
   **Why:** `unit_restart_defect` requires `sim.Epoch t s` and a fine step out of `s`. The closing version obtains the epoch along reach from the initial epoch. `UnitCertifiesAt.restart_defect` calls `restart_tube` directly. `swap_unit_never_closes` calls `restart_margin`.  
   **Replace the sentence with:** “For a unit-stride lax simulation whose macro transitions agree with `stepQ`, a fine step `s → s′` from `s` in its epoch has restart defect at most `α 0 + ε` (`LaxSim.unit_restart_defect`, via `LaxSim.unit_step`). Along the reach of a unit closing at `Δ`, that defect is at most `Δ` (`LaxSim.UnitCertifiesAt.restart_defect`).”  
   **Replace the dependency clause with:** “`restart_defect` calls `restart_tube` on a one-step course, and `swap_unit_never_closes` calls `restart_margin`”.

6. **`Becoming.lean:5663` — the swap citation omits the theorem proving impossibility.**  
   **Current:** “For the held swap step, stride two certifies where no unit lax closing exists (`SwitchedDrainWitness.stride_needed_for_swap_step`).”  
   **Why:** The cited theorem gives the squared-step identity, the stride-two closing, and a unit closing for the alternative identity step. The negative result for `swapQ` is a separate theorem for member `true`.  
   **Replace with:** “For member `true`, stride two certifies onto the square of `swapQ` (`SwitchedDrainWitness.stride_needed_for_swap_step`), and no unit lax closing exists onto any process whose transitions agree with `swapQ` (`SwitchedDrainWitness.swap_unit_never_closes`).”

7. **`Becoming.lean:5661`, `polynomial-dynamic-interfaces-and-coupled-laxity.json:345`, `regions.json:6145` — the two list implications have different stride-bound hypotheses.**  
   **Current `Becoming.lean`:** “For a nonempty list over the coarsened substrate, memberwise `OpenSubPathSim.CoarseLe` gives the forward implication. Memberwise `OpenSubPathSim.CoarseGe` and the same gap bound for the substrate and every member give the converse at any stride bound.”  
   **Current record:** “The stride-1 closing then gives the coarse closing of any such simulation”  
   **Current region:** “At every drift δ, parts-first absorption at Δ is equivalent to the unit bound at coupling radius Δ + δ for a nonempty list over a coarsened substrate with upper and lower comparisons to each member’s coarsening formula and slack gaps ≤ 1 for the substrate and each member.”  
   **Why:** In the displayed iff, coarse absorption is on the left, so “forward” suggests the opposite of what `CoarseLe` proves. The unit-to-coarse theorem uses the common schedule `σ k = (n + 1) * k` and stride bound `n + 1`. The coarse-to-unit theorem keeps that schedule but permits any `Mstride`. `CoarseLe` alone does not constrain the path simulation’s schedule.  
   **Replace the two `Becoming.lean` sentences with:** “For a nonempty list of contracted parts on the common block schedule of length `n + 1`, memberwise `CoarseLe` sends the drift-adjusted unit bound to coarse absorption at stride bound `n + 1`. Memberwise `CoarseGe` sends coarse absorption at any stride bound to the unit bound when the coarse closing slack is at most one above the substrate slack and each unit member’s slack.”  
   **Replace the record fragment with:** “At the common block schedule and stride bound `n + 1`, the unit absorption bound with coupling inputs at `Δ + δ` gives coarse absorption and in-block radius `Δ` for any such simulation”.  
   **Replace the region sentence with:** “For a nonempty list of contracted parts on the common block schedule of length `n + 1`, at stride bound `n + 1` and every drift δ, parts-first absorption at Δ is equivalent to the unit bound at coupling radius Δ + δ under both member comparisons and slack gaps ≤ 1 for the substrate and each member.”

8. **`Becoming.lean:5661` — the drawn-step theorem requires an in-epoch start and an admissible environment.**  
   **Current:** “Under the block-start excursion with stride bound at least two, the margin contains one substrate step under any draw (`SubstrateLaxSim.drawn_step_le_of_excursion`).”  
   **Why:** The declaration quantifies over every draw, but requires `epX₀` and `jointAdm env`. Its conclusion is a distance bound relative to the **start’s macro reading**.  
   **Replace with:** “If `f` dominates the substrate’s one-step excursion and its `Mstride − 1` iterates from `Δ` are bounded by `ρ`, then for `Mstride ≥ 2`, every draw from a start in its epoch, in any admissible environment, gives a substrate step whose reading lies within `ρ` of the start’s reading (`SubstrateLaxSim.drawn_step_le_of_excursion`).”

9. **`lax-multi-scale-viability.json:226`, `polynomial-dynamic-interfaces-and-coupled-laxity.json:273` — drift belongs to the coupled closing, not to the path-simulation structures.**  
   **Current lax record:** “PathLaxSim measures a lax simulation's excursion along a path within each macro block, with a drift δ bounding the path's moves and a margin asked only at offsets inside a block. path_lax_kernel_of_certificate carries a macro certificate to a fine kernel under α Δ + ε ≤ Δ and that margin.”  
   **Current coupled record:** “SubstratePathSim and OpenSubPathSim carry a path for each macro block, a drift δ bounding its moves, and a margin asked only along the paths of guarded macro states.”  
   **Why:** `PathLaxSim` has `mid` and an excursion bound. Its kernel theorem has no `δ` premise and requires both initial epochs and certificate membership. In the coupled construction, the closing supplies `δ` and bounds the two paths on the certificate set. The guard margin is a separate premise.  
   **Replace the lax-record sentences with:** “`PathLaxSim` bounds fine excursions against `mid` at offsets inside each block. Given a macro certificate, `α Δ + ε ≤ Δ`, and the fine guard margin along those paths, `path_lax_kernel_of_certificate` gives the fine kernel from a start in its fine epoch whose reading lies in the initial macro epoch and the certificate set.” Also replace “the block-start path with δ = 0” on the same line with “the constant block-start path”.  
   **Replace the coupled-record sentence with:** “`SubstratePathSim` and `OpenSubPathSim` supply the two paths. The coupled closing bounds their directed distances from the block-start values by `δ` at every offset `i < Mstride` from a state in the certificate set, and asks for the fine guard margin along paths from guarded macro states.”

10. **`polynomial-dynamic-interfaces-and-coupled-laxity.json:432` and `:459` — two surviving scope claims conflict with the hidden-draw witness.**  
    **Current at 432:** “one sampling schedule for every level, and no environment draw on the hidden sites.”  
    **Current at 459:** “SealTree's per-seal conditions and the hidden draw's + E are proved and not exercised (stride 1).”  
    **Why:** `hideEnv` permits admissible hidden environment draws. `env_pair_absorb` actually evaluates the hidden **gain** with `+ 12`. It is the per-seal **excursion** iterate that is trivial at the unit-stride seal.  
    **Replace at 432 with:** “one common sampling schedule, and zero hidden environment draw for `hideWith`. The `hideEnv` variant admits hidden environment draws when outer tolerance implies hidden admissibility and the supplied draw bounds hold.”  
    **Replace at 459 with:** “The unit-stride seal has a trivial per-seal excursion iterate. The hidden-draw pair uses `E = 12` in its hidden gain (`env_pair_absorb`), and `env_pair_coarse_closing` transfers its absorption test to every positive block length.”

11. **`KERNEL.md:162`, `KERNEL.zh.md:164` — the block-start special cases are attributed to the wrong theorem.**  
    **Current EN:** “with `lax_kernel_of_certificate` and the one-step closings its calls at the block-start path”  
    **Current ZH:** “`lax_kernel_of_certificate` 与单步闭合是它在块起点路径上的调用”  
    **Why:** `lax_kernel_of_certificate` calls `path_lax_kernel_of_certificate`. The component theorem `closed_lax_kernel_with` calls `closed_path_lax_kernel_with`. A constant block-start path does not require unit stride.  
    **Replace EN with:** “with `lax_kernel_of_certificate` specializing `path_lax_kernel_of_certificate` and `closed_lax_kernel_with` specializing `closed_path_lax_kernel_with` at constant block-start paths”.  
    **Replace ZH with:** “取常值块起点路径时，`path_lax_kernel_of_certificate` 给出 `lax_kernel_of_certificate`，`closed_path_lax_kernel_with` 给出 `closed_lax_kernel_with`”.

12. **`KERNEL.md:160`, `KERNEL.zh.md:162` — the heavy-phase failure has a radius bound.**  
    **Current EN:** “raising the hidden phase weight makes the absorption fail”  
    **Current ZH:** “提高隐藏相位权重则使吸收条件失效”  
    **Why:** `heavy_phase_absorb_fails` sets the weight to 30 and proves failure for every `ρ` when `Δ ≤ 17`. The same weight absorbs on the diagonal at 78 at drift zero.  
    **Replace EN with:** “raising the hidden phase weight from 2 to 30 makes the depth-2 absorption premise fail for every `ρ` at every `Δ ≤ 17`”.  
    **Replace ZH with:** “把隐藏相位权重从 2 提高到 30 后，对每个 `Δ ≤ 17` 和任意 `ρ`，深度 2 的吸收条件都失效”.

13. **`polynomial-dynamic-interfaces-and-coupled-laxity.json:332` — the introductory claim suggests transfer of reach or certificates.**  
    **Current:** “With the slack inside the excursion max, closing coarsened parts reaches what the unit closing reaches.”  
    **Why:** `coarsened_closing_of_unit` transfers an absorption inequality and computes an in-block radius. A macro certificate and its reachable set are separate data. This distinction matters because the held-input macro and the iterated closed macro can differ.  
    **Replace with:** “With slack inside the excursion maximum, the unit absorption bound at `Δ`, evaluated with coupling inputs at `Δ + δ`, gives coarse absorption at `Δ` and in-block radius `Δ` for the two coarsened parts.”

14. **`KERNEL.zh.md:7` — the new translation banner describes the opposite of this diff.**  
    **Current:** “本版落后于英文版：它依 2026 年 12 月 1 日的[英文版](KERNEL.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。”  
    **Why:** The English content change since the recorded edition is in §2.3, and this pass revises Chinese §2.3 alongside it. The stored edition digest still points to the earlier English text.  
    **Exact replacement:** Delete the banner paragraph and its following blank line when the paired revision is stamped.

15. **`lax-multi-scale-viability.json:473`, `polynomial-dynamic-interfaces-and-coupled-laxity.json:542` — both validation entries identify a historical receipt as the current file.**  
    **Current in both:** “Core run receipt 20261129T151032.225585Z (becoming-verification.json, status passed, 483 modules) binds”  
    **Why:** The retained 29 November receipt does have 483 modules. The worktree’s `becoming-verification.json` identifies run `20261130T154309.281776Z` with 560 modules. It lacks the `StrideTube` hash and contains an earlier `StridedLaxComposition` hash. The joined scratch counts in the following sentences match the scratch log.  
    **Replace the shared fragment with:** “The retained core receipt for run 20261129T151032.225585Z (`verification.json`, status passed, 483 modules) records the historical versions of”. In the lax record, replace the ensuing “the five cited Lean sources by hash” with “these five Lean sources by hash”.

── cx · ok · session 01a22e2d-7550-7ab0-a9c7-e1dda2795c03 · gpt-6.2-astra/high · read-only · 345s · 2897.3k tokens · 57 cmds
continue: cx -r 01a22e2d-7550-7ab0-a9c7-e1dda2795c03 "…"
log: /Users/ren/.cache/cx/runs/20261201-033740-40022
