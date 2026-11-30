# Row CL: final design verdicts (six items)

Nothing was built or edited. I checked the points where design and attack disagree against the Lean in the worktree (paths relative to `Becoming/`):

- **`closed_lax_kernel_with` is already generic** in `RX`, `σ` and `simX` (`PolyComposition.lean:2819`). The attack on (a) is right that `closed_lax_kernel_held` would be a re-packing.
- **The open boundary is time-free by definition.** `OpenSubLaxSim.epoch_step` needs `EpochX t a.1` at the exact `t` (`:2325`), while `sim_block` supplies only `∃ t, EpochX t a.1` (`:2341`). `splitEpoch`'s kept half is existential (`SealedLaxComposition.lean:82`), and `closed_excursion_bound` concludes with `∃ t'` (`:2610`).
- **`hide` charges the hidden substrate the whole modulus**, `simC.drawMod` (`SealedLaxComposition.lean:130, 245, 398`).
- **`pooledLaw`, `JoinClosed`, `JoinClosed.inOne` and `retainedLaw` exist** (`ContextArrivalTraces.lean:88–125`), over `Process S A` with the context forgotten. The attack on (e) is right that `Viability.switched` duplicates `pooledLaw`.
- **`iter_iff_gfp` uses `inside` at only two places** (`CommonResponse.lean:170–178`): at `V₀`, and at post-fixed classes.
- **`MultiScaleViability` has 7 direct importers**, including `OpenComposition`, so (d)'s rebuild cone is the whole composition stack.
- **`MasterSpine.lean:2439` unfolds `OpenComponent.hide`** with `dsimp only`, so its body must stay as it is.

The numbers in the briefs are the designers' and attackers' (Python and hand arithmetic; for (f), Init-only replicas compiled with empty axiom reports). I did not recompute them.

## Summary

| Item | Verdict | Modules | After |
|---|---|---|---|
| (f) listed iteration | FREEZE, with a sharper general theorem | `PredicateIteration`, `CommonResponse`, `GuardHorizon`, `ObservedControl` | none |
| (e) needed for a family | FREEZE, with three repairs | new `FamilyLaxViability` | none |
| (b) hidden draws | FREEZE as designed, wording repairs | `OpenComposition`, `SealedLaxComposition` | none |
| (d) within-block excursion | FREEZE, with three repairs | `MultiScaleViability`, `PolyComposition`, `OpenLaxComposition`, `StridedLaxComposition` | none |
| (c) kept modulus | REVISE (one round; nothing lands alone) | `SealedLaxComposition` | (b) |
| (a) schedule per level | REVISE (one round; nothing lands now); `closed_lax_kernel_held` WITHDRAWN | — | (d) |

**Order.**
1. (f) and (e) are independent lanes and can start now.
2. (b) and (d) touch disjoint files and can run as parallel lanes. Join them with one compile of `OpenComposition` → `PolyComposition` → `OpenLaxComposition` → `SealedLaxComposition` → `StridedLaxComposition`, since (b) generalises `hideOneStepGain` binders that `StridedLaxComposition` calls.
3. The (c) design round runs after (b) lands, and the (a) design round after (d) lands.

**For every implementer.**
- Claim the row on the board before any scratch build.
- Build only the touched modules and their direct importers, compile-only, with `lake +leanprover/lean4:v4.30.0-rc2`. The full gate is deferred to the train.
- Every new declaration must have an empty axiom report. No `simp` or `omega`; `decide` only on closed terms; follow the neighbouring term-mode style.
- Run `proof_uses.py` after the core run. Never hand-edit generated pages.
- Reviewers read; they do not run tests.

---

## (f) Listed iteration — FREEZE

Both serious attacks are accepted. The frozen form adds the theorem that makes `iter_iff_gfp` a case and states the exact boundary of `inside`.

**Build order and statements**

1. **`PredicateIteration.lean`**, after `end Falling`: `Iteration.iterDecidable`, as designed.

2. **`CommonResponse.lean`**, directly before `iter_iff_gfp` (new; it replaces the `Unit` witness as the account of `inside`):

```lean
theorem iter_iff_gfp_of_bounded {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (mono : MonotoneStep Φ) (start : ∀ y, Φ V₀ y → V₀ y)
    (bounded : ∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y)
    {all : List S} (within : ∀ x, V₀ x → x ∈ all) (y : S) :
    iter Φ V₀ all.length y ↔ Kernel.Modal.Gfp Φ y
-- proof: the present body of iter_iff_gfp, with `largest K (bounded K postK) postK y held`

theorem iter_iff_gfp_iff_bounded {S : Type u} {Φ : (S → Prop) → S → Prop} {V₀ : S → Prop}
    (mono : MonotoneStep Φ) (start : ∀ y, Φ V₀ y → V₀ y)
    {all : List S} (within : ∀ x, V₀ x → x ∈ all) :
    (∀ y, iter Φ V₀ all.length y ↔ Kernel.Modal.Gfp Φ y) ↔
      ∀ K : S → Prop, (∀ y, K y → Φ K y) → ∀ y, K y → V₀ y
-- mp: K y gives Gfp y (⟨K, postK, h⟩), then iter, then V₀ by (iter_largest mono start within).1
-- mpr: iter_iff_gfp_of_bounded
```

   `iter_iff_gfp` keeps its statement byte-identical. Its body becomes one call:
   `iter_iff_gfp_of_bounded mono (inside V₀) (fun K postK z hz => inside K z (postK z hz)) within y`.

3. **`CommonResponse.lean`**: `Iteration.gfpDecidable` and `regionStepDecidable`, as designed. Use `@List.decidableBAll _ X decX (next s)`, which the attacker's replica confirmed.

4. **`GuardHorizon.lean`, `OneMoveKeeps`**:
   - `next` and `steps_iff`, with the attacker's elaboration fixes: bind the membership index explicitly at `s = 1`; use `Eq.subst` with motive `fun w => w ∈ next 1`.
   - `boxDecidable` as a `def` or `local instance`, not a global instance.
   - `box_kernel_computed`: 0 in, 1 out, 2 out.
   - New contrast `unguarded`, replacing `below_start_not_gfp`. With `Φ := regionStep (Steps plant) (fun _ => True)`, `V₀ := safe`, list `[0,1,2]`, it states the conjunction:
     - `MonotoneStep Φ`;
     - `∀ y, Φ safe y → safe y`;
     - `listed`;
     - `¬ ∀ K, (∀ y, K y → Φ K y) → ∀ y, K y → safe y` (K = True, y = 3);
     - `safe 1 ∧ Gfp Φ 1 ∧ ¬ iter Φ safe [0,1,2].length 1` (the iterate is {0}; `decide` through `iterDecidable`).
   
     The failure is inside the guard, so the repair "Gfp ∧ V₀" is also ruled out.
   - Do not build `short_list` or the `Unit` witness. One docstring clause says that `within` enters only through the list's length, and that `Descent` is its contrast.

5. **`ObservedControl.lean`, `Fork`**: `iterate_premises` and `iterate_not_kernel`, as designed.
   - Checked iterates: I1 = {start}, I2 = {left, right}, I3 = {start}, I4 = {left, right}; Gfp = {left, right}.
   - The docstring must say "at the length of the guard's list (3)" and must state the oscillation. At the four-state list (length 4) the iterate agrees with Gfp.

**Byte-identical:** the statement of `iter_iff_gfp`; `iter_largest`; `zero_in_box_gfp`, `one_not_in_box_gfp`, `iterates_at_length`, `box_depth`, `Descent.*`; every `Fork` statement.

**Wording:** `box_kernel_computed` is "the same verdict, reached by evaluation". It is not "the old proofs become cases". Before a record says it "calls `iter_iff_gfp`", check what the proof-uses lister prints, because the call goes through two defs.

**Counts against:**
- `decide` fails to reduce (fallback `@of_decide_eq_true _ inst rfl`).
- Any non-empty axiom report.
- Lean disagrees with the iterate tables above.

**Size:** about 130 lines.

---

## (e) "Needed" for a family — FREEZE

The witness numbers stand. All three repairs from the attack are adopted.

**Module:** new `Becoming/FamilyLaxViability.lean`, importing `Becoming.MultiScaleViability` and `Becoming.ContextArrivalTraces`. No existing statement changes. The root import goes in the batch.

**General part**

1. **No `Viability.switched`.** Use `pooledLaw P` (`Process S A`).
   - `certificate_pooled_iff : Viability.Certificate (pooledLaw P) guard C ↔ (∀ s, C s → guard s) ∧ ∀ p, Invariant (P p) C`
   - `JoinClosed.pooled_kernel (joins : JoinClosed P) (seed : ι) (kept : ∀ p, Viability.Kernel (P p) guard s) : Viability.Kernel (pooledLaw P) guard s`, by one call of `JoinClosed.inOne`.

2. **Definitions**
   - `LaxSim.CommonEpochs sim := (∀ p p' t s, (sim p).Epoch t s → (sim p').Epoch t s) ∧ (∀ p p' k q, (sim p).EpochQ k q → (sim p').EpochQ k q)`
   - `LaxSim.Certifies sim guardS s₀`: the design's `UniformlyCertifies` body (one `guardQ`, `K`, `Δ`; per-member absorb, margin and start epoch).
   - `LaxSim.UniformlyCertifies sim guardS s₀ := CommonEpochs sim ∧ Certifies sim guardS s₀`
   - `FamilyNeeded P guardS s₀ Shape := ¬ ∃ C, Shape C ∧ C s₀ ∧ Viability.Certificate (pooledLaw P) guardS C`
   - `LaxNeededForFamily := UniformlyCertifies ∧ FamilyNeeded`

3. **Theorems**
   - `familyNeeded_iff` (against `¬ Kernel (pooledLaw P) guardS s₀`, calling `Viability.kernel_iff_certificate`).
   - `FamilyNeeded.of_every_set`.
   - `uniform_kernel` (one `lax_kernel_of_certificate` per member).
   - `family_unit_stride_certificate`, stated for the union and without `Nonempty`:
     `Viability.Certificate (pooledLaw P) guardS (fun s => ∃ p, (sim p).certifiedSet K Δ s)`
     - `within` is `(unit_stride_certificate (sim p) …).within`.
     - `closed` transports the witness from `p` to the stepping member `p'` by `CommonEpochs`, then applies `certifiedSet_invariant (sim p')`.
     - The docstring says "calls `unit_stride_certificate`", not "generalizes".
   - `unit_stride_pooled_kernel` (needs `Nonempty ι`; uses `certifiedSet_start`).
   - `unit_stride_not_needed : ¬ LaxNeededForFamily sim guardS s₀ (fun _ => True)` for unit `σ` and `Nonempty ι`, with no loose epoch premises.

**Witness `SwitchedDrainWitness`** (as designed, on `pooledLaw P`)
- Data: `odd`, `push`, `next`, `P`, `R` = identity, `SlackDist.drop`, `σ₂ k = 2k`, α = β = id, ε = 0, η = 1, epochs `s.2 = t`.
- Certificate: K = {40}, guardQ = `40 ≤ c`, Δ = 0, floor 39 from (40,0).
- Theorems:
  - `common : CommonEpochs sim`, `uniform`, `member_kernel`.
  - `member_floor_attained`: member true reaches (39,1).
  - `pooled_leaves`: (40,0) → (39,1) → (38,2).
  - `drain`: (40 − n, n) for every n.
  - `needed`, `lax_needed`.
  - `not_joinClosed : ¬ JoinClosed P`, from `needed`, `member_kernel` and `JoinClosed.pooled_kernel`.
  - `stride_needed`: no unit-stride family with `CommonEpochs` satisfies `Certifies` for these members.
  - `dwell_kernel`: one call of `lax_kernel_of_certificate dwellSim`.
- Its docstring names `retainedLaw` as the dwell-for-ever end.

**Contrast, now required:** `orbit_weak_needed : Certifies orbitSim guardS s₀ ∧ FamilyNeeded P guardS s₀ (fun _ => True)` at unit stride (K = {39..41}, Δ = 0, member-specific epochs). This is the reason `CommonEpochs` is in the definition.

**Wording**
- The switching principle is "robust when switches cannot fall inside a block (unit stride, or dwell ≥ stride)". Do not say "exactly when".
- Per member, "two values of x", not "two points".
- For coupled closings at unit stride: common epochs already include one contract set `c.K` that every member keeps.

**Counts against**
- A set containing (40,0), inside `39 ≤ x`, closed under both members.
- A failure of the union certificate.
- An axiom entering through parity or the hand-built iffs.

**Not covered** (record as open): the general dwell-time law; a coupled family at stride ≥ 2, which follows (d).

**Size:** about 300 lines.

---

## (b) Environment draws on hidden sites — FREEZE as designed

The attack found nothing fatal or serious, and both parties' numbers agree.

**Build order**

1. **`OpenComposition.lean`**
   - `OpenComponent.hideEnv`.
   - `hide_eq_hideEnv_zero := rfl`.
   - `InterfaceContract.hideEnv`; `InterfaceContract.hide` becomes its call at `fun _ _ => 0` (fallback: keep both bodies and report the weaker join).
   - `OpenComponent.hide` keeps statement and body byte-identical. Cite `MasterSpine.lean:2439` in the docstring as the reason.

2. **`SealedLaxComposition.lean`**
   - `drawn_trace_undrawn` (inline `distNat e 0 ≤ e`; do not move `SealedPairWitness.distNat_zero_right_le`).
   - `SubstrateLaxSim.drawShift` and `drawShift_gain_β`.
   - `hideOneStepGain` and its two lemmas made generic in `{HEnv}`.
   - `hide_port_step_split`, `hide_excursion_bound`, `hide_gain_le` widened in place, with `tol_admH`.
   - `OpenSubLaxSim.hideEnv`; `OpenSubLaxSim.hide` with byte-identical statement and body = `hideEnv` at `drawShift 0`.
   - `SealTree` constructor `sealEnv`; theorem `SealTree.seal` with the old constructor's exact signature.

3. **`HiddenDrawWitness`** (rename the def `simH` to `drawnSimH`)
   - `env_pair_absorb`: Δ = ρ = 39, E = 12; terms 28 / 26 / 38, slack 1; tight.
   - `env_pair_lax_kernel`: outer ≥ 161, hidden ≥ 146; reuses `sealedPairCert`.
   - `env_pair_absorb_fails`: every Δ ≤ 38 with ρ ≥ Δ.
   - `env_hidden_leaves`: the four-step course to hidden 173 with outer 201.
   - `env_breaks_zero_floor`: ¬ kernel at 174.

**Byte-identical**
- `OpenComponent.hide` (statement and body).
- Statements of `OpenSubLaxSim.hide`, `InterfaceContract.hide`, `SealTree.gain_le`, `sealTree_closed_absorb`, `sealTree_closed_lax_kernel`, `hide_closed_absorb`, `hide_closed_lax_kernel`.
- Every `.seal` call site, every witness, and all of `StridedLaxComposition`.

**Wording (from the attack)**
- The three widened lemmas are replaced. Their old statements are not kept as cases, and the records must say so.
- Contrast 3 reads: "the certificate grows with E and is vacuous at E = 240 (least Δ = 587), while the substrate itself keeps 120; `drawShift` cannot see that floor."
- Contrast 4 is a remark, not a contrast.
- The docstring says the per-seal excursion `+ E` and `tol_admH` are "proved, not exercised" (stride 1, `admH = True`).
- One docstring line: `drawShift` also gives bounded world draws on kept (outer) sites for every existing closing.
- Prose only: the course's 173 is also below the undrawn system's enumerated least of 182. That figure is not Lean.

**Counts against**
- The zero-case bodies do not elaborate by unfolding (`+ 0`, `(drawShift 0 _).EpochX`).
- `env_pair_absorb` fails `decide`.
- The course does not reduce to 179 / 175 / 174 / 173 and 200 / 200 / 200 / 201.
- The `HEnv` generalisation breaks `StridedLaxComposition` or `nestInner`.
- `Nat.decBallLT` in `env_pair_absorb_fails` leaves a non-empty axiom report (fallback: the arithmetic of `heavy_phase_absorb_fails`).

**Open after it:** `hideContract` with a hidden floor is not widened; one schedule still serves every level.

**Note for (c):** `hideEnv` and `sealEnv` are new and have few callers. The (c) round may add a hidden-site modulus to them. `hide` and the theorem `SealTree.seal` stay fixed through that.

**Size:** about 220 lines.

---

## (d) Excursion within a block — FREEZE

The design stands. The attack's three repairs are adopted, as follows.

**Repair 1: margin offsets bounded to the block.**
- `path_lax_kernel_of_certificate` uses `after u q r := ∃ k i, i < σ (k+1) − σ k ∧ M.d (π u) (sim.mid q i) ≤ sim.β r + sim.η`.
- Its margin premise becomes
  `margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) − σ k) → M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → guardS u`.
- `closed_path_lax_kernel_with` and `closed_path_lax_kernel` take margin `∀ q i u, guardQ q → i < Mstride → … → P u`, discharged through `stride_le`. This is the same window as `drift`.
- The old theorems call these by ignoring the window. The instance is unchanged.

**Repair 2: one block-step proof.**
- Define `closed_pathLaxSim` before `closed_laxSim`.
- `closed_laxSim` keeps its declared type. Its `sim_block` field is obtained from `closed_pathLaxSim … simX.toPath simC.toPath (fun _ => True) (fun _ _ _ _ _ => trivial) 0 (refl drift)`: feed it `⟨epQ.1, epQ.2, trivial⟩` and project the result.
- If the α defeq (`closeBlockGain` against `closePathBlockGain … 0`) does not go through with one `rfl` lemma, keep the old field and report the duplication on the row. Do not hide it.

**Repair 3: the δ / `KQ` half made honest.**
- `uniform_drift_absorb_fails` is required: with δ = 120, absorption fails at every Δ ≤ 123. It is worded "this sufficient condition fails", not as an obstruction.
- The implementer looks for one instance with δ > 0: a `KQ` closed under both two-step macros whose within-block path moves. The search program must check every premise.
- If none is found, the NOTE and the record say "δ and `KQ` in the macro epoch are proved, not exercised".

**Build order**

1. **`MultiScaleViability`**: `PathLaxSim`, `LaxSim.toPath`, `path_lax_kernel_of_certificate`. `lax_kernel_of_certificate` has a byte-identical statement and becomes one call.

2. **`PolyComposition`**
   - `SubstratePathSim`, `OpenSubPathSim`, both `toPath`.
   - `closePathStepGain`, `closePathBlockGain`.
   - `closed_path_excursion_bound`, `closed_pathLaxSim`, `closed_path_lax_kernel_with`, `closed_path_lax_kernel`.
   - `closed_excursion_bound` and `closed_lax_kernel_with` have byte-identical statements and become calls at `toPath`, δ = 0. Fallback for the two `match` terms: case-split on `w.length` in the new body.

3. **`OpenLaxComposition`**: `OpenSubPathSim.compose`, `composeListPathSim`.

4. **`StridedLaxComposition`**
   - `SubstratePathSim.drawn_step_near_path`, described only as the term `drawn_step_le_of_excursion` now calls.
   - `StrideTwoWitness`: `sigma2`, `RX240x2`, `simX240x2`, `partMacro2`, `partPathSim`, `tripleCert2`, `triple2_absorb`, `triple2_drift`, `triple2_margin`, `three_part_stride_two_lax_kernel`.

**Instance numbers (both parties agree)**
- `tripleFix` = (198; 99, 99, 99), a fixed point of both two-step macros (draw 24 + 9 + 9 = 42).
- δ = 0, Δ = 7. D(7) = D(8) = 5; step gain f(7) = 8; block gain max(6, 5) = 6; ε = 1; 6 + 1 ≤ 7.
- Certified floor 198 − 8 = **190**, on the byte-identical system that `three_part_floor_le_of_stride_bound` caps at 120 under the block-start definition.
- Outside Lean: reachable minimum 195 over 165 states.

**Label.** This instance shows that the closing applies at stride 2 and escapes the 120 cap. It does not show that stride 2 is needed: stride 1 certifies 188. That question stays open in the NOTE.

**Byte-identical**
- Statements of `lax_kernel_of_certificate`, `closed_excursion_bound`, `closed_lax_kernel_with`, `closed_lax_kernel`, `drawn_step_le_of_excursion`.
- The type of `closed_laxSim`.
- `coupled_closed_lax_kernel`, `composeList_closed_lax_kernel`, `hide_closed_lax_kernel`, `sealTree_closed_lax_kernel`.
- The four margin theorems and `three_part_floor_le_of_stride_bound`.
- The structures `LaxSim`, `SubstrateLaxSim`, `OpenSubLaxSim`.

**Wording**
- The docstring of `three_part_floor_le_of_stride_bound` and the record sentence ("no floor above 120 at any stride ≥ 2") gain "under `SubstrateLaxSim`'s block-start excursion".
- `StridedLaxComposition`'s module docstring points to the path laws.

**Counts against**
- The two-step gain fields cannot be proved from `half_step_lip`, `distNat_sub_le`, `distNat_div_le` (the grid and random checks are not proofs).
- The old theorems do not go through as calls. Then "the old results are cases" is withdrawn and reported.
- Any of the numbers above fails `decide`.

**Not covered** (record as open): a path-aware `hide` / `SealTree`; `certifiedSet`, `unit_stride_certificate` and `comp` for `PathLaxSim`; a shared base structure for the repeated fields.

**Build claim.** Size it to `MultiScaleViability`'s cone (it sits under `OpenComposition` and everything above), compile-only, once. The (a) round may strengthen `OpenSubPathSim.sim_block`'s letter hypothesis, so keep its instance count small until then.

**Size:** about 800–950 lines.

---

## (c) A kept modulus computed by the tree — REVISE

The attack's central point holds against the Lean. `SiteLip` changes no statement and no number: `nest_absorb` and `nest_lax_kernel` (Δ = ρ = 39, floor 162) are today's. `whole_absorb_fails` refutes a simulation defined only to fail. Landing this now would be a relocation.

The place where a per-site modulus does work is `hide`'s charge to the hidden substrate, which is `simC.drawMod` with the kept draws included. The attacker's hand check gives floor 181 at Δ = ρ = 20 if the hidden substrate is charged only the hidden-site modulus. That figure is not verified in Lean or by enumeration.

**Nothing lands from (c) alone.** After (b) lands, the next round must deliver the following.

1. **A hidden-site modulus in `OpenSubLaxSim.hideEnv` and `SealTree.sealEnv`.**
   - A parameter `drawModHide`, its monotonicity, and `draw_lip_hide` on `Sum.inr` sites.
   - `hide_excursion_bound`, `hide_gain_le` and the seal index use `drawModHide` in place of `simC.drawMod`.
   - `OpenSubLaxSim.hide` and the theorem `SealTree.seal` stay byte-identical, as the case `drawModHide := simC.drawMod`.
   - `hideOneStepGain simH simC` stays callable unchanged from `StridedLaxComposition`: it is the case at `simC.drawMod` of a function-taking form.

2. **The `SiteLip` laws as designed** (`siteLip_drawMod`, `SiteLip.compose`, `SiteLip.hide`, `SiteLip.keep`), plus `SiteLip.hidden`, which produces `draw_lip_hide` from a per-site bound on `inr` sites.

3. **The nest instance with exact numbers at each depth.** An absorption theorem at the new least radius (claimed 20) and a `nest_lax_kernel` at the new floor (claimed 181), checked by a script against the enumerated least level of 193. The old 39 / 162 theorem is then a case or is retired by this landing.

4. **A contrast that is forced.** `whole_absorb_fails` may stay only as a labelled contrast about the default rule `drawModKeep := simC.drawMod`, tied to `SiteLip` by a proved line: `nestSimW`'s modulus is the `SiteLip` computation at default leaves. Otherwise drop it and keep only `half_absorb_fails`, with `leak_absorb_fails` as its call.

5. **The pair-distance lemma shared.** Say whether it moves into `PolyComposition` so that `compose.draw_lip` and `SiteLip.compose` both call it, and what that rebuild costs.

**Wording until then.** The NOTE's open line becomes: "a per-site draw modulus carried by the tree; the uniform kept modulus as a computed max over a finite site list; the hidden substrate charged its per-site modulus". The kept modulus `D` remains a supplied bound.

---

## (a) A sampling schedule per level — REVISE; `closed_lax_kernel_held` WITHDRAWN

**Withdrawn** (sentence for the record): "`closed_lax_kernel_held` is `closed_lax_kernel_with` at `RX := heldBlocks RX n`, `simX := simX.coarsen …`; the one-schedule theorem is already generic in the macro and the simulation, so the per-level closing is a call of it and not its generalisation."

**Nothing lands now.** The attack is right on three counts:
- `ClockWitness.no_held_coarsening` is stated over `heldBlocks`, so it cannot land without the deferred part.
- `blockAdvanceWithin`, `PhaseFree` and its closure lemmas have no consumer.
- The phase failure comes from the `∃ t` in `sim_block`'s letter hypothesis; no closing needs it. It is not forced.

**What holds on the present definitions** (argued from reading; record on the row as argued, not proved):
- A substrate simulation coarsens to `σ ∘ ρ` with no new premise.
- An open component coarsens under `PhaseFree`. Every leaf built so far has it, and so does every sealed simulation.
- Without `PhaseFree`, the clock component has no coarse simulation onto `heldBlocks stutter 1`. That impossibility is relative to the `∃ t` boundary and to the stutter macro.
- Over a rising substrate (`G240`), any closing at stride bound ≥ 2 under the block-start excursion certifies at most 120. Scope this to rising substrates (`full_draw_step_le_of_rises`), not to every substrate.

**The next round, after (d) lands, must do the following.**

1. **State the coarsenings so they produce path simulations.** `SubstrateLaxSim.coarsen : … → SubstratePathSim … (σ ∘ ρ)` and the open analogue, with `pathX` / `pathA` the sub-step path under the held draw. Use `LaxSim.comp`'s `macro_excursion_split` as the template. Resolve how a relational macro (`heldBlocks`) yields the path function the structures require: a deterministic macro, or a chosen path.

2. **Make (d)'s hand-built instance a case.** Derive `simX240x2` and `partPathSim` (or their gains up to ≤) from `simX240` and `partSim` by the coarsening at ρ k = 2k. Or show precisely why not, with the gain comparison in numbers.

3. **Decide the boundary once.** Compare:
   - a time-exact letter hypothesis in `OpenSubPathSim.sim_block` (the i-th letter in `EpochX (σ k + i)`), with what it costs in `closed_path_excursion_bound`, `compose` and a path-aware `hide` / `splitEpoch`;
   - keeping `∃ t` and adding the `PhaseFree` premise.
   
   If time-exact is chosen, `ClockWitness` is reworded "the time-free boundary is lossy". If `PhaseFree` is kept, `ClockWitness` is the contrast for dropping it.

4. **State the identity case where it is true.** `coarsen` at ρ = id, n = 0 reproduces `simX` (gain defeq; `heldBlocks RX 0` step-equivalent to `RX`, both directions).

5. **Give an informative per-level instance.** A closing with non-trivial ρ whose certified floor beats the one-step floor 120, with every premise checked by the search program.

6. **Fix the smaller points.**
   - `held` is a premise on the substrate's macro epoch, not the component's.
   - Drop the redundant `strict_τ`.
   - Per-part schedules mean coarsening to a common τ; the title must not promise more.
   - `CoupledSmallGainWitness`'s `hKern2` is not a case of any closing theorem.

---

## Dependencies

- **(a) waits on (d).** It shares `OpenSubPathSim`, and the boundary decision may change that structure's `sim_block`.
- **(c) waits on (b).** It shares `hideEnv` / `sealEnv`, whose signatures may gain the hidden modulus.
- **(e)'s coupled stride ≥ 2 family** waits on (d) and is not in this row's frozen scope.
- **(f) and (e)** depend on nothing.

**Records and NOTE** (batch, after the core run):
- NOTE "What remains open": rewrite the lines for the within-block excursion (now (d)), hidden draws (now (b)), needed-for-a-family (now (e)) and the `inside` contrast (now (f)).
- Narrow the kept-modulus and per-level-schedule lines to the forms given under (c) and (a).