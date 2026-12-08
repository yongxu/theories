# Bipolar Open-System Tower (`BipolarOpenTower`, Row `BOT1`)

[Home](../../../README.md) · [中文](BIPOLAR-OPEN-TOWER.zh.md) · [The Way](../../../THEWAY.md) · [Formal Kernel](../KERNEL.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Terminology](../../../TERMINOLOGY.md) · [3-Layer Bipolar × Plural-Harmonic Nexus](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.md) · [Boundary Trial](../../../experiments/bipolar-open-tower-trial/README.md)

*7–8 December 2026 (`Rows BOT1`, `PHN1`). Grounded in Ren's 7 December unification directive ([BOT1 source](../../../sources/15-codex-theory-conversations/2026-12-07-bipolar-open-tower-swarm-directive.md)) and 8 December plural-harmonic directional correction ([PHN1 source](../../../sources/15-codex-theory-conversations/2026-12-08-phn1-plural-harmonic-yuan-ling-shen.md)). Every claim marks its epistemic register (`理 ⊢` machine-checked `0`-axiom theorem, `验 ⊭` Model–World Boundary, `用 ▷` deterministic boundary trial, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation, `公 ⇄` Common Ground bridge). [`THEWAY.md`](../../../THEWAY.md) remains verbatim untouched.*

---

## 1. Why `BipolarOpenTower` Completes the Structural Spine (`公 ⇄`)

Prior layers established three seemingly separate bodies of theory across the repository:
1. **The May 2026 Reversible Algebraic Spine (`V4 / R0–R8`):** The `(Z/2)^n` squaring hierarchy and Klein four-group `V4` symmetry (`{id, cuo, zong, cuoZong}` / `Bool × Bool` bitwise XOR; archived background in [`I_八卦全集.md`](../../../sources/07-shengsheng-buxi/ssbx-repo/义理/I_八卦全集.md)), where transitions are lossless and bijective.
2. **The November–December Dissipative & Enriched Kernels (`Becoming.Kernel.*`):** Open storage–flux balance ([`DissipativeOpen.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean)), lax metric simulations ([`Enriched.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean)), quotient blindness & `Modal.Gfp` ([`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)), diagonal open unfolding ([`Diagonal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean)), oplax history spans ([`OplaxHistory.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistory.lean)), and competing-clocks turnaround deadlines ([`DeadlineCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DeadlineCore.lean)).
3. **The 3 Embodied Bipolar Pairs (`物↔子 · 动↔生 · 位↔命`) × Plural-Harmonic Triad (`元 · 灵 · 神`) & Plural External `愿` (`向〔生〕`):** Formalized qualitatively in [Causal Recurrence & Living Dynamics](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.md).

`BipolarOpenTower` snaps all three into a single **`0`-axiom, `Init`-only Lean 4 package** — extended in `Row PHN1` by `PluralHarmonicNexus.lean` (`88` theorems / `72` defs / `15` types, `175` decls total: keeping all `68` single-tower theorems intact and adding `20` theorems / `20` defs / `5` types in `BipolarOpenTower.PluralNexus`, `#print axioms` = `[]`, `-DwarningAsError=true`, receipt SHA-256 `dcc8f4effcee115fec084504fa9f3030b5d58716b2fe8415b5140b5dc33b24ec`):
- **Reversible `V4` / `R0–R8` algebra is not an ad-hoc parallel track**: it is proved to be an **exact `iff` degenerate slice** (`LosslessGroupSlice`) where dissipation vanishes and Beck–Chevalley holds (`chi` is bijective) — and breaks immediately under a `1`-unit irreversible storage drop or Beck–Chevalley failure.
- **Exact structural seats (`«位核»`) generalize cleanly to approximate seat tubes** (`VSimulation`), separating absorbing stability (`gain r ≤ radius`) from supercritical finite-step escape.
- **All four operational viability walls collapse into one mother biconditional** (`unified_four_wall_headroom_iff`), proving that failing any single wall collapses the cone even while the other three walls hold individually.
- **Single-tower embodied locus vs. plural harmonic web inside ambient unfolding `神`:** `Core.lean` models one embodied locus (`物↔子 · 动↔生 · 位↔命` plus its bounded local readout interface `AgencyUnfoldingLayer`) staying non-deterministic downward-to-upward, while `PluralHarmonicNexus.lean` proves **`神` (`AmbientUnfolding`) occupies no layer or apex**, harmonizing plural irreducible `元` (`PluralLoci`) via open relational responsiveness `灵` (`和` over `同` and `乱`) and leaving plural external `愿` (`PluralStances : I → ExternalStance`) unentailed across `独 ⊭`.

---

## 2. Placement in the 2D Skeleton

| Register | Content in `BOT1` | Anchor |
|---|---|---|
| **`Formal Theory` (`理 ⊢`)** | `0`-axiom `Init`-only `BipolarOpenTower` (`175` decls — `88` theorems / `72` defs / `15` types across `5` submodules, `#print axioms` = `[]`, receipt SHA-256 `dcc8f4effcee115fec084504fa9f3030b5d58716b2fe8415b5140b5dc33b24ec`): single-tower modules `BipolarTower`, `group_slice_degeneration_iff`, `v4_klein_group_slice_witness`, `approxSeat_zero_recovers_exact_bisim`, `approxSeat_absorbing_preserves_gfp`, `unified_four_wall_headroom_iff`, `unified_four_wall_certifies_gfp`, & breach witnesses; plus `PluralHarmonicNexus` (`20` thms / `20` defs / `5` types): `ambient_unfolding_transcends_every_locus`, `no_monistic_apex_exhausts_unfolding`, `monistic_collapse_creates_fiber_split`, `monistic_collapse_breaks_plural_viability`, `plural_harmony_three_way_separation`, `plural_nexus_leaves_each_stance_open`, and `harmonic_coexistence_refutes_one_way_drain`. | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean), [`GroupSliceDegeneration.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/GroupSliceDegeneration.lean), [`ApproximateSeatInvariance.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/ApproximateSeatInvariance.lean), [`FourWallUnifiedCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/FourWallUnifiedCone.lean), [`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean) |
| **`Model–World Boundary` (`验 ⊭`)** | Finite `T = 40` simulation passes never certify eternal viability or group closure (`never_certified_by_finite_logs: true`); empirical application of any tower or plural-nexus premise remains fallible recognition (Rule 2). | [`README.md`](../../../experiments/bipolar-open-tower-trial/README.md), [`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) |
| **`Empirical Contact` (`用 ▷`)** | Pre-registered deterministic `BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1` (`T = 40`, `7` regimes, `7/7` checks passing, `6/6` unit tests `-B -O -W error` clean). | [`run_trial.py`](../../../experiments/bipolar-open-tower-trial/run_trial.py), [`RESULTS.json`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) |
| **`Is–Ought Boundary` (`独 ⊭`)** | Single-tower `ExternalStance` (`tower_leaves_external_stance_open`) and plural `PluralStances : I → ExternalStance` (`plural_nexus_leaves_each_stance_open`) are strictly external to dynamics via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, while conditional coexistence refutes one-way drain (`harmonic_coexistence_refutes_one_way_drain`). | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/Core.lean), [`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean) |
| **`Normative Orientation` (`向〔生〕 ∅_dyn`)** | Plural uncoerced `愿` (`PluralStances` / `towardOpenness`) lives solely outside dynamics; [`THEWAY.md`](../../../THEWAY.md) is untouched. | [`THEWAY.md`](../../../THEWAY.md) |
| **`Common Ground` (`公 ⇄`)** | Single-tower embodied strata (`物↔子 · 动↔生 · 位↔命`) + bounded agency interface, plural harmonic nexus (`元 · 灵 · 神`), `V4` embedding, `VSimulation` seat-tube semantics, and Four-Wall Unified Cone reading. | §3–§6 below |

---

## 3. Single-Tower Embodied Locus (`Core.lean`) & Plural Harmonic Web (`PluralHarmonicNexus.lean`)

`BipolarOpenTower.Core` organizes **one embodied open-system tower** via forgetful downward projections (`toInvariance`, `toDissipative`, `toCarrier`) — **with constructive non-determination going upward** (no lower stratum uniquely fixes the next). Per the `Row PHN1` directional correction, the first three strata capture the single locus's embodied bipolar pairs (`物↔子 · 动↔生 · 位↔命`), whereas `AgencyUnfoldingLayer` is **strictly a single-tower bounded local readout interface with `Becoming.Kernel.Diagonal.Unfolds` — NOT a Layer-4 apex housing `神`**. Layer-free ambient unfolding **`神`** (`AmbientUnfolding`) and cross-locus plural harmony (`元 · 灵`) are formalized in `PluralHarmonicNexus.lean` (§3.1):

| Single-Tower Stratum | Embodied Pair / Interface | Lean Layer Type | Downward Projection & Constructive Separation Theorem |
|---|---|---|---|
| **Stratum 1 (Base)** | **`物 ↔ 子`** *(Carrier / Member-Part)* | `CarrierLayer` | Ground carrier instantiation (`toCarrier` from `DissipativeLayer`). |
| **Stratum 2 (Flux)** | **`动 ↔ 生`** *(Relational Transition / Generative Openness)* | `DissipativeLayer` | Adds `DiscreteDissipative` storage–flux coupling. **`carrier_not_determines_dissipative`** proves one `CarrierLayer` supports distinct dissipative regimes. |
| **Stratum 3 (Seat–Context)** | **`位 ↔ 命`** *(Invariant Structural Seat / Contingent Context)* | `InvarianceLayer` | Adds relational equivalence/quotient context (`Rel`). **`dissipative_not_determines_invariance`** proves identical dissipative dynamics admit distinct quotient invariances. |
| **Single-Tower Agency Interface (not a `神` apex)** | **Bounded Local Policy × Open Diagonal Seam** | `AgencyUnfoldingLayer` | Pairs one locus's local quotient policy `Q → U` with open `Becoming.Kernel.Diagonal.Unfolds`. **`invariance_not_determines_agency`** proves invariance leaves agency open; **`disembodied_agency_bypasses_mutual_renewal`** confirms agency without mutual ecological renewal; no single locus's tower encloses ambient `神`. |
| **Single-Tower Interface** | Embodied Stack (`理 ⊢`) | `BipolarTower` | Strictly separated from `ExternalStance` (`towardOpenness \| againstOpenness`) by **`tower_leaves_external_stance_open`** (`ParamIndep.cannot_entail`). |

### 3.1 Plural Harmonic Nexus (`PluralHarmonicNexus.lean`, namespace `BipolarOpenTower.PluralNexus`, Row `PHN1`)

To situate embodied towers inside plural coexistence and layer-free ambient unfolding, `BipolarOpenTower.PluralNexus` (`0`-axiom `Init`-only, `20` theorems / `20` defs / `5` types, constructively witnessed by `canonicalPluralHarmonicNexus`) establishes four pillars:

1. **Ambient Unfolding (`神` / `AmbientUnfolding`) Transcends Every Locus:** `ambient_unfolding_transcends_every_locus` and `no_monistic_apex_exhausts_unfolding` prove that over indexed embodied loci `PluralLoci I` (each carrying its own `InvarianceLayer` = `物↔子 · 动↔生 · 位↔命`), ambient `神` occupies no single stratum and no monistic apex ever exhausts it.
2. **Irreducible Plurality (`元`) vs. Monistic Collapse (`同`):** `monistic_collapse_creates_fiber_split` (via `InvarianceLayer.exactReadout_iff_rel_respects`) and `monistic_collapse_breaks_plural_viability` prove collapsing distinct irreducible `元`s into one quotient creates `FiberSplit` blindness and breaks admissibility/viability on at least one locus while plural non-collapsed policies preserve all loci.
3. **Bounded Relational Responsiveness (`灵`) & Three-Way Separation (`乱` vs. `同` vs. `和`):** Over a shared `RegenerativeSubstrate` (`PluralSubstrateState`), `solipsistic_agency_drains_shared_substrate` (solipsistic drain `乱`), `uniform_consensus_without_residual_drains` (collusive consensus without external residual `同`), and `plural_responsive_coupling_preserves_open_viability` (finite-`元` responsiveness preserving `Modal.Gfp` `OpenViable` across all loci) yield **`plural_harmony_three_way_separation`** (`和实生物，同则不继`).
4. **Plural External Orientations (`PluralStances : I → ExternalStance`) across `独 ⊭`:** `plural_nexus_leaves_each_stance_open` proves via `ParamIndep.cannot_entail` that plural harmonic dynamics leave every locus's `ExternalStance` open, while `harmonic_coexistence_refutes_one_way_drain` proves conditional coexistence refutes one-way drain.

---

## 4. Embedding May's `V4 / R0–R8` as the Lossless + Beck–Chevalley Group Slice (`GroupSliceDegeneration.lean`)

Why did May 2026's `R0–R8` / `Cell256` (`V4` Klein four-group `{id, cuo, zong, cuoZong}`) admit clean bijective group inversions, whereas real open systems collapse asymmetrically?

`BipolarOpenTower.GroupSlice` joins `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` with `Becoming.OplaxHistory` (`Bij`, `SpanFunctor`, `IsBijective`, `chi`, `chi_bijective_iff_bc_all`) and proves the **exact biconditional characterization `group_slice_degeneration_iff`**:

- **Positive Side (`LosslessGroupSlice` & `v4_klein_group_slice_witness`):** A dissipative component under a `SpanFunctor` closes under invertible macro-history bijections (`Bij` closed under `refl` / `trans` / `symm`) **if and only if** transitions are bijective, storage is lossless (`outRate = inRate` / `storage x' = storage x`), and the span comparison `chi` is bijective (Beck–Chevalley holds). `v4_klein_group_slice_witness` constructs the finite `V4 := Bool × Bool` bitwise XOR witness realizing `LosslessGroupSlice` with zero axioms.
- **Two Sharp Breaking Boundaries:**
  1. **`unit_dissipation_breaks_group_inverse`:** A `1`-unit irreversible storage drop destroys forward injectivity (two distinct storage states map to the same post-state), eliminating the group inverse (`collapse_step = 10` in the Python trial).
  2. **`bc_failure_breaks_macro_group_slice`:** Even if micro-transitions are lossless, a non-bijective `chi` (Beck–Chevalley failure across coarse-graining) breaks macro-level group bijectivity.

---

## 5. Approximate Seat Invariance via `Kernel.Enriched.VSimulation` (`ApproximateSeatInvariance.lean`)

Real substrates rarely preserve an exact quotient seat `«位核»`. `BipolarOpenTower.ApproxSeat` activates `Becoming.Kernel.Enriched.VSimulation` over `OrderedScale V` via `ApproxSeatSim`:

1. **Exact Bisimulation Limit (`approxSeat_zero_recovers_exact_bisim`):** When `near s q M.zero ↔ EqRel s q` and `gain M.zero = M.zero`, zero-excursion forward/backward `VSimulation` recovers exact step simulation compatible with `Becoming.Grammar.«位核»`.
2. **Absorbing Seat-Tube Preservation (`approxSeat_absorbing_preserves_gfp`):** Whenever `gain r ≤ radius` for all `r ≤ radius`, any `Modal.Gfp` viability invariant on abstract model `R` lifts directly to concrete process `P` via `VSimulation.absorbing_radius_transfer` (staying inside `radius = 4` across all `T = 40` steps in the boundary trial).
3. **Supercritical Drift Escape (`supercritical_drift_escapes_seat_tube`):** An explicit `Nat` witness (`gain r := 2 * r + 1` or `r + 1`) proves supercritical gain escapes any finite `radius` in finitely many steps (`escape_step = 2` for `r₀ = 1, radius = 4`).

---

## 6. The Four-Wall Unified Cone (`FourWallUnifiedCone.lean`) & Boundary Trial (`用 ▷`)

`BipolarOpenTower.FourWall` packages the four operational drains into `FourWallEnvelope` over `Nat`:
1. **Wall 1 — Coarse-quotient worst draw:** `coarseDraw` (`Kernel.Modal` / fiber split)
2. **Wall 2 — Fine-interface upkeep draw:** `ifaceDraw` (partition & sensing upkeep)
3. **Wall 3 — Cadence / turnaround lag draw:** `lagSteps * lagRate`, linked via `lag_window_fits_cutAt` to `Becoming.CutAt` (`DeadlineCore`)
4. **Wall 4 — Pooled net external draw:** `pooledDeficit`, linked to `Becoming.Kernel.DissipativeOpen.Network.pooled_le`

The mother theorem **`unified_four_wall_headroom_iff`** proves that:
$$\text{floor} + \text{coarseDraw} + \text{ifaceDraw} + \text{lagSteps}\cdot\text{lagRate} + \text{pooledDeficit} \le \text{reserve}$$
holds **if and only if** remaining reserve after all four draws stays `≥ floor` — and **`unified_four_wall_certifies_gfp`** lifts stationary step-headroom preservation to `Modal.Closed` and eternal `Modal.Gfp`.

Four surgical Lean witnesses (`breach_coarse_wall_only`, `breach_interface_wall_only`, `breach_lag_wall_only`, `breach_pooled_wall_only`) and all `7` regimes of [`BOT1-BIPOLAR-OPEN-TOWER-TRIAL-v1`](../../../experiments/bipolar-open-tower-trial/RESULTS.json) confirm that **satisfying any 3 walls individually (and even jointly) never prevents immediate floor breach when the 4th wall exceeds headroom or `CutAt`**.

For full trial telemetry and reproduction commands, see [`experiments/bipolar-open-tower-trial/README.md`](../../../experiments/bipolar-open-tower-trial/README.md) and [`TESTS.md`](../../../TESTS.md).

> **Cross-Package Closure (`NX5`, `理 ⊢` + `用 ▷`):** [`StructuralRecurrence.FullPictureBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean) formally embeds the `NX2` two-wall cone into `FourWallEnvelope` (`bipolarCone_iff_fourWall_zeroLag_zeroPooled`: exact `lagSteps = 0 ∧ pooledDeficit = 0` slice) and connects `CutAt` turnaround lag to all-carrier `DiverseReinstantiation` (`fourWall_cutAt_turnaround_controls_bipolarCone_recurrence`), while [`tools/daoli.py`](../../../tools/daoli.py) `nexus check / audit-real / monitor / intervene` executes exact-rational four-wall audits and streaming closed-loop interventions online.
