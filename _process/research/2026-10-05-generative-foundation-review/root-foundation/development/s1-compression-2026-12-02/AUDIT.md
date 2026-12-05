# S1-D Rule-9 Compression & Kernel Joins Audit (2026-12-02)

Worktree: `/Users/ren/theories/.claude/worktrees/s1d-rule9-joins` (`antigravity/s1d-rule9-joins-20261202`)
Verification substrate: Lean 4 `Init`-only, `0` axioms (`Becoming` full build: `602` modules, `unclean: []`, `0` axiom dependencies across all `14` audited modules).

---

## (a) Rule-9 Folds & Cross-Region Kernel Joins Performed

### 1. Unified `0`-Axiom Finite-Prefix Firewall 1 Law (`Becoming.FinitePrefixFirewall`)

Created `Becoming/FinitePrefixFirewall.lean` (`6` theorems, `0` axioms, importing only `Becoming.Kernel.Modal`, sitting cleanly below `Parting`, `Learning`, `PremiseRecognition`, and `LabelledRoles` with zero import cycles). Registration of `Becoming.FinitePrefixFirewall` in `check_becoming.py` `CORE`, `Becoming.lean`, and `regions.json` is deferred to the integration train (`S1-TRAIN`).

Routed finite-prefix, partial-readout, and beyond-data theorems across `knowing` and `root` through `Becoming.Kernel.Modal`:

| Region (`regions.json`) | File & Line | Declaration | Proof-Term Target (`FinitePrefixFirewall` → `Kernel.Modal`) |
|---|---|---|---|
| Pending `S1-TRAIN` | `Becoming/FinitePrefixFirewall.lean:44–103` | `agree_refutes_exact_classifier`, `prefix_factored_closed`, `sound_prefix_monitor_passes_bad`, `prefix_split_not_both_right`, `through_closed`, `unselected_beyond_agree` | `Kernel.Modal.agree_refutes_closed_cert`, `Kernel.Modal.Closed`, `Kernel.Modal.merged_reads_alike` |
| `knowing` | `Becoming/PremiseRecognition.lean:1376` | `PremiseRecognition.no_green_light_from_agreement` (called by `passing_finite_monitors_never_entails_eternal_premise` at `:1409`) | `FinitePrefixFirewall.sound_prefix_monitor_passes_bad` → `prefix_factored_closed` → `Kernel.Modal.Closed` |
| `knowing` | `Becoming/Parting.lean:159` | `Parting.not_right_on_both` (used by `Parting.free_open`) | `FinitePrefixFirewall.prefix_split_not_both_right` → `Kernel.Modal.merged_reads_alike` |
| `knowing` | `Becoming/Learning.lean:964` | `Learning.Training.unselected_beyond_data` | `FinitePrefixFirewall.unselected_beyond_agree` → `through_closed` → `Kernel.Modal.Closed` |
| `knowing` | `Becoming/Learning.lean:1019` | `Learning.selects_not_right_of_parted` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |
| `root` | `Becoming/LabelledRoles.lean:163` | `Renewable.finite_reading_withholds_renewal` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |
| `root` | `Becoming/LabelledRoles.lean:179` | `Renewable.no_exact_finite_reading` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |

---

### 2. `Becoming.Kernel.DissipativeOpen.Network.pooled_le` Core Caller (`Becoming.Flow`)

Routed multi-site family balance in `Becoming/Flow.lean` (`map`) through `Kernel.DissipativeOpen.Network.pooled_le` (`natEqScale`, `natEqScale_interchange`), eliminating duplicate induction between `BalancesOn.over` and `Balances.over` while preserving all original signatures with `0` axioms:

| Region (`regions.json`) | File & Line | Declaration | Proof-Term Target |
|---|---|---|---|
| `map` | `Becoming/Flow.lean:396` | `Flow.BalancesOn.over` | `Becoming.Kernel.DissipativeOpen.Network.pooled_le` (`natEqScale`) |
| `map` | `Becoming/Flow.lean:415` | `Flow.Balances.over` | `(balances.on cs t).over` (eliminates duplicate induction; inherited downstream across `Flow.Balances.over` callers) |

*Honesty note on `StockFlowCore.lean`:* `StockFlowBridge.list_clampedStep_imbalance_eq_sum_overdraw` (`Becoming/StockFlowCore.lean:131`) already has a 2-line proof `(total_congr ...).trans (total_add ...)` from `clampedStep_balance_discrepancy`. Wrapping it through `net.pooled_le` inflated 2 lines into 29 lines of `Network` plumbing without unifying any shared induction, so `StockFlowCore.lean` was kept in its original concise form.

---

### 3. Honest Assessment of `DeadlineCore` Cross-Region Status

- `Becoming/DeadlineCore.lean` (`NoReturnAt`, `NoReturnAt.recoverable_iff`, region `map`) remains a **regional law across `map` (`DeadlineCore`, `UnifiedDrawdown`, `TurningInTime`, `LevelAlone`) and `significance` (`ReadOffInTime`, `Soundness`)**.
- Candidate theorems in `ActiveInquiryLoop.lean` (`exploration_deadline_impossibility`), `EndogenousDetectionRace.lean` (`watch_thin_too_late`), `RecognitionRaceBridges.lean` (`xor_operational_deadline_separation`), and `SelectionHorizon.lean` (`DrawingCourse.first_crossing`) derive infeasibility/collapse directly from their own concrete step, probe, or drawdown transitions rather than sharing `NoReturnAt.recoverable_iff`'s inductive cutoff structure. Packing their direct collapse proofs into a carrier-general `TraceNoReturnAt` wrapper and bouncing them back through `.past_fails` added 20–105 lines of anti-compression boilerplate per file without simplifying any proof, so those wrappers and the unused `TraceNoReturnAt` / `TraceRecoverable` additions in `DeadlineCore.lean` were reverted cleanly.

---

### 4. `COMPLETION.md` Baseline Folds (Lines 114–129)

Among the `39` baseline central declarations listed as "Resting on no shared law" in `theories/becoming/results/completion/COMPLETION.md`:

- **3 declarations genuinely folded onto Kernel / Grammar shared laws (plus 1 companion theorem):**
  1. `Viability.kernel_and_iff` (`Becoming/JointKeeping.lean:64`, `map`): folded via `Viability.kernel_iff_gfp` and `Kernel.Modal.gfp_guardBoxOp_iff_within_closure` (reaches both `Kernel.Modal.Gfp` and the grammar anchor `«所闭»`).
  2. `Renewable.no_exact_finite_reading` (`Becoming/LabelledRoles.lean:179`, `root`; plus `Renewable.finite_reading_withholds_renewal` at `:163`): folded via `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert`.
  3. `Learning.Training.unselected_beyond_data` (`Becoming/Learning.lean:964`, `knowing`; paired with `Learning.selects_not_right_of_parted` at `:1019` → `agree_refutes_exact_classifier`): routes through `FinitePrefixFirewall.unselected_beyond_agree` → `FinitePrefixFirewall.through_closed` (`Kernel.Modal.Closed`), linking it to the formal Kernel (`Kernel.Modal.Closed`). Note that `COMPLETION.md`'s 5-anchor `measure_grammar.py` metric only counts the grammar anchor `«所闭»` (which `Viability.kernel_and_iff` reaches, whereas `Learning.Training.unselected_beyond_data` reaches `Kernel.Modal.Closed` directly).
- **3 declarations already anchored on grammar shared laws (outside the 5-row `COMPLETION.md` table anchors):**
  4. `Tolerance.answers_restores_iff` (`Becoming/Tolerance.lean:475`): proved from `answers_closed`, reaching `«承之迭»`.
  5. `WithinMoves.after_course` (`Becoming/Labelled.lean:960`): proved from `«迭内之接»`.
  6. `Withholding.withholding_spreads` (`Becoming/Withholding.lean:216`): proved via `waitsAll_closed`, reaching `«存承之迭»`.

---

## (b) Remaining `33` Unlinked Baseline Declarations (`COMPLETION.md` Lines 114–129)

In accordance with Rule 9 honesty (never force dummy wrappers onto irreducible primitives, definitional `Iff.rfl` equivalences, single-step projections, or domain-specific algebraic identities), the remaining `33` declarations in `COMPLETION.md` are genuinely irreducible at their stated level:

| Group | Declarations (true defining location) | Exact Mathematical Reason |
|---|---|---|
| **Definitional / trivial equivalences (`6`)** | `Ideals.verifiableBy_iff_interior` (`Becoming/Verification.lean:146`), `Limit.identifies_iff_tracks` (`Becoming/LimitVerification.lean:420`), `Web.renewingAt_iff_over_all` (`Becoming/Regions.lean:254`), `Web.transmits_at_iff` (`Becoming/Transmission.lean:169`), `Valuation.significant_iff_held` (`Becoming/Standpoints.lean:106`), `unrestricted_iff_livingSignificance` (`Becoming/Relevance.lean:137`) | Pure `Iff.rfl` or direct quantifier/conjunction unpacking (`def` equivalence with no step/flow/closure hypothesis). |
| **Sum-type / role structural embeddings (`3`)** | `Web.roles_supported` (`Becoming/Roles.lean:211`), `Web.roles_dependent` (`Becoming/Roles.lean:217`), `Web.roles_alive` (`Becoming/Roles.lean:277`) | Disjoint-sum `F ⊕ C` role constructor identities assigning formation and condition roles inside one `Web`. |
| **Single-step 1-hop `Neutral` / `transmit` projections (`2`)** | `Web.living_on_reaches` (`Becoming/Descent.lean:100`), `Flow.descent_reaches` (`Becoming/Descent.lean:137`) | Single-step `transmit` / `Neutral` projections rather than transitive multi-step `Reach`. |
| **Actor / counterfactual / existential counter-witness primitives (`6`)** | `Dependence.differenceOnlyTogether_iff` (`Becoming/Joint.lean:236`), `Dependence.Overdetermined.only_together` (`Becoming/Joint.lean:226`), `Run.not_fixes_of_untaken` (`Becoming/Experiment.lean:122`), `Web.significance_undetermined` (`Becoming/Significance.lean:419`), `carried_iff_rising` (`Becoming/LevelCoupling.lean:904`), `responses_le_missBound` (`Becoming/Remainder.lean:223`) | Primitive counterfactual/joint-difference definitions, `retarget` of untaken acts, explicit two-constant valuation witnesses (`significance_undetermined`), 1-step level-coupling carry vs rise, or direct arithmetic miss-bound sum. |
| **Evolution / Price-equation algebraic identities & inequalities (`12`)** | `Flow.selection_within` (`Becoming/Evolution.lean:242`), `Flow.transmitted_supported` (`Becoming/Evolution.lean:291`), `Flow.selected_le` (`Becoming/Evolution.lean:231`), `SelectionTerm.covariation` (`Becoming/SelectionTerm.lean:240`), `SelectionTerm.Flow.support_not_lower` (`Becoming/SelectionTerm.lean:648`), `SelectionTerm.Flow.support_moved_rises` (`Becoming/SelectionTerm.lean:660`), `Reproduction.Flow.number_within_take` (`Becoming/Reproduction.lean:529`), `SelectionLevels.levels_sized` (`Becoming/SelectionLevels.lean:299`), `SelectionLevels.rises_exact_iff_levels` (`Becoming/SelectionLevels.lean:628`), `GroupEnding.Flow.rises_iff_inactive` (`Becoming/GroupEnding.lean:302`), `GroupEnding.Flow.all_end` (`Becoming/GroupEnding.lean:398`), `Drift.falls_back` (`Becoming/Drift.lean:251`) | Single-step Price covariance / support-movement / offspring-number / multi-level decomposition algebraic identities, single-step inactive-group exhaustion, or Wright–Fisher-style expectation inequalities (`Drift.falls_back`) over `Nat`. |
| **Collective / Alignment algebraic & frontier witnesses (`4`)** | `SharedCodes.run_agrees_every_start_iff` (`Becoming/SharedCodes.lean:609`), `RelativePosition.rise_needs_fall` (`Becoming/RelativePosition.lean:167`), `Web.optimum_broken_iff` (`Becoming/Optimum.lean:731`), `ExchangeLaw.response_not_fixed_by_coupling` (`Becoming/PoolResponse.lean:226`) | Pointwise agreement across all starts (`SharedCodes`), zero-sum rank order arithmetic (`RelativePosition`), single-witness optimum break (`Optimum`), or explicit inhabited witness pair `ofClass` vs `zero` (`ExchangeLaw`). |

*(Count reconciliation: `3` newly folded + `3` already on grammar laws + `6 + 3 + 2 + 6 + 12 + 4 = 33` genuinely irreducible = `39` total listed in `COMPLETION.md` lines 114–129.)*

---

## (c) Flagship Spine vs. Historical Extended Ledger Classification

Observed counts in the worktree (`check_becoming.py`, `Becoming.lean`, `Becoming/` filesystem, `theories/becoming/topics/CANONICAL-MAP.md`, `theories/becoming/results/data/regions.json`, `theories/becoming/results/records/`):

1. **Closed `L0-kernel` (`16` modules in `check_becoming.py` `KERNEL`):**
   Pure `0`-axiom `Init`-only nucleus (`Becoming/Kernel/`'s `5` anchor files: `Modal`, `DissipativeOpen`, `Enriched`, `Diagonal`, `FiniteCounting`, plus `11` closed-kernel foundations including `Prelude`, `Frame`, `Grammar`, `GrammarLaws`, `Viability`, `World`, `RelSpan`, etc.), with zero upward imports.
2. **Flagship Spine (`28` Landed Modules per `CANONICAL-MAP.md §2`: `22` Core + `6` Periphery):**
   A **reading path**, not a separate import layer:
   - **Tier 0a (`6`):** `Frame`, `Grammar`, `GrammarLaws`, `Viability`, `World`, `RelSpan`
   - **Tier 0b:** `#20 UniversalKernel` (`5` files, Mathlib `L0-universal`)
   - **L1 Pillar A — Blindness & Drain (`3`):** `Selection`, `ClosedCapture`, `UnifiedDrawdown`
   - **L1 Pillar B — Turning & Recognition (`5`):** `PacedStock`, `AdaptiveLoops`, `PremiseRecognition`, `PerformativeRecognition`, `EndogenousDetectionRace`
   - **L1 Pillar C — Composition & Spine (`7`):** `OpenComposition`, `OpenEndedComposition`, `HandoffOptionEntry`, `OplaxHistory`, `DoubleKernel`, `SeamLoop`, `MasterSpine`
   - **L1 Pillar D — Ethics Firewall (`1` + `2` bridges):** `Significance` (+ `EvaluativeIndependence`, `EvaluativeBridge`)
   - **L2 Classical Stochastic (`3`):** `ObservationalFidelity`, `SurvivalDistinguishability`, `QuantitativeTransfer`
   - **L3 Operator Algebra (`1`, `8` files):** `#19 QuantumOperatorLayer`
   - **Constructive Core:** `#21 GenerativeViability`, `#22 ScaleIrreducibility`, `#23 OpenOntology`, `#26 OpenConcern`, plus `OperationalSpace` & `ConstructiveSynthesis`.
3. **Core & Extended Ledger (`579` `CORE` modules in `check_becoming.py`, alongside `16` `KERNEL`, `12` `INSTANCES`, and `7` `APPLICATIONS`; filesystem contains `594` top-level `Becoming/*.lean` + `5` `Becoming/Kernel/*.lean` = `599` `.lean` files total, `597` root imports in `Becoming.lean`, `654` tagged entries in `regions.json`, `1,516` files in `theories/becoming/results/records/`):**
   Outside the `16`-module `KERNEL` and `28`-module Flagship Spine reading path, the remainder of the `579` `CORE` modules (plus instances/applications/periphery) comprises:
   - Supporting lemmas inside the Flagship Spine's import closure (`~half` of the `Becoming.*` modules);
   - Named companion/bridge modules beside the pillars (e.g., `EvaluativeIndependence`, `EvaluativeBridge`, `EndogenousHeadroomDP`, `PulseSiteCapDiscovery`, `AffectedPartyVerification`, `DynamicSiteCapDiscovery`, `DownstreamConcernAndMediatedReturn`, `SeamLoopSwitchoverBridge`, `PolyComposition`, `CausalConeDownstream`, `ExtensionOverExchange`);
   - Historical record-bound modules across the `8` regions in `regions.json` (`knowing`: `187`, `map`: `144`, `root`: `88`, `significance`: `82`, `collective`: `56`, `life`: `52`, `method`: `33`, `classical`: `12`), plus `12` `INSTANCES` + `7` `APPLICATIONS` in `check_becoming.py` (`Becoming.FallibleInquiry` legacy leaf) and periphery packages.
   - **Rule-9 policy:** Compress shared proof structure *below* the spine (`FinitePrefixFirewall`, `Kernel.DissipativeOpen.Network.pooled_le`, `Kernel.Modal.Gfp`) without forcing artificial wrappers or rewriting historical record-bound Extended Ledger modules.

---

## Verification Output (`scratch_build.py`)

Command run inside `experiments/integrated-correction/general-framework/generative-basis/lean/becoming`:
```
python3 -B scratch_build.py . Becoming Becoming.FinitePrefixFirewall Becoming.Flow Becoming.JointKeeping Becoming.Learning Becoming.Parting Becoming.LabelledRoles Becoming.PremiseRecognition Becoming.DeadlineCore Becoming.StockFlowCore Becoming.ActiveInquiryLoop Becoming.EndogenousDetectionRace Becoming.RecognitionRaceBridges Becoming.SelectionHorizon
```

- **Exit code:** `0`
- **Modules checked:** `602` (`unclean: []`)
- **Axiom & Signature audits (`with_axioms: {}` — `0` axioms everywhere):**
  - `Becoming`: `0` theorems / `0` declarations / `with_axioms: {}`
  - `Becoming.FinitePrefixFirewall`: `6` / `6` / `with_axioms: {}`
  - `Becoming.Flow`: `107` / `145` / `with_axioms: {}`
  - `Becoming.JointKeeping`: `22` / `39` / `with_axioms: {}`
  - `Becoming.Learning`: `80` / `114` / `with_axioms: {}`
  - `Becoming.Parting`: `43` / `63` / `with_axioms: {}`
  - `Becoming.LabelledRoles`: `11` / `12` / `with_axioms: {}`
  - `Becoming.PremiseRecognition`: `75` / `111` / `with_axioms: {}`
  - `Becoming.DeadlineCore`: `15` / `21` / `with_axioms: {}`
  - `Becoming.StockFlowCore`: `18` / `26` / `with_axioms: {}`
  - `Becoming.ActiveInquiryLoop`: `60` / `139` / `with_axioms: {}`
  - `Becoming.EndogenousDetectionRace`: `153` / `232` / `with_axioms: {}`
  - `Becoming.RecognitionRaceBridges`: `8` / `25` / `with_axioms: {}`
  - `Becoming.SelectionHorizon`: `62` / `85` / `with_axioms: {}`
- **Lean hygiene check on added/edited `.lean` lines:** `0` disallowed tokens added, `0` `MARKET_WORDS` in new declaration names, `0` broken signatures.
