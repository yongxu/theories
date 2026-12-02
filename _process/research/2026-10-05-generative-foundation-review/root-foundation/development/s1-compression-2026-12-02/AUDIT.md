# S1-D Rule-9 Compression & Kernel Joins Audit (2026-12-02)

Worktree: `/Users/ren/theories/.claude/worktrees/s1d-rule9-joins` (`antigravity/s1d-rule9-joins-20261202`)
Verification substrate: Lean 4 `Init`-only, `0` axioms (`Becoming` full build: `602` modules, `unclean: []`, `0` axiom dependencies across all `14` audited modules).

---

## (a) Rule-9 Folds & Cross-Region Kernel Joins Performed

### 1. Cross-region Deadline Cut (`Becoming.DeadlineCore`) — spans 4 regions by proof term

Preserved `NoReturnAt` and `NoReturnAt.recoverable_iff` unchanged. Added carrier-general `TraceRecoverable`, `TraceNoReturnAt`, `TraceRecoverable.earlier`, `TraceNoReturnAt.recoverable_iff`, `traceNoReturnAt_of_past`, `TraceNoReturnAt.past_fails`, and `TraceNoReturnAt.too_late_of_alike` in `Becoming/DeadlineCore.lean` (`map`), and routed deadline-impossibility theorems across `knowing` and `life` through `TraceNoReturnAt.past_fails` by proof term (joining existing `map` and `significance` callers such as `UnifiedDrawdown`, `TurningInTime`, `ReadInTime`, and `Soundness`):

| Region (`regions.json`) | File & Line | Declaration | Kernel / Shared Law Target (by proof term) |
|---|---|---|---|
| `map` | `Becoming/DeadlineCore.lean:194–245` | `TraceRecoverable`, `TraceNoReturnAt`, `TraceNoReturnAt.recoverable_iff`, `TraceNoReturnAt.past_fails`, `TraceNoReturnAt.too_late_of_alike` | Carrier-general deadline cut (`Nat → S`) generalizing `NoReturnAt` |
| `knowing` | `Becoming/ActiveInquiryLoop.lean:981` (`call@1064`) | `ActiveInquiryLoop.exploration_deadline_impossibility` | `DeadlineCore.TraceNoReturnAt` / `TraceNoReturnAt.past_fails` |
| `knowing` | `Becoming/EndogenousDetectionRace.lean:3680` (`call@3781`) | `EndogenousDetectionRace.watch_thin_too_late` | `DeadlineCore.TraceNoReturnAt` / `TraceNoReturnAt.past_fails` |
| `knowing` | `Becoming/RecognitionRaceBridges.lean:456` (`call@498`) | `RecognitionRaceBridges.xor_operational_deadline_separation` | `DeadlineCore.TraceNoReturnAt` / `TraceNoReturnAt.past_fails` |
| `life` | `Becoming/SelectionHorizon.lean:1253` (`call@1278`) | `SelectionHorizon.DrawingCourse.first_crossing` | `DeadlineCore.TraceNoReturnAt` / `TraceNoReturnAt.past_fails` |

*Note:* Together with `Becoming.Soundness` (`significance`) and `DeadlineCore` / `UnifiedDrawdown` / `TurningInTime` (`map`), the deadline cut now spans **`map`, `significance`, `knowing`, and `life`** (4 distinct regions) by proof term.

---

### 2. Cross-region `Becoming.Kernel.DissipativeOpen.Network.pooled_le` Core Callers

Routed multi-site balance / conservation theorems in the `Becoming` core through `Kernel.DissipativeOpen.Network.pooled_le` (`natEqScale`, `natEqScale_interchange`), preserving all original signatures with `0` axioms:

| Region (`regions.json`) | File & Line | Declaration | Proof-Term Target |
|---|---|---|---|
| `map` | `Becoming/Flow.lean:396` | `Flow.BalancesOn.over` | `Becoming.Kernel.DissipativeOpen.Network.pooled_le` (`natEqScale`) |
| `map` | `Becoming/Flow.lean:415` | `Flow.Balances.over` | `(balances.on cs t).over` (eliminating duplicate induction) |
| `map` | `Becoming/StockFlowCore.lean:131` | `StockFlowBridge.list_clampedStep_imbalance_eq_sum_overdraw` | `Becoming.Kernel.DissipativeOpen.Network.pooled_le` (`natEqScale`) |

---

### 3. Unified `0`-Axiom Finite-Prefix Firewall 1 Law (`Becoming.FinitePrefixFirewall`)

Created `Becoming/FinitePrefixFirewall.lean` (`9` theorems, `0` axioms, importing only `Becoming.Kernel.Modal`, `Becoming.Frame`, and `Becoming.CoreHelpers`, sitting cleanly below `Parting`, `Learning`, `PremiseRecognition`, and `LabelledRoles` with zero import cycles). Routed finite-prefix, partial-readout, and beyond-data theorems across `knowing` and `root` through `Becoming.Kernel.Modal`:

| Region (`regions.json`) | File & Line | Declaration | Proof-Term Target (`FinitePrefixFirewall` → `Kernel.Modal`) |
|---|---|---|---|
| — (new Rule-9 layer) | `Becoming/FinitePrefixFirewall.lean:49–148` | `agree_refutes_exact_classifier`, `finite_prefix_refutes_closed_cert`, `prefix_factored_closed`, `prefix_classifier_refuted`, `sound_prefix_monitor_passes_bad`, `prefix_split_not_both_right`, `through_closed`, `unselected_beyond_agree`, `prefix_param_not_entails` | `Kernel.Modal.agree_refutes_closed_cert`, `Kernel.Modal.Closed`, `Kernel.Modal.ParamIndep.not_entails` |
| `knowing` | `Becoming/PremiseRecognition.lean:1407` | `PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise` | `FinitePrefixFirewall.sound_prefix_monitor_passes_bad` → `agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |
| `knowing` | `Becoming/Parting.lean:160` | `Parting.not_right_on_both` (used by `Parting.free_open`) | `FinitePrefixFirewall.prefix_split_not_both_right` |
| `knowing` | `Becoming/Learning.lean:964` | `Learning.Training.unselected_beyond_data` | `FinitePrefixFirewall.unselected_beyond_agree` → `Kernel.Modal.Closed` |
| `knowing` | `Becoming/Learning.lean:1019` | `Learning.selects_not_right_of_parted` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |
| `root` | `Becoming/LabelledRoles.lean:163` | `Renewable.finite_reading_withholds_renewal` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |
| `root` | `Becoming/LabelledRoles.lean:179` | `Renewable.no_exact_finite_reading` | `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert` |

---

### 4. `COMPLETION.md` Baseline Folds (Lines 114–129)

Among the `39` baseline central declarations listed as "Resting on no shared law" in `theories/becoming/results/completion/COMPLETION.md`:

- **3 declarations genuinely folded onto Kernel / Grammar shared laws (plus 1 companion theorem):**
  1. `Viability.kernel_and_iff` (`Becoming/JointKeeping.lean:64`, `map`): folded via `Viability.kernel_iff_gfp` and `Kernel.Modal.gfp_guardBoxOp_iff_within_closure` (reaches `Kernel.Modal.Gfp` and `«所闭»`).
  2. `Renewable.no_exact_finite_reading` (`Becoming/LabelledRoles.lean:179`, `root`; plus `Renewable.finite_reading_withholds_renewal` at `:163`): folded via `FinitePrefixFirewall.agree_refutes_exact_classifier` → `Kernel.Modal.agree_refutes_closed_cert`.
  3. `Learning.Training.unselected_beyond_data` (`Becoming/Learning.lean:964`, `knowing`): folded via `FinitePrefixFirewall.unselected_beyond_agree` → `Kernel.Modal.Closed` (paired with `Learning.selects_not_right_of_parted` at `:1019` → `agree_refutes_exact_classifier`).
- **3 declarations already anchored on grammar shared laws (outside the 5-row `COMPLETION.md` table anchors):**
  4. `Tolerance.answers_restores_iff` (`Becoming/Tolerance.lean:475`): proved from `answers_closed`, reaching `«承之迭»`.
  5. `WithinMoves.after_course` (`Becoming/Labelled.lean:960`): proved from `«迭内之接»`.
  6. `Withholding.withholding_spreads` (`Becoming/Withholding.lean:216`): proved via `waitsAll_closed`, reaching `«存承之迭»`.

---

## (b) Remaining `33` Unlinked Baseline Declarations (`COMPLETION.md` Lines 114–129)

In accordance with Rule 9 honesty (never force dummy wrappers onto irreducible primitives, definitional `Iff.rfl` equivalences, single-step projections, or domain-specific algebraic identities), the remaining `33` declarations in `COMPLETION.md` are genuinely irreducible at their stated level:

| Group | Declarations (with location) | Exact Mathematical Reason |
|---|---|---|
| **Definitional / trivial equivalences (`6`)** | `Ideals.verifiableBy_iff_interior` (`Becoming/Verification.lean:146`), `Limit.identifies_iff_tracks` (`Becoming/LimitVerification.lean:420`), `Web.renewingAt_iff_over_all` (`Becoming/Regions.lean:254`), `Web.transmits_at_iff` (`Becoming/Transmission.lean:169`), `Valuation.significant_iff_held` (`Becoming/Standpoints.lean:106`), `unrestricted_iff_livingSignificance` (`Becoming/Relevance.lean:137`) | Pure `Iff.rfl` or direct quantifier/conjunction unpacking (`def` equivalence with no step/flow/closure hypothesis). |
| **Sum-type / role structural embeddings (`3`)** | `Web.roles_supported` (`Becoming/Roles.lean:211`), `Web.roles_dependent` (`Becoming/Roles.lean:217`, `Becoming/OverExchange.lean:587`), `Web.roles_alive` (`Becoming/Roles.lean:277`) | Disjoint-sum `F ⊕ C` role constructor identities assigning formation and condition roles inside one `Web`. |
| **Single-step 1-hop `Neutral` / `transmit` projections (`2`)** | `Web.living_on_reaches` (`Becoming/Descent.lean:100`), `Flow.descent_reaches` (`Becoming/Descent.lean:137`, `Becoming/GrammarScope.lean:371`) | Single-step `transmit` / `Neutral` projections rather than transitive multi-step `Reach`. |
| **Actor / counterfactual / existential counter-witness primitives (`6`)** | `Dependence.differenceOnlyTogether_iff` (`Becoming/Joint.lean:236`), `Dependence.Overdetermined.only_together` (`Becoming/Joint.lean:226`), `Run.not_fixes_of_untaken` (`Becoming/Experiment.lean:122`), `Web.significance_undetermined` (`Becoming/Significance.lean:419`), `carried_iff_rising` (`Becoming/LevelCoupling.lean:904`), `responses_le_missBound` (`Becoming/Remainder.lean:223`) | Primitive counterfactual/joint-difference definitions, `retarget` of untaken acts, explicit two-constant valuation witnesses (`significance_undetermined`), 1-step level-coupling carry vs rise, or direct arithmetic miss-bound sum. |
| **Evolution / Price-equation algebraic identities & inequalities (`12`)** | `Flow.selection_within` (`Becoming/Evolution.lean:242`), `Flow.transmitted_supported` (`Becoming/Evolution.lean:291`), `Flow.selected_le` (`Becoming/Evolution.lean:231`), `SelectionTerm.covariation` (`Becoming/SelectionTerm.lean:240`), `SelectionTerm.Flow.support_not_lower` (`Becoming/SelectionTerm.lean:648`), `SelectionTerm.Flow.support_moved_rises` (`Becoming/SelectionTerm.lean:660`), `Reproduction.Flow.number_within_take` (`Becoming/Reproduction.lean:529`), `SelectionLevels.levels_sized` (`Becoming/SelectionLevels.lean:299`), `SelectionLevels.rises_exact_iff_levels` (`Becoming/SelectionLevels.lean:628`), `GroupEnding.Flow.rises_iff_inactive` (`Becoming/GroupEnding.lean:302`), `GroupEnding.Flow.all_end` (`Becoming/GroupEnding.lean:398`, `Becoming/Continuation.lean:802,937`), `Drift.falls_back` (`Becoming/Drift.lean:251,1520`, `Becoming/LeastLoss.lean:435`) | Single-step Price covariance / support-movement / offspring-number / multi-level decomposition algebraic identities, single-step inactive-group exhaustion, or Wright–Fisher-style expectation inequalities (`Drift.falls_back`) over `Nat`. |
| **Collective / Alignment algebraic & frontier witnesses (`4`)** | `SharedCodes.run_agrees_every_start_iff` (`Becoming/SharedCodes.lean:609`), `RelativePosition.rise_needs_fall` (`Becoming/RelativePosition.lean:167`), `Web.optimum_broken_iff` (`Becoming/Optimum.lean:731`), `ExchangeLaw.response_not_fixed_by_coupling` (`Becoming/PoolResponse.lean:226`) | `SharedCodes.run_agrees_every_start_iff` is pointwise agreement across all starts; `RelativePosition.rise_needs_fall` is zero-sum rank order arithmetic; `Web.optimum_broken_iff` characterizes an optimum breaking at a single witness step; `ExchangeLaw.response_not_fixed_by_coupling` constructs an explicit inhabited witness pair (`ofClass` vs `zero`) with identical coupling behavior. |

*(Count reconciliation: `3` newly folded + `3` already on grammar laws + `6 + 3 + 2 + 6 + 12 + 4 = 33` genuinely irreducible = `39` total listed in `COMPLETION.md` lines 114–129.)*

---

## (c) Flagship Spine vs. Historical Extended Ledger Classification

Observed counts in the worktree (`check_becoming.py`, `Becoming.lean`, `theories/becoming/CANONICAL-MAP.md`, `theories/becoming/results/data/regions.json`, `theories/becoming/results/records/`):

1. **Closed `L0-kernel` (`16` modules in `check_becoming.py` `KERNEL`):**
   Pure `0`-axiom `Init`-only nucleus (`Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}` plus its `11` closed-kernel foundations including `Prelude`, `Frame`, `Grammar`, `GrammarLaws`, `Viability`, `World`, `RelSpan`, etc.), with zero upward imports.
2. **Flagship Spine (`28` Landed Modules per `CANONICAL-MAP.md §2`: `22` Core + `6` Periphery):**
   - A **reading path**, not a separate import layer:
     - **Tier 0a (`6`):** `Frame`, `Grammar`, `GrammarLaws`, `Viability`, `World`, `RelSpan`
     - **Tier 0b:** `#20 UniversalKernel` (`5` files, Mathlib `L0-universal`)
     - **L1 Pillar A — Blindness & Drain (`3`):** `Selection`, `ClosedCapture`, `UnifiedDrawdown`
     - **L1 Pillar B — Turning & Recognition (`5`):** `PacedStock`, `AdaptiveLoops`, `PremiseRecognition`, `PerformativeRecognition`, `EndogenousDetectionRace`
     - **L1 Pillar C — Composition & Spine (`7`):** `OpenComposition`, `OpenEndedComposition`, `HandoffOptionEntry`, `OplaxHistory`, `DoubleKernel`, `SeamLoop`, `MasterSpine`
     - **L1 Pillar D — Ethics Firewall (`1` + `2` bridges):** `Significance` (+ `EvaluativeIndependence`, `EvaluativeBridge`)
     - **L2 Classical Stochastic (`3`):** `ObservationalFidelity`, `SurvivalDistinguishability`, `QuantitativeTransfer`
     - **L3 Operator Algebra (`1`, `8` files):** `#19 QuantumOperatorLayer`
     - **Constructive Core:** `#21 GenerativeViability`, `#22 ScaleIrreducibility`, `#23 OpenOntology`, `#26 OpenConcern`, plus `OperationalSpace` & `ConstructiveSynthesis`.
3. **Extended Ledger (`579` `CORE` modules in `check_becoming.py`, `599` total `Becoming/*.lean` files, `597` root imports in `Becoming.lean`, `654` tagged entries in `regions.json`, `1,516` files in `theories/becoming/results/records/`):**
   Consists of:
   - Supporting lemmas inside the Flagship Spine's import closure (`~half` of the `Becoming.*` modules);
   - Named companion/bridge modules beside the pillars (e.g., `EvaluativeIndependence`, `EvaluativeBridge`, `EndogenousHeadroomDP`, `PulseSiteCapDiscovery`, `AffectedPartyVerification`, `DynamicSiteCapDiscovery`, `DownstreamConcernAndMediatedReturn`, `SeamLoopSwitchoverBridge`, `PolyComposition`, `CausalConeDownstream`, `ExtensionOverExchange`);
   - Historical record-bound modules across the `8` regions in `regions.json` (`knowing`: `187`, `map`: `144`, `root`: `88`, `significance`: `82`, `collective`: `56`, `life`: `52`, `method`: `33`, `classical`: `12`), plus `12` `INSTANCES` + `7` `APPLICATIONS` in `check_becoming.py` (`Becoming.FallibleInquiry` legacy leaf) and periphery packages.
   - **Rule-9 policy:** Compress shared proof structure *below* the spine (`DeadlineCore`, `FinitePrefixFirewall`, `Kernel.DissipativeOpen.Network.pooled_le`, `Kernel.Modal.Gfp`) without rewriting the ~400 historical record-bound Extended Ledger modules or breaking any downstream public signature.

---

## Verification Output (`scratch_build.py`)

Command run inside `experiments/integrated-correction/general-framework/generative-basis/lean/becoming`:
```
python3 -B scratch_build.py . Becoming Becoming.FinitePrefixFirewall Becoming.DeadlineCore Becoming.Flow Becoming.StockFlowCore Becoming.JointKeeping Becoming.Learning Becoming.Parting Becoming.LabelledRoles Becoming.PremiseRecognition Becoming.SelectionHorizon Becoming.RecognitionRaceBridges Becoming.EndogenousDetectionRace Becoming.ActiveInquiryLoop
```

- **Exit code:** `0`
- **Modules checked:** `602` (`unclean: []`)
- **Axiom & Signature audits (`with_axioms: {}` — `0` axioms everywhere):**
  - `Becoming`: `0` theorems / `0` declarations / `with_axioms: {}`
  - `Becoming.FinitePrefixFirewall`: `9` / `9` / `with_axioms: {}`
  - `Becoming.DeadlineCore`: `20` / `28` / `with_axioms: {}`
  - `Becoming.Flow`: `107` / `145` / `with_axioms: {}`
  - `Becoming.StockFlowCore`: `18` / `26` / `with_axioms: {}`
  - `Becoming.JointKeeping`: `22` / `39` / `with_axioms: {}`
  - `Becoming.Learning`: `80` / `114` / `with_axioms: {}`
  - `Becoming.Parting`: `43` / `63` / `with_axioms: {}`
  - `Becoming.LabelledRoles`: `11` / `12` / `with_axioms: {}`
  - `Becoming.PremiseRecognition`: `75` / `111` / `with_axioms: {}`
  - `Becoming.SelectionHorizon`: `62` / `85` / `with_axioms: {}`
  - `Becoming.RecognitionRaceBridges`: `8` / `25` / `with_axioms: {}`
  - `Becoming.EndogenousDetectionRace`: `153` / `232` / `with_axioms: {}`
  - `Becoming.ActiveInquiryLoop`: `60` / `139` / `with_axioms: {}`
- **Lean hygiene check on added/edited `.lean` lines:** `0` disallowed tokens added, `0` `MARKET_WORDS` in new declaration names, `0` broken signatures.
