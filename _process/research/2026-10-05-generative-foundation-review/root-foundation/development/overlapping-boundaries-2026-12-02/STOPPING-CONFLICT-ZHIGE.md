# Stopping Conflict (止戈): The Second Half of Overlapping Boundaries

*2 December 2026 (Row `OB2`).* Anchors: [Ren's 2 December 止戈 direction](../../../../../../sources/15-codex-theory-conversations/2026-12-02-stopping-conflict-zhige-direction.md) · [Priority 4 in DIRECTION.md](../../../../../../_process/DIRECTION.md) · [Part 1: OB1 Overlap Regimes](NOTE.md).

> **Note on 止戈:** *止戈为武* ("stopping the halberd is true martial wisdom") is used here in its classical *Zuozhuan* (宣公十二年) philosophical sense, not as a paleographic claim about early script formation (see [jian-and-wenyan-as-formal-language](../../../../../../theories/jian-and-wenyan-as-formal-language/README.md#L150)).

Formalization (stacked on `OB1`):
- **0-axiom `Init`-only L1 core:** [`OverlappingBoundaries/StoppingConflictCore.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean) · [`OverlappingBoundaries/ObservableInquiryAndException.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean) (`SB1` harvest from `repos/生生不息`)
- **Mathlib L2 dynamics & reopening equilibria:** [`OverlappingBoundaries/StoppingConflictDynamics.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean)
- **Umbrella root & `-O`-safe receipt:** [`OverlappingBoundaries.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries.lean) · [`overlapping-boundaries-verification.json`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/overlapping-boundaries-verification.json)

---

## 1. Why OB1 was only half the picture

`OB1` mapped the **four static/dynamical regimes** of two overlapping boundary-maintaining systems: when an overlap is infeasible, when it blows up in an avoidable trap, when widening/damping/pass-through/gating allow coexistence, and where Firewall 2 leaves equilibrium choice open.

What `OB1` did **not** yet give was the **craft of stopping conflict inside an active or noisy interaction**—how a boundary-maintaining system avoids both helpless collapse and self-reinforcing war, exits fights already underway, and navigates radical power asymmetry. That second half is **止戈**.

---

## 2. The Four Pillars of 止戈

### Pillar 1 — Bounded, Non-Expansive, Reopening Deterrence (Three-Way Separation)
Three architectures compete wherever boundaries overlap:
1. **Unguarded openness:** no boundary defense against net-draining extraction. Collapses below `floor` in finite steps (`unguarded_field_predator_drain_wall`).
2. **Unbounded or irreversible retaliation:**
   - Linear pushback (`gainComp k₁`, `gainComp k₂` with `1 < k₁ * k₂`) escalates past every finite bound (`overlap_pushback_undamped_escapes`).
   - Grim-trigger cooperation locks permanently into `(0, 0)` war after a single bad signal (`grimTriggerWar_loses_openFuture`: stays inside a static guard while permanently closing `AG EF` reachability back to `.peace`).
3. **止戈 (Stopping the Halberd):** combines three invariants simultaneously:
   - **Tolerance stillness (`|x| ≤ τ → 0`, `zhigePush_eq_zero_of_abs_le`):** small perturbations inside `[-τ, τ]` receive *zero* retaliation, settling to `(0, 0)` in one step.
   - **Firm, capped deterrence (`zhigePush_deters_of_gt`, `abs_zhigePush_le`):** intrusions past `τ` face proportional pushback up to ceiling `cap`, keeping even `1 < k₁ * k₂` systems inside an eternal `Viability.Kernel` (`saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`) while `careFieldGate` symmetrically blocks extractive predation (`stopping_conflict_three_way_separation_l1`).
   - **Forgiving reopening (`forgiving_zhige_reopening_in_selfGenSet`):** instead of permanent `(0, 0)` grim trigger, a bad signal triggers a **1-step bounded halt** `zhigeHoldVec := (δ, δ)` playing `(D, D)` once and reopening directly back to `(1, 1)`. Both `(1, 1)` and `(δ, δ)` lie in `SelfGenSet (gc2Game P) 1` whenever `P.g ≤ P.δ * (1 - P.γ)` (equivalently `δ ≥ g / (1 - γ)`), keeping every reachable continuation value strictly positive (`≥ δ > 0`) and preserving `OpenFuture` back to `.peace` (`zhigeReopening_preserves_openFuture`).
   - **The exact patience cost of forgiveness:** `gc2DeltaCrit_lt_zhigeReopenDeltaCrit` proves:
     $$\delta_{\text{grim}} = \frac{g}{g + 1 - \gamma} < \frac{g}{1 - \gamma} = \delta_{\text{止戈}}.$$
     Forgiving, non-permanent deterrence is literally *impossible* if patience sits between $\delta_{\text{grim}}$ and $\delta_{\text{止戈}}$—explaining why systems with borderline short horizons fall into permanent grim-trigger feuds even when they can maintain grim-trigger cooperation!

### Pillar 2 — The Security Dilemma & Legible Defensiveness
Even two systems that *only* want to defend their own boundaries walk into Regime II whenever their observable postures merge defense and offense (`AgreeCoarse pDef pAtk`). By `Becoming.Kernel.Modal.agree_refutes_closed_cert`, **no** coarse-closed certificate can be both sound and complete (`security_dilemma_indistinguishability_and_legible_defense`). Resolving the security dilemma requires **legible defensiveness**: refining observable structure (`AgreeWide`) so defensive boundary protection separates cleanly from offensive projection, while keeping private interiors autonomous behind voluntary outer ports (`openInterface_preserves_internal_autonomy`).

### Pillar 3 — Dynamic De-escalation: Inhibitory Pause (`止`) & Revocable Off-Ramps
Exiting a conflict already in motion without becoming prey requires two joined mechanisms (`deescalation_via_inhibitory_hold_and_revocable_offramp`):
1. **Inhibitory pause (`HoldBeforeSteering.inhibitory_hold_strictly_widens_steerable_headroom`):** absorbing a disturbance at reduced hold draw (`dHold < dFast`) before retaliating strictly widens viable headroom at the critical reserve `resCrit`, remaining inside `Viability.Kernel` where immediate reflexive escalation (`gatedSteerStep`) crashes below `floor`.
2. **Revocable off-ramps (`ReflectiveCapture.openFuture_preserved_under_revocable_handoff`):** coupled coordination transitions preserve `OpenFuture` back to `.peace` when every reachable state retains a revocable return path.

### Pillar 4 — Asymmetric Power & Firewall 2
When overlapping systems differ sharply in strength (`asymmetric_power_coalition_complementarity_and_firewall`), deterrence splits into three regimes:
1. **Coalition floor-gating (`solo_carer_deficit_impossibility_and_coalition_rescue`):** where a solo weaker system cannot absorb a deficit (`sA < dB`), an `m`-member coalition (`dB ≤ m * sA`) restores joint `Viability.Kernel`.
2. **Restraint from strength via complementarity (`assimilation_collapses_while_plurality_survives`):** even a dominant system loses joint fiber headroom and breaches reserve margins when it imposes uniformity rather than preserving distinct complementary ontologies.
3. **The honest Firewall-2 limit (`Clearing.greatest_continues` + `Clearing.loss_needs_significance`):** where a dominant system (`clearer`) does *not* causally depend on what it drains and faces no coalition check, it remains active and supported at every step while ending `dweller`. Counting that loss requires an evaluative orientation (`Unrestricted` / Stratum 3 `生生`), never bare mechanics alone.

### Pillar 5 — Observable Inquiry, Anti-Mind-Reading & Anti-Schmitt Exception (`SB1` Deep Harvest)
Harvested from `repos/生生不息` (`Sincerity`, `X_反施密特`, `W_非道之形式`, and `四界不混同 · 测量推感`) into `0`-axiom `Init`-only `OverlappingBoundaries.ObservableInquiryAndException`:
1. **Anti-mind-reading (observable quotient blindness, `mindreading_verdict_refuted_on_agreeing_observables`):** whenever outer observables fail to distinguish inner states, `Becoming.Kernel.Modal.agree_refutes_closed_cert` proves no certificate respecting observable agreement can be sound and complete for inner states.
2. **Coherence vs. truth Firewall 2 (`observable_consistency_not_entails_truth`):** an observable coherence predicate (`observableCoherenceLaw`, independent of outer target truth via `ParamIndep`) never entails that observable coherence guarantees external truth.
3. **Graded observable `T–E` alignment & asymptotic cultivation (`observableMatchCount_le`, `observableMatchCount_eq_iff_pointwise`, `asymptotic_cultivation_monotone_never_perfect`):** instead of binary pass/fail verdicts ("sincere" vs. "liar"), observable word–deed alignment is graded in `[0, n]`, agrees with pointwise equality only at the upper endpoint `n`, and admits strictly monotone improvement across infinite horizons without requiring retroactive binary perfection.
4. **Observation sovereignty & consent gating (`ConsentGatedBoundary`, `unconsented_boundary_blocks_inner_verdict_and_preserves_autonomy`):** when internal inspection lacks consent, observation-closed classifiers remain mathematically incomplete across inner splits while `NonPossessiveSupport.openInterface_preserves_internal_autonomy` protects interior `Viability.Kernel` behind voluntary outer ports.
5. **Inquiry hold vs. verdict escalation (`verdict_escalation_loses_openFuture`, `inquiry_hold_preserves_openFuture`, `inquiry_pause_widens_headroom_over_verdict`):** binary verdict escalation locks into `.permanentBreak`, staying inside a static guard while permanently closing `AG EF` reachability to `.alignedTarget`, whereas bounded inquiry hold preserves `OpenFuture` and widens `Viability.Kernel` headroom via `HoldBeforeSteering`.
6. **Schmitt three-pillar unification & Anti-Schmitt = Anti-Moloch (`friend_enemy_binary_closes_reopening_middle`, `schmitt_three_pillars_break_symmetric_open_order`, `anti_schmitt_dynamics_not_entails_normative`):** friend–enemy binary classification (`IsFriendEnemyBinary`), sovereign decisionist asymmetry (`IsDecisionistAsymmetry`), and unilateral state of exception (`IsStateOfException`) share one structural root—breaking symmetric rule universalizability (`careFieldGate`). Punched exceptions are the exact enabling condition for Moloch race-to-the-bottom externality drain below `floor` in bounded finite steps (`sharedPool_uncond_breaches`), whereas symmetric `careFieldGate` preserves `Viability.Kernel`. Universalizing unlimited partisan retaliation collapses **both** combatants below `floor` (`partisan_total_war_collapses_both_sides`), and plural middle reopening (`止戈`) separates cleanly from both friend–enemy lock and uniform absorbing capture (`plural_coexistence_separates_from_uniform_capture`), while Firewall 2 (`ParamIndep`) refuses to smuggle normative imperatives out of bare dynamics.
7. **Design boundary — Four Non-Conflated Registers (`感 ≠ 测 ≠ 量 ≠ 推`):** following `四界不混同` in design and crosswalk without adding tautological enum boilerplate to Lean, `感` (situated responsiveness inside an unfolding) ≠ `测` (finite probe / boundary intervention) ≠ `量` (graded counting on `[0, n]` or real metrics) ≠ `推` (deductive inference inside a closed model)—matching Rule 2 (`PremiseRecognition`, finite passing prefixes never certify eternal premise satisfaction) and Firewall 2 (`EvaluativeIndependence`, bare mechanics never settle significance).

---

## 3. Verified Receipt Summary (`OB1 + OB2 + SB1`)

- **Command:** `lake +leanprover/lean4:v4.30.0-rc2 build OverlappingBoundaries && python3 -OB .../check_overlapping_boundaries.py`
- **Status:** `passed` (`python_optimize: true`, Lean `v4.30.0-rc2`, Mathlib `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`)
- **Receipt UTC:** `20261202T204237.469552Z`
- **Retained run:** `/Users/ren/.cache/becoming-lean/runs/overlapping-boundaries-checks/20261202T204237.469552Z`
- **Package totals:** `62` theorems, `103` declarations, `253` module environment constants across `6` modules (`0` source-private declarations, `0` compiler-private constants, `"zero_axiom_modules_actual_axioms": []`).

| Module | Layer | Theorems | Declarations | Env constants | Actual axioms |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `OverlappingBoundaries.Core` | `L1-zero-axiom` | `9` | `18` | `37` | `[]` |
| `OverlappingBoundaries.DynamicsAndRegimes` | `L2-overlapping-boundaries` | `10` | `15` | `67` | `Classical.choice`, `Quot.sound`, `propext` |
| `OverlappingBoundaries.StoppingConflictCore` | `L1-zero-axiom` | `9` | `16` | `37` | `[]` |
| `OverlappingBoundaries.StoppingConflictDynamics` | `L2-overlapping-boundaries` | `8` | `12` | `16` | `Classical.choice`, `Quot.sound`, `propext` |
| `OverlappingBoundaries.ObservableInquiryAndException` | `L1-zero-axiom` | `26` | `42` | `96` | `[]` |
| `OverlappingBoundaries` (root import) | `L2-overlapping-boundaries` | `0` | `0` | `0` | `[]` |
