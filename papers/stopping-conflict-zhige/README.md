# Paper 4: Stopping Conflict From Within (*止戈*)

**Directory:** `papers/stopping-conflict-zhige/`  
**Primary Manuscript:** [`paper4-stopping-conflict-from-within.md`](paper4-stopping-conflict-from-within.md)  
**Formal Audit Dossier:** [`companion/DOSSIER-OB-FORMAL.md`](companion/DOSSIER-OB-FORMAL.md)  
**Series Position:** Paper 4 in the *Embedded Adaptive Formations* series (advancing from Papers 2–3's metaethical diagnosis of immanent evaluation and early `OB1` preview to full constructive conflict resolution under overlapping boundaries).

---

## Core Thesis

How do boundary-maintaining systems—states, ecological commons, institutions, or multi-agent artificial intelligences—stop conflict **from within** shared dynamics without positing an exogenous Leviathan or third-party sovereign?

Paper 4 systematically expands the `OB1` overlapping-boundary foundation (`OverlappingBoundaries.Core` and `OverlappingBoundaries.DynamicsAndRegimes`, `19` theorems / `33` declarations previously previewed in Papers 2–3) and integrates it with the **new `OB2` conflict-stopping architecture** (`OverlappingBoundaries.StoppingConflictCore` and `OverlappingBoundaries.StoppingConflictDynamics`, `17` theorems / `28` declarations), showing why both **unguarded openness** and **irreversible grim-trigger or linear deterrence** fail, and establishing a machine-checked four-pillar constructive alternative in Lean 4:

1. **Anatomy of Overlap (`OB1`, expanded from Papers 2–3):** Overlapping systems fail either by *blind sustenance overlap* (`OverlappingBoundaries.blind_sustenance_overlap_ends_both`, where `_disjointPerceived` is decoupled from the proof body so sustenance excess ends both regardless of perceived maps) or by *over-wide symbolic imposition* (`OverlappingBoundaries.overwide_symbolic_imposition_vs_plurality`) that erases complementary distinctions. Under linear mutual pushback with retaliatory sensitivities $1 < k_1 k_2$, zero friction crosses every finite bound in finitely many discrete steps whereas institutional damping $(1 + \mu_1)(1 + \mu_2) \ge k_1 k_2$ keeps the exact same sensitivities inside an eternal `Becoming.Viability.Kernel` (`OverlappingBoundaries.friction_flips_identical_sensitivity_from_escalation_to_viability`). Two structural exits—dimensional widening (`OverlappingBoundaries.widening_boundary_resolves_rival_overlap`) and causal pass-through (`OverlappingBoundaries.wider_passthrough_lowers_deltaCrit`, `OverlappingBoundaries.wider_coupling_flips_cooperation_threshold`)—dissolve rivalry without shrinking needs, unified across four regimes (`OverlappingBoundaries.overlapping_boundaries_four_regime_synthesis`).
2. **Pillar 1 — Bounded, Saturated, Reopening Deterrence:**
   - *Zero-axiom three-way separation (`OverlappingBoundaries.stopping_conflict_three_way_separation_l1`):* Unguarded sharing collapses under predation (`GenerativeViability.unguarded_field_predator_drain_wall`); grim-trigger war satisfies a static safety guard yet permanently forfeits `ConstructiveSynthesis.ReflectiveCapture.OpenFuture` back to `.peace` (`OverlappingBoundaries.grimTriggerWar_loses_openFuture`); floor-protected reopening defense blocks healthy extraction inside `Becoming.Viability.Kernel` while keeping `OpenFuture` alive (`OverlappingBoundaries.zhigeReopening_preserves_openFuture`).
   - *Discrete-time saturated deadband controller (`OverlappingBoundaries.zhigePush`):* Even in the unstable linear regime $1 < k_1 k_2$, `OverlappingBoundaries.saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop` collapses minor friction ($|x| \le \tau$, with modeling restriction $0 \le \tau$) to $(0, 0)$ in one step, delivers firm deterrence beyond $\tau$, and traps all orbits inside the invariant box $[-\mathrm{cap}_1, \mathrm{cap}_1] \times [-\mathrm{cap}_2, \mathrm{cap}_2]$ (without requiring continuity, non-expansiveness, or global asymptotic decay outside $[-\tau, \tau]$).
   - *Forgiving reopening in repeated games (`OverlappingBoundaries.forgiving_zhige_reopening_in_selfGenSet`):* Inside `ConstructiveSynthesis.APS.SelfGenSet` (where `P(good | C, C) = 1` has zero cooperative false alarms, `γ` is the false-negative miss rate under defection, and `1 - γ` is defection-detection probability), the 1-step hold vector `OverlappingBoundaries.zhigeHoldVec` $(\delta, \delta)$ pairs with $(1, 1)$ to extract explicit Public Perfect Equilibria whenever $\delta \ge \mathrm{zhigeReopenDeltaCrit}(g, \gamma) := g/(1 - \gamma)$, strictly excluding $(0, 0)$ war and quantifying the exact patience threshold gap for this symmetric 2-point protocol: $\delta_{\mathrm{grim}} = g/(g + 1 - \gamma) < g/(1 - \gamma) = \delta_{\text{止戈}}$ (`OverlappingBoundaries.gc2DeltaCrit_lt_zhigeReopenDeltaCrit`).
3. **Pillar 2 — The Security Dilemma & Legible Defensiveness (`OverlappingBoundaries.security_dilemma_indistinguishability_and_legible_defense`):** Formalizes Jervis's (1978) differentiation axis via modal indistinguishability (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), resolves it conditionally given assumed `hWideClosed` (`Becoming.Kernel.Modal.widening_refines_separates`), and joins it with `GenerativeViability.openInterface_preserves_internal_autonomy` (`Becoming.OpenComposition.InterfaceContract / .hide`) given a supplied interface contract so legibility does not surrender hidden interior viability.
4. **Pillar 3 — Dynamic De-Escalation via Inhibitory Hold & Revocable Off-Ramps (`OverlappingBoundaries.deescalation_via_inhibitory_hold_and_revocable_offramp`):** Proves that at the critical reserve `resCrit` where immediate reflexive escalation (`gatedSteerStep`) crashes below `floor` during observation lag, an inhibitory pause (`dHold < dFast`) preserves `Becoming.Viability.Kernel` forever (`GenerativeViability.inhibitory_hold_strictly_widens_steerable_headroom`), while revocable return-and-lift handoffs preserve `OpenFuture` (`ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff`).
5. **Pillar 4 — Asymmetric Power, Coalition Checks, Complementarity, & Firewall 2 (`OverlappingBoundaries.asymmetric_power_coalition_complementarity_and_firewall`):** Establishes coalition rescue arithmetic where solo deterrence fails (`GenerativeViability.solo_carer_deficit_impossibility_and_coalition_rescue`), complementarity over coercive assimilation (`GenerativeViability.assimilation_collapses_while_plurality_survives`), and the honest Firewall-2 boundary (`Becoming.Clearing.greatest_continues`, `Becoming.Clearing.loss_needs_significance`, `ConstructiveSynthesis.APS.coexistence_preserves_not_entails`). Top-level theorem `OverlappingBoundaries.zhige_stopping_conflict_synthesis` joins Pillar 1 with Firewall 2 (`coexistence_preserves_not_entails`), while Pillars 2, 3, and the coalition/complementarity/`Clearing` trichotomy stand as separate proved theorems in `StoppingConflictCore`.

---

## Verification Provenance & Landed `main` Standing

- **Landed on Local `main` (`6f2db6b244`, 2 December 2026):** `antigravity/train-ob-20261202` (`OB-TRAIN`) has **landed onto local `main` (`6f2db6b244`)**, uniting all `OverlappingBoundaries` modules (`Core`, `DynamicsAndRegimes`, `StoppingConflictCore`, `StoppingConflictDynamics`, and umbrella root) with the `223` inherited upstream modules (`Becoming.*`, `GenerativeViability.*`, `OperationalSpace.*`, `ConstructiveSynthesis.*`) on `main` across `5/5` verified `main` receipts (`163/163` cited declarations; `becoming-verification.json` UTC `20261202T150821.545482Z`, `602` closure modules).
- **Preserved `OB-TRAIN` Provenance Trail:** Audited receipt payload frozen at `86b06a1ce5` via `overlapping-boundaries-verification.json` (`status = "passed"`, `kernel_checked: true`, UTC `20261202T150545.319428Z`, Lean `v4.30.0-rc2`, Mathlib `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`, `python_optimize: true`, `0 sorry`, `0` private/unnamed compiler leaks), tracing cleanly from `OB1` (`e5f1ceb81f`), `OB2` (`7db3a63ef8`), pre-merge wiring (`e6a0474998`), audited payload (`86b06a1ce5`), queue cleanup (`a6720a6eab`), and `PT-TRAIN` merge (`af789f03dd`) to `main` landing (`6f2db6b244`). Package totals: **`36` theorems, `61` declarations, `157` environment constants** (`L1` modules strictly `[]` zero authored axioms; `L2` modules strictly `["Classical.choice", "Quot.sound", "propext"]`).

---

## Epistemic Firewalls & Tier-3 Quarantine

- **Firewall 1 (`PremiseRecognition`, Rule 2):** `OB1 + OB2` is **pure Stratum 1 mechanized mathematical theory**. `TESTS.md` currently contains **zero live empirical conflict/IR datasets or multi-agent LLM/RL simulations** for `OverlappingBoundaries`. Section 6 of the manuscript pre-registers four concrete empirical falsifiers (non-stationary or state-dependent retaliation breaking scalar gain/cap bounds; non-zero on-path cooperative false alarms `P(bad | C, C) > 0` or loss of common binary public signal knowledge in forgiving reopening; absence of endogenous frame-widening discovery; and hidden-port leakage or irreversible handoff lock-in).
- **Firewall 2 (`ParamIndep` / `not_entails`) & Tier-3 *止戈*:** Dynamics never derives an ethical "ought." Coexistence in `SelfGenSet` leaves `(1, 1)` and `(0, 0)` non-entailed (`ConstructiveSynthesis.APS.coexistence_preserves_not_entails`), and where uncoupled `.clearer` persistence ends `.dweller`, `Unrestricted sig` suffices to count the loss while `sig ≡ False` remains blind (`Becoming.Clearing.loss_needs_significance`). The *Zuozhuan* (`左傳·宣公十二年`) motif *止戈為武* (opening the seven virtues of *wu*, `武有七德`) is cited strictly as **Tier-3 non-canonical classical resonance** with no paleographic claim and zero formal proof weight.

---

## Continuity & Advance Beyond Companion Papers 2 and 3

Companion Paper 2 (*Immanent Evaluation Without Transcendent "Should"*) established why embedded evaluation cannot collapse into bare persistence (`Becoming.Clearing.greatest_continues`, `Becoming.Clearing.loss_needs_significance`) or repeated-game equilibrium selection (`ConstructiveSynthesis.APS.coexistence_preserves_not_entails`), while Papers 2–3 previewed early `OB1` boundary dynamics. Paper 4 expands `OB1` and adds `OB2` to advance from that metaethical diagnosis to constructive conflict architecture: proving how overlapping formations can deter predation without losing `OpenFuture`, stabilize unstable mutual pushback ($1 < k_1 k_2$) inside an invariant box via discrete-step saturated deadbands, sustain 1-step off-path forgiving reopening inside `SelfGenSet`, conditionally separate defensive from offensive postures without surrendering hidden internal autonomy, widen crisis headroom through inhibitory pauses at `resCrit`, and constrain asymmetric power through coalition checks and complementarity.

---

## Manuscript Structure

| Section | Focus | Key Anchors |
|---|---|---|
| **Abstract & §1** | Problem framing without an exogenous Leviathan; Papers 2–3 continuity; `OB1` vs `OB2` split; `main` landing & firewall quarantines | `main` (`6f2db6b244` landing `OB-TRAIN` `86b06a1ce5` / `af789f03dd`), Firewall 1 & 2 |
| **§2** | Anatomy of overlap (`OB1`, expanded): perceived vs. sustenance split, gain/friction phase boundary, widening & pass-through exits, 4 regimes | `BoundarySystem`, `effectiveGain`, `widening_boundary_resolves_rival_overlap`, `wider_passthrough_lowers_deltaCrit`, `overlapping_boundaries_four_regime_synthesis` |
| **§3** | Pillar 1: 3-way separation, discrete-time saturated deadband `zhigePush`, repeated-game 1-step forgiving reopening (`zhigeHoldVec`) & patience gap | `stopping_conflict_three_way_separation_l1`, `saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop`, `forgiving_zhige_reopening_in_selfGenSet`, `gc2DeltaCrit_lt_zhigeReopenDeltaCrit` |
| **§4** | Pillars 2 & 3: Jervis differentiation axis vs. conditional legible defense with hidden ports; inhibitory hold at `resCrit` & revocable off-ramps | `security_dilemma_indistinguishability_and_legible_defense`, `deescalation_via_inhibitory_hold_and_revocable_offramp` |
| **§5** | Pillar 4: Asymmetric power coalition rescue, XOR complementarity vs. assimilation, `Clearing` Firewall-2 wall, Pillar 1 + Firewall-2 synthesis | `asymmetric_power_coalition_complementarity_and_firewall`, `zhige_stopping_conflict_synthesis` |
| **§6** | Empirical quarantine (no `TESTS.md` rows yet), 4 pre-registered falsifiers, Tier-3 `止戈` (`武有七德`) note, reflexive formal bounds | `PremiseRecognition` (Rule 2), `左傳·宣公十二年` (Tier 3) |
| **§7 & Refs** | Complete 101-row 4-column Formal Audit Table matching `DOSSIER-OB-FORMAL.md` line-for-line & literature bibliography | `61` `OB1 + OB2` declarations + `40` inherited `main` declarations |

---

## Directory Contents

- [`paper4-stopping-conflict-from-within.md`](paper4-stopping-conflict-from-within.md) — Complete publication manuscript (`10,782` words, including the `101`-row formal audit table in Section 7 matching `companion/DOSSIER-OB-FORMAL.md`).
- [`companion/DOSSIER-OB-FORMAL.md`](companion/DOSSIER-OB-FORMAL.md) — Line-numbered formal declaration inventory, literature map, and provenance dossier.
- [`companion/CITATION-MANIFEST.json`](companion/CITATION-MANIFEST.json) — Machine-checkable declaration, receipt, and firewall manifest.
- [`companion/verify_paper4_claims.py`](companion/verify_paper4_claims.py) — Independent `-B -O`-safe Layer A / Layer B verification script.
- [`companion/REFEREE-GUIDE.md`](companion/REFEREE-GUIDE.md) — Step-by-step referee verification protocol.
- [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md) — Phase 3 cross-model adversarial review audit log and dispositions.
- [`README.md`](README.md) — This overview.
