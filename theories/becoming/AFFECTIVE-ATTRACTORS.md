# Structural Dynamics Map of Emotional and Behavioral Attractors (`AFFECTIVE-ATTRACTORS` · Row `EA1`)

[Home](../../README.md) · [中文](AFFECTIVE-ATTRACTORS.zh.md) · [Paper 9 (ZH)](../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [Formal Kernel `KERNEL`](KERNEL.md) · [Canonical Map `CANONICAL-MAP`](CANONICAL-MAP.md) · [The Map of Wisdom](THE-MAP-OF-WISDOM.md) · [Daoli Rosetta](DAOLI-ROSETTA.md) · [Alignment Foundation](ALIGNMENT-FOUNDATION.md) · [The Way `THEWAY`](../../THEWAY.md) · [Tests `TESTS`](../../TESTS.md) · [Direction `_process/DIRECTION`](../../_process/DIRECTION.md)

*3 December 2026 (Row `EA1`, anchored in [Ren's 3 December affective attractors directive](../../sources/15-codex-theory-conversations/2026-12-03-affective-attractors-and-moral-alignment.md), building on [immanent causal flow and pass-through](../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md), [overlapping boundaries & 止戈](../../sources/15-codex-theory-conversations/2026-12-02-stopping-conflict-zhige-direction.md), and [cross-species Seeing the Way](../../sources/15-codex-theory-conversations/2026-12-03-we-see-the-way-this-is-the-way.md)).*

> **Core Structural Thesis:** Under crossed ecological demands, finite metabolic budgets, and real-time competing clocks, internal emotions and behavioral attractors in humans and social animals are **not** irrational noise tacked onto cognitive alignment—they are the **low-latency, low-upkeep dynamical routing interface and basin-switching machinery** that implements multi-dimensional viability and coexistence alignment in living nervous systems. Because evolution shapes **radius-bounded viability alignment and a bifurcated phase portrait** (never a 1D scalar goodness score), every affective family splits cleanly into a **live pass-through attractor** (reality-coupled, damped, recalibratable) and a **locked/hijacked attractor** (decoupled, runaway gain, active immune rejection, or parochial closure), held strictly beside **Firewall 1 (Rule 2 empirical humility)** and **Firewall 2 (normative non-entailment)**.

---

## 1. Unified Affective Phase Diagram

```mermaid
flowchart TD
    Flow["One Interconnected Causal Flow<br/>(Reserve · Other's Pain · Overlapping Boundaries · Trust · Hidden Drift)"]
    Gate["Multi-Modal Affective Router (AffectRouter)<br/>1D Scalar Insufficient (monotone_scalar_collapse)<br/>Full Deliberation Over-Budget (boundary_sweet_spot_sandwich)"]

    Live["Live Pass-Through Attractors<br/>Preserving Damping (mu) x Residual Pass-Through (1 - lambda > 0) x Off-Ramps"]
    Lock["Locked / Hijacked Attractors<br/>Decoupled · Gain Blowup (k1 k2 > 1) · Active Immune Rejection · Parochial Closure"]

    L1["1. Pain / Fear / Alert: preemptive reserve guard & fast switch"]
    L2["2. Bounded Anger / Reconciliation: zhige damping & revocable off-ramp"]
    L3["3. Trust / Gratitude / Live Guilt: low-audit flow & endogenous pullback"]
    L4["4. Attachment / Compassion / Awe: embodied pain pass-through & widening"]
    L5["5. Play / Curiosity / Doubt: budgeted active probing & anti-freeze"]

    K1["1'. Panic / Trauma Rigidity: lambda = 1 freeze or false-alarm exhaustion"]
    K2["2'. Vengeance Spiral / Grim War: k1 k2 > 1 escape & peace closed"]
    K3["3'. Toxic Shame / Distrust Hysteresis: active immune rejection & trapped basin"]
    K4["4'. Parochial Exclusion / Coercion: local SubTrue without StandpointInvariant"]
    K5["5'. Addiction / Self-Blinding: ClosedCapture proxy lock & obs flattening"]

    FW1["Firewall 1 (Rule 2): finite calm prefixes never certify eternal safety; biological map is falsifiable"]
    FW2["Firewall 2 (ParamIndep / not_entails): affective dynamics never logically entail universal care"]

    Flow --> Gate
    Gate -->|"Pass-through + damping intact"| Live
    Gate -->|"Decoupled / hijacked / undamped"| Lock
    Live --> L1 & L2 & L3 & L4 & L5
    Lock --> K1 & K2 & K3 & K4 & K5
    L3 -. "Transient shock past x* (hysteresis)" .-> K3
    K3 -. "Bounded bilateral repair window" .-> L3
    L2 -. "Undamped gain k1 k2 > 1" .-> K2
    K2 -. "Zhige deadband + forgiving reopening" .-> L2
    Live -. "Always bounded by" .-> FW1 & FW2
    Lock -. "Always bounded by" .-> FW1 & FW2
```

---

## 2. Six-Family Live-vs.-Locked Affective Dynamics Map

Strictly separating **Stratum 1 (machine-checked Lean 4 mechanisms)**, **Stratum 2 (falsifiable biological reading)**, and **non-biological AI alignment functional analogues**:

| Affective / Behavioral Family | Stratum 1 Formal Anchors (`AffectiveAttractors`) | Live Pass-Through Attractor | Locked / Hijacked Attractor | Phase-Transition Control Lever | AI Alignment Functional Analogue |
|---|---|---|---|---|---|
| **1. Reserve & Competing-Clocks Alarms** | `scalar_valence_insufficient_for_crossed_regimes`, `affective_mode_bank_sweet_spot`, `affective_competing_clocks_exact_iff`, `inhibitory_affect_pause_rescues_where_reflex_crashes` | **Pain, fear, vigilance, disgust**: preemptive early-warning & hard guard beating depletion clocks ($\tau_{\text{detect}} + \tau_{\text{switch}} < \tau_{\text{deplete}}$); early low-draw inhibitory pause (`止`) widens headroom. | **Generalized anxiety, panic spiral, trauma rigidity**: `λ = 1` freezes appraisal (`rigid_affect_freezes_under_context_drift`), or costly false alarms drain reserve (`WALL-A2` / `chronic_false_alarms`). | Switch latency `lag`, low-draw hold `dHold < dFast`, residual rate `1 - λ > 0`. | Multi-channel hard reserve gates, fast interrupt pathways, anytime-valid calibrated alerts (Ville e-processes). |
| **2. Overlapping Boundaries & `止戈`** | `affective_conflict_three_way_zhige_separation`, `affective_escalation_vs_damped_zhige_dichotomy`, `forgiving_reconciliation_ppe_bifurcation` | **Bounded anger / territorial legibility**: raises cost of one-way extraction; **restraint & post-conflict reconciliation**: damped pause + 1-step forgiving reopening (`zhigeHoldVec`) preserving `OpenFuture .peace`. | **Vengeance spiral & grim-trigger war**: reciprocal reactivity `k₁k₂ > 1` escapes every finite sublevel; `grimTriggerWar` permanently closes `.peace`. | Damping `μ` giving `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1`, saturated deadband `zhigePush`, horizon `δ ≥ g/(1-γ)`. | Bounded rate-limiting, non-expansive defensive isolation, legible defensiveness, revocable de-escalation off-ramps. |
| **3. Trust Reserve, Guilt & Hysteresis** | `guilt_vs_toxic_shame_exact_separation`, `affective_bistable_trust_hysteresis`, `concrete_trust_hysteresis_witness` | **Trust / gratitude**: low-audit cooperative flow; **live guilt / remorse**: negative valence targets *action mismatch* (`true`), keeping the sensory port open and pulling back into `Viability.Kernel ∧ OpenFuture`. | **Toxic shame / defensive rage**: identical arriving cue is valence-inverted as identity threat (`false`), triggering **active immune rejection** and reserve collapse; **distrust hysteresis**: transient shock past `x*` stays trapped after benign return. | Valence target bit (action mismatch vs. cue source), bounded bilateral repair window crossing `x*`. | Action-scoped error rollback (not auditor evasion), explicit trust-rebuilding & re-verification windows. |
| **4. Interoceptive Pass-Through & Care Radius** | `parochial_empathy_lacks_unrestricted`, `cold_neutrality_lacks_care`, `empathy_widening_via_standpoint_invariant` | **Attachment, compassion, empathy, grief**: couples vulnerable others' losses into felt distress, locally crossing `Downstream.one_way`; **awe / clarity**: relaxes rigid self-boundaries toward `StandpointInvariant`. | **Parochial exclusion / tribalism**: strong local `SubTrue` coupled with out-group denial (`¬ StandpointInvariant`); **cold neutrality**: `sig := False` is vacuously unbiased yet zero-care. | Live care (`SubTrue`) × dropping parochial gating (`BoundaryInvariant`). | Explicit externality accounting and affected-party feedback pass-through beyond narrow principal proxies. |
| **5. Open Future & Budgeted Active Probing** | `play_curiosity_probing_vs_passive_blindness`, `anytime_affective_alarm_false_positive_bound`, `residual_affect_tracks_moving_context` | **Play, curiosity, productive doubt & boredom**: budgeted active probing inside headroom breaks passive `TV = 0` blindness while anytime Ville bounds cap false alarms. | **Unbudgeted recklessness** (`WALL-A4`: probe upkeep > renewal collapses even under `H0`); **ossified numbness** (`λ = 1` incurs linear drift error `t·Δ`). | Reserve-gated probing (`res > floor`), dilution-free change-point e-process, residual gain `η(1-λ) ∈ (0, 1]`. | Budgeted private red-team / active probes, Shiryaev–Roberts–Ville change-point monitoring. |
| **6. Symbolic Hijacking & Addiction Lock** | `affective_proxy_addiction_locks_outliving_loss`, `toxic_shame_self_blinding_rewrite_wall` | *(Contrast)* Coupling the reading back to actual loss (`turned_by_loss`) unlocks the loop once loss passes `N`. | **Addiction, craving, status proxy races**: reward reads only favored share (`ReadsShare` + `Raises`) while unread loss grows (`Accrues`), staying permanently `Locked`; **active self-blinding** flattens `obs₁` at all `t ≥ 1`. | Breaking self-referential proxy readback, wiring physical/social loss into updates, non-rewritable audit ports. | Write-access separation, independent anti-sycophancy / anti-reward-hacking external anchors. |

---

## 3. Stratum 1 Formal Verification Ledger (`AffectiveAttractors` · `35` Machine-Checked Theorems)

The standalone package [`affective-attractors/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/) builds cleanly against `main` (zero edits to `lakefile.toml` or frozen kernel files), audited by `-O`-safe [`check_affective_attractors.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/check_affective_attractors.py) via full `Lean.collectAxioms` over every compiled `.olean` constant plus **`7/7`** negative tamper tests ([`test_affective_attractors_tampers.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/test_affective_attractors_tampers.py); receipt [`affective-attractors-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json)):

| Module | Layer & Axioms | Authored Theorems | Exact Proved Scope (Premise-Faithful) |
|---|---|---|---|
| **[`AffectiveAttractorsCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean)** | `L1` (`25/25` authored theorems & defs strictly `[]` zero axioms; `2` compiler `.mk.injEq` `[propext]` helpers transparently listed; zero Mathlib imports) | `25` | Non-scalar crossed-regime necessity & metabolic sweet-spot (`1 < 2 < 4`); competing clocks & inhibitory hold (`止`) headroom widening; `Gfp` routing & coarse-code blindness; **single-bit routing separation** on identical state & arriving cue (Live Guilt `Viability.Kernel ∧ OpenFuture` vs. Toxic Shame active immune rejection draining reserve to `0` and destroying `OpenFuture`); active self-blinding rewrite wall; `ClosedCapture` proxy addiction lock vs. `turned_by_loss`; `止戈` three-way separation; parochial empathy wall vs. cold-neutrality wall vs. `StandpointInvariant` widening; explicit Firewalls 1 & 2. |
| **[`AffectiveAttractorsPhaseTransitions.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean)** | `L2` (standard Mathlib `{Classical.choice, Quot.sound, propext}`, `0` custom axioms, `0` `sorry`) | `10` | Bistable trust/trauma hysteresis (`1/3 < 1/2 < 2/3`: trapped after benign return vs. resilient after bounded repair); dyadic reactivity escape (`k₁k₂ > 1`) vs. inhibitory damping `μ`, saturated deadband `zhigePush`, and 1-step forgiving reopening APS PPE alongside coexisting defection; trauma freeze (`λ = 1`, linear error `t·Δ`) vs. geometric residual tracking tube (`ρ^t|θ₀-w₀| + Δ/(η(1-λ))`); passive `TV = 0` blindness vs. 1-step active probing & anytime KT/Ville false-alarm bound; unified master synthesis. |

---

## 4. Stratum 2 Pre-Registered Stress Lab ([`experiments/affective-attractors-lab/`](../../experiments/affective-attractors-lab/RESULTS.md))

Frozen via git-committed `FREEZE-SPEC.json` strictly prior to executing disjoint held-out CRN seed blocks (`N = 80`/arm, `1,360` episodes/run):

1. **Archived `v1.1.0` (`ab868f42b2`, seeds `81101..84180`, preserved verbatim in [`RESULTS-v1.1-historical.md`](../../experiments/affective-attractors-lab/RESULTS-v1.1-historical.md)):** **`7/10`** criteria matched, surfacing three genuine mechanistic lessons: (i) buffer-masked slow scalar drift over `T = 60` (`ScalarUtility 0.6875` vs `Router 1.000`, `p = 5.96e-8`); (ii) cheap blind periodic repair (`repair_cost = 0.40 < 0.45` renewal yielded `0.075` collapse, showing false-alarm collapse requires `repair_cost > renewal`); and (iii) pre-shift exponential dilution in a single-origin KT e-process (`TPR = 0.725`, `FPR = 0.000`, `p = 3.73e-9`).
2. **Pre-registered `v2.0.0` (`2524346f68`, fresh seeds `81201..84280`, [`RESULTS.md`](../../experiments/affective-attractors-lab/RESULTS.md), `6/6` `-O` unit tests):** **`9/10`** criteria matched (`5 PASS`, `4 WALL_CONFIRMED_FAIL`, `1` honestly preserved `UNEXPECTED`):
   - **A2 single-parameter false-alarm wall (`H-A2-1`, `H-A2-2`):** With `repair_cost = 1.15 > 0.45` fixed across all arms, dropping only `cue_accuracy` from `0.92` to `0.50` flipped collapse from **`0/80`** (`LiveGuiltPullback`) to **`72/80 = 0.900`** (`WALL_A2_NoisyCueBlinded`, `p = 4.24e-22`), while `ToxicShameImmuneReject` and `ProxyAddictionLoop` collapsed `80/80` (`p = 1.65e-24`).
   - **A3 hysteresis & `止戈` (`H-A3-1`, `H-A3-2`, `H-A3-3`):** Transient shock trapped `80/80` (`mean x_end = 0.010`) vs. `80/80` recovery under control and bilateral repair (`0.989`); `ZhigeDampedReopening` survived `80/80` (`max amp = 0.45`) vs. `UndampedAngerSpiral` `0/80` (`3.12e+5`); `WALL_A3_OneWayPredator` collapsed `80/80` (`p = 1.65e-24`).
   - **A4 exact Shiryaev–Roberts–Ville change-point mixture (`H-A4-1`, `H-A4-2`, `H-A4-3`):** `PlayfulBudgetedProber` reached **`80/80 = 1.000` survival, `TPR = 1.000`, `FPR = 0.000`, Youden's $J = 1.000$** vs. `PassiveAvoidant` `40/80 = 0.500` (`p = 1.82e-12`), while `WALL_A4_RecklessOverProbing` collapsed `80/80`; all `14` cross-seed streams audited by `tools/daoli.py audit-trajectory` locked **`NEVER_CERTIFIED_BY_FINITE_LOGS`** ([`daoli_audit.json`](../../experiments/affective-attractors-lab/daoli_audit.json)).
   - **Honest preserved `UNEXPECTED` (`H-A1-1`):** Over `T = 120`, `AffectiveRouter4Mode` (`80/80 = 1.000`) decisively beat `ScalarUtility` (`31/80 = 0.3875`, decayed from `0.6875` at `T = 60`, `p = 3.55e-15`), `FullDeliberation` (`0/80`), and `WALL_A1_StaleAffectLag` (`0/80`), while honestly retaining the `-0.05/step` stochastic survival tail above the strict `0.25` pre-registered ceiling without post-hoc retuning.

---

## 5. Orthogonal Plane — 3-Tier Classical Wisdom Crosswalk

Enforcing **Tier 1 (verified Lean signature) → Tier 2 (premise-bounded operational gloss) → Tier 3 (non-canonical Classical Chinese crest)**:

| Classical Anchor | Tier 1 (Verified Lean Anchor) | Tier 2 (Controlled Operational Gloss) | Tier 3 (Classical Crest · Non-Canonical) |
|---|---|---|---|
| **Emotions in Measure (`七情中节`)** | `affective_mode_bank_sweet_spot`, `affect_router_preserves_gfp_core`, `affective_competing_clocks_exact_iff` | Under crossed demands and finite metabolic/clock budgets, 1D scalars blind and full deliberation overspends; an intermediate affective bank preserves `Gfp` viability. | 情非理垢，乃应境之枢；过简则盲，过繁则竭，中节乃存。 |
| **Remorse vs. Defensive Evasion (`羞恶改过 / 文过饰非`)** | `guilt_vs_toxic_shame_exact_separation`, `toxic_shame_self_blinding_rewrite_wall` | Given identical arriving correction, action-targeted negative valence repairs into `Viability.Kernel ∧ OpenFuture`; cue-targeted shame rejects evidence to collapse or self-blinds. | 耻于失行则自返，耻于闻过则拒谏；一念转向，生死分途。 |
| **Stillness & Clarity (`止观双守`)** | `affective_escalation_vs_damped_zhige_dichotomy`, `affective_recalibration_sharp_dichotomy` | Inhibitory damping `μ` restores cyclic small-gain `≤ 1` (`止`); residual pass-through `1 - λ > 0` bounds tracking error geometrically against `λ = 1` freeze (`观`). | 怒无止则互燃，执无观则泥古；止以平澜，观以随实。 |
| **Stopping the Halberd & Repair (`止戈复和`)** | `affective_conflict_three_way_zhige_separation`, `forgiving_reconciliation_ppe_bifurcation`, `concrete_trust_hysteresis_witness` | Saturated deadband `zhigePush` and 1-step forgiving reopening deter without closing peace; once trust drops past `x*`, benign return alone stays trapped without bounded repair. | 止戈护界不绝和，信倾难自复；必假有界修补，始返通途。 |
| **Compassion, Parochialism & Widening (`恻隐与扩充`)** | `parochial_empathy_lacks_unrestricted`, `cold_neutrality_lacks_care`, `empathy_widening_via_standpoint_invariant` | Local in-group `SubTrue` remains parochial (`Rival`), and zero-care detachment fails `Unrestricted`; universal care requires live care plus standpoint invariance (Firewall 2). | 偏爱则残外，枯寂则无仁；有痛而破界，生生自此开。 |
| **Empirical Humility (`道可道，非常道`)** | `affective_firewall1_finite_calm_never_certifies`, `anytime_affective_alarm_false_positive_bound` | Finite calm prefixes never certify eternal safety (`trBad` fails at `T + 1 + k` while sound monitors stay `.u`); empirical mappings require falsifiable testing. | 暂安非永保，常察不轻封；图以指月，实待事验。 |

---

## 6. Two Firewalls & Scope Discipline

1. **Firewall 1 (Rule 2):** Mapping emotions into dynamical regimes is a **falsifiable Stratum 2 scientific hypothesis** (see `F1–F6` neuro-behavioral predictions in [Paper 9](../../papers/affective-attractors-and-moral-alignment/paper-zh.md)), never a rigid 1-to-1 folk dictionary; synthetic stress labs test dynamical consistency and walls rather than replacing empirical biology.
2. **Firewall 2 (`affective_firewall2_dynamics_never_entail_normative_care`):** Evolved affective dynamics generate both compassion/reconciliation and parochial coercion/vengeance. Mapping their geometry clarifies which signals carry live causal pass-through and which reflect parochial closure or proxy hijacking—while the open ethical orientation **`生生`** ([`THEWAY.md`](../../THEWAY.md)) always stands transparently beside dynamics at Stratum 3.
