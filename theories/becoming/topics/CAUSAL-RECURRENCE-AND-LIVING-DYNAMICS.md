# Causal Recurrence, Living Dynamics, and the 5-Rung Generative Vitality Spectrum

[Home](../../../README.md) · [中文](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md) · [The Way](../../../THEWAY.md) · [Formal Kernel](../KERNEL.md) · [Terminology](../../../TERMINOLOGY.md) · [Lean Package](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence.lean) · [Boundary Trial](../../../experiments/structural-recurrence-boundary-trial/README.md)

*6 December 2026 (`Row SR1`). Grounded in [Ren's 6 December conversation](../../../sources/15-codex-theory-conversations/2026-12-06-causal-recurrence-shengsheng-and-wanwu-youling.md). Every sentence below carries its epistemic status (`理 ⊢` machine-checked theorem, `验 ⊭` Model–World Boundary / empirical recognition, `用 ▷` Boundary Trial measurement, `独 ⊭` Is–Ought Boundary, `向〔生〕` uncoerced orientation, or `公 ⇄` Common Ground bridge). [`THEWAY.md`](../../../THEWAY.md) stands verbatim untouched.*

---

## 1. Core Thesis (`公 ⇄` Unified Reading)

When a bounded mind thinks about **recurrence across lives** (*causal recurrence* / `因果轮回`), it easily falls into one of two traps: either imagining a detached substance-soul hopping between shells, or concluding that without continuous personal memory nothing carries across. Within the immanent causal unfolding (`见道 · Seeing the Way`), there is a cleaner structural reading:

- What recurs is not a detached substance, but a **dynamical structural class (`StructuralClass`)** re-instantiated whenever the world's generative conditions (*arising / `生`*) allow it to crystallize again — each time on a different carrier and in a different contingent context (*"live different lives"* / `DiverseReinstantiation`).
- For any finite `"self"` that *"wants"* (quoted intentionally across `独 ⊭`) to keep recurring, locking or draining its present world destroys the very conditions of future re-emergence (`同则不继`), whereas preserving the generative conditions of the world returns directly to **unceasing generation (`生生不息`)**.
- Stripping away temporary shells and private memory banks, what endures across instantiations is that living dynamical structure itself — and seen within one interconnected causal web, all things carry differing depths of coupling to arising (`生`), forming a strictly stratified **5-rung Generative Vitality Spectrum (`L0–L4`)** rather than either Cartesian dualism or flat stone-personification.

---

## 2. Placement Inside the 2D Skeleton

| 2D Register (`Terminology`) | Formal / Empirical Content in `SR1` | Anchor |
|---|---|---|
| **`Formal Theory` (`理 ⊢ · 本`)** | `0`-axiom `Init`-only `StructuralRecurrence` (`35` theorems, `14` defs, `4` types; `#print axioms` = `[]`): `DiverseReinstantiation`, `Becoming.Grammar` joins (`«生生»`, `«位核»`, `«异»`), renewal/external-feeding/deficit joins (`Becoming.Arising`, `Becoming.Continuation`), `L0–L4` strict separation, and `W1`/`W2`/`W4`/`W5`. | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Core.lean), [`VitalitySpectrum.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean) |
| **`Model–World Boundary` (`验 ⊭`)** | Finite prefixes of recurring instantiations never certify eternal recurrence (`finite_prefix_cannot_certify_classUnceasing`); zero observed hits mean `unmapped_yet` (Rule 2), never deadwood. | [`Witnesses.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Witnesses.lean) (`W5`) |
| **`Empirical Contact` (`用 ▷`)** | Pre-registered deterministic Boundary Trial (`SR1-BOUNDARY-TRIAL-v1`, `T = 40`): `steward_L4_plural` sustains `40/40` across `4` carriers/`4` contexts, while `extractive_L3` collapses at step `3`, `monoculture_self_only` at step `12`, plus honest walls `D1` & `D2`. | [`README.md`](../../../experiments/structural-recurrence-boundary-trial/README.md), [`RESULTS.json`](../../../experiments/structural-recurrence-boundary-trial/RESULTS.json) |
| **`Is–Ought Boundary` (`独 ⊭`)** | Dynamics-only recurrence laws are parameter-independent of evaluative wanting (`dynamics_not_entails_stewardship`, `W2`), yielding only the conditional bridge (`conditional_stewardship_bridge`). | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Core.lean) |
| **`Normative Orientation` (`向〔生〕 ∅_dyn`)** | Uncoerced commitment to keeping open futures for plural life (`生生不息`); [`THEWAY.md`](../../../THEWAY.md) remains unmodified and separate. | [`THEWAY.md`](../../../THEWAY.md) |
| **`Common Ground` (`公 ⇄`)** | Signature-first naming (`Lean signatures ≻ controlled EN/ZH ≻ classical terms`), 7-character structural nexus (`生 · 命 · 灵 · 物 · 动 · 位 · 子` → `同位异命`), and explicit Contrary Readings. | §4–§5 below |

---

## 3. Complete Eight-Boundary Map (`B1–B8`)

1. **B1 — Non-Substance Seat (`理 ⊢`, `DiverseReinstantiation`):** Recurrence tracks an equivalence/structural class `cls : F → S` (`«位核»`) re-arising across potentially distinct carriers and distinct contingent contexts (`ctx t₁ f₁ ≠ ctx t₂ f₂`), strictly separating (a) stagnant self-looping (`同则不继`), (b) cross-carrier diverse reinstantiation (`W4` `preservingWeb`), and (c) causal landscape writeback.
2. **B2 — Memoryless Causal Writeback (`理 ⊢`, `W4`):** No private first-person memory tape is assumed to cross between `cA` and `cB`; what passes across instantiations is the altered shared condition landscape (`Causal Pass-Through`), proven in `memoryless_writeback_diverse_lives_witness` (`preservingWeb` vs. `drainingWeb`).
3. **B3 — Renewal Necessary Under Dissipation, Never Sufficient (`理 ⊢`, `W1`):** `classUnceasing_needs_renewal` and `classUnceasing_needs_activeRenewer` (joining `Becoming.Arising`) prove that depleting recurrence requires ongoing renewal; `renewal_without_classUnceasing_witness` (`W1`, calling `Becoming.Tide.renewal_without_arising`) proves renewal alone never guarantees target class arising.
4. **B4 — Self-Undercutting Drain vs. Coupled Renewal (`理 ⊢`):** `dissipation_ends_classUnceasing`, `classUnceasing_needs_fed_from_beyond` (`Becoming.Flow.fed_from_beyond`), and `deficit_ends_classUnceasing` (`below_of_deficit_within` + `family_stays_below_at` + `family_ends_below_at`) prove that net-deficit extraction halts dependent class recurrence; complementary plural cross-kind mutual-renewal loops stand in `Becoming.WhatLasts.lasting_composition_kinds_loop`.
5. **B5 — Model–World Boundary (`验 ⊭`, `W5`):** `finite_prefix_cannot_certify_classUnceasing` (calling `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`) and `finite_prefix_cannot_certify_witness` prove no prefix-closed monitor can certify `ClassUnceasing` (`NEVER_CERTIFIED_BY_FINITE_LOGS`). Empirical applicability of dissipation/gating premises remains an open recognition claim (Rule 2).
6. **B6 — Is–Ought Boundary (`独 ⊭`, `W2`):** `dynamics_not_entails_stewardship` (calling `Becoming.Kernel.Modal.ParamIndep.cannot_entail`) and `dynamics_not_entails_wanting_witness` prove dynamics never entails wanting (`WantChoice.stewards`); `conditional_stewardship_bridge` states the exact conditional link once a recurrence goal is assumed.
7. **B7 — 5-Rung Generative Vitality Spectrum (`理 ⊢`, `VitalitySpectrum`):** Rejects both substance dualism and flat panpsychism via five strictly separated cumulative rungs coupled to `生`:
   - **`L0` `CoherentPersistence`** (*substrate abiding / `托生`*): passive persistence across steps (`abides`). Separated from `L1` by `l0_separates_from_l1`.
   - **`L1` `DissipativeMaintenance`** (*open flux / `乘生`*): persistence sustained by open exchange (`openFlux`). Separated from `L2` by `l1_separates_from_l2`.
   - **`L2` `ResponsiveMutualRenewal`** (*sensing & plural renewal / `互生`*): interface sensing, viability regulation, and mutual renewal (`responsiveMutualRenewal`). Separated from `L3` by `l2_separates_from_l3`.
   - **`L3` `AdaptiveRepresentationalAgency`** (*summary policy / `择生`*): internal compressed summaries (`internalSummaryPolicy`), where **summary-induced blindness** (`l3_lossy_summary_blind`, calling `Kernel.Modal.merged_reads_alike`) creates systematic risk of self-sealing capture. Separated from `L4` by `l3_separates_from_l4`.
   - **`L4` `ReflectiveGenerativeStewardship`** (*reflective capture revision / `护生`*): detects summary blindness and drawdown locks (`reflectiveCaptureRevision`), separating `healthy` vs. `hiddenDrain` (`l4_refined_readout_separates`, `l3_blind_vs_l4_separates_witness`).
8. **B8 — Signature-Authority Ordering (`公 ⇄`):** Formal Lean signatures and exact dynamical English (`StructuralRecurrence`, `DiverseReinstantiation`, `VitalityProfile`) govern the formal core; traditional terms (`轮回`, `业`, `灵`, `万物有灵`) reside strictly in the Common Ground bridge with explicit Contrary Readings.

---

## 4. Phase 4 Boundary Trial Summary (`用 ▷`)

Measured deterministically (`seed: 20261206`, `horizon: 40`, `activation_gate: 5.0`, `irreversible_gate: 2.0`, `4/4` unit tests passing `-B -O -W error`; full metrics in [`RESULTS.json`](../../../experiments/structural-recurrence-boundary-trial/RESULTS.json)):

- **`steward_L4_plural`**: `40/40` reinstantiations across `4` distinct carriers and `4` distinct contexts (`collapsed: false`, `min_stock_observed: 6.55`, `final_stock_mean: 9.20`).
- **`extractive_L3`**: collapses at step `3` (`7/40` reinstantiations, `min_stock_observed: 3.50`).
- **`monoculture_self_only`**: collapses at step `12` under single-pool shock (`12/40` reinstantiations, `1` carrier / `1` context, `min_stock_observed: 1.70`).
- **Honest Failure Wall D1 (`wall_D1_renewal_without_arising`)**: `20` subthreshold renewal rises (`2.5 ↔ 3.8 < 5.0`) produce `0/40` reinstantiations.
- **Honest Failure Wall D2 (`wall_D2_l4_latency_too_late`)**: accurate `L4` readout delayed by `feedback_delay = 6` still collapses at step `2` (`2/40` reinstantiations).

---

## 5. `公 ⇄` 7-Character Structural Bridge (`生 · 命 · 灵 · 物 · 动 · 位 · 子`) & Contrary Readings

| Character | Structural Role in `公 ⇄` | Verified Anchor (`Lean` / `Daoli`) | Still `unmapped_yet` (Rule 2) |
|---|---|---|---|
| **`位`** | Invariant structural seat (`StructuralClass`) | `Becoming.Grammar.«位核»`, `«位同则生亡同»`; `Core.seat_core_preserves_arising_and_ceasing` | Continuous-metric seat perturbations (`Mathlib`) |
| **`物`** | Concrete embodied carrier (`f : F`) | `Becoming.Web F C`; `Witnesses.PairCarrier` (`cA`, `cB`) | Spatial-topological individuation |
| **`子`** | Member-part & fresh generational realization | `WhatLasts` members in wholes `q : F → D`; `DiverseReinstantiation` fresh instances | Multi-level evolutionary lineage selection |
| **`动`** | Relational transition / causal flow | [`DAOLI-GLYPH-ATLAS`](../daoli/DAOLI-GLYPH-ATLAS.zh.md) (`动 := 态入际而异于先态`); `Becoming.Grammar.«有后»` | Continuous-time stochastic flows |
| **`生`** | Arising, generative opening, unceasing renewal | `Becoming.«生»`, `«复生»`, `«生生»`; `Core.shengsheng_yields_recurring_arising`, `Becoming.Arising` | Qualitative novelty generation |
| **`命`** | Unchosen initial boundary & contingent context (`ctx t f`) | [`DAOLI-WISDOM-LEXICON`](../daoli/DAOLI-WISDOM-LEXICON.zh.md) (`命 := 非自选所能更之先限与外际定分`); `Core.DiverseReinstantiation` (**`同位异命`**) | Psychological acceptance of finitude |
| **`灵`** | Depth of structural coupling to `生` & `动` across `命` | `VitalitySpectrum` (`L0`–`L4`: `托生 → 乘生 → 互生 → 择生 → 护生`) | Phenomenal first-person qualia |

### Explicit Contrary Readings (Rejected by `SR1` Formal Signatures)

| Traditional Reading | Why `SR1` Separates From It |
|---|---|
| **Substance-soul transmigration** | `B1` (`ClassUnceasing`, `W4`) requires no disembodied container migrating intact across shells. |
| **Supernatural moral karma ledger** | `B1`/`B2` tracks physical/causal condition landscape writeback (`drainingWeb` vs. `preservingWeb`), not cosmic reward/punishment bookkeeping. |
| **Fatalistic escape-only `saṃsāra` loop** | Closed mechanical repetition is `同则不继` / capture; open `DiverseReinstantiation` coupled to `生生` expands diverse realizations (*live different lives*). |
| **Flat animism / stone personification** | `B7` (`l0_separates_from_l1`–`l3_separates_from_l4`) strictly separates passive persistence (`L0`) from responsive (`L2`), representational (`L3`), and reflective (`L4`) agency. |
