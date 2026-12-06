# Row `SR1` Phase 1 Recon & Gap Ledger

Read-only verification of existing Lean declarations and lexicon/atlas entries in `main` (`8b18c823d99c`) prior to writing `StructuralRecurrence`, ensuring Board Rule 9 compliance (reuse and generalize below; never reprove beside existing modules).

## 1. Verified Existing Anchors (Direct Proof-Term Reuse)

| Boundary / Concept | Verified Existing Symbol | Module / File | Role in `StructuralRecurrence` |
|---|---|---|---|
| **Grammar `生` / `复生` / `生生` / `异`** | `Becoming.«生»`, `«复生»`, `«生生»`, `«生生之展»`, `«异»` | `Becoming/Grammar.lean` | `shengsheng_yields_recurring_arising` directly calls `«生生之展»`; `different_lives_via_yi` bridges `«异»` |
| **Grammar `位` (`位核`)** | `Becoming.«位核»`, `«位同则生亡同»`, `«位同则住同»` | `Becoming/Grammar.lean` | `seat_core_preserves_arising_and_ceasing` directly calls `«位同则生亡同»` |
| **Arising & Renewal Necessity (B3)** | `Becoming.Web.Arises`, `Unceasing`, `RenewedBy`, `Depletes`, `Still`, `Unceasing.rises`, `Unceasing.activeRenewer_recurs`, `dissipation_arising_not_recurring`, `Tide.renewal_without_arising` | `Becoming/Arising.lean` | `classUnceasing_needs_renewal`, `classUnceasing_needs_activeRenewer`, and `dissipation_ends_classUnceasing` call these directly by proof term |
| **Kind-level Opening** | `Becoming.KindsAriseOutside`, `Reaching.KeepsWidening.opens_outside` | `Becoming/RenewalOpening.lean` | Documented as antecedent; `StructuralRecurrence` adds context variation (`ctx : Nat → F → Ctx`) inside a shared class `cls : F → S` |
| **Coupled Drawdown & External Feeding (B4)** | `Becoming.Flow.fed_from_beyond`, `below_of_deficit_within`, `family_stays_below_at`, `family_ends_below_at`; complementary plural-loop reference: `Becoming.WhatLasts.lasting_composition_kinds_loop`, `lasting_composition_plural_loop` | `Becoming/Continuation.lean`, `Becoming/WhatLasts.lean` | `classUnceasing_needs_fed_from_beyond` calls `Flow.fed_from_beyond` directly; `deficit_ends_classUnceasing` joins `below_of_deficit_within`, `family_stays_below_at`, and `family_ends_below_at`; `WhatLasts` stands as complementary plural-loop reference in the core ledger |
| **Model–World Boundary (B5)** | `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, `sound_prefix_monitor_passes_bad` | `Becoming/FinitePrefixFirewall.lean` | `finite_prefix_cannot_certify_classUnceasing` calls `agree_refutes_exact_classifier` |
| **Is–Ought Boundary (B6) & L3 Blindness** | `Becoming.Kernel.Modal.ParamIndep`, `ParamIndep.cannot_entail`, `merged_reads_alike`, `widening_refines_separates` | `Becoming/Kernel/Modal.lean` | `dynamics_not_entails_stewardship` calls `ParamIndep.cannot_entail`; `l3_lossy_summary_blind` calls `merged_reads_alike` |
| **Mediated vs. One-Way Return** | `Becoming.DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked` | `Becoming/DownstreamConcernAndMediatedReturn.lean` | Cited in topic docs & ledger; `StructuralRecurrence` stays concise and avoids duplicating tripartite models |
| **Lexicon `命` & Atlas `动`** | `命 := 非自选所能更之先限与外际定分` (`gap_unsaid`, `fed_from_beyond`); `动 := 态入际而异于先态` (`«有后»`) | `theories/becoming/daoli/DAOLI-WISDOM-LEXICON.zh.md`, `DAOLI-GLYPH-ATLAS.zh.md` | Anchors `命` and `动` in the 7-character `公 ⇄` bridge (`同位异命`) |

## 2. Genuine Formal Gaps Filled in Phase 2

1. **Cross-carrier class recurrence with distinct contextual realizations (B1 — *live different lives* / `同位异命`):**
   `Becoming.Arising` quantifies over `∃ f, W.Arises t f` without factoring formations through an invariant class `cls : F → S` paired with a changing contextual realization `ctx : Nat → F → Ctx` (`ctx t₁ f₁ ≠ ctx t₂ f₂`). `StructuralRecurrence.Core` defines `ClassArises`, `ClassUnceasing`, and `DiverseReinstantiation` and links them directly to `Becoming.Web.Unceasing`.
2. **Memoryless cross-carrier writeback contrast witness (B2):**
   Explicit `Type 0` two-carrier (`cA ≠ cB`) witness showing zero private memory carried from `cA` to `cB`, yet `cA`'s preservation vs. drainage of the shared condition determines whether `cB` subsequently arises in a distinct context (`preservingWeb` vs. `drainingWeb`).
3. **5-rung Generative Vitality Spectrum (`L0–L4`) strict separation (B7):**
   Explicit `VitalityProfile` tying each rung to `生` (`L0` abiding → `L1` open flux → `L2` mutual renewal → `L3` summary-based policy → `L4` reflective capture revision), proving `L4 → L3 → L2 → L1 → L0`, connecting `L3` blindness directly to `Kernel.Modal.merged_reads_alike`, and constructing inhabited `Type 0` separation witnesses `l0_not_entails_l1` through `l3_not_entails_l4` plus `l3_blind_vs_l4_separates_witness`.
4. **Explicit Conditional Stewardship Bridge & Firewall Witnesses (B3, B5, B6):**
   `conditional_stewardship_bridge` proves that any course keeping a depleted family still from `T` onward refutes any goal entailing `ClassUnceasing`, paired directly with `ParamIndep.cannot_entail` so dynamics never entails wanting (`W2`).
