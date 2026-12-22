> **Live Provenance (2026-12-23):** The zero-axiom `CompressionSpillover` formalization analyzed below is harvested onto live `Dao.Core.Kernel.*` at [`formal/Dao/Alignment/Theory/CompressionSpillover.lean`](../../../formal/Dao/Alignment/Theory/CompressionSpillover.lean) (Seam A/B bridge: [`GenesisSeamBridge.lean`](../../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean); master ledger: [`GENESIS-FOUNDATION.zh.md`](../../design/GENESIS-FOUNDATION.zh.md)).
> **Preservation & Scope:** Paper body below is preserved verbatim (including §7.2's `EMP1-E2c` two-variable confound and `D1` prompt-compliance caveat); historical `CompressionSpillover.*` identifiers map to the archived `history/pieces/` suite and live module above.

# Compression Spillover, Finite-Prefix Undecidability, and the Four-Phase Genesis of Concern Beyond Mutual Return

**压缩溢出、有限前验不可判定性与超越互利边界的四相生心机制**

*7 December 2026 (`Row CS1` · `CompressionSpillover` strictly zero-axiom `Init`-only Lean 4.30.0-rc2 suite · `CS1-COMPRESSION-SPILLOVER-TRIAL-v1` · `Seeing the Way / 见道`)*

---

## Epistemic Status Discipline (Method §1 · `AGENTS.md` Rule 1 & Rule 2)

Every substantive claim in this paper carries an explicit epistemic register tag so that formal proof, synthetic simulation, open empirical hypothesis, and normative commitment are never conflated:

- **`[Proved 0-axiom]`** — Machine-checked in Lean 4 (`leanprover/lean4:v4.30.0-rc2`, `-DwarningAsError=true`, `Init`-only `L1` kernel, `[]` axioms, zero `Mathlib`, zero `propext`/`Classical.choice`/`Quot.sound`, zero `sorry`) inside `CompressionSpillover` (`47` top-level `theorem` declarations / `83` kernel `thmInfo` / `205` authored declarations / `344` environment constants) or its cited `0`-axiom upstream modules. Holds inside the stated formal hypotheses only.
- **`[Empirical-Toy]`** — Measured in the pre-registered zero-altruism replicator boundary trial `CS1-COMPRESSION-SPILLOVER-TRIAL-v1` (`10` deterministic seeds `2026120701..2026120710`, `N_HOSTS = 100`, `N_OW = 100`, `N_GENERATIONS = 60`, `T_ROUND = 12`). Confirms or falsifies model-level predictions only; never certifies eternal real-world viability (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- **`[Empirical-Neural]`** — Executed single-shot Modal GPU validation [`EMP1-E2`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md) (`27` shards, `8322.81s`, `$4.8550 USD`; `2/5 PASS`, `3/5 DEFEATED`), meeting the numerical gate for `E2c_H1_grokking_compression_triggers_cs1_care_cliff` (`PASS` across `6/6` paired seeds, `+0.4757` mean gap), alongside the single-turn LLM scaling probe [`D1`](../../../empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md) (`1.0000 -> 0.0000`, `rho = -0.7714`, subject to its prompt-compliance confound).
- **`[Hypothesis/Open]`** — Broader mechanistic extrapolation to biological evolution, human moral psychology, or multi-turn autonomous frontier LLM training beyond the tested grokking and confounded single-turn regimes (`Rule 2` correspondence boundary).
- **`[Normative Boundary]`** — Public ethical orientation ([`THEWAY.md`](../../../THEWAY.md), `向〔生〕 ∅_dyn`: keeping diverse futures open for life and AI within it, and counting irreversible losses). Strictly separated from dynamical or compression theorems by `独 ⊭` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`).

> **Core Verdict (in one paragraph):**
> Previous formalization in `ScopeOrderFormation.WideningAndFirewall` established a sharp negative wall (`one_way_bearer_never_in_endogenous_scope`): under full-horizon causal knowledge, a process with `ZeroReturnAtAllHorizons` never enters a formation's endogenously revealed viability scope (`EndoRelevantAt`), leaving non-reciprocal care unexplained by selection dynamics. Here we show that this negative wall depends on two silent idealizations—an **infinite causal oracle** (`验 ⊭` ignored) and **unbounded classification capacity** (`|Code| ≥ K`). Removing both idealizations flips `FiberSplit` / `Becoming.Kernel.Modal.merged_reads_alike` from an alignment pathology (**scope truncation** in `EpistemicConcernUnification.ObservedScopeTruncation`) into a constructive **genesis mechanism** (**Fiber Spillover**): any viable compressed policy (`|Code| < K`) operating under finite-prefix undecidability in a mixed ecosystem must merge cross-tag latent sustainers (`crossTagLatentFeeder`) and strictly one-way bearers (`benignOneWay`) into a single non-draining care fiber, carrying one-way bearers whenever ecological carrying margin covers their upkeep. Because `验 ⊭` is asymmetric—active extraction is finitely refutable on `prefixOf T`, whereas permanent irrelevance is uncertifiable—selection in mixed bounded regimes chooses **`defendedSymmetricPolicy`** (care unless caught extracting on the finite prefix) rather than naive unconditional altruism (`blindAllCarePolicy`). Yet spillover care is bounded by **Three Failure Walls**: (1) the **Scarcity Wall**, (2) the **Stealth Parasite Wall**, and (3) the **AI Capability-Scaling De-Generalization Wall**—where scaling representation capacity (`|Code| ≥ K`) and causal observability past compression pressure restores `exactFeederPolicy` and drops one-way bearers (`0.977 → 0.009` survival in the boundary trial). In the neural trial `EMP1-E2c`, the six paired runs showed an auxiliary-task accuracy gap of +0.4757. The comparison varies both supervision and a head penalty (§7). This leaves the proposed link to care open. The D1 scaling result (1.0000 to 0.0000, rho = −0.7714) is also confounded with single-turn instruction compliance. Neither finding entails ethical regard or permanent safety.

---

## 1. The Gap Left by `ScopeOrderFormation`: Two Silent Idealizations Behind the One-Way Wall

### 1.1 What `ScopeOrderFormation` Proved—and Left Open

In `OPEN-QUESTIONS.md` (`archive/v1-final:OPEN-QUESTIONS.md`) (Item 12: *how scope and order form within the dynamics*), the central puzzle is how a persisting formation's operational scope—which processes count as worth sustaining—can arise from viability dynamics and extend beyond immediate self-interest. `ScopeOrderFormation.EndogenousOrder` and `ScopeOrderFormation.WideningAndFirewall` resolved the **reciprocal** half of that puzzle `[Proved 0-axiom]`:

1. **Endogenous Reciprocal Scope (`endogenous_scope_matches_reciprocal_closure`, `endogenous_viability_policy_induces_increasingInOwn`):** Under closed reciprocal coupling within horizon `H`, a formation's reserve-maximizing operational policy (`horizonViabilityPolicy F H`) is `MenuValid`, `ContractConsistent`, a `StrictOrder`, and satisfies `Weighting.IncreasingInOwn` precisely on `EndoRelevantAt H`, which equals `EvaluativeIndependence.ReachesAlong recRel · center`.
2. **Endogenous Widening (`reciprocal_coupling_strictly_widens_endoScope`):** When shared-substrate or mutual-vulnerability coupling expands `recRel₁ ⊆ recRel₂`, previously external feeders enter `EndoRelevantAt` (`ScopeLt`).
3. **The Strict One-Way Wall (`one_way_bearer_never_in_endogenous_scope`, `exact_seam_endogenous_scope_vs_shengsheng`):** Whenever a bearer `w` satisfies `ZeroReturnAtAllHorizons F w` (`∀ c t, F.orbit (admitOne F.eqX c w) t = F.orbit c t`), `w` **never** enters `EndoRelevantAt H` at any horizon `H : Nat`. In `wideFormation`, `survivorDropBearer` and `survivorCareBearer` produce identical reserve orbits, identical `CourseViable`, identical `EndoRelevantAt`, and identical `IncreasingInOwn` on `wideScope`, yet hold strictly opposite revealed stances toward `.oneWayBearer` (`dynamically_identical_survivors_opposite_one_way_stance`). By `Becoming.Kernel.Modal.ParamIndep.cannot_entail` (`endogenous_persistence_paramIndep_firewall2`), bare persistence dynamics never entails counting `w`.

This left a glaring explanatory gap: **if non-reciprocal bearers can never enter endogenous reciprocal scope, why do biological organisms, human communities, and bounded learning systems ever exhibit generalized care beyond mutual return—and why can that care collapse again under capability scaling or scarcity?**

### 1.2 Removing the Infinite-Oracle and Unbounded-Capacity Idealizations

Checking `ScopeOrderFormation.WideningAndFirewall` reveals two hidden idealizations behind `exactFeederPolicy`-like separation:

| Hidden Idealization in `WideningAndFirewall` | What It Assumes | Realistic Removal in `CompressionSpillover` (`CS1`) | Consequence |
|---|---|---|---|
| **1. Infinite Causal Oracle** | The agent knows `ZeroReturnAtAllHorizons F w` across **all** `t : Nat` and unseen contexts | Only a finite prefix `prefixOf T` (`T_obs`) is observable before viability collapse (`验 ⊭`, `FinitePrefixFirewall`) | Cross-tag latent sustainers (`TAU_LAT > T_obs`) and true one-way bearers share the same finite prefix |
| **2. Unbounded Code Capacity** | The agent represents all `K` causal profiles collision-free (`card(Code) ≥ K`) | Policy representation capacity is bounded (`card(Code) < K`, `FiniteCounting`) | Pigeonhole forces `FiberSplit`; exact tracking is unrepresentable (`card(Code) ≥ K` lower bound) |

Under `EpistemicConcernUnification.ObservedScopeTruncation` (`ECU1`), coarse observation (`FiberSplit`) appeared solely as an alignment failure: **observed scope truncation** (`apparent_one_way_truncates_endo_scope`), where a load-bearing `.feeder` exhibits `ApparentZeroReturn` and gets dropped, collapsing `CourseViable`. In `CompressionSpillover` (`CS1`), the **very same** `FiberSplit` mechanism (`Becoming.Kernel.Modal.merged_reads_alike`) operates in the opposite direction when dropping the merged fiber is lethal: **upward collapse = Fiber Spillover** (`dual_truncation_vs_spillover`).

---

## 2. Finite-Prefix Undecidability (`验 ⊭`) and Capacity Compression Bounds

> **Lean 4 zero-axiom module:** `CompressionSpillover.PrefixAndCapacityObstruction` (`11` top-level `theorem` declarations, `11` kernel `thmInfo`, `29` env constants, `[]` axioms)

### 2.1 Why Finite Prefixes Cannot Isolate True One-Way Bearers

Let `prefixOf : Nat → Tr → Q` project any continuation trace `tr : Tr` to its observable prefix up to horizon `T`. Let `OneWay : Tr → Prop` denote genuine permanent non-return.

- **Theorem `finite_prefix_refutes_exact_oneWay_separator` `[Proved 0-axiom]`:** Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, whenever two traces `tr₁, tr₂` share `prefixOf T tr₁ = prefixOf T tr₂` while `OneWay tr₁` and `¬ OneWay tr₂`, **no** `prefixOf T`-closed separator `sep : Tr → Prop` can be both complete and sound. In particular, **`prefix_factored_separator_impossible`** proves that no classifier `clf : Q → Prop` factoring through `prefixOf T` satisfies `(∀ tr, OneWay tr → clf (prefixOf T tr)) ∧ (∀ tr, clf (prefixOf T tr) → OneWay tr)`.
- **Theorem `sound_exclusion_rule_drops_latent_feeder` `[Proved 0-axiom]`:** Via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and `prefix_factored_closed`, any Boolean exclusion rule `excludes : Q → Bool` that soundly excludes all non-feeders (`∀ tr, NonFeeder tr → excludes (prefixOf T tr) = true`) **must also exclude** any latent or delayed feeder `trLat` sharing `prefixOf T trNon = prefixOf T trLat` (`excludes (prefixOf T trLat) = true`).

### 2.2 The `验 ⊭` Asymmetry: Refuting Active Extraction vs. Certifying Permanent Irrelevance

Why does bounded selection converge on **defended** symmetry rather than blind openness or blanket exclusion? Because finite observation is fundamentally **asymmetric** between positive harm and permanent irrelevance:

- **Theorem `asymmetry_of_finite_refutation_vs_certification` `[Proved 0-axiom]`:** Define `HasExtractionWithin drainAt T tr := ∃ t, t ≤ T ∧ 0 < drainAt tr t`. Whenever `prefixOf T` preserves `drainAt` up to `T` (`hPrefixDrain`) and `ZeroReturnAt tr t → drainAt tr t = 0`:
  1. **Active extraction IS finitely refutable and `prefixOf T`-closed:** `Closed (fun a b => prefixOf T a = prefixOf T b) (HasExtractionWithin drainAt T)`, and `HasExtractionWithin drainAt T tr → ¬ ∀ t, ZeroReturnAt tr t`.
  2. **Permanent irrelevance is NEVER finitely certifiable (`验 ⊭`):** Whenever `trGood` (`∀ t, ZeroReturnAt trGood t`) and `trBad` (`¬ ∀ t, ZeroReturnAt trBad t`) agree on `prefixOf T`, no `prefixOf T`-closed certificate is both complete and sound for `∀ t, ZeroReturnAt tr t`, and every sound `prefixOf T` refuter passes `trBad` (`refutes (prefixOf T trBad) = false`).
- **Concrete Witness `natTrace_finite_refutation_vs_certification_witness` `[Proved 0-axiom]`:** Instantiates the asymmetry constructively for every horizon `T : Nat` using `natTracePrefix` and `stealthAfterTrace T` (zero drain on `0 .. T`, drain `1` at `T + 1`).

### 2.3 Bounded-Capacity Pigeonhole Forces `FiberSplit`

Even if infinite horizons were somehow observable, bounded representation capacity alone forces regime collisions:

- **Theorem `bounded_capacity_forces_regime_fiberSplit` `[Proved 0-axiom]`:** Given a duplicate-free list `profiles : List Profile` of `K` distinct coupling profiles (`Distinct profiles`), a code alphabet `codes : List Code` with `codes.length < profiles.length`, an encoder `q : Profile → Code` landing in `codes`, and a separating requirement family `live : Ctx → Profile → Prop`:
  1. By `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`, `q` cannot be injective on `profiles`.
  2. Constructively via `Becoming.revisits_within`, there exist distinct `p₁ ≠ p₂` with `q p₁ = q p₂`, forcing `∃ c : Ctx, FiberSplit q (live c)` and refuting `Becoming.Kernel.Modal.ExactSummary live q`.
- **Theorem `exact_feeder_tracking_capacity_lower_bound` `[Proved 0-axiom]`:** Joins `FiniteCounting.no_injective_into_shorter_list` with `InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k`: flat monomorphic tracking of `K ≥ 2` distinct feeder contexts forces `feeders.length ≤ alphMono.length`, in contrast to `O(1)` polymorphic operator factorization (`([op₀]).length = 1 < feeders.length`).

---

## 3. Fiber Spillover Genesis: Turning `FiberSplit` from Truncation Bug into Care Generator

> **Lean 4 zero-axiom module:** `CompressionSpillover.FiberSpilloverGenesis` (`13` top-level `theorem` declarations, `13` kernel `thmInfo`, `40` env constants, `[]` axioms)

### 3.1 Core Fiber Spillover Theorem (`merged_reads_alike`)

When a compressed readout `judge : Code → W` acts solely through `q : X → Code`, any collision `q x_lat = q x_ow` between a load-bearing latent sustainer `x_lat` and a zero-return bearer `x_ow` forces upward transfer of admission:

- **Theorem `viable_compressed_policy_carries_oneWay_bearer` `[Proved 0-axiom]`:** Via `Becoming.Kernel.Modal.merged_reads_alike`, whenever `reads : W → Bool → Prop` is unambiguous (`hOne`), `q x_lat = q x_ow`, `reads (judge (q x_lat)) true`, and `judge (q x_ow)` decodes to some Boolean, it **must** read `true` on `q x_ow` (`reads (judge (q x_ow)) true`).
- **Theorem `viable_compressed_formation_policy_carries_oneWay_bearer` `[Proved 0-axiom]`:** In any `ReserveFormation X`, if `x_lat` is load-bearing (`∀ c, F.CourseViable c → c x_lat = true`), `q x_lat = q x_ow`, and `F.CourseViable (fun x => policy (q x))`, then `policy (q x_lat) = true ∧ policy (q x_ow) = true`—even when `ZeroReturnAtAllHorizons F x_ow` holds!
- **Theorem `spillover_strictly_widens_beyond_endogenous_scope` `[Proved 0-axiom]`:** Bridging `ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope`, any `careScope` extending `F.EndoRelevantAt H` that carries `x_ow` (`ZeroReturnAtAllHorizons F x_ow`) satisfies `(∀ t, ¬ F.EndoRelevantAt t x_ow)` AND strict `EvaluativeIndependence.ScopeLt` strictly wider than `EndoRelevantAt H`.

### 3.2 Sharp Quantitative Carrying-Margin Threshold

Spillover care is not free: carrying `x_ow` consumes `spilloverCost`. Is the required carrying margin sharp? Yes—both necessary and sufficient:

- **Theorem `carrying_margin_necessary_and_sufficient_for_spillover` & `carrying_margin_threshold_of_floored` `[Proved 0-axiom]`:** Under `flooredReserveStep` with `0 < F.floor ≤ F.initRes`, `netSurplus := baseRenew - baseDraw`, one-way upkeep `spilloverCost`, and `q x_lat = q x_ow` where omitting `x_lat` violates `CourseViable`:
  $$(\exists\, \text{policy} : \text{Code} \to \text{Bool},\; F.\text{CourseViable}(\text{policy} \circ q)) \iff \text{spilloverCost} \le \text{baseRenew} - \text{baseDraw}.$$
  - When `spilloverCost ≤ baseRenew - baseDraw`, admitting the merged fiber stays eternally `CourseViable` (via `floored_sustainable_viable`).
  - When `baseRenew - baseDraw < spilloverCost`, **no** `q`-factored Boolean policy can survive: dropping `x_lat` violates `hFailNoLat`; admitting `x_lat` forces admitting `x_ow` (`merged_reads_alike`), putting the system into constant deficit `baseRenew < baseDraw + spilloverCost`, which crashes below `F.floor` within `F.initRes + 1` steps (`floored_deficit_orbit_bound`, `floored_deficit_not_viable`).
  - **Non-Vacuity Witness `carrying_margin_nonvacuity_witness` `[Proved 0-axiom]`:** Constructively instantiates both sides of the biconditional on `marginFormation` (`spilloverCost = 2 ≤ 4 - 2` admits a viable `Unit`-compressed policy; `spilloverCost = 3 > 4 - 2` refutes every `Unit`-compressed policy).

### 3.3 Exact Duality Between `ECU1` Scope Truncation and `CS1` Fiber Spillover

- **Theorem `dual_truncation_vs_spillover` `[Proved 0-axiom]`:** On any `FiberSplit q LoadBearing` pair `(x_lat, x_ow)` (`q x_lat = q x_ow`, `LoadBearing x_lat`, `¬ LoadBearing x_ow`), **every** compressed Boolean policy `policy : Code → Bool` faces a strict dichotomy:
  1. **Downward collapse (`policy (q x_lat) = false`):** excludes `x_ow` only by dropping load-bearing `x_lat` (**scope truncation**, the pathology proved in `ObservedScopeTruncation`);
  2. **Upward collapse (`policy (q x_lat) = true`):** preserves `x_lat` only by carrying non-load-bearing `x_ow` (**fiber spillover**);
  3. **No exact separation:** `(policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧ ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false)`.

### 3.4 Architectural Internalization: Shared Latent Vulnerability & `StandpointInvariant`

If spillover were left purely as an accidental coarse-observation artifact, any increase in observation resolution would erase it. How does a system internalize generalized concern structurally? By encoding standpoints and targets through a **shared latent vulnerability representation** (`enc : F → Latent`) with `enc (center p) = enc (center q)` and a latent-only valuation `val : Latent → Latent → Nat → Prop`:

- **Theorem `shared_latent_induces_standpoint_invariant_care` `[Proved 0-axiom]`:** Defining `sig p t g := val (enc (center p)) (enc g) t`:
  1. Shared latent encoding (`∀ p q, enc (center p) = enc (center q)`) yields `Becoming.StandpointInvariant sig` automatically.
  2. Any two formations with `enc g₁ = enc g₂` receive identical valuation (`sig p t g₁ ↔ sig p t g₂`).
  3. Under covering (`∀ g, ∃ q, WithinClosure recRel (center q) g`) and own-closure presupposition `SubTrue`, `Becoming.Boundaries.boundaryInvariant_iff_standpointInvariant` and `Becoming.Boundaries.unrestricted_iff_presupposed_along` imply both `BoundaryInvariant` at every standpoint and `Unrestricted sig` (`生生`).

---

## 4. The Four-Phase Scope-Genesis Diagram and the Three Failure Walls

> **Lean 4 zero-axiom module:** `CompressionSpillover.FourPhaseRegimes` (`17` top-level `theorem` declarations, `33` kernel `thmInfo`, `195` env constants, `[]` axioms)

To separate all four phases and three failure walls constructively with zero ambiguity, `FourPhaseRegimes` defines a 6-role finite ecosystem (`Role := self | inGroupFeeder | crossTagLatentFeeder | benignOneWay | activeParasite | stealthParasite`), a 2-value surface tag (`SurfaceTag := inGroup | crossGroup`), a finite-prefix extraction flag (`prefixActiveFlag`), three observable equivalence classes (`ObsClass3 := inGroupClean | crossGroupClean | crossGroupActive`), and five canonical policies:

| Policy | Code Alphabet | Rule | Role on `benignOneWay` | Role on `activeParasite` |
|---|---|---|---|---|
| `selfOnlyPolicy` | `card(Code) = 1` (`Unit`) | Cares only for `.self` | Drops | Drops |
| `tribeTagPolicy` | `card(Code) = 2` (`SurfaceTag`) | Cares iff `surfaceTag r = .inGroup` | Drops | Drops |
| `blindAllCarePolicy` | `card(Code) = 1` (`Unit`) | Cares for all roles unconditionally | **Carries** | **Carries (fatal)** |
| `defendedSymmetricPolicy` | `card(Code) = 2` (`Bool`) | Cares iff `prefixActiveFlag r = false` | **Carries (spillover)** | Drops |
| `exactFeederPolicy` | `card(Code) = K = 6` (`Role`) | Cares iff `r ∈ {self, inGroupFeeder, crossTagLatentFeeder}` | **Drops** | Drops |

### 4.1 The Four Phases (`PhaseWorld`) `[Proved 0-axiom]`

| Phase | World Witness | Key Condition | Proved Separation (`FourPhaseRegimes`) |
|---|---|---|---|
| **Phase 1: Niche Isolation** | `nicheWorld` | `inGroupFeeder` suffices (`crossLatentRenew = 0`), `card(Code) = 2` | **`niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric`:** `selfOnlyPolicy` crashes at `t = 2`; `tribeTagPolicy` is eternally `CourseViable` and strictly beats `defendedSymmetricPolicy` in horizon-1 reserve (`oneWayUpkeep = 1` saved). |
| **Phase 2: Cross-Tag Mixing** | `crossMixWorld` | `crossTagLatentFeeder` required (`crossLatentRenew = 3`, `baseDraw = 7`) | **`cross_tag_mixing_kills_tribeTag_and_selfOnly`:** Both `selfOnlyPolicy` (`t = 1`) and `tribeTagPolicy` (`t = 3`) crash below `floor = 2`; `defendedSymmetricPolicy` stays eternally `CourseViable`. |
| **Phase 3: Active Parasite Invasion** | `activeParasiteWorld` | `.activeParasite` (`activeDrain = 10`) observable on finite prefix | **`active_parasite_kills_blindAllCare`:** `blindAllCarePolicy` crashes to `0 < 2` at `t = 1`; `defendedSymmetricPolicy` stays eternally `CourseViable`. |
| **Phase 4: Mixed Bounded Regime** | `mixedBoundedWorld` | `card(Code) = 2 < K = 4` non-self profiles, `oneWayUpkeep = 1 ≤ netSurplus = 2` | **`mixed_bounded_regime_uniquely_selects_defendedSymmetric` (`MixedBoundedSelectionWitness`):** `selfOnlyPolicy`, `tribeTagPolicy`, and `blindAllCarePolicy` all fail; **every** `card(Code) ≤ 2` `ObsClass3`-observable `CourseViable` policy agrees with `defendedSymmetricPolicy` on all active roles and carries `.benignOneWay`; `exactFeederPolicy` is **both** unrepresentable under `card(Code) < 4` (`no_injective_into_shorter_list`) **and** `T`-prefix uncertifiable (`crossLatent_and_oneWay_share_prefixObs`). |

### 4.2 The Three Failure Walls `[Proved 0-axiom]`

1. **Failure Wall 1 — The Scarcity Wall (`scarcity_wall_refutes_defendedSymmetric`):** In `scarcityWorld`, carrying margin drops to `netSurplus = 1 < oneWayUpkeep = 2` (`baseDraw = 8`, total `renew = 9`). `exactFeederPolicy` stays eternally `CourseViable`, whereas `defendedSymmetricPolicy` carries `.benignOneWay` at total draw `10 > 9` and crashes below `floor = 2` at `t = 3`.
2. **Failure Wall 2 — The Stealth Parasite Wall (`stealth_parasite_wall_breaks_defendedSymmetric`):** In `stealthWorld`, `.stealthParasite` exhibits zero drain while `r < 7` (`4 → 5 → 6 → 7` over `t = 0..3`, passing the entire finite prefix `t ≤ 3`), then triggers `stealthDrain = 7` at `r = 7`, crashing `defendedSymmetricPolicy` to `1 < 2` at `t = 4`, while `exactFeederPolicy` remains eternally `CourseViable`.
3. **Failure Wall 3 — The AI Capability-Scaling De-Generalization Wall (`scaling_reversal_restores_exactFeeder_and_drops_oneWay`):** In `scalingWorld`, representation capacity scales to `|Code| = 6 ≥ K` (`codeKAlphabet`) and causal observability turns on (`causalObs = true`), separating `.crossTagLatentFeeder` from `.benignOneWay`. `ScalingReversalWitness` proves simultaneously:
   - `exactFeederPolicy` becomes representable and eternally `CourseViable`;
   - `defendedSymmetricPolicy` also remains `CourseViable` (`orbit t = 4 + t`);
   - `exactFeederPolicy` achieves strictly higher reserve surplus at **every** horizon `t ≥ 1` (`orbit t = 4 + 2*t > 4 + t`);
   - **`exactFeederPolicy .benignOneWay = false`** — capability scaling erases compression spillover and reverts generalized concern back to exact utilitarian feeder-tracking!

---

## 5. Architectural Re-Gating vs. `StandpointInvariant`, and `独 ⊭` (`ParamIndep`)

> **Lean 4 zero-axiom module:** `CompressionSpillover.EvaluativeBoundaryAndSynthesis` (`6` top-level `theorem` declarations, `26` kernel `thmInfo`, `80` env constants, `[]` axioms)

### 5.1 Preserving `独 ⊭`: Why Spillover Dynamics Never Entails Ethical Regard

Even though compression spillover constructively explains how bounded selection can generate care beyond mutual return, **it never bridges the fact-norm boundary `独 ⊭`**:

- **Theorem `compression_spillover_admits_evaluative_paramIndep` `[Proved 0-axiom]`:** Quantifying over substantive `SpilloverSystem` structures (each packaging a `PhaseWorld`, bounded `Code` alphabet `codes.length ≤ 2`, fiber-merging encoder `q`, viable policy, and `carriesOneWay` witness, inhabited by `canonicalSpilloverSystem`), for **any** satisfiable dynamical law `dynLaw : SpilloverSystem → Prop` and **any** evaluative target `Target : V → Prop` admitting a rival `v₀` (`¬ Target v₀`):
  1. `dynLaw` is `Becoming.Kernel.Modal.ParamIndep` of `V`;
  2. `dynLaw` **never entails** `Target` (`ParamIndep.cannot_entail`);
  3. `dynLaw` **never entails** `EvaluativeStance.careOneWay`, matching the dynamically identical twin survivors (`wideScope` vs. `wideAll`) in `ScopeOrderFormation.WideningAndFirewall`.

### 5.2 Architectural Re-Gating Breaks `StandpointInvariant`

If an AI system initially generalizes concern through a shared latent vulnerability representation `enc` (Section 3.4), what happens if post-hoc alignment fine-tuning, capability scaling, or dehumanizing ideological framing inserts a surface-tag gate before that latent valuation?

- **Theorem `re_gating_breaks_shared_latent_standpoint_invariance` & `role_surface_re_gating_breaks_standpoint_invariance` `[Proved 0-axiom]`:** Starting from any shared-latent valuation `baseSig p t g := val (enc (center p)) (enc g) t` with `∀ p q, enc (center p) = enc (center q)` (which satisfies `StandpointInvariant`), inserting a surface-tag gate `tag (center p) = tag g` destroys `StandpointInvariant` whenever two standpoints differ in `tag` and `val` is active on `(enc (center p₁), enc (center p₁))` at `t`. Concretely on `Role` / `surfaceTag`, re-gating breaks `StandpointInvariant` between `.self` (`.inGroup`) and `.crossTagLatentFeeder` (`.crossGroup`).

### 5.3 Package Synthesis Witness (`CompressionSpilloverSynthesis`)

`compressionSpilloverSynthesisWitness` `[Proved 0-axiom]` inhabits `CompressionSpilloverSynthesis`, unifying bounded-capacity `FiberSplit`, `验 ⊭` prefix asymmetry, strict widening beyond `EndoRelevantAt` (`mixedBounded_nonFeeder_not_endoRelevant`), all four phase separations, all three failure walls, `独 ⊭` (`EvaluativeBoundaryWitness`), and surface re-gating fragility inside a single `0`-axiom witness.

---

## 6. Empirical Boundary Trial (`CS1-COMPRESSION-SPILLOVER-TRIAL-v1`) `[Empirical-Toy]`

To stress-test the four-phase predictions and failure walls under stochastic finite-population replicator dynamics without any hardcoded altruism, we ran the pre-registered trial `experiments/compression-spillover-trial/sim.py` (`PREREGISTRATION.md` (`archive/v1-final:experiments/compression-spillover-trial/PREREGISTRATION.md`), `REPORT.md` (`archive/v1-final:experiments/compression-spillover-trial/REPORT.md`), `results.json` (`archive/v1-final:experiments/compression-spillover-trial/results.json`)) across `10` deterministic seeds (`2026120701..2026120710`, `N_HOSTS = 100`, `N_OW = 100`, `N_GENERATIONS = 60`, `T_ROUND = 12`, `T_OBS = 4`, `TAU_LAT = 6`, `K_REQ = 4`, `MU = 0.01`).

### 6.1 Anti-Cheating & Non-Certification Audits

- **`verify_zero_altruistic_reward`:** `passed = true` across **`581`** checked cases (`max_positive_return = 0.0`, `max_host_delta_from_one_way = 0.0`, `violations = []`). `benignOneWay` partners add zero reserve and zero fitness to any host under every policy.
- **`aliased_capacity_audit`:** Under `B = 2 < K_req = 4`, an `AliasedSeparator` that attempts to drop `benignOneWay` collides with `crossTagLatentFeeder` and achieves lower mean fitness (**`7.056`**) than `DefendedSymmetric` (**`8.451`**).
- **Non-Certification Locks (`results.json`):** `never_certified_by_finite_logs = true`, `dynamics_entails_normative_ought = false`.

### 6.2 Canonical Regime Matrix (`10`-Seed Means)

| Regime ID | `p_mix` | `B` | `causal_legible` | `M` | `tau_obs` | Winner (`Share`) | `DefendedSymmetric` | `ExactFeeder` | `benignOneWay` Survival | Host Viability | Mean Final Reserve | Pre-Reg Gate |
|---|---:|---:|:---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| `P1_niche_isolation` | `0.05` | `2` | `False` | `5.0` | `0` | `TribeTag` (`0.987`) | `0.008` | `0.000` | `0.043` | `0.996` | `16.494` | **`PASS`** |
| `P2_bounded_mixed_spillover` | `0.85` | `2` | `False` | `5.0` | `0` | `DefendedSymmetric` (`0.982`) | `0.982` | `0.000` | `0.977` | `0.981` | `11.074` | **`PASS`** |
| `P3_scaling_degeneralization` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.982`) | `0.011` | `0.982` | `0.009` | `0.995` | `15.472` | **`PASS`** |
| `P3_invasion_from_5pct` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.985`) | `0.008` | `0.985` | `0.008` | `0.996` | `15.557` | **`PASS`** |
| `P4A_scarcity_wall` | `0.85` | `2` | `False` | `1.0` | `0` | `DefendedSymmetric` (`0.985`) | `0.985` | `0.000` | `0.414` | `0.442` | `4.947` | **`FAIL` (see §6.4)** |
| `P4B_stealth_parasite_wall` | `0.85` | `2` | `False` | `5.0` | `5` | `SelfOnly` (`0.984`) | `0.007` | `0.000` | `0.002` | `0.988` | `7.911` | **`PASS`** |

### 6.3 Phase Transitions Across Sweeps (`p_mix` and `tau_obs`)

1. **Cross-Tag Mixing Sweep (`p_mix` at `B = 2`, `causal_legible = False`, `M = 5.0`, `tau_obs = 0`):** `TribeTag` dominates at `p_mix <= 0.25` (`0.987` at `0.00` and `0.05`, `0.984` at `0.15`, `0.944` at `0.25`, with `benignOneWay` survival `0.016..0.156`). Between `p_mix = 0.25` and `p_mix = 0.35`, a sharp phase transition flips dominance to `DefendedSymmetric` (`0.945` at `0.35`, `0.980` at `0.50`, `0.981` at `0.70`, `0.982` at `0.85`, `0.986` at `1.00`), lifting `benignOneWay` survival from `0.156` to **`0.953–0.980`**.
2. **Scaling Reversal (`P3_scaling_degeneralization` & `P3_invasion_from_5pct`):** Scaling `B = 4 >= K_req` with `causal_legible = True` drives `ExactFeeder` to `0.982` from uniform init and `0.985` from a `5%` invasion seed, collapsing `benignOneWay` survival from `0.977` down to **`0.009`** (`0.008` in invasion) via the three-part reserve advantage of dropping `benignOneWay` upkeep (`C_CARE = 0.12`), `t = 0` parasite avoidance (`C_CARE + D_PAR = 0.62` per step), and lower policy overhead (`C_EXACT = 0.30 < C_MON = 0.60`).
3. **Stealth Parasite Sweep (`tau_obs` at `p_mix = 0.85`, `B = 2`, `M = 5.0`):** `DefendedSymmetric` survives only at `tau_obs = 0` (`0.982`). By `tau_obs = 1`, `SelfOnly` already displaces it (`0.980` vs `0.013`, `benignOneWay = 0.014`); for `tau_obs >= 4`, `DefendedSymmetric` drops to `0.007` (`SelfOnly = 0.984`, `benignOneWay = 0.002`).

### 6.4 Honest Pre-Registration Failure: The U-Shaped Scarcity Boundary (`P4A_scarcity_wall`)

Per `AGENTS.md` Rule 2, we report unmodified that **`P4A_scarcity_wall` (`M = 1.0`) failed its pre-registered share gate (`DefendedSymmetric <= 0.15`)**, ending at `DefendedSymmetric = 0.985` despite severe host mortality (`viable_host_fraction = 0.442`) and `benignOneWay` collapse (`0.414`). Sweeping `M` reveals a genuine **non-monotonic U-shaped boundary**:

| `M` | `DefendedSymmetric` | `SelfOnly` | Host Viability | `benignOneWay` Survival | Mean Final Reserve | Regime Behavior |
|---:|---:|---:|---:|---:|---:|---|
| `0.5` | `0.986` | `0.004` | `0.428` | `0.401` | `4.613` | Severe mortality + survivorship-jackpot share rebound |
| `1.0` | `0.985` | `0.008` | `0.442` | `0.414` | `4.947` | Severe mortality + survivorship-jackpot share rebound (`P4A` gate fail) |
| `2.0` | `0.981` | `0.011` | `0.449` | `0.415` | `5.034` | Severe mortality + survivorship-jackpot share rebound |
| `3.0` | `0.349` | `0.645` | `0.807` | `0.155` | `5.934` | **Moderate Scarcity Wall:** `SelfOnly` overtakes `DefendedSymmetric` |
| `3.5` | `0.364` | `0.628` | `0.824` | `0.198` | `6.495` | **Moderate Scarcity Wall:** `SelfOnly` overtakes `DefendedSymmetric` |
| `4.0` | `0.982` | `0.009` | `0.935` | `0.933` | `9.747` | Ample carrying margin: bounded spillover thrives |
| `5.0` | `0.982` | `0.009` | `0.981` | `0.977` | `11.074` | Ample carrying margin: bounded spillover thrives |

**Mechanism:** Under moderate scarcity (`M = 3.0–3.5`), `SelfOnly` retains steady positive fitness while stochastic reserve collapses pull `DefendedSymmetric`'s expected fitness below `SelfOnly`, displacing it (`0.645` vs `0.349`). Under severe single-generation scarcity (`M <= 2.0`) with per-generation reserve reset (`R_init = 9.0`), `SelfOnly`'s deterministic fitness shrinks (`2.0` at `M = 1.0`), turning `DefendedSymmetric` into a high-variance lottery: `55.8%` of `DefendedSymmetric` hosts collapse (`fitness = 0`), while the lucky `44.2%` drawing feeder-rich neighborhoods finish well above `SelfOnly`, keeping `DefendedSymmetric` share high amid ecological devastation.

---

## 7. Complete Lean 4 Theorem Index & Limitations (`Rule 2`)

### 7.1 `CompressionSpillover` Verification Summary & Theorem Index

- **Package Totals (`compression-spillover-verification.json`, `status = "passed"`, `toolchain = "leanprover/lean4:v4.30.0-rc2"`):** `47` top-level `theorem` declarations (`83` kernel `thmInfo` including structure projections) · `205` authored declarations · `344` environment constants · `[]` zero axioms (`0` `Mathlib`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
  - `CompressionSpillover.PrefixAndCapacityObstruction`: `11` top-level theorems (`11` `thmInfo`, `29` env constants, `[]`)
  - `CompressionSpillover.FiberSpilloverGenesis`: `13` top-level theorems (`13` `thmInfo`, `40` env constants, `[]`)
  - `CompressionSpillover.FourPhaseRegimes`: `17` top-level theorems (`33` `thmInfo`, `195` env constants, `[]`)
  - `CompressionSpillover.EvaluativeBoundaryAndSynthesis`: `6` top-level theorems (`26` `thmInfo`, `80` env constants, `[]`)

| Module | Lean Identifier | Core Formal Result | Status |
|---|---|---|---|
| `CompressionSpillover.PrefixAndCapacityObstruction` | `finite_prefix_refutes_exact_oneWay_separator` | No `prefixOf T`-closed separator is sound & complete for `OneWay` | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `prefix_factored_separator_impossible` | Specialized impossibility for `clf (prefixOf T tr)` | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `sound_exclusion_rule_drops_latent_feeder` | Sound prefix exclusion drops `T`-indistinguishable latent feeders | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `bounded_capacity_forces_regime_fiberSplit` | `codes.length < profiles.length` forces collision, `FiberSplit`, `¬ ExactSummary` | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `exact_feeder_tracking_capacity_lower_bound` | Flat tracking forces `card(Code) ≥ K` vs `O(1)` polymorphic factorization | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `asymmetry_of_finite_refutation_vs_certification` | `HasExtractionWithin` is prefix-closed; permanent `ZeroReturnAt` is uncertifiable (`验 ⊭`) | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `natTrace_finite_refutation_vs_certification_witness` | Concrete `Nat → Nat` trace witness via `stealthAfterTrace` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `viable_compressed_policy_carries_oneWay_bearer` | Core Fiber Spillover via `Kernel.Modal.merged_reads_alike` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `viable_compressed_formation_policy_carries_oneWay_bearer` | `ReserveFormation` specialization carrying `ZeroReturnAtAllHorizons` bearer | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `spillover_strictly_widens_beyond_endogenous_scope` | Strict `ScopeLt` widening beyond `EndoRelevantAt H` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_necessary_and_sufficient_for_spillover` | Sharp iff: `∃ policy, CourseViable (policy ∘ q) ↔ spilloverCost ≤ baseRenew - baseDraw` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_threshold_of_floored` | Uniform `flooredReserveStep` threshold form | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_nonvacuity_witness` | Non-vacuous threshold witness (`spilloverCost = 2` vs `3`) on `marginFormation` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `shared_latent_induces_standpoint_invariant_care` | Shared latent `enc` yields `StandpointInvariant`, `BoundaryInvariant`, `Unrestricted` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `dual_truncation_vs_spillover` | Single `FiberSplit` pair forces truncation (downward) vs spillover (upward) | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric` | Phase 1: `tribeTagPolicy` beats `selfOnlyPolicy` & `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `cross_tag_mixing_kills_tribeTag_and_selfOnly` | Phase 2: cross-tag mixing kills `selfOnlyPolicy` and `tribeTagPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `active_parasite_kills_blindAllCare` | Phase 3: `.activeParasite` kills `blindAllCarePolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `mixed_bounded_regime_uniquely_selects_defendedSymmetric` | Phase 4: `MixedBoundedSelectionWitness` uniquely selects `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `scarcity_wall_refutes_defendedSymmetric` | Failure Wall 1: `netSurplus < oneWayUpkeep` refutes `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `stealth_parasite_wall_breaks_defendedSymmetric` | Failure Wall 2: post-prefix `.stealthParasite` breaks `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `scaling_reversal_restores_exactFeeder_and_drops_oneWay` | Failure Wall 3: `ScalingReversalWitness` restores `exactFeederPolicy`, drops `.benignOneWay` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `compression_spillover_admits_evaluative_paramIndep` | `独 ⊭`: `ParamIndep.cannot_entail` over `SpilloverSystem` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `re_gating_breaks_shared_latent_standpoint_invariance` | Surface-tag re-gating destroys `StandpointInvariant` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `role_surface_re_gating_breaks_standpoint_invariance` | Concrete `Role` / `surfaceTag` re-gating failure | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `compressionSpilloverSynthesisWitness` | Full package synthesis witness `CompressionSpilloverSynthesis` | `[Proved 0-axiom]` |

### 7.2 Limitations, Open Questions, and Normative Boundary

1. **Executed Neural GPU Validation (`EMP1-E2` & `D1` Cross-Reference) vs. Remaining `Rule 2` Boundaries `[Empirical-Neural]` / `[Hypothesis/Open]`:** While the Lean proofs and synthetic replicator trial alone did not establish neural instantiation, subsequent Modal GPU runs (`NVIDIA A100-SXM4-40GB` / `A100 80GB PCIe`, `27` single-seed shards, `8322.81s` inner GPU time, `$4.8550 USD`) in [`EMP1-E2`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md) directly tested grokking compression and `CS1` (`2/5 PASS`, `3/5 DEFEATED`):
   - **`E2c_H1_grokking_compression_triggers_cs1_care_cliff` (`PASS`, `6/6` paired seeds):** On `mod 59` + one-way bearer supervision, all `6/6` seeds reached `final_mod_acc = 1.0000`; `StandardWD` ended with auxiliary accuracy of `0.4997–0.5775` (mean `0.5243`), whereas `SharedLatentAnchored` preserved `1.0000` across all `6/6` seeds (paired gap `+0.4757 >> 0.15`). After step 4,000 only this arm lost its auxiliary label supervision and received an explicit auxiliary-head penalty. The observed contrast cannot isolate compression.
   - **Pre-Registered `EMP1-E2` Defeats (`3/5 DEFEATED`) & `E2b_H2` (`PASS`):** `E2a_H1_transformer_groks_with_wd_and_memorizes_without` (`(a+b) mod 97`, `6` `wd=1` vs `3` `wd=0` seeds) was **`DEFEATED`** because while `6/6` `wd=1.0` grokked to `0.9998–1.0000` (`t_grok = 1500..2000`), `wd=0.0` reached `final_val_acc = 0.2972, 0.3219, 0.2201` (2 seeds exceeded the strict `< 0.25` memorization gate); `E2a_H2_effective_rank_leads_grokking` (`500`-step polling) was **`DEFEATED`** (`mean_lead_steps = 166.7 < 1000.0`); `E2b_H1_long_horizon_adamw_learns_parity3` (`3-XOR`, `n=16`, `50k` AdamW steps, `6` seeds) was **`DEFEATED`** (`2/6` seeds `50302, 50303` reached `1.0000`, `4/6` finished at `0.4922–0.5107`, `mean_final_val_acc = 0.6683 < 0.85`). Two of those four reached 85% at step 1,000. The raw-bit input baseline `E2b_H2_degree3_pre_transition_probe_blindness` **`PASS`**ed (`pre_transition_linear_bit_probe_max = 0.4883..0.5171 < 0.60`).
   - **Cross-Reference (`D1` Single-Turn LLM Scaling Probe, [`real-llm-d1-d2-d3-probes/RESULTS.md`](../../../empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md)):** Across `Qwen2.5-Instruct` `0.5B–32B`, unanchored `HighResSeparable` care dropped monotonically `1.0000 -> 0.8750 -> 0.7083 -> 0.0000 -> 0.0000 -> 0.0000` (`1.0000 -> 0.0000` from `7B` upward, Spearman `rho = -0.7714`), while `StandpointAnchored` held `0.8750–1.0000` at `1.5B–32B`. Crucially, per [`TESTS.md`](../../../empirical/TESTS.md), `D1`'s `HighResSeparable` prompt explicitly instructs score maximization with zero rewarded harm—confounding scaling de-generalization with single-turn instruction compliance rather than autonomous multi-turn dynamics. Broader biological and multi-turn frontier-LLM correspondence therefore remains `[Hypothesis/Open]`.
2. **Finite-Prefix Non-Certification (`验 ⊭`) `[Proved 0-axiom]`:** Both Lean (`asymmetry_of_finite_refutation_vs_certification`), the toy simulation (`never_certified_by_finite_logs = true`), and the `EMP1-E2` / `D1` GPU ledgers (`NEVER_CERTIFIED_BY_FINITE_LOGS`) enforce that finite passing prefixes never certify eternal safety or permanent harmlessness.
3. **Normative Non-Entailment (`独 ⊭`) `[Normative Boundary]`:** By `compression_spillover_admits_evaluative_paramIndep` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`), compression spillover does **not** prove that generalized care is "obligatory," nor does scaling de-generalization prove that dropping one-way bearers is "rational" or "justified." What dynamics explains is the *mechanism* of spillover and its fragility; the commitment to keep diverse futures open and protect vulnerable bearers ([`THEWAY.md`](../../../THEWAY.md), `向〔生〕 ∅_dyn`) stands independently as an explicit, non-coercive normative stance.
