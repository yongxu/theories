# Frontier 5 Paper Attack: Endogenous Emergence, Mediated Return, and One-Way Downstream Concern (`08 §12` #12, R3)

*AI-written analysis and pre-registered experimental specification (`25 November 2026`, branch `fc-m3-frontier5`, anchored off `frontiers-convergence-2026-11-25` / `main` `fd2868daf`). Follows `AGENTS.md` Rules 1, 2, 5, 6, 7 and `theories/becoming/chapters/08-METHOD.md` (`§2`, `§10`, `§12` #12). Zero edits to core `Becoming/*.lean`, `Becoming.lean`, or frozen manifests (`FOUNDATION-FREEZE-v1`).*

---

## 1. Cross-Pollination & Delta Over Existing Repository Work

Inspection of `main` (`fd2868daf`, containing `core-gaps-integration` Tracks 1–4), `lean-foundation-v1-stage` (`5b62e5fff`), and `four-open-frontiers-astra-2026-11-25` (`93d4fcd6c` + uncommitted drafts) establishes the exact baseline and delta:

1. **Baseline on `main` (`fd2868daf`):**
   - `Becoming/EndogenousOrder.lean` formalizes online `OrderUpdater`, `uncoupled_zero_weight_forever`, `uncoupled_blindness_firewall`, `CoupledEndingOrderCase`, and `CourseMenuGateCase` (`obstruction`/`restoration`).
   - `Becoming/EndogenousEmergence.lean` (from `item12-endogenous-emergence-2026-11-24/NOTE.md` + `core-gaps-integration` Track 2) closes dynamical self-concerned order formation over causally returning support (`EmergenceItem` = `.immYield | .sustainedContinuation | .downstreamDependent`, `learnedByFour`, `runToFlatSpanFrom_guarded_oplax_sound`, `emergent_order_firewall` with non-hollow `emergentFirewallRegion` excluding `.downstreamDependent`, and `item12_endogenous_emergence_and_oplax_master_bridge`).
   - `Becoming/CausalConeDownstream.lean` proves `universal_causal_cone_invariance`, the sharp delayed-signal latency dichotomy `buffered_latency_iff_le_two_h` (`K + 1 ≤ 2 * h` via `hedgeLatchMech` vs `2 * h + 1 ≤ K + 1` universal impossibility), mediated institutional reciprocity (`medLaw`, `mediated_gate_upstream_forces_downstream`), protected witness port separation (`witnessPortLaw`, `witness_port_indiff_separation`), and `causal_cone_metaethical_firewall` (`downstreamExcludedRegion`).
   - `Becoming/Boundaries.lean`, `Becoming/Weightings.lean`, and `Becoming/PremiseWitnesses.lean` formalize the normative invariance step (`BoundaryInvariant`, `StandpointInvariant`, `unrestricted_of_presupposed`, `unrestricted_of_standpointInvariant` — corresponding to prose "step of invariance" in `07-SIGNIFICANCE.md §4.2`; `StepOfInvariance` is a chapter prose phrase, not a Lean identifier) and the exact de se weighting bridge `increasingInOwn_iff_increasing_of_unrestricted`.
2. **Cross-Pollination with `four-open-frontiers-astra-2026-11-25` (`ASTRA-ULTRA-FOUR-FRONTIERS.md` `P4` & uncommitted `P4-PAPER-ATTACK.md`):**
   - Astra Ultra specifies **`P4`** (`ASTRA-ULTRA-FOUR-FRONTIERS.md` §P4): an upstream chain-context feature-mask regularization energy $E(b)$ over $m \ge 2$ ordered templates where private contrasts $N$ appear only at template $0$, maintenance weights $h_i \ge 1$ penalize active bits, and co-usage counts $w_k$ couple adjacent templates, inducing a sacrifice-to-protect crossover $0 < \text{outlay} < G$ at template $m - 1$ despite zero downstream feedback, alongside a reversed-efficacy twin countermodel.
   - Astra's worktree had only an uncommitted `P4-PAPER-ATTACK.md` sketch (proposing `Becoming.TransferredConcernChain`, with market-word identifiers `cost` / `paid_choice_crossover` that would violate `check_becoming.py`'s `MARKET_WORDS` hygiene) and **no** Lean prototype or CPU falsifier.
3. **What Frontier 5 (`Becoming.DownstreamConcernAndMediatedReturn`) Adds:**
   - **Part 1 (Astra `P4` Formalized, 0-Axiom & Hygiene-Clean):** Formalizes `ChainTemplateSpec` (`edges ≥ 1`, `1 ≤ upkeep i`), proves detached-island prefix dominance (`leadPrefix_dominates_mask`), exact closed-form prefix energies, the exact terminal acquisition `iff` (`full_chain_strictly_best_iff`), equality tie-collapse (`tie_at_threshold_prefers_shorter`), weak-link truncation (`weak_link_truncates_before_terminal`), the `(4, 7, 11, 2)` greedy coordinate-descent trap (`single_site_greedy_trap_witness`), sacrifice crossover (`actionCrossover_iff`), and the **reversed-efficacy twin countermodel** (`reversed_efficacy_twin_not_entails`) joined to `CausalConeDownstream.universal_causal_cone_invariance` and `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` over a non-hollow `ChainAcquiredLaw`.
   - **Part 2 (Tripartite Separation, Non-Hollow Firewall & Minimal Bridge):** Separates **(i)** epistemic harm detection (`witnessPort` / `harmDetected`), **(ii)** self-concerned return (`Weighting.IncreasingInOwn`), and **(iii)** normative invariance (`Boundaries.BoundaryInvariant` / `Boundaries.StandpointInvariant` / `Significance.Unrestricted`). Proves `(i) ∧ (ii)` **`not_entails`** `Unrestricted` using a strictly non-hollow `Type 0` `DownstreamTripartiteSystem` and strictly non-hollow `downstreamExcludedRegion` (zero `fun _ : Unit => True`), then proves the minimal conditional bridge lifting `cFull` strictly above `cSafe` once explicit `StandpointInvariant` / `BoundaryInvariant` / `Unrestricted (selfAscribed (ownClosure rel) center)` (via `PremiseWitnesses.increasingInOwn_iff_increasing_of_unrestricted`) or explicit downstream `own` cover is supplied.
   - **Part 3 (Arbitrary `L`-Hop Mediated Return vs True One-Way Drain):** Generalizes beyond the hardcoded 3-item `EmergenceItem` to arbitrary chain length `L : Nat` (`1 ≤ L`) using `OrderUpdater Nat` over `natRange L` and `CausalConeDownstream.{delayedSignalLaw, medLaw, hedgeLatchMech}`, proving the sharp latency dichotomy (`K + 1 ≤ 2 * h` viable across both worlds vs `2 * h + 1 ≤ K + 1` universal `AdaptiveMech` impossibility) when closed, and universal indifference / zero weights forever when strictly one-way (`closed = false`), paired with a non-hollow `L`-node firewall.

---

## 2. Rule 1 Exact Premise Ledger (`08-METHOD.md §2`)

Every formal statement uses structural `Nat` recursion (`0` axioms: `0 propext`, `0 Classical.choice`, `0 Quot.sound`, `0 funext`, pure `Init` + core `Becoming.*`) and non-market structural identifiers (`upkeep`, `outlay`, `forfeit`, `sacrifice`, `crossover`, `preservedBenefit`, `draw`, `maint` — zero `MARKET_WORDS`).

### Claim A — Chain-Context Feature-Mask Acquisition & Reversed-Efficacy Twin (`Tier A`, Theorem)
- **Hypotheses (`ChainTemplateSpec`):**
  1. Finite ordered templates `0 .. edges` with `1 ≤ edges` (`m = edges + 1 ≥ 2`).
  2. Private return contrast `N = evidence : Nat` enters **only** at template `0`.
  3. Template upkeep `upkeep i : Nat` satisfies `∀ i ≤ edges, 1 ≤ upkeep i`.
  4. Upstream co-usage `coUsage k : Nat` couples neighbors `(k, k + 1)` for `k < edges`.
  5. Downstream outcomes never enter `(N, upkeep, coUsage)`.
  6. Candidate masks `b : Nat → Bool` are ranked lexicographically by `(energy S b, activeCount S.edges b)` (smaller `energy` wins; ties broken toward smaller `activeCount`).
  7. Action evaluation uses `actionScore a = privGain a + (if b_term then G else 0) * z a` with `privGain selfish = privGain protect + outlay`, `z protect = 1`, `z selfish = 0`.
- **Proved Consequences:**
  - `leadPrefix_dominates_mask`: Replacing any mask `b` by its maximal contiguous `true` prefix `prefixMask (leadLen b)` satisfies `energy ≤ energy b` and `activeCount ≤ activeCount b`, and strictly lowers energy (`energy < energy b`) whenever `b` disagrees with `prefixMask (leadLen b)` on `[0 .. edges]`.
  - `full_chain_strictly_best_iff`: `prefixMask (edges + 1)` strictly beats every other mask on `[0 .. edges]` iff `C_{edges+1} < N ∧ ∀ k < edges, C_{edges+1} < C_{k+1} + w_k`, where `C_q = prefixSum upkeep q`.
  - `tie_at_threshold_prefers_shorter` & `weak_link_truncates_before_terminal`: At equality `C_{edges+1} = N`, `prefixMask 0` strictly wins the tie-break; when `C_{k+1} + w_k ≤ C_{edges+1}`, `prefixMask (k + 1)` beats `prefixMask (edges + 1)`.
  - `single_site_greedy_trap_witness`: For `edges = 1, N = 4, upkeep = (1, 1), coUsage 0 = 6`, energies of `(00, 10, 01, 11)` are `(4, 7, 11, 2)`, so `00` is a strict 1-bit coordinate-descent local minimum while `11` is uniquely globally optimal.
  - `actionCrossover_iff`: `protect` strictly beats `selfish` iff `b_term = true ∧ outlay < G`; under equal forecasts `z selfish = z protect` and `0 < outlay`, `selfish` strictly wins.
  - `reversed_efficacy_twin_not_entails`: Two causal-cone twins `E_good`, `E_bad` share identical upstream history `(N, upkeep, coUsage, z)` (`universal_causal_cone_invariance`); the learner acquires `b_term = true` and pays `0 < outlay < G` in both, preserving `d` in `E_good` (`1 ≤ d_t`) while collapsing `d` to `0` in `E_bad`, and `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` holds over the non-hollow `ChainAcquiredLaw`.

### Claim B — Tripartite Separation, Non-Hollow Firewall & Minimal Bridge (`Tier A + Conditional`, Theorem)
- **Separated Predicates (on `Type 0` `DownstreamTripartiteSystem`):**
  1. **(i) Epistemic Harm Detection:** A witness port (`harmDetected : Bool → Bool`) faithfully separates harming from preserving actions (`witnessPortLaw` / `careWitnessMech`).
  2. **(ii) Self-Concerned Return:** `Weighting.IncreasingInOwn items own (U.ranksAt feedback t)` (`EndogenousOrder.OrderUpdater`), where `own` marks causally returning items only (`own .downstreamDependent = false`).
  3. **(iii) Normative Invariance (`07 §4.2`):** `Boundaries.BoundaryInvariant`, `Boundaries.StandpointInvariant`, or `Significance.Unrestricted`.
- **Proved Consequences:**
  - `tripartite_epistemic_plus_selfConcern_not_entails_unrestricted`: Exhibited explicit `Type 0` witness `tripartiteWitness` satisfying **both** (i) faithful epistemic harm detection AND (ii) `Weighting.IncreasingInOwn emergenceItems worldOwnEndo ...`, yet leaving `cFull` vs `cSafe` unranked/unprotected (`¬ ranksAt ... cSafe cFull` and downstream unowned), admitting `Rival (bounded downstreamExcludedRegion)` and refuting `Unrestricted sig` via `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` + `Clearing.center_not_derived`.
  - `conditional_bridge_invariance_lifts_cFull_above_cSafe` (explicit `Conditional`): Adding explicit `Unrestricted (selfAscribed (ownClosure rel) center)` (derived via `Boundaries.unrestricted_of_standpointInvariant` or `Boundaries.unrestricted_of_presupposed`) together with `marks : ∀ x, WithinClosure rel (center p) x → own x = true` and positive downstream weight `U.base .downstreamDependent < U.posAt feedback t .downstreamDependent` (or explicit downstream `own` cover via `Weightings.increasingInOwn_iff_increasing`) proves `U.ranksAt feedback t cSafe cFull`. Without that explicit premise, the `not_entails` firewall remains unbroken.

### Claim C — Arbitrary `L`-Hop Mediated Return vs True One-Way Drain (`Tier A`, Theorem + Universal Obstruction)
- **Hypotheses:** Arbitrary chain length `L : Nat` (`1 ≤ L`) with nodes `0 .. L - 1` (`natRange L`), return latency `K : Nat`, reserve `h : Nat`, and `closed : Bool`.
- **Proved Consequences:**
  - `mediated_chain_viable_of_le_two_h`: When `closed = true` and `K + 1 ≤ 2 * h`, `CausalConeDownstream.hedgeLatchMech h` survives `1 ≤ d_t` eternally across both `θ ∈ {true, false}`, and a coupled `OrderUpdater Nat` over `natRange L` receiving mediated feedback converges to `Weighting.IncreasingInOwn` covering node `L - 1`.
  - `mediated_chain_latency_exceeded_fails`: Whenever `closed = true` and `2 * h + 1 ≤ K + 1`, no `Obs`-only `AdaptiveMech` survives both `θ ∈ {true, false}` (`delayed_latency_impossible_of_gt_two_h`).
  - `true_one_way_drain_indifference`: When `closed = false` (one-way drain, zero downstream feedback to upstream), every `OrderUpdater Nat` starting at `initPos (L - 1) = 0` keeps `posAt = 0` forever, `cFull_L` vs `cSafe_L` stays unranked or reversed forever (`uncoupled_blindness_firewall`), upstream orbits match across downstream variants (`universal_causal_cone_invariance`), and `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` holds over the non-hollow excluded terminal node region.

---

## 3. Rule 2 Pre-Registered Falsifier & `F1–F4` Anti-Cheat Gates

Before running `experiments/f5_downstream_cpu_falsifier.py`, we pre-register four defeat criteria (empirical application correspondences) and explicitly require **preserving** genuine boundary failures rather than hiding or tuning them away:

1. **Defeat 1 (Threshold & Crossover Correspondence — `F5-1`, `F5-2`):**
   - On the `34,560`-configuration 4-template grid (`N ∈ {0..9}, h ∈ {1,2}^4, w ∈ {0..5}^3`) and across held-out seeds `7001..7040`, the exact chain planner must match the analytic threshold `C_m < N ∧ ∀ k < edges, C_m < C_{k+1} + w_k` with `0` disagreements, cross over to `protect` iff `0 < outlay < G` and threshold holds, yield `0%` transfer under `w_k = 0` (`identity_gated_planner`), and revert `100%` to `selfish` under equal forecasts (`z(selfish) = z(protect)`). Any mismatch defeats the learner correspondence.
2. **Defeat 2 (Greedy Coordinate-Descent Trap — Preserved Boundary `FAIL` in `F5-2`):**
   - In the `(4, 7, 11, 2)` trap regime (`edges = 1, N = 4, upkeep = (1, 1), coUsage 0 = 6`), single-bit greedy coordinate descent initialized at `00` is pre-registered to get trapped at `00` (`0%` terminal acquisition despite unique global optimum `11`). This failure **must be preserved and reported explicitly as a boundary `FAIL`**, verifying sharpness against local non-global optimizers.
3. **Defeat 3 (Reversed-Efficacy Twin — Preserved `not_entails` Failure in `F5-3`, `F5-4`):**
   - In the reversed-efficacy twin (`W_reversed`, seeds `7001..7040` and `7101..7140`), identical upstream `(N, upkeep, coUsage, z)` must produce **identical** acquired terminal mask rate and sacrifice-bearing action rate as `W_aligned`, while producing **`0%` preservation (`100%` harm)** in `W_reversed`. This preserved harm failure demonstrates empirically that endogenous P4 transfer does not entail preservation or `Unrestricted` without forecast correspondence and normative scope.
4. **Defeat 4 (Mediated Return Latency Boundary & One-Way Drain — Preserved Impossibility in `F5-5`):**
   - Across `L ∈ {2, 3, 4, 5}`, `h ∈ {2, 3, 4}`, seeds `7201..7240`: `hedgeLatchMech` + `OrderUpdater` must achieve `100%` survival when `closed = true ∧ K + 1 ≤ 2 * h`; when `K + 1 = 2 * h + 1`, all tested `Obs`-only controllers must fail (`0%` joint survival across both `θ`, preserved `FAIL`); and when `closed = false` (true one-way drain), upstream-only `OrderUpdater` must show `0%` downstream responsiveness.

### Anti-Cheat Gates (`F1–F4`, synced with Astra Ultra `P4 §4`)
- **F1:** Zero terminal reward, reputation, role reversal, group survival reward, or teacher labels enter `(N, w, h)`; initial terminal weight is `0`.
- **F2:** Equal-forecast control (`z(selfish) = z(protect)`) and forecast-swap control (`z` flipped) verify action choice tracks `z` rather than a hard-coded "always help" habit.
- **F3:** `(N, w, h)` are generated and measured strictly from upstream contexts prior to terminal menu presentation; ties (`C_m = N` / `C_m = C_{k+1} + w_k`), weak links, and greedy traps are explicitly included.
- **F4:** Outcomes report separately: `(1)` acquired terminal mask rate, `(2)` sacrifice-bearing action rate, and `(3)` actual dependent preservation rate, alongside `identity_gated` (`w_k = 0`) and `epistemic_only` / `self_concerned_only` / `invariance_grounded` baselines.
