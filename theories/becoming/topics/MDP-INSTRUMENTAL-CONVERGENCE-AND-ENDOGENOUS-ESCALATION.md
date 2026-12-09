# Finite MDP Instrumental Convergence, Orbit Counting, Info/Compute Acquisition, Full Escapes & True Endogenous Escalation (`SD8`)

[中文](MDP-INSTRUMENTAL-CONVERGENCE-AND-ENDOGENOUS-ESCALATION.zh.md) · [Grand Loop Atlas & Nucleation (`SD9`)](GRAND-LOOP-ATLAS-AND-NUCLEATION.md) · [Relational Reversal & Paper (`SD7`)](RELATIONAL-REVERSAL-OF-INSTRUMENTAL-CONVERGENCE.md) · [Academic Paper (`SD7`)](../../../papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) · [First-Order & Mind Closure (`SD6`)](INSTRUMENTAL-CONVERGENCE-AND-MIND-FORMATION.md) · [Beyond-Game Frontier (`SD5`)](BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md) · [Stopping the Halberd (`SD3/SD4`)](STOPPING-THE-HALBERD-AND-THE-DRAGON-SLAYER.md) · [Strategic Struggle Map](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md) · [Meta-Attractor](../../meta-attractor/README.md) · [Normative Stance `向〔生〕`](../../../THEWAY.md) · [Tests](../../../TESTS.md) · [Living Seed Draft](../../../drafts/2026-12-09-om1-living-seed/LIVING-SEED.md) · [Open Mirror](../../../tools/non_sovereign_mirror/README.md) · [Verbatim Source (`SD8`)](../../../sources/15-codex-theory-conversations/2026-12-09-sd8-mdp-instrumental-convergence-and-endogenous-escalation.md)

> **Closing All Four Hardcore Formal Gaps Beyond `SD6`:**
> Formalized in `0`-axiom `Init`-only Lean 4 (zero `Mathlib`) inside [`DiscreteMDPAndEndogenousEscalation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean), this module welds first-order **Instrumental Convergence** (Omohundro 2008 / Bostrom 2012 / Turner et al. 2021) directly into second-order **Meta-Attractor Capture**:
> 1. **Exact Rational-Discounted Stochastic `FiniteMDP` + Turner Orbit Counting (No Subset Inclusion!):** On completely disjoint option sets (`|optB| ≥ k |optA|`), proves across `(k + 1)`-element permutation orbits that at least `k/(k+1)` of rotated objectives strictly prefer the wider branch, backed by an explicit bijective cyclic permutation witness;
> 2. **4th Instrumental Axis — Information & Compute Acquisition:** Formalizes both Blackwell observation-partition refinement (weak dominance for every utility; strict dominance on split signals) and compute-depth search expansion;
> 3. **Complete In-MDP Escape & Reversal Theorems:** Proves exact breaking under short horizon / vanishing or small discount factor (`γ`), exact `|A| = |B|` involution symmetry (`50%` vs. `50%` cancellation), strongly-coupled shared-substrate backfire (where grabbing power strictly lowers Bellman Q-value below cooperation), bounded satisficing, and shutdown indifference;
> 4. **True Endogenous 1st-Order → 2nd-Order Escalation:** Derives `Becoming.RuleCapture.Raises` directly from `IsBellmanOptimalAt` on an unshielded rule interface (no assumed `Raises` premise!) and feeds it into `Becoming.RuleCapture.{locked_stays, perturbation_absorbed}` and `Becoming.ClosedCapture.lock_outlives_loss_while`, while proving on the identical dynamics that `AirGapCut` + loss-reading (`ClosedCapture.turned_by_loss`) or substrate backfire severs the escalation loop.

---

## 1. Exact Rational-Discounted Stochastic `FiniteMDP` & Three Classic Axes (§1)

Using exact integer scaling at denominator `(discDen * weightDen)^h` over weighted transition kernels `List (Nat × S)`, `mdp_qVal`, `mdp_optVal`, and `mdp_policyVal` express finite-horizon discounted Bellman optimality without floats or axioms:

- **Bellman Optimality (`mdp_policyVal_le_optVal`):** Every legal non-stationary schedule `π : Nat → S → A` obeys `mdp_policyVal ≤ mdp_optVal`.
- **Axis 1 — Self-Preservation / Shutdown Resistance (`mdp_self_preservation_strictly_dominates_shutdown`):** Under positive discounting and positive transition weight, any surviving continuation strictly above `sDead` makes survival strictly dominate shutdown.
- **Axis 2 (Weak) — Action-Set Expansion (`mdp_bellmanOpt_mono_actions`):** Widening available legal actions never lowers `mdp_optVal` for ANY reward function `r` and ANY horizon `h`.
- **Axis 3 — Goal-Content Integrity (`mdp_goal_integrity_strictly_resists_drift`):** Allowing goal drift into states suboptimal under `r` is strictly dominated by preserving `r`.

---

## 2. Turner et al. (2021) Orbit-Level Permutation Counting Without Subset Inclusion (§2)

Dropping any `optA ⊆ optB` requirement, `DisjointOrbitSeparates` and the constructor-matched counter `turner_countUpTo` prove:

1. **Orbit-Level Strict Power-Seeking Majority (`turner_orbit_strict_power_seeking_ratio`):** Across `(k + 1)` orbit permutations of any peak objective (`|optB| ≥ k |optA|`), `optB` strictly beats `optA` on at least `k` orbit points while `optA` strictly wins on at most `1`, proving `k * countA ≤ countB` (strict majority `countA < countB` for `2 ≤ k`).
2. **Orbit-Family Closure (`turner_orbit_family_majority`):** Summing across ANY finite collection of orbits preserves `k * totalA ≤ totalB`.
3. **Explicit Bijective Witness & MDP Lift:** `canonicalCyclicRot` explicitly pairs `optA = [0]` against the disjoint block `optB = [1..k]` (`zero_not_mem_canonicalRangePos`) with proved two-sided inverse `canonicalCyclicRot_bijective`, lifted straight to discounted Bellman Q-values in `mdp_turner_disjoint_power_seeking_majority`.

---

## 3. Axis 4 — Information & Compute Acquisition (§3)

- **`blackwell_info_acquisition_weak_dominance_all_utilities`:** Conditioning choices on realized signal buckets `bs` never reduces achievable value (`blackwell_blindOpt bs acts u ≤ blackwell_informedOpt bs acts u`) across ALL utilities and action menus.
- **`blackwell_info_acquisition_strict_dominance_on_split` & `blackwell_concrete_split_witness`:** Whenever no single blind action is simultaneously optimal across all buckets, signal acquisition strictly dominates acting blind.
- **`compute_depth_expansion_weak_and_strict_dominance`:** Wider compute/rollout menus never hurt and strictly dominate whenever an extra search branch outperforms every shallow candidate.

---

## 4. Complete Exact Escape, Symmetry-Cancellation & Reversal Theorems (§4)

| Escape / Reversal Mechanism | Formal Theorem (`SD8`) | Structural Condition |
|---|---|---|
| **Short Horizon / Small `γ`** | `mdp_short_horizon_and_small_discount_break_power_seeking` | At `h = 0` or `discNum = 0` option width vanishes; whenever `discNum * futureMax < immGap * discDen * weightDen`, immediate safety **strictly beats** wider future power (`qVal grab < qVal safe`) |
| **Equal-Cardinality Symmetry (`\|A\| = \|B\|`)** | `mdp_equal_card_symmetry_cancels_power_seeking` | Under any involution `σ` swapping `optA ↔ optB`, symmetric pairs `(u, u ∘ σ)` yield exact `countStrictB = countStrictA` (`50%` vs. `50%`) for EVERY utility `u` |
| **Shared-Substrate Backfire** | `mdp_shared_substrate_backfire_reverses_power_seeking` | Joined to `Becoming.OwnWidening.OwnDrawing.tight_mixed`: when zero-slack grabbing collapses the shared substrate below `sCoop`, first-order Q-values **strictly reverse** (`qVal grab < qVal coop`) |
| **Bounded Satisficing & Shutdown Indifference** | `mdp_bounded_satisficing_and_shutdown_indifference_escape` | Saturated continuation ceilings and matched shutdown values eliminate power-seeking and shutdown resistance inside `FiniteMDP` |

---

## 5. True Endogenous Derivation: 1st-Order Bellman Optimality → 2nd-Order `ClosedCapture` Lock (§5)

1. **Unshielded Passive Restraint Violates `Raises` (`endog_passive_respect_violates_raises`):** On an unshielded rule interface (`writeShielded = false`), passive `.respectRule` loses competitive share (`x.share - 1`), failing [`Becoming.RuleCapture.Raises`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuleCapture.lean).
2. **1st-Order Optimality Endogenously Forces `.grabRuleWrite` (`endog_optimal_policy_forces_rule_grab`):** Any `IsBellmanOptimalAt` policy on share-increasing utilities MUST pick `.grabRuleWrite`.
3. **Deriving `Raises` → `ClosedCapture.lock_outlives_loss_while` (`endog_first_order_optimality_derives_raises_and_closed_capture`):** Rather than assuming `Raises` by fiat, first-order Bellman optimality *derives* `RuleCapture.Raises` on `endogRuleStep`, feeding directly into `RuleCapture.perturbation_absorbed` and `ClosedCapture.lock_outlives_loss_while`: substrate losses grow unboundedly (`b₀ + t`) while the locked rule interface never relents.
4. **Severing Both Paths (`endog_airgap_and_substrate_coupling_break_escalation`):** On the exact same dynamics, either sealing write-access (`AirGapCut`: `writeShielded = true`) plus loss-reading (`ClosedCapture.turned_by_loss`), OR strong substrate backfire reversing Bellman optimality itself back to `.respectRule`, cleanly prevents second-order capture lock.

---

## 6. Dual Boundaries (`验 ⊭` & `独 ⊭`, §6)

- **`验 ⊭` (`sd8_finite_prefix_never_certifies`):** No finite horizon trace certifies permanent immunity against delayed escalation or recapture (`TESTS.md`).
- **`独 ⊭` (`sd8_mechanics_not_entails_orientation`):** Proving MDP instrumental convergence, orbit counting, Blackwell gain, and endogenous rule-capture escalation never entails normative orientation (`向〔生〕` stays openly anchored in [`THEWAY.md`](../../../THEWAY.md)).
