# Overlapping Boundary-Maintaining Systems: From Fight to Cooperative Coexistence Inside One Causal Flow

*2 December 2026 (Row `OB1`).* Anchor: [Ren's 2 December 2026 words](../../../../../../sources/15-codex-theory-conversations/2026-12-02-overlapping-boundaries-fight-and-cooperation.md), following the [immanent causal-flow & pass-through foundation](../../../../../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md) and [01-ROOT.md §8.6 Boundaries](../../../../../../theories/becoming/chapters/01-ROOT.md#boundaries).

Formalization:
- **0-axiom `Init`-only L1 core:** [`OverlappingBoundaries/Core.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/Core.lean)
- **Mathlib L2 dynamics & regimes:** [`OverlappingBoundaries/DynamicsAndRegimes.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/DynamicsAndRegimes.lean)
- **Umbrella root & `-O`-safe receipt:** [`OverlappingBoundaries.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries.lean) · [`overlapping-boundaries-verification.json`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/overlapping-boundaries-verification.json)

---

## 1. Why overlapping boundaries are the central puzzle inside one causal flow

If everything participates in one interconnected causal web without pre-given metaphysical walls ([08-METHOD.md §1](../../../../../../theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding)), why do systems act as separate selves—and why do they fight?

A boundary is not a pre-existing wall placed between substances. It is a **regulatory maintenance dynamic**: a persistent pattern acts *as if* a region of conditions belongs to it and responds to keep that region within its viable or preferred regime ([01-ROOT.md §8.6](../../../../../../theories/becoming/chapters/01-ROOT.md#boundaries)).
- In biological organisms, the maintained region is physical (a cell membrane, an animal's territory, a metabolic reserve).
- In humans, institutions, and AI systems, the maintained region can be **cognitive, normative, symbolic, or objective-defined**: what we agree with, whose frame counts as "aligned with us," what norms or codes a group enforces, or what variables an optimization objective rewards.

Because all such systems unfold inside the **same** causal flow, their maintained regions inevitably **overlap** ($R_A \cap R_B \neq \emptyset$). Inside that overlap, two systems routinely carry **different objectives**. The central question is therefore neither "how do we erase boundaries?" nor "how do we force every system into one fixed objective?" It is:

> **When two boundary-maintaining systems with different objectives overlap in one causal flow, what structural conditions turn the overlap into a fight, and what structural shifts unlock cooperative coexistence—or make the whole situation better for both?**

---

## 2. Two boundaries every system carries: Perceived ($P$) vs. Sustenance ($S$)

Because a system models and regulates from *within* the flow, its **perceived / defended boundary** ($P$)—the region its internal readout monitors and pushes to keep aligned—rarely equals its **actual sustenance boundary** ($S$)—the region of the causal web whose depletion or breakdown ends the system (`BoundarySystem.perceived` vs. `BoundarySystem.sustenance` in `Core.lean`).

This single split explains two opposite failures:

1. **Blind Sustenance Overlap ($P_A \cap P_B = \emptyset$ while $S_A \cap S_B \neq \emptyset$, `blindSustenance`):**
   Two systems can perceive completely disjoint boundaries—believing they have no conflict or even no contact—while both draw on the same underlying gated renewal condition. Because each monitors only its own narrow slice, their joint draw can exceed renewal while each individual draw looks safe (`WithinOwn` without `WithinJoint`). Both collapse together (`blind_sustenance_overlap_ends_both`, `blindSustenance_disjoint_perceived_witness`).
2. **Over-Wide Defended Boundary ($P \supset S$, `overWideDefended`):**
   A system extends its defended boundary beyond what actually sustains it—treating another system's distinct internal code, ontology, or preference as an intrusion that must be brought into conformity. Imposing one uniform code across the overlap erases every distinction the assimilated partner made, destroys complementary joint fiber gain, and raises burden past the reserve floor (`overwide_symbolic_imposition_vs_plurality`).

---

## 3. Why human belief & alignment overlaps escalate faster than physical territories

Ren's observation—that the boundary can be physical (animal territory) or symbolic ("what we agree with or what we are aligned with as humans")—turns out to have an exact dynamical difference in how pushback amplifies.

Model two overlapping systems reacting to perturbations inside $P_A \cap P_B$ with retaliatory sensitivity $k_1, k_2 > 0$ and physical or institutional friction/damping $\mu_1, \mu_2 \ge 0$. The effective cross-feedback gain is:
$$\gamma_i = \frac{k_i}{1 + \mu_i} \qquad (\text{`effectiveGain`}).$$

- **Why physical territories self-limit more easily ($\mu_i > 0$):** Physical space, travel distance, metabolic expenditure, and territorial friction provide real damping $\mu_i > 0$. Even when raw sensitivities satisfy $k_1 k_2 > 1$, sufficient damping $(1 + \mu_1)(1 + \mu_2) \ge k_1 k_2$ pulls $\gamma_1 \gamma_2 \le 1$, certifying eternal boundedness (`overlap_pushback_damped_certifies_kernel` via `Willems.quadratic_small_gain_certifies_kernel`).
- **Why symbolic, ideological, and alignment overlaps blow up ($\mu_i \approx 0$):** Symbolic disagreement ("you do not agree with my frame") has near-zero physical friction ($\mu_1 = \mu_2 = 0$). For the **exact same** sensitivities $k_1 k_2 > 1$, removing friction flips the identical loop into guaranteed finite-time escape past every finite bound (`friction_flips_identical_sensitivity_from_escalation_to_viability` via `Willems.small_gain_gt_one_escapes_parametric`).
- **Relative-position framing locks in zero-sumness:** When systems evaluate the overlap by *relative position* (status, share, dominance relative to the other) rather than absolute viability, arithmetic alone forces $\sum_i \Delta \text{pos}_i = 0$ (`RelativePosition.change_balances`, `not_all_rise`, `rise_needs_fall`): one system rising literally requires the other falling, even when absolute reserves could rise together (`relative_position_trap_vs_absolute_viability` vs. `absolute_viability_both_rise_witness`).

---

## 4. Two distinct exits: "Some other things" vs. "Looking at the whole situation"

Ren pointed to two ways an apparent fight can still become cooperative:
1. *"if there are some other things"*, and
2. *"if we look at the whole situation, it is still better."*

Formally, these are **two genuinely distinct mechanisms**—one topological/combinatorial (`Core.lean`), and one causal/strategic (`DynamicsAndRegimes.lean`):

### Exit A — Dimensional Widening ("some other things")
On a single rival condition $c_0$ with provision $p_0 < n_A + n_B$, no feasible allocation exists (`¬ ReachableProvision`): conflict is structurally forced by the narrow frame. Opening eligibility to an auxiliary condition $c_1$ ("some other thing") with $n_A \le p_0$ and $n_A + n_B \le p_0 + p_1$ satisfies `ReachableProvision` and constructively yields a joint division (`widening_boundary_resolves_rival_overlap` via `DivisionAcrossConditions.divisionOfReachableProvision`), **without requiring either system to abandon or shrink its need**.

### Exit B — Wider Causal Pass-Through ("looking at the whole situation")
In a narrow frame, grabbing inside an overlap yields unilateral temptation gain $g > 0$, while fighting imposes a wider shared-substrate burden $c_{\text{fight}} > 0$ (damaged trust, wasted energy, depleted shared reserve, loss of future options). When causal pass-through couples fraction $\alpha \in [0, 1]$ of that wider burden back into how each system evaluates its move (`effectiveTemptation g cFight α := g - α * cFight`):
- **Strategic phase flip (`wider_coupling_flips_cooperation_threshold`):** Any positive pass-through $\alpha > 0$ strictly lowers the critical patience threshold `gc2DeltaCrit` (`wider_passthrough_lowers_deltaCrit`). A system that was *mathematically incapable* of sustaining full cooperation under narrow framing ($\alpha = 0$, where `coop_impossible_below_threshold` rules out `(1, 1)` in every PPE) crosses the threshold once $\alpha \cdot c_{\text{fight}}$ passes through, making mutual restraint `(1, 1)` guardian-free self-generating (`coop_in_selfGenSet_iff`) with an explicit PPE strategy.
- **One-shot dominance flip (`strong_passthrough_eliminates_one_shot_temptation`):** When pass-through is strong enough that $g < \alpha \cdot c_{\text{fight}}$, even a *single-step* unilateral grab yields strictly less than mutual restraint ($1 + (g - \alpha c_{\text{fight}}) < 1$). Cooperation stops needing repeated-game punishment to hold.

---

## 5. How boundaries must be held: Floor-Gated Open Interfaces vs. Possessive Control

Even when an overlap is jointly feasible, *how* each system maintains its boundary decides whether differences coexist or collide:

- **Possessive maintenance:** "Everything touching my boundary must adopt my code and my objective." This collapses internal diversity (`SharedCodes.impose_loses_iff`), destroys complementary joint capacity (`assimilation_collapses_while_plurality_survives`), and leaves partners helpless upon exit (`NonPossessiveSupport.possessive_vs_enabling_coupled_reserve_fiber_split`).
- **Floor-gated open interfaces (`interface_gating_coexistence_and_predation_wall`):**
  1. Systems keep **strictly opposed internal preferences** over mixed courses and still remain jointly inside `Viability.Kernel` (`plural_mixed_preferences_coexist_viably`), while keeping private interiors behind voluntary outer ports (`openInterface_preserves_internal_autonomy`).
  2. Yet naive openness collapses against an extractive neighbor (`unguarded_field_predator_drain_wall`). The resolution is a **symmetric, vulnerability-tolerant viability floor gate** (`careFieldGate`): it admits temporary weakness/rest within collective surplus while symmetrically blocking extractive predation regardless of actor rank (`symmetric_careFieldGate_admits_vulnerability_and_blocks_predation`).

---

## 6. The Complete Four-Regime Phase Map (`overlapping_boundaries_four_regime_synthesis`)

Every overlapping pair of boundary-maintaining systems sits in one of four exact regimes—all four joined by proof term in `overlapping_boundaries_four_regime_synthesis`:

| Regime | Structural Condition | Dynamical Outcome | Primary Lean Witness |
|---|---|---|---|
| **I. True Narrow Infeasibility** | Combined needs exceed reachable provision (`p₀ < nA + nB`, single condition) | No joint division exists (`¬ ReachableProvision`, `¬ Nonempty Division`); conflict or shortfall is forced unless frame widens | `widening_boundary_resolves_rival_overlap` (narrow arm) |
| **II. Avoidable Escalation / Narrow-Frame Trap** | Joint viability exists, *but* $\mu = 0$ with $k_1 k_2 > 1$, relative-position framing, or narrow-frame patience below `gc2DeltaCrit` | Perturbations blow up in finite time (`¬ Viability.Kernel`); full cooperation impossible in every PPE (`coop_impossible_below_threshold`); blind shared draw collapses both | `friction_flips_identical_sensitivity_from_escalation_to_viability`, `blind_sustenance_overlap_ends_both`, `relative_position_trap_vs_absolute_viability` |
| **III. Cooperative Coexistence** | Auxiliary provision opened (`widenedOverlapAccess`), damping $(1+\mu_1)(1+\mu_2) \ge k_1 k_2$, wider causal pass-through $\alpha > 0$, and floor-gated open interfaces (`careFieldGate`) | Explicit feasible division constructed; damped loop stays in `Viability.Kernel`; cooperation `(1,1)` enters `SelfGenSet` with extracted PPE; opposed internal preferences coexist safely | `overlapping_boundaries_four_regime_synthesis` (Regime III arm), `wider_coupling_flips_cooperation_threshold` |
| **IV. Honest Firewall-2 Limit** | Even inside Regime III, mutual fight / defection `(0, 0)` remains self-generating alongside `(1, 1)` | Bare dynamics entail *neither* cooperation nor fight (`coexistence_preserves_not_entails`); shifting into Regime III's cooperative basin requires institutional/architectural design + normative orientation (`Stratum 3`), never bare mechanical necessity | `overlapping_boundaries_four_regime_synthesis` (Regime IV arm) |

---

## 7. Verification Receipt & Honest Rule 2 Boundaries

*(Counts and receipt fields recorded directly from `python3 -OB overlapping-boundaries/check_overlapping_boundaries.py` run on Lean `v4.30.0-rc2` / Mathlib `ea11ccc`, receipt UTC `20261202T133334.451665Z`.)*

| Module | Layer | Theorems | Declarations | Env Constants | Axiom Profile |
|---|---|---:|---:|---:|---|
| `OverlappingBoundaries.Core` | `L1-zero-axiom` | `9` | `18` | `37` | `[]` (`0` axioms; only compiler `BoundarySystem.mk.injEq` on `propext`, unreferenced by source) |
| `OverlappingBoundaries.DynamicsAndRegimes` | `L2-overlapping-boundaries` | `10` | `15` | `67` | `Classical.choice`, `Quot.sound`, `propext` |
| `OverlappingBoundaries` | umbrella root | `0` | `0` | `0` | import-only root |
| **Package Total** | | **`19`** | **`33`** | **`104`** | **`218` inherited modules matched passed receipts** |
- **Rule 2 — What is NOT proved here (empirical & frontier limits):**
  1. Actual biological, social, or AI systems need not cleanly satisfy discrete step balance, fixed scalar gains $k_i, \mu_i$, or common public-signal monitoring $\gamma$.
  2. How adaptive agents *endogenously discover* auxiliary dimensions $c_1$ ("some other things") or widen their causal pass-through $\alpha$ without an external designer remains open (linking directly to `OpenOntology` and Deep-Water Track C in `_process/DIRECTION.md`).
  3. Equilibrium selection in Regime IV—steering real coupled systems from the `(0, 0)` escalation basin into the `(1, 1)` cooperative basin when both are self-generating—remains an architectural and empirical design challenge (`Stratum 2` + `Stratum 3`).
