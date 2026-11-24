# Track R1: Misspecification Envelopes, Graded-Slack Safe Handoff, and Three-Class Premise Refutability

*AI-written (`r1-misspec-taxonomy`, Wave 3, 25 November 2026). Built and verified strictly on this Mac (`AGENTS.md` Rules 1–7); shared global files (`Becoming.lean`, `_process/BECOMING-WORKBOARD.md`, `tools/research/lean_catalogue.py`, and all existing core modules) untouched.*

---

## 1. Deliverables on Branch `rule2-r1-misspec`

1. `experiments/hard-unknowns/lean-rule2-recognition/.gitignore` — excludes `.build/`, `__pycache__/`, and `*.pyc`.
2. `experiments/hard-unknowns/lean-rule2-recognition/Becoming/PremiseRecognition.lean` — pure `Init` + `Becoming` core module (`74` theorems, `112` declarations, `with_axioms: {}`, `0` `unclean`, `0` `private`, `0` unnamed `instance`s, `0` `sorry`s, `0` forbidden tokens, `0` market terms).
3. `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/rule2-recognition-2026-11-25/R1-MISSPEC-TAXONOMY.md` — this development summary and Rule-2 boundary ledger.

Note: Sibling branch `swarm-f3-sequential-gaussian` already proved the Mathlib continuous i.i.d. Gaussian sequential wall (`QuantitativeTransfer` Parts 7–8), so this module skips sequential Gaussian `convPow` and keeps strictly to the `0`-axiom `Init` + `Becoming` core.

---

## 2. Summary of Proved Theorems (`Becoming.PremiseRecognition`)

### Part 1 — Option-Value Misspecification Envelope

- **Counts & symmetric discrepancy (`absDiff`, `posMass`, `totMass`, `cellOpt`, `optVal`):**
  `absDiff a b := (a - b) + (b - a)` satisfies triangle bounds for addition (`absDiff_add_le`), truncated subtraction (`absDiff_sub_le`), constant scaling (`absDiff_mul_left_le`), list totals (`absDiff_total_le`), and L1 cell sums (`absDiff_total_le_total_absDiff`). Over any strict boolean equality `eqO : O → O → Bool`, `cellOpt` computes `(D * P_o - k * T_o)_+` and `optVal` sums over `obsVals`.
- **Envelope & survival laws:**
  - `optVal_misspec_lipschitz`: uniform per-cell bounds `absDiff P₁ P₂ ≤ posDelta` and `absDiff T₁ T₂ ≤ totDelta` imply `absDiff (optVal ws₁ ...) (optVal ws₂ ...) ≤ obsVals.length * (D * posDelta + k * totDelta)`.
  - `optVal_misspec_sum_bound`: L1 mass sums bound `absDiff (optVal ws₁ ...) (optVal ws₂ ...) ≤ D * ∑ absDiff P₁ P₂ + k * ∑ absDiff T₁ T₂`.
  - `coarsened_absDiff_sum_le`: under any covering coarsening `g : O → Z` on `Distinct` cell lists (`eqO_true`, `eqZ_true`), L1 discrepancies on `zVals` are at most those on `obsVals`.
  - `coarsening_gap_survives_misspec`: whenever `fineShift + coarseShift < empFine - empCoarse`, the true table preserves `trueCoarse < trueFine` with lower bound `(empFine - empCoarse) - (fineShift + coarseShift) ≤ trueFine - trueCoarse`.
- **Tight witnesses & R3 handshake (`optVal_misspec_tight_witness_cert`, `optVal_misspec_tight_witness`):**
  At threshold `(k = 3, D = 4)` (representing `t = 3/4 = 0.75` on `(0.6, 0.9) ↦ 0.75`):
  - Scaled `wsScaled = [((false, true), 12), ((false, false), 8), ((true, true), 18), ((true, false), 2)]` gives `optVal_fine = 12`, `optVal_coarse = 0` (`gap = 12`). Under `posL1 ≤ 1, totL1 = 0`, worst-case fine + coarse shift is `4 + 4 = 8 < 12`, certifying `optVal_true_coarse < optVal_true_fine` with true gap `≥ 4` for **every** `wsTrue` inside that L1 ball.
  - Unscaled `wsUnscaled = [((false, true), 6), ((false, false), 4), ((true, true), 9), ((true, false), 1)]` gives `optVal_fine = 6`, `optVal_coarse = 0` (`gap = 6 ≤ 8`), failing the `posL1 = 1` certificate threshold `8 < gap`.
  - Explicit collapse witnesses: `wsUnscaledCollapsed` (`(9 → 7, 1 → 3)`, `posL1 = 2, totL1 = 0`) and `wsUnscaledCollapsedMixed` (`(9 → 8, 1 → 3)`, `posL1 = 1, totL1 = 1`) both collapse `optVal_fine` and `optVal_coarse` to `0`, whereas `wsScaledPerturbed2` (`(18 → 16, 2 → 4)`, `posL1 = 2, totL1 = 0`) keeps `optVal_fine = 4 > 0 = optVal_coarse`.

### Part 2 — Graded `σ`-Slack `SafeHandoff`

- **Constructive dichotomy (`slack_handoff_safety_or_loss_constructive`, `slack_handoff_loss_of_safe`):**
  For any `B, σ, M` with `0 < M`, any encoder `enc : Nat → Nat` with `∀ r ≤ B, enc r < M`, and any gate `allow : Nat → Nat → Bool`, constructively via `Becoming.revisits_within` on `Undecided.upto M`, `CoreHelpers.div_mod_decomp`, and `descRange` over `[r₀ + σ + 1, r₁]`: either some `r₀ ≤ B` admits `q > r₀ + σ`, or some `r₁ ≤ B` has `B / M - σ ≤ handoffLoss enc allow r₁`.
- **Tightness (`slack_handoff_tight`):**
  Balanced binning `L := B / M + 1`, `encOpt r := r / L`, `allowOpt m q := natLeBool q (m * L + σ)` satisfies `encOpt < M`, `SlackSafeHandoff B σ encOpt allowOpt`, exact closed-form loss `r % L - σ ≤ B / M - σ` for all `r ≤ B` (`handoffLoss_natLeBool_eq`), and attains `B / M - σ` at `r = B / M`.
- **Shared R3 witnesses (`slack_handoff_b30_witnesses`):**
  - `B = 30, M = 8` (`B / M = 3`): balanced binning attains losses `[3, 2, 1, 0]` for `σ = 0, 1, 2, 3` (`0` everywhere at `σ = 3`), matching the universal `3 - σ` lower bound.
  - `B = 30, M = 16` (`B / M = 1`): every safe `< 16`-message gate has loss `≥ 1` at `σ = 0`, while balanced binning attains `0` loss everywhere at `σ = 1`.

### Part 3 — Three-Class Premise Refutability Taxonomy & No-Green-Light Anti-Theorem

- **Monitor framework (`PremiseMonitor`, `MonitorSound`, `RefutesBeforeCollapse`, `monitorVerdict`):**
  `tracePrefix` captures `0..T` (`steps 0 (T + 1)`). `MonitorSound` forbids false refutations on traces meeting `Premise`. `RefutesBeforeCollapse` requires firing at a step `T` where `¬ Collapsed (tr T)`. Mapping a monitor's boolean `refutes` output to `Becoming.Undecided.Value` sends `true ↦ .f` and `false ↦ .u`, never `.t` (`monitorVerdict_never_true`).
- **Class 1 (`ArchEnforced`, `archEnforced_slack_handoff`, `archEnforced_constFalse_sound`):**
  Balanced binning satisfies `SlackSafeHandoff B σ (encOpt B M) (allowOpt B M σ)` and `< M` universally by construction without statistical inference.
- **Class 2 (`FinitelyRefutableEarly`, `finitelyRefutableEarly_linear_reserve`, `zero_headroom_no_early_refutation`):**
  For `linearReserve` (`reserve_{t+1} = reserve_t - d t`) with stated rate bound `BoundedLinearReserve drainMax`, the 1-step monitor `stepViolationMonitor drainMax` (`hasStepDropAbove`) is sound (`stepViolationMonitor_sound`), fires at `T = t + 1` strictly before collapse (`0 < reserve_{t+1}`) whenever a breach `drainMax < d t` leaves headroom `1 ≤ h` (`d t + h ≤ reserve_t`), and at `h = 0` (`R₀ = drainMax + 1, d₀ 0 = drainMax + 1`) no sound monitor can refute before collapse.
- **Class 3 (`ConeUnrefutableFromInside`, `cone_premise_unrefutable_from_inside`, `cone_plant_fiber_split`, `cone_plant_unrefutable_from_inside`):**
  Using `OplaxHistory.FiberViabilitySplit` and `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`, whenever upstream projections `upStreamOf upObs` identify a viable and a collapsing trace, no sound upstream monitor can distinguish them (`¬ RefutesBeforeCollapse` on the collapsing plant). Realized on `ConePlantState` (`conePlantUpObs` reading `upReserve` only).
- **Witness-port promotion (`witness_port_promotes_class3_to_class2`):**
  Exposing an external 1-bit downstream breach flag (`conePlantPortObs s = (s.upReserve, s.downBreach)`) makes `witnessPortMonitor` sound and Class-2 early-refuting whenever `1 ≤ h` (`0 < downReserve_{t+1}`), while preserving the `h = 0` impossibility boundary.
- **No-Green-Light anti-theorem & `Clearing` join (`no_green_light_from_agreement`, `passing_finite_monitors_never_entails_eternal_premise`, `clearing_resource_constant_while_habitat_collapses`):**
  - For ANY finite horizon `T`, `drainMax`, and `upStream`, there exist `trGood, trBad` agreeing identically on `0..T` (`trGood t = trBad t`), so every sound monitor (on `conePlantUpObs` OR `conePlantPortObs`) returns `false` and `Undecided.Value.u` up to `T`, while `trGood` satisfies `conePlantPremise drainMax` forever and `trBad` violates it at every `T + 1 + k` (`downReserve = 0`).
  - Joined explicitly to `Clearing.center_not_derived` and `Clearing.undermines_within_renewal` / `Clearing.unsupported_with`: `Clearing`'s dependence-closed self-significance leaves the living, related dweller uncounted from the clearer's standpoint, and `.resource` stays constant at `1` across all `t` while `.habitat` drops `2 → 1 → 0` and `.dweller` loses support from step `2`.

---

## 3. Verbatim Verification Outputs

### Build & 0-Axiom Audit (`scratch_build.py`)

Command:
`python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py experiments/hard-unknowns/lean-rule2-recognition Becoming.PremiseRecognition`

```json
{
  "tree": "/Users/ren/.gemini/antigravity/worktrees/6221b989-d1c5-405c-a461-fe7386a87d9b/swarm-r1-misspec-taxonomy-798eb91f/experiments/hard-unknowns/lean-rule2-recognition",
  "modules": 135,
  "ran": [
    "Becoming.PremiseRecognition",
    "BecomingPremiseRecognitionAxiomAudit"
  ],
  "reused": 134,
  "unclean": [],
  "audits": {
    "Becoming.PremiseRecognition": {
      "theorems": 74,
      "declarations": 112,
      "with_axioms": {}
    }
  },
  "seconds": {
    "Becoming.PremiseRecognition": 3.483,
    "BecomingPremiseRecognitionAxiomAudit": 0.519
  }
}
```

### Regex & Hygiene Checks (`Becoming/PremiseRecognition.lean`)

- `declarations`: `112`
- `theorems`: `74`
- `private`: `[]`
- `unnamed_instances`: `[]`
- `bad_market_names`: `{}`
- `MARKET_EN_entire_file`: `[]`
- `forbidden_tokens`: `{}`

---

## 4. Rule-2 Recognition Boundaries (What Is NOT Shown)

1. **Empirical membership in an envelope (`Part 1`):** `optVal_misspec_lipschitz` and `optVal_misspec_sum_bound` certify a coarsening gap only *if* the empirical-vs-true weight table discrepancy lies within `(posDelta, totDelta)` or `(posL1, totL1)`. No theorem verifies that a real system's sample error satisfies those bounds.
2. **Physical reserve model & headroom (`Part 2` & `Part 3 Class 2`):** `SlackSafeHandoff` and `BoundedLinearReserve` assume known reserve bounds `B`, linear discrete subtraction `reserve - drain`, and single-step headroom `1 ≤ h`. A jump violating `d t + h ≤ reserve_t` collapses in one step at `h = 0` before any sound monitor fires.
3. **Witness-port integrity (`Part 3 Class 3`):** `witness_port_promotes_class3_to_class2` requires an uncorrupted downstream bit `downBreach`. If the observed channel itself omits or aliases the breach (or if the center selects only over an upstream dependence cone as in `Clearing.center_not_derived`), internal soundness cannot reject silent collapse.
4. **No finite green light (`Part 3`):** Passing every sound monitor up to any finite `T` yields `Undecided.Value.u`, never `Undecided.Value.t`. Empirical recognition remains fallible (`AGENTS.md` Rule 2).
