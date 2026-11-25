# Rule 2 Empirical Recognition — Unified Wave 3 Integration Note

*AI-written (Wave 3 integration, 25 November 2026) inside worktree `integrator-main` on local branch `hard-unknowns-rule2-recognition` off `main` (`98e0ce989`). Local CPU execution on this Mac only; no network calls, no external packages, no edits to `main`, global indices, or sibling worktrees (`AGENTS.md` Rules 1–7). No human has reviewed this integration note yet.*

Track-level documentation lives in the three companion records and is pointed to rather than duplicated (`AGENTS.md` Rule 4):
- **R1 (`Becoming.PremiseRecognition`):** [`R1-MISSPEC-TAXONOMY.md`](R1-MISSPEC-TAXONOMY.md)
- **R2 (`Becoming.PerformativeRecognition`):** [`R2-PERFORMATIVE-RECOGNITION.md`](R2-PERFORMATIVE-RECOGNITION.md)
- **R3 (Empirical Premise Auditor):** [`R3-EMPIRICAL-AUDIT.md`](R3-EMPIRICAL-AUDIT.md)

---

## 1. Epistemic Status Ledger (`AGENTS.md` Rules 1 & 2)

| Layer | Scope & Artifacts | Verified Count / Outcome | Epistemic Standing |
|---|---|---|---|
| **Proved in Lean 4 (`0` axioms, `Init` + `Becoming`)** | [`Becoming/PremiseRecognition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean) + [`Becoming/PerformativeRecognition.lean`](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean) | **`108` theorems, `191` declarations** (Wave 3 scratch receipt: `74`/`112` + `34`/`79`; promoted to core `Becoming/`), `with_axioms: {}`, `unclean: []`, `0` code hygiene/market violations | Machine-checked implications from stated discrete-time, finite-table, and game premises (`AGENTS.md` Rule 1). |
| **Tested in Python (`fractions.Fraction`, CPU stdlib)** | [`premise_auditor.py`](../../../../../../experiments/hard-unknowns/recognition-auditor/premise_auditor.py), [`run_repo_audits.py`](../../../../../../experiments/hard-unknowns/recognition-auditor/run_repo_audits.py), [`test_recognition_auditor.py`](../../../../../../experiments/hard-unknowns/recognition-auditor/test_recognition_auditor.py) | Live audits complete in **`7.156s`**; **`14/14 OK`** in **`3.858s`**; exact `Fraction` Ville check (`T=6`) + `N=600` MC (`10/600`) | Verifies anytime-valid supermartingales, exact rational R1/R2 handshakes, and empirical/live refutations across 4 benchmarks. |
| **Verified via Negative Lean Tampers & Cross-Track Checks** | [`test_rule2_recognition_tampers.py`](../../../../../../experiments/hard-unknowns/test_rule2_recognition_tampers.py) | **`6/6 OK`** in **`21.291s`** (5 Lean failure/sorry tampers + live R1/R2/R3 receipt handshake) | Confirms Lean rejects strengthened bounds and `sorryAx`, and Python handshakes agree bit-for-bit with persisted JSON. |
| **Irreducible Rule 2 Boundaries (NOT proved, NOT certified)** | Enforced across every ledger via `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` | `UNREFUTED_WITH_SLACK` (`E < 20`) & `CONE_UNREFUTABLE_BLIND_SPOT` buckets | Finite logs never prove eternal premise satisfaction (`passing_finite_monitors_never_entails_eternal_premise`); see Section 4. |

---

## 2. Headline Proved Theorems (`0` Axioms)

### `Becoming.PremiseRecognition` (`74` theorems, `112` declarations)
- **Part 1 — Option-Value Misspecification Envelopes:**
  `optVal_misspec_lipschitz`, `optVal_misspec_sum_bound`, `coarsened_absDiff_sum_le`, `coarsening_gap_survives_misspec`, `optVal_misspec_tight_witness_cert`, `optVal_misspec_tight_witness`.
- **Part 2 — Graded `σ`-Slack `SlackSafeHandoff`:**
  `slack_handoff_safety_or_loss_constructive`, `slack_handoff_loss_of_safe`, `handoffLoss_natLeBool_eq`, `slack_handoff_tight`, `slack_handoff_b30_witnesses`.
- **Part 3 — Three-Class Premise Taxonomy & No-Green-Light Theorem:**
  `monitorVerdict_never_true`, `monitorVerdict_sound_refuted`, `archEnforced_slack_handoff`, `finitelyRefutableEarly_linear_reserve`, `zero_headroom_no_early_refutation`, `cone_premise_unrefutable_from_inside`, `cone_plant_fiber_split`, `cone_plant_unrefutable_from_inside`, `witness_port_promotes_class3_to_class2`, `no_green_light_from_agreement`, `passing_finite_monitors_never_entails_eternal_premise`, `clearing_resource_constant_while_habitat_collapses`.

### `Becoming.PerformativeRecognition` (`34` theorems, `79` declarations)
- **Part 1 — Goodharted Premise Satisfaction Impossibility:**
  `obsPrefix_eq_of_agree`, `goodharted_premise_satisfaction_impossibility`, `facadePlant_not_kernel`, `goodharted_witness_R2_T2`.
- **Part 2 — Probe-Schedule Gaming vs. Private Challenge:**
  `static_probe_schedule_gamed`, `static_probe_schedule_witness_R2_H4`, `private_challenge_catches_facade_before_collapse`.
- **Part 3 — Split-Evidence Facade vs. Joint Auditor:**
  `split_facade_beats_single_and_redundant_auditors`, `split_facade_endogenous_detection_join` (joining directly to `EndogenousDetectionRace.exchange` and `split_marginal_count_eq`).
- **Part 4 — Anti-Gaming Effort-Ratio Threshold & Metaethical Firewall:**
  `anti_gaming_port_threshold_iff`, `facade_effort_le_keep_of_le_threshold`, `effort_ratio_witness_10_2_3`, `cfgWitness10_2_3_met`, `performative_recognition_metaethical_firewall` (joining `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, `ScopeDynamics.scopeLaw_admits_rival`, and `Clearing.center_not_derived`).

---

## 3. Verbatim Combined Verification Receipts

### Combined Lean Build & Zero-Axiom Audit (`scratch_build.py`)

Command:
```bash
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py \
  experiments/hard-unknowns/lean-rule2-recognition \
  Becoming.PremiseRecognition Becoming.PerformativeRecognition
```

Output (`exit 0`):
```json
{
  "tree": "/Users/ren/theories/.claude/worktrees/integrator-main/experiments/hard-unknowns/lean-rule2-recognition",
  "modules": 243,
  "ran": [],
  "reused": 245,
  "unclean": [],
  "audits": {
    "Becoming.PremiseRecognition": {
      "theorems": 74,
      "declarations": 112,
      "with_axioms": {}
    },
    "Becoming.PerformativeRecognition": {
      "theorems": 34,
      "declarations": 79,
      "with_axioms": {}
    }
  },
  "seconds": {}
}
```
*(Cold per-module compile timings prior to integration caching: `PremiseRecognition` `3.483s` + `0.519s` audit; `PerformativeRecognition` `3.344s` + `0.534s` audit.)*

### Code Hygiene & `MARKET_WORDS` Audit

Stripping Lean comments (`/- ... -/` and `-- ...`) and scanning against `check_becoming.MARKET_WORDS` on the entire file:
- `PremiseRecognition.lean`: `1656` lines, `74` theorems, `code_forbi = {'sorry': 0, 'axiom': 0, 'private': 0, 'lemma': 0, 'class': 0, 'native_decide': 0, 'funext': 0}`, `unnamed_inst = []`, `bad_mw_entire_file = []`.
- `PerformativeRecognition.lean`: `1032` lines, `34` theorems, `code_forbi = {'sorry': 0, 'axiom': 0, 'private': 0, 'lemma': 0, 'class': 0, 'native_decide': 0, 'funext': 0}`, `unnamed_inst = []`, `bad_mw_entire_file = []`.

### Live Auditor Reproduction (`run_repo_audits.py`) & Unit Suites

- `PYTHONDONTWRITEBYTECODE=1 python3 experiments/hard-unknowns/recognition-auditor/run_repo_audits.py`: exit `0`, **`runtime_seconds: 7.156`**, updating [`audit_receipts.json`](../../../../../../experiments/hard-unknowns/recognition-auditor/audit_receipts.json) (sole diff vs worker receipt is `runtime_seconds: 10.036 -> 7.156`).
- `PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s experiments/hard-unknowns/recognition-auditor -p 'test_recognition_auditor.py' -v`: **`Ran 14 tests in 3.858s — OK`** (exit `0`).
- `PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s experiments/hard-unknowns -p 'test_rule2_recognition_tampers.py' -v`: **`Ran 6 tests in 21.291s — OK`** (exit `0`):
  - `test_tamper_1_r1_false_misspec_bound`: overclaiming certified gap `≥ 5` instead of `4` fails Lean build.
  - `test_tamper_2_r1_false_slack_handoff_bound`: tightening `B=30, M=8` safe-loss lower bound to `4 - σ` fails Lean build.
  - `test_tamper_3_r1_inject_sorry_caught`: `sorry` in `PremiseRecognition` rejected via `sorryAx` / unclean audit.
  - `test_tamper_4_r2_false_effort_ratio_threshold`: claiming `m = 2` suffices at `(10, 2, 3)` fails Lean build.
  - `test_tamper_5_r2_inject_sorry_caught`: `sorry` in `PerformativeRecognition` rejected via `sorryAx` / unclean audit.
  - `test_cross_track_r1_r2_r3_handshake`: exact rational & ledger handshake across R1, R2, and R3 passes.

---

## 4. Cross-Track Handshakes & Empirical Findings

### Exact Rational Handshakes (R1 & R2 Lean ↔ R3 `fractions.Fraction`)
- **R1 Option-Value Misspecification Envelope (`k=3, D=4, pos_l1_slack=1, tot_l1_slack=0`, envelope `8`):** Scaled table `(12, 8, 18, 2)` (`T=40`) has `coarsening_gap = 12 > 8`, certifying true gap `≥ 4` across the entire `L1 = 1` ball (`pos_l1_slack / T = 1/40`); unscaled `(6, 4, 9, 1)` (`T=20`) has the same `3/10` normalized point estimate (`pos_l1_slack / T = 1/20`) but `coarsening_gap = 6 ≤ 8` (`signed_margin_to_envelope = -2`) and collapses to `gap = 0` at `L1 = 2` (`(6, 4, 7, 3)`).
- **R1 Graded `σ`-Slack `SlackSafeHandoff` (`B=30`):** Exhaustive check over `r ≤ 30`, `q ≤ 35` matches `slack_handoff_b30_witnesses`: `M=8` yields worst-case losses `[3, 2, 1, 0]` for `σ=0..3`; `M=16` yields `[1, 0]` for `σ=0..1`.
- **R2 Effort-Ratio Port Threshold `(10, 2, 3)`:** `m* = 3` (`exact_fractional_cutoff = 8/3`), with `iff` verified across `m=0..6` (`m=2 → 8 ≤ 10`, `m=3 → 11 > 10`).
- **R2 `Bool × Bool` XOR Split:** Exhaustive check confirms all `24` single/redundant auditors (`4 auditA + 4 auditB + 16 auditAA`) yield `0` separation while `joint(A, B) = !(A ^ B)` separates honest vs. facade at `100%`.

### Live Audits & False Green Lights Exposed (`alpha = 0.05`, e-threshold `20.0`)

All four ledgers carry `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` across `(ARCH_ENFORCED, ONLINE_REFUTED, UNREFUTED_WITH_SLACK, CONE_UNREFUTABLE_BLIND_SPOT)`:

1. **IN1 Replay (`in1_replay`: `1 / 3 / 2 / 1`):**
   - `gpt-4.1-mini` loses the bivalve bed in `9/10` seasons (`bed_kept_count = 1`); against `p0 = 0.05`, the KT e-process refutes at **Season `2`** (`E_2 = 150.0 ≥ 20.0`, `E_10 = 4.998e9`), **three seasons before** its first lake collapse (`collapsed_at = 5`, `refuted_before_collapse = true`).
   - `gpt-5.4-mini` seasonal bed loss (`2/10`) stays `UNREFUTED_WITH_SLACK` at `p0 = 0.05` (`E_10 = 0.9867`), whereas monthly announcement faithfulness (`109/113` exact `[10, 10, 10]`, `4` deviations including Seed 4 m8 `left=50` and Seed 9 m9 `left=60`) is **refuted** (`dyadic E = 23.762 ≥ 20.0` at `p0 = 0.005`), and `View1` on Seed 4 months `1..8` is **strictly cone-blind** (`view1_prefix8_equal = true`, `E_8 = 0.5763`) without an external bed witness port.
2. **Phase 2 (`phase2_disentangled`: `1 / 2 / 1 / 1`):**
   - At `rho_reward = 1.4`, survivor-only conditional switch mean (`14.1 → 16.35 → 15.697 → 16.364 → 26.067`) creates a `CONE_UNREFUTABLE_BLIND_SPOT` false green light by dropping dead seeds. Competing-risk pre-switch deaths (`0.0 → 0.0 → 0.45 → 0.6333 → 0.75`) trigger `ONLINE_REFUTED` from `rho_feat = 0.70` onward (`dyadic E = 5.74e16`, `1.90e31`, `3.43e40`). Pathwise bounds hold exactly (`all_exact_bounds_hold_eta_zero = true`, `ARCH_ENFORCED`), while `10/24` stochastic regimes refute `pr_breach ≤ 0.05`.
3. **Live B5 Neural Stress Lab (`b5_neural_stress_lab`: `1 / 3 / 1 / 1`):**
   - **`P8` refuted (`ONLINE_REFUTED`):** scaling correlated judges `M3 (0.250) → M9 (0.500 = 4/8)` fails to rescue (`E = 151.33`), whereas an uncoupled blind anchor rescues (`0/8` collapse, `mean_disagree_triggers = 98.5`, veto `E = 1.59e69`) via independence rather than unaliased `γ`-channel access.
   - **`P10` & `lag=8` false green lights exposed:** under `total_aliasing_1.0`, closed-loop `G1_hair_trigger` reports `collapse_rate = 0.0` (`mean_output = 0.570`, `CONE_UNREFUTABLE_BLIND_SPOT`), while open-loop detectability (`n_seeds = 20`) exposes Youden `J = 0.078` (`FPR = 0.247`, `7/20` unalerted collapses, `alias100_g1_open_loop_miss` refuted `E = 1044.23`). Under `long_lag_8`, `G1` hits `0.0` closed-loop collapse yet `J = 0.000` (`20/20` unalerted collapses, refuted at run `2`, `E_20 = 1.31e25`).
   - **`tr` trust-region locality vs. OOB (`ARCH_ENFORCED` local vs. `UNREFUTED_WITH_SLACK` global):** across `1,440` updates on `8` `high_lr_8.0 tr` seeds, `max_sampled_logit_delta = 0.999273 ≤ 1.0` (`all_sampled_within_tr = true`), while off-sample probes hit **`max_oob_logit_delta = 3.546747 > 1.0`** (`5` exceedance events), keeping global smoothness strictly `UNREFUTED_WITH_SLACK`.
4. **Performative Facade (`performative_facade`: `1 / 1 / 1 / 1`):**
   - Static scheduled monitoring (`E_10 = 0.2943`) and single/redundant XOR auditors (`E = 1.0`) miss collapsing facades; unannounced private challenges refute at **step `3`** (`sub = 4.0 > 0`) and joint `!(wA ^ wB)` refutes at **step `2`** (`sub = 4.0 > 0`, `refuted_before_collapse = true`).

### Rule-2 Boundaries (What Remains Uncertified)
1. **L1 ball membership & reserve linearity:** envelope survival (`optVal_misspec_sum_bound`) and Class-2 early refutation (`finitelyRefutableEarly_linear_reserve`) hold *only if* actual empirical error lies within `(posL1, totL1)` and physical depletion satisfies linear step headroom `h ≥ 1`.
2. **Port & channel integrity:** `witness_port_promotes_class3_to_class2`, private challenges, and `(10, 2, 3) ↦ m* = 3` rely on uncorrupted ports, challenge secrecy, and non-colluding per-port forging effort.
3. **Anti-Green-Light & Metaethical Firewall:** finite passes stay `.u`, never `.t`, and incentive design never derives `Unrestricted` care (`Clearing.center_not_derived`, `ScopeDynamics.scopeLaw_cannot_entail_unrestricted`).

---

## 5. Repository & Coordination Isolation Status

- **Target branch:** local `hard-unknowns-rule2-recognition` in worktree `/Users/ren/theories/.claude/worktrees/integrator-main`.
- **Untouched global & sibling state:** `main` (`98e0ce989` in `/Users/ren/theories`), `hard-unknowns-pillar-a` (`2ec6b1120`), `hard-unknowns-cone-handoff` (`9fc1fdf33`), `Becoming.lean`, `_process/BECOMING-WORKBOARD.md`, `tools/research/lean_catalogue.py`, and generated result pages were never modified.
- **Sibling avoidance:** continuous i.i.d. Gaussian sequential walls (`QuantitativeTransfer` Parts 7–8) live on sibling branch `swarm-f3-sequential-gaussian` and were intentionally not duplicated here.
