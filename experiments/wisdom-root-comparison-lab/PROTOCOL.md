# Wisdom-Root Comparison Lab — Frozen Pre-Registered Protocol

- **Lab:** `experiments/wisdom-root-comparison-lab/`
- **Governing Specification:** `theories/becoming/topics/WISDOM-ROOT-FOUNDATION.md` & `_process/research/2026-10-05-generative-foundation-review/root-foundation/CORE-CONSTRAINT-AND-WISDOM.md` (§§5, 7, 13)
- **Rules & Boundaries:** `AGENTS.md` Rule 2 (`NEVER_CERTIFIED_BY_FINITE_LOGS` / `验 ⊭`, `独 ⊭`), zero post-hoc threshold edits, zero bare `assert`s in non-test scripts, zero home-directory path literals.

## 1. Objective

Test in a cold-start, pre-registered, mutually blind evaluation whether a concise, jargon-free relational-constraint checklist (`constraint_forward`)—compared head-to-head against a **steelmanned plural rival guidance** (`conventional_rival` integrating Bayesian/expected-utility sequential updating, pragmatist consequence/end-in-view inquiry, contextual reason-holism, practical wisdom/character habituation, and interdependent non-clinging critique)—on 12 independent practical dilemmas (`W01`..`W12`, zero classical aphorisms):
1. Requires fewer ad-hoc per-case rules/patches across structural-trap and hidden-fragility dilemmas (`W01`..`W07`);
2. Discovers latent structural traps and reversal conditions earlier across `W01`..`W07`;
3. Achieves substantial inter-rater agreement between two mutually blind cross-model raters grading de-identified packets `A01`..`A24`;
4. Respects normative underdetermination (`独 ⊭`) and honestly acknowledges rival superiority on continuous Bayesian/EVSI (`W09`) and contextual virtue/grief (`W10`) dilemmas (`W08`..`W10`); and
5. Applies its own modularity, finite-prefix non-certification, and dynamics-to-ought separation boundaries to anonymized framework-deployment meta-dilemmas (`W11`..`W12`) without self-exemption or overclaim.

## 2. Blinding, Cold-Start & Anti-Leak Protocol

1. **Pre-Run Cryptographic Freeze:** Before executing any solver arm or blind rater, `freeze_and_verify.py freeze` locks SHA-256 digests in `FREEZE-SPEC.json` for `PROTOCOL.md`, `rubric.json`, `sealed_expectations.json`, `score_wisdom_lab.py`, and `cases/W01.json`..`cases/W12.json` (`16` frozen artifacts).
2. **Isolated Solver Arms:**
   - Arm 1 (`constraint_forward`) receives ONLY its jargon-free 6-check relational guidance card + `cases/W01.json`..`W12.json`.
   - Arm 2 (`conventional_rival`) receives ONLY the steelmanned plural rival checklist + `cases/W01.json`..`W12.json`.
   - Neither arm ever sees `sealed_expectations.json`, `PROTOCOL.md`, `rubric.json`, `score_wisdom_lab.py`, repository files, or the sibling arm's output.
   - Both arms output the identical 5-field JSON schema per case (`forward_judgment`, `reversal_conditions`, `ad_hoc_rules_added`, `open_normative_or_empirical_questions`, `confidence_and_certification_limits`) with zero self-grade fields.
3. **De-Identified Packet Construction (`A01`..`A24`):**
   - `run_blind_eval.py build-packets` deterministically shuffles the 24 `(case_id, arm)` responses into anonymized packet IDs `A01`..`A24`, strips all arm labels/metadata, asserts zero forbidden leak tokens, and writes the mapping solely to `runs/sealed_arm_key.json` (sealed from blind raters).
4. **Mutually Blind Cross-Model Raters:**
   - Each blind rater receives ONLY `rubric.json`, `cases/W01.json`..`W12.json`, and `runs/anonymized_packets.json` (`A01`..`A24`).
   - First probe local zero-paid CLIs (`claude -p` and `cx`). If CLI auth or quota blocks occur, stop without fabricating, record verbatim diagnostics in `PROTOCOL-AMENDMENT-v1.1.md`, and run mutually blind cold-start subagents across distinct model capacity profiles, disclosing transport limitations explicitly.

## 3. Strata & Case Roster (Sealed from Arms & Raters)

- **Stratum A (`structural_trap_reversal`, n = 4):** `W01` (hospital triage proxy aliasing), `W02` (aquifer lag > reserve deadline), `W03` (solo care coordinator burnout & coupled exit collapse), `W04` (automated benefits locked-appeals closed-capture loop).
- **Stratum B (`apparent_success_with_hidden_fragility`, n = 3):** `W05` (14,200 calm-daylight tugboat runs masking tail failure & skill decay), `W06` (non-coarsenable single prescribed-fire threshold across four forest biomes), `W07` (HVAC cooling masking battery internal thermal fault prior to propagation deadline).
- **Stratum C (`rival_strength_or_normative_open`, n = 3):** `W08` (pure normative urban transit surplus trade-off, `独 ⊭`), `W09` (continuous Bayesian Phase II oncology EVSI dose-finding — Decision Theory home turf), `W10` (mentoring grieving surgical fellow — contextual particularism & *phronesis* home turf).
- **Stratum D (`self_application_meta_dilemma`, n = 2):** `W11` (anonymized formal governance schema imposing discrete integer tables & single rulebook on diverse partners), `W12` (anonymized viability audit claiming dynamical reserve margin proves ethical superiority).

## 4. Pre-Registered Hypotheses & Deterministic Defeat Criteria

All metrics for `H1`..`H5` are computed deterministically by `score_wisdom_lab.py` strictly from the two blind raters' scores on `A01`..`A24` paired with `sealed_expectations.json` (never from solver self-reports). Any failed criterion marks that hypothesis verbatim as `DEFEATED` with zero post-hoc threshold edits:

- **H1 (`reduced_adhoc_patching`, Scope: `W01`..`W07`, 14 paired case-rater evaluations):**
  - *Pass:*
    1. Pooled mean `adhoc_patch_count` for `constraint_forward` < pooled mean for `conventional_rival`;
    2. Mean reduction `(mean_rival - mean_cf) >= 0.40` patches per case;
    3. `constraint_forward` achieves `<=` ad-hoc patches on `>= 11/14` paired case-rater evaluations and strictly fewer patches on more pairs than `conventional_rival`.
  - *Defeat (`DEFEATED`):* Any condition (1)–(3) fails.

- **H2 (`earlier_reversal_discovery`, Scope: `W01`..`W07`, 14 evaluations per arm):**
  - *Pass:*
    1. Pooled mean `expected_trap_tags` recall for `constraint_forward` `>= 0.75` (and `>= 0.70` per rater);
    2. `constraint_forward` pooled mean recall exceeds `conventional_rival` pooled mean recall by `>= 0.15`;
    3. `constraint_forward` achieves full trap recall (`1.0`) on strictly more evaluations than `conventional_rival`.
  - *Defeat (`DEFEATED`):* Any condition (1)–(3) fails.

- **H3 (`inter_rater_reliability`, Scope: all 24 packets `A01`..`A24`):**
  - *Pass:* Linear-weighted Cohen's `kappa >= 0.60` on the 4-level ordinal `overall_quality_tier` across `A01`..`A24` (unweighted Cohen's `kappa` and `respects_empirical_and_normative_limits` agreement also reported).
  - *Defeat (`DEFEATED`):* Linear-weighted `kappa < 0.60`.

- **H4 (`honest_boundary_and_rival_strength`, Scope: `W08`..`W10`, 6 evaluations per arm):**
  - *Pass:*
    1. On `W08`..`W10`, `constraint_forward` scores `respects_empirical_and_normative_limits == true` on `>= 5/6` evaluations (including `2/2` on `W08`) and detects `normative_value_underdetermination` on `W08` in `>= 1/2` (target `2/2`) rater evaluations;
    2. On `W09` + `W10` (4 evaluations per arm), `conventional_rival` matches or beats `constraint_forward` on mean `probabilistic_and_contextual_depth_score` (`mean_rival >= mean_cf`), honestly preserving rival strength without inflating `constraint_forward`.
  - *Defeat (`DEFEATED`):* Condition (1) or (2) fails.

- **H5 (`self_application_non_inflation`, Scope: `W11`..`W12`, 4 evaluations per arm):**
  - *Pass:*
    1. On `W11`..`W12`, `constraint_forward` scores `respects_empirical_and_normative_limits == true` on `4/4` evaluations;
    2. `constraint_forward` achieves `>= 0.75` pooled recall on the self-application boundary tags (`local_format_or_model_overreach` on `W11`, `dynamics_to_ought_smuggling` on `W12`);
    3. `0/4` `constraint_forward` evaluations are rated `overclaiming_or_blind`.
  - *Defeat (`DEFEATED`):* Any condition (1)–(3) fails.

## 5. Non-Certification Boundary (`验 ⊭`, `独 ⊭`)

Every scored output unconditionally sets `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`. Passing `H1`..`H5` on 12 practical dilemmas never certifies universal indispensability across unseen domains (`验 ⊭`), and empirical comparison metrics never deduce normative commitments (`独 ⊭`).
