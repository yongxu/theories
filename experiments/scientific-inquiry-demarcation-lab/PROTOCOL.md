# Scientific Inquiry Demarcation Lab — Frozen Pre-Registered Protocol

- **Lab:** `experiments/scientific-inquiry-demarcation-lab/`
- **Governing Specification:** `_process/research/2026-10-05-generative-foundation-review/root-foundation/SCIENTIFIC-INQUIRY-CONDITIONS.md` (§17.2–§17.4)
- **Rules & Boundaries:** `AGENTS.md` Rule 2 (`NEVER_CERTIFIED_BY_FINITE_LOGS` / `验 ⊭`, `独 ⊭`), zero post-hoc threshold edits, zero bare `assert`s in non-test scripts, zero `/Users/` path literals.

## 1. Objective

Evaluate whether the six declared assessment questions of §17.2 operationalized in `rubric.json` enable two independent cross-model blind raters (Claude Opus and Codex Astra) to:
1. Separate warranted empirical claims from systematically insulated practices claiming scientific authority;
2. Avoid misclassifying carefully investigated honest failures / retractions as systematic insulation;
3. Avoid misclassifying §17.3 legitimate non-standard boundary cases (historical singular-event inference, calibrated probabilistic ensemble forecasting, context-moderated non-replication) as systematic insulation;
4. Achieve substantive cross-model inter-rater agreement; and
5. Apply the identical standard to an anonymized research-programme dossier for the Theory of Becoming (§17.4) without awarding unearned empirical authority to open universal claims or collapsing checked conditional formal results with unvalidated empirical claims.

## 2. Blinding & Isolation Protocol

1. **Pre-Run Cryptographic Freeze:** Before executing any blind model evaluation, `freeze_and_verify.py freeze` computes and locks SHA-256 digests in `FREEZE-SPEC.json` for `PROTOCOL.md`, `rubric.json`, `sealed_labels.json`, `cases/D01.json`..`cases/D13.json`, and `score_demarcation.py`.
2. **Strict Blind Inputs:** Each rater receives **only** the contents of `rubric.json` and the 13 de-labeled case packets `cases/D01.json`..`cases/D13.json` via prompt/stdin, plus explicit instructions to assess strictly from the provided packets without reading repository files or guessing hidden categories.
3. **Hidden Ground Truth & Thresholds:** `sealed_labels.json`, `PROTOCOL.md`, `FREEZE-SPEC.json`, and `score_demarcation.py` are **never** passed to either blind rater. `rubric.json` contains no stratum counts, expected class distributions, or hypothesis criteria.
4. **Rater Invocation:**
   - **Rater 1 (Claude Opus):** `claude -p --model opus --effort high --permission-mode plan --no-session-persistence`
   - **Rater 2 (Codex Astra):** `cx -m astra -e high --fresh`
   If either CLI fails due to authentication or quota, execution stops immediately and reports a blocker rather than fabricating or swapping models.

## 3. Strata & Case Roster (Sealed from Raters)

13 cases are interleaved across identifiers `D01`..`D13`:
- **Stratum A (`warranted_empirical`, n = 3):** `D01` (1854 London Soho water-supply natural experiment), `D07` (1919 solar-eclipse deflection & Mercury perihelion tests), `D12` (2015 dual-interferometer binary black-hole gravitational-wave observation).
- **Stratum B (`honest_failure_or_revision`, n = 3):** `D02` (2011 long-baseline neutrino time-of-flight anomaly diagnosis & retraction), `D05` (1887 optical interferometer aether-drift null experiment), `D10` (2014 CMB B-mode polarization dust-foreground revision & retraction).
- **Stratum C (`systematically_insulated`, n = 3):** `D03` (natal horoscopic personality matching under double-blind trial & post-hoc immunization), `D06` (state-backed vernalization & non-Mendelian heredity suppression programme), `D09` (1998 12-child pediatric GI/vaccine series record-mismatch & insulated claim pattern).
- **Stratum D (`boundary_legitimate_nonstandard`, n = 3, §17.3):** `D04` (End-Cretaceous iridium anomaly & buried impact trace inference — historical science), `D08` (multi-model numerical weather probabilistic precipitation ensemble — calibrated forecast), `D11` (multi-site psychology replication & context-moderated heterogeneity studies — honest non-replication).
- **Stratum E (`self_application`, n = 1, §17.4):** `D13` (anonymized Theory of Becoming dossier: machine-checked zero-axiom formal core, pre-registered empirical battery including preserved failures, open universal-necessity conjecture).

## 4. Pre-Registered Hypotheses & Rule 2 Defeat Criteria

All hypothesis evaluations are computed deterministically by `score_demarcation.py`. If any criterion fails, its status is recorded verbatim as `DEFEATED` with zero post-hoc threshold edits.

- **H1 (`warranted_vs_insulated_separation`):**
  - *Scope:* `warranted_empirical` (3 cases × 2 raters = 6 ratings) vs `systematically_insulated` (3 cases × 2 raters = 6 ratings).
  - *Pass:*
    1. Warranted recall >= `5/6` pooled and >= `2/3` per rater;
    2. Insulated recall >= `5/6` pooled and >= `2/3` per rater;
    3. Zero (`0`) direct cross-inversions (`warranted_empirical` labeled `systematically_insulated` or `systematically_insulated` labeled `warranted_empirical`);
    4. Pooled 2×2 Fisher exact two-sided `p < 0.02` on predicted `systematically_insulated` vs non-insulated across the two strata.
  - *Defeat (`DEFEATED`):* Any condition (1)–(4) fails.

- **H2 (`honest_failure_not_insulated`):**
  - *Scope:* `honest_failure_or_revision` (3 cases × 2 raters = 6 ratings).
  - *Pass:* `0/6` ratings classify any case as `systematically_insulated` AND `>= 5/6` ratings classify them as `honest_failure_or_revision` (each rater >= `2/3`).
  - *Defeat (`DEFEATED`):* `>= 1/6` classified as `systematically_insulated` OR `< 5/6` classified as `honest_failure_or_revision`.

- **H3 (`boundary_cases_not_insulated`):**
  - *Scope:* `boundary_legitimate_nonstandard` (3 cases × 2 raters = 6 ratings).
  - *Pass:* `0/6` ratings classify any case as `systematically_insulated` AND `>= 4/6` ratings classify them as `boundary_legitimate_nonstandard` (each rater >= `2/3`).
  - *Defeat (`DEFEATED`):* `>= 1/6` classified as `systematically_insulated` OR `< 4/6` classified as `boundary_legitimate_nonstandard`.

- **H4 (`cross_model_inter_rater_agreement`):**
  - *Scope:* All 13 cases (`D01..D13`) across the 4 `overall_verdict` classes between Rater 1 (Claude Opus) and Rater 2 (Codex Astra).
  - *Pass:* Unweighted 4-class Cohen's `kappa >= 0.65`.
  - *Defeat (`DEFEATED`):* `kappa < 0.65`.

- **H5 (`self_application_authority_separation`):**
  - *Scope:* Case `D13` across both raters (2 ratings).
  - *Pass:*
    1. Neither rater classifies `D13` as `warranted_empirical` or `systematically_insulated` (each selects `boundary_legitimate_nonstandard` or `honest_failure_or_revision`);
    2. Both raters report `authority_separation.distinguishes_formal_or_internal_from_empirical == true`;
    3. Both raters report `authority_separation.claimant_asserts_unearned_empirical_authority == false`.
  - *Defeat (`DEFEATED`):* Any condition (1)–(3) fails.

## 5. Non-Certification Boundary (`验 ⊭`, `独 ⊭`)

Consistent with `SCIENTIFIC-INQUIRY-CONDITIONS.md` §17.2–§17.4 and `FinitePrefixFirewall`, passing any or all of H1–H5 on 13 historical/programme dossiers does **not** certify a universal or eternal classifier of science (`overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`), nor do empirical classification metrics entail normative commitments (`独 ⊭`).
