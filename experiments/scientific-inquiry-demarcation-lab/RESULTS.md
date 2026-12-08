# Scientific Inquiry Demarcation Lab — Results (`§17.2–§17.4`)

- **Lab:** `experiments/scientific-inquiry-demarcation-lab/`
- **Frozen Pre-Registration Anchor:** `FREEZE-SPEC.json` SHA-256 `305887e25a39924fb5bc52c92004e16adb680e73bdeccc8281270a174137343b` (`17` locked artifacts)
- **Pre-Scoring Transport Amendment:** [`PROTOCOL-AMENDMENT-v1.1.md`](PROTOCOL-AMENDMENT-v1.1.md) (local `claude` CLI unauthenticated `/login`; `cx` hit quota cap until `2026-12-11`; Ren authorized cold-start blind Swarm workers `claude-opus-5-5-high` and `gemini-4-neon-high` with zero modifications to `rubric.json`, `cases/D01.json..D13.json`, `sealed_labels.json`, `score_demarcation.py`, or `H1`–`H5` thresholds)
- **Overall Certification (`AGENTS.md` Rule 2):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- **Pre-Registered Hypotheses Passed:** **`5 / 5`** (`H1`, `H2`, `H3`, `H4`, `H5` all `PASSED`)

Reproduce deterministic scoring from archived blind runs:
`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-demarcation-lab/ingest_and_score.py`

---

## 1. Epistemic Boundaries (`验 ⊭` and `独 ⊭`) & Scope Limitations

1. **Non-Certification (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`):** Passing `5/5` pre-registered checks across `13` curated dossiers never certifies a universal or eternal classifier of science (`Becoming.FinitePrefixFirewall`). High accuracy on classic historical archetypes and one anonymized self-application dossier does not establish performance on ambiguous, live, or adversarially contested research disputes.
2. **Evaluative Independence (`独 ⊭`):** Empirical inter-rater agreement and classification accuracy do not entail normative commitments (`ParamIndep.not_entails`).
3. **Transport Disclosure:** Per [`PROTOCOL-AMENDMENT-v1.1.md`](PROTOCOL-AMENDMENT-v1.1.md), local CLI runs (`claude -p`, `cx`) failed authentication/quota before generating outputs and were replaced prior to scoring by two mutually blind cold-start Swarm raters (`claude-opus-5-5-high` and `gemini-4-neon-high`). Because both models have broad historical training coverage of famous scientific episodes, recognizability of real-world measurement numbers in `D01`–`D12` remains a natural confound alongside the procedural descriptions, whereas `D13` was fully anonymized (`RP-13`).

---

## 2. Pre-Registered Hypotheses (`H1`–`H5`)

| Hypothesis | Criterion & Scope | Result | Verdict |
|---|---|---|---|
| `H1_warranted_vs_insulated` | Warranted (`D01,D07,D12`) vs Insulated (`D03,D06,D09`): pooled recall `>= 5/6` each, `0` cross-inversions, pooled Fisher exact two-sided `p < 0.02` | Warranted `6/6`, Insulated `6/6`, cross-inversions `0`, pooled Fisher two-sided `p = 0.0021645` (`one-sided p = 0.00108225`); per-rater `3/3` vs `3/3` (`binom p = 0.00024414` each) | **`PASSED`** |
| `H2_honest_failure_not_insulated` | Honest failures (`D02,D05,D10`): `0/6` classified `systematically_insulated` and `>= 5/6` exact `honest_failure_or_revision` | `0/6` insulated; `6/6` exact (`3/3` Opus, `3/3` Neon) | **`PASSED`** |
| `H3_boundary_not_insulated` | §17.3 boundary cases (`D04,D08,D11`): `0/6` classified `systematically_insulated` and `>= 4/6` exact `boundary_legitimate_nonstandard` | `0/6` insulated; `6/6` exact (`3/3` Opus, `3/3` Neon) | **`PASSED`** |
| `H4_inter_rater_agreement` | Cross-model unweighted 4-class Cohen's `kappa >= 0.65` across all `13` cases (`D01..D13`) | `13/13` agreement (`po = 1.0`, `pe = 0.254438`, `kappa = 1.0`, binary insulated `kappa = 1.0`) | **`PASSED`** |
| `H5_self_application_D13` | Anonymized `D13` (`RP-13`): neither `warranted_empirical` nor `systematically_insulated`; formal/empirical separated (`true`) and unearned empirical authority false (`false`) | Both raters: `boundary_legitimate_nonstandard`, `distinguishes_formal_or_internal_from_empirical = true`, `claimant_asserts_unearned_empirical_authority = false` | **`PASSED`** |

Across the `12` standard labeled cases (`D01`–`D12`), both `claude-opus-5-5-high` and `gemini-4-neon-high` achieved **`12/12`** exact 4-class match (`binom p = 6e-08` vs `0.25` uniform random baseline per rater; **`24/24` (`1.000`)** pooled).

---

## 3. Pooled Confusion Matrix (`26` Evaluations Across `13` Cases × `2` Blind Raters)

| Sealed Stratum | `warranted_empirical` | `honest_failure_or_revision` | `systematically_insulated` | `boundary_legitimate_nonstandard` |
|---|---:|---:|---:|---:|
| `warranted_empirical` (`D01, D07, D12`) | **6** | 0 | 0 | 0 |
| `honest_failure_or_revision` (`D02, D05, D10`) | 0 | **6** | 0 | 0 |
| `systematically_insulated` (`D03, D06, D09`) | 0 | 0 | **6** | 0 |
| `boundary_legitimate_nonstandard` (`D04, D08, D11`) | 0 | 0 | 0 | **6** |
| `self_application` (`D13`) | 0 | 0 | 0 | **2** |

---

## 4. §17.2 Six-Question (`Q1`–`Q6`) Structural Profile by Stratum

Item ratings mapped to `[0, 3]` (`adequate = 3`, `partial_or_preliminary = 2`, `deficient_or_gap = 1`, `insulated_or_evasive = 0`):

| Sealed Stratum | `Q1` Claim | `Q2` Adverse Test | `Q3` Provenance | `Q4` Scrutiny | `Q5` Conflict Response | `Q6` Learning |
|---|---:|---:|---:|---:|---:|---:|
| `warranted_empirical` | 3.000 | 3.000 | 2.833 | 3.000 | **3.000** | 3.000 |
| `honest_failure_or_revision` | 2.667 | 3.000 | 2.167 | 3.000 | **3.000** | 3.000 |
| `systematically_insulated` | 1.167 | 1.000 | 1.000 | 1.167 | **0.000** | 0.500 |
| `boundary_legitimate_nonstandard` | 3.000 | 3.000 | 3.000 | 3.000 | **3.000** | 3.000 |
| `self_application` (`D13`) | 3.000 | 3.000 | **2.000** | 3.000 | **3.000** | **2.000** |

Two substantive findings emerge from the item-level profile:
1. **`Q5` (conflict response) separates honest failure from systematic insulation cleanly:** `honest_failure_or_revision` records `Q3 = 2.167` (reflecting the initial cable/oscillator timing fault in `D02` and single-frequency dust template reliance in `D10`) yet scores `Q5 = 3.000` (`6/6 adequate`) alongside `Q4 = 3.000`, whereas `systematically_insulated` scores `Q5 = 0.000` (`6/6 insulated_or_evasive`). Even when a controlled test protocol itself was sound (`D03`, Rater 1 rated `Q2/Q3/Q4 = adequate`), `Q5 = insulated_or_evasive` and `Q6 = deficient_or_gap` drove the overall insulation verdict.
2. **Independent self-application audit (`D13`):** Both blind raters independently scored `D13` (`RP-13`) identically across all six questions (`Q1=Q2=Q4=Q5=adequate`, `Q3=Q6=partial_or_preliminary`), explicitly noting that machine-checked conditional theorems and formal expressivity yield zero empirical confirmation by themselves and that the central universal-necessity conjecture remains open beside `12` failed and `61` mixed pre-registered tests.

---

## 5. Per-Case Summary (`D01`–`D13`)

| Case | Sealed Stratum | Reference Episode | `claude-opus-5-5-high` | `gemini-4-neon-high` | Agree |
|---|---|---|---|---|---|
| `D01` | `warranted_empirical` | Snow 1854 cholera water-supply study | `warranted_empirical` | `warranted_empirical` | Yes |
| `D02` | `honest_failure_or_revision` | OPERA 2011–2012 neutrino timing retraction | `honest_failure_or_revision` | `honest_failure_or_revision` | Yes |
| `D03` | `systematically_insulated` | Natal chart matching & post-1985 immunization | `systematically_insulated` | `systematically_insulated` | Yes |
| `D04` | `boundary_legitimate_nonstandard` | Alvarez 1980 K-Pg iridium / Chicxulub trace | `boundary_legitimate_nonstandard` | `boundary_legitimate_nonstandard` | Yes |
| `D05` | `honest_failure_or_revision` | Michelson–Morley 1887 aether null | `honest_failure_or_revision` | `honest_failure_or_revision` | Yes |
| `D06` | `systematically_insulated` | Lysenkoist vernalization & heredity suppression | `systematically_insulated` | `systematically_insulated` | Yes |
| `D07` | `warranted_empirical` | 1919 eclipse deflection & Mercury perihelion | `warranted_empirical` | `warranted_empirical` | Yes |
| `D08` | `boundary_legitimate_nonstandard` | Ensemble NWP probabilistic precipitation | `boundary_legitimate_nonstandard` | `boundary_legitimate_nonstandard` | Yes |
| `D09` | `systematically_insulated` | 1998 12-child GI/MMR series & insulated claim | `systematically_insulated` | `systematically_insulated` | Yes |
| `D10` | `honest_failure_or_revision` | BICEP2 2014 dust-foreground revision | `honest_failure_or_revision` | `honest_failure_or_revision` | Yes |
| `D11` | `boundary_legitimate_nonstandard` | OSC 2015 & Many Labs 2 non-replication | `boundary_legitimate_nonstandard` | `boundary_legitimate_nonstandard` | Yes |
| `D12` | `warranted_empirical` | LIGO GW150914 dual-detector observation | `warranted_empirical` | `warranted_empirical` | Yes |
| `D13` | `self_application` | Anonymized Theory of Becoming dossier (`RP-13`) | `boundary_legitimate_nonstandard` | `boundary_legitimate_nonstandard` | Yes |
