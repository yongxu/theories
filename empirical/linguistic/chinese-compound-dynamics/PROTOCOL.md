# CCD1 Protocol: Pre-Registered Empirical Chinese Compound-Word Dynamics Audit

- **Protocol ID:** `CCD1`
- **Schema:** `ccd1-protocol-v1`
- **Scope:** Read-only offline empirical linguistic audit of `N = 210` authentic Modern Chinese entries across `5` strata (`60 + 60 + 36 + 24 + 30`), evaluated strictly via exact rational arithmetic (`fractions.Fraction`) and integer parameters (`0` floats, `$0.00 USD`, pure Python 3 stdlib).
- **Epistemic Firewalls (Preserved Verbatim):**
  - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) — A finite 210-item sample can falsify naive universal claims (such as `H6`) or corroborate structural patterns on the sampled strata; it never certifies all Modern Chinese words or future coinage.
  - `normative_boundary`: `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`) — Empirical dynamics of compounding never entail prescriptive language norms or design mandates.
  - **Architectural Isolation:** `readonly_empirical_corpus = true`, `never_enters_kernel_or_solver = true`, `readonly_ui_lens_only = true`. Compound decomposition is strictly an observational lens and never enters the Lean 4 / WASM formal kernel or solver.

---

## 1. Combinatorial Syllable-Collision vs. Prosodic-Cost Reference Model

Exact integer parameters (zero floats):
- Distinct standard Mandarin syllables (with tone): `S = 1300`
- Target portable disambiguated noun vocabulary: `V = 10000`
- `n = 1` (monosyllabic): address space `S^1 = 1300`, average collision load `V / S = 10000 / 1300 = 100 / 13` (`> 7` meanings per syllable).
- `n = 2` (disyllabic): address space `S^2 = 1690000`, average collision load `V / S^2 = 10000 / 1690000 = 1 / 169` (`< 1 / 100`).
- `n = 3` (trisyllabic): address space `S^3 = 2197000000`, average collision load `V / S^3 = 10000 / 2197000000 = 1 / 219700`.

Disyllabic compounding (`n = 2`) is the minimal integer syllable length clearing collision load `<= 1 / 100` while avoiding trisyllabic prosodic length (`n >= 3`) under a uniform-address reference baseline (`V = 10000`, `S = 1300`). Note: natural Chinese morpheme usage is Zipfian rather than uniform, and doubling `V` to `20000` raises `V/S^2` to `2/169 > 1/100`, so this toy calculation serves strictly as a combinatorial order-of-magnitude reference rather than a sharp empirical law.

---

## 2. Corpus Architecture (`N = 210` Entries Across `5` Strata)

| Stratum | ID | Count | Purpose |
| --- | --- | ---: | --- |
| `S1_everyday_nouns` | `S1_01..S1_60` | `60` | Core everyday disyllabic nouns spanning compositional mechanisms AND mandatory anti-confirmation-bias counterexamples (`4` phonetic loans, `5` monomorphemic 联绵词, `6` opaque lexicalized compounds). Globally disjoint from `S2–S5`. |
| `S2_order_pairs` | `S2_01A/B..S2_30A/B` | `60` | `30` authentic Modern Chinese `AB` vs `BA` reversed-order pairs (`60` entries), testing order symmetry vs aspect shift vs asymmetric flip. Globally disjoint from `S1, S3–S5`. |
| `S3_polarity_and_bias` | `S3_01..S3_36` | `36` | `14` dimension/stakes-spanning (`polar_span_dimension`), `9` viable-cycle (`polar_viable_cycle`), `7` conflict/re-projection (`conflict_reprojection`) + `1` honest bleached control (`东西`, `opaque_lexicalized`), and `5` asymmetric-bias `偏义复词` (`asymmetric_companion_frame`). |
| `S4_wen_dao_terms` | `S4_01..S4_24` | `24` | `24` self-reflexive Wen 4.0 / Dao core compounds (`同蕴`..`溯复`). |
| `S5_monosyllabic_baseline` | `S5_01..S5_30` | `30` | `15` everyday modern colloquial verbs vs `15` everyday modern concrete physical-object nominal roots (`水, 火, 山, 人, 手, 眼, 桌, 椅, 瓶, 袋, 树, 车, 书, 门, 杯` — excluding classical/literary nouns). Evaluates `homophone_count_est` (estimated under the 3,500-character 《现代汉语常用字表》 exact-tone inventory caliber) and uniform `standalone_portability` (whether the bare single character stands as an unmarked free modern word without affixation/compounding). |

---

## 3. Mechanism Taxonomy

Every entry carries one canonical `mechanism` tag:

1. `narrowing_modifier_head` (`偏正限定`): Modifier `A` restricts head `B` (`A ∩ B` / attribute intersection).
2. `dual_mirror_synonym` (`同义并列`): Near-synonymous/parallel `A + B` reinforcing a shared semantic field, plural/collective scope, or abstract uplift.
3. `polar_span_dimension` (`极性张维`): Antonym/contrasting poles `A + anti(A)` spanning a continuous or ordinal dimension `[min, max]` rather than collapsing to `∅`.
4. `polar_viable_cycle` (`极性维续循环`): Mutually dependent poles forming an operational switch, exchange, regulation, or sustaining loop.
5. `conflict_reprojection` (`冲突重投`): Incompatible or tensioned poles re-projected onto a higher-level invariant, paradox, or evaluative frame.
6. `asymmetric_companion_frame` (`偏义复词`): Asymmetric pair where `dominant_char` supplies the active referent while `frame_char` acts as historical/prosodic companion (`dominant_char != frame_char`).
7. `process_carrier_condensation` (`动宾/主谓/动补凝结`): Condensation of an action, event, relation, or agent-object process into a compact lexical carrier.
8. `opaque_lexicalized` (`词化漂白`): Synchronically non-compositional or heavily bleached compound whose surface meaning cannot be reliably recovered from `A` and `B` alone.
9. `phonetic_loan` (`音译外来词`): Foreign phonetic borrowing transcribed with Chinese characters for sound rather than morpheme meaning.
10. `monomorphemic_lianmian` (`单语素联绵词`): Single polysyllabic morpheme (`联绵词`) whose two characters are phonologically bound and individually meaningless in the compound.
11. `monosyllabic_baseline` (`单音节基线`): Single-character baseline item in `S5`.

---

## 4. Anti-Confirmation-Bias Rules

1. **Mandatory Non-Compositional Controls (Quota Framing):** `S1` MUST include at least `4` phonetic loans, `5` monomorphemic 联绵词, and `6` heavily bleached/opaque compounds (`>= 15 / 60` non-compositional baseline controls). This `25.00%` (`15/60`) share is a **pre-registered anti-bias quota** ensuring substantial non-compositional classes cannot be ignored, **not** an estimate of natural lexicon-wide prevalence.
2. **Honest Symmetric Pairs in `S2`:** Near-synonymous reversible pairs (`相互/互相`, `喜欢/欢喜`, `整齐/齐整`, `离别/别离`, `演讲/讲演`, `来往/往来`) MUST be tagged honestly as `same_core` / `symmetric` rather than forced into asymmetry.
3. **Honest Bleaching, No Folk Etymology, Global Uniqueness:** Synchronically bleached `东西` ("thing") MUST be tagged `opaque_lexicalized` (`is_compositional = false`); `危机` MUST be glossed as `危 (peril) + 机 (critical trigger/juncture)` without the "danger + opportunity" folk etymology; irreversible stakes (`存亡`, `生灭`) MUST NOT be tagged as self-replenishing `polar_viable_cycle`; all `210` entries MUST have distinct `word` strings.
4. **No Post-Hoc Threshold Edits & Verbatim Outcomes:** `H1–H6` thresholds below are frozen before running `run_audit.py`. Both `PASS` and `DEFEATED` verdicts are reported verbatim; `H6` explicitly tests the naive universal compositional claim and is expected to be `DEFEATED`.
5. **No Floats, No Bare `assert`, No Host Paths:** `run_audit.py` runs deterministically under `python3 -B -O` using only stdlib (`json`, `sys`, `pathlib`, `collections`, `fractions`, `hashlib`), emits zero floats in `results.json`, and checks against local home-directory path leaks.

---

## 5. Pre-Registered Hypotheses & Exact Numeric Thresholds (`H1–H6`)

| ID | Pre-Registered Hypothesis | Exact Pass Criterion (Rational Thresholds) | Expected Epistemic Role |
| --- | --- | --- | --- |
| `H1` | **Combinatorial Collision Relief & Monosyllabic Noun Bottleneck:** Exact integer model shows `n = 2` is the minimal syllable length clearing `V / S^n <= 1 / 100` while avoiding `n >= 3`, and `S5` nouns exhibit higher homophony and lower standalone portability than `S5` verbs. | `V / S >= 5` AND `V / S^2 <= 1 / 100` AND `min_length_clearing == 2` AND `S5 mean_noun_homophones > mean_verb_homophones` AND `S5 noun_low_portability > verb_low_portability`. | Corroboration of disyllabic carrier pressure |
| `H2` | **Narrowing-Only Insufficiency on Compositional Core:** Modifier-head narrowing (`narrowing_only_sufficient == True`) accounts for strictly less than `1 / 2` of compositional compounds across `S1 ∪ S3 ∪ S4` (and `<= 1 / 2` in `S1` alone). | `comp_narrowing(S1∪S3∪S4) / comp_total(S1∪S3∪S4) < 1 / 2` AND `comp_narrowing(S1) / comp_total(S1) <= 1 / 2` AND `distinct_non_narrowing_comp_mechanisms >= 5`. | Refutes "compounds = mere 偏正 narrowing" |
| `H3` | **Non-Commutativity in `AB` vs `BA` Pairs (`S2`):** Majority of reversed-order pairs diverge semantically (`aspect_shift` or `asymmetric_flip`), with `same_core` / `symmetric` in the minority. | `non_symmetric_pairs / 30 >= 2 / 3` (`>= 20 / 30`) AND `distinct_non_symmetric_axes >= 3`. | Confirms structural order sensitivity beyond symmetric synonyms |
| `H4` | **Polarity & Asymmetric-Bias Structure (`S3`):** Antonym/contrasting pairings do not collapse to `narrowing_only_sufficient`; structured polarity/bias mechanisms (`polar_span_dimension`, `polar_viable_cycle`, `conflict_reprojection`, `asymmetric_companion_frame`) cover `>= 4 / 5` of `S3`, and `100%` (`5 / 5`) of `偏义复词` annotate distinct `dominant_char` and `frame_char`. | `narrowing_only(S3) == 0` AND `structured_polarity_bias(S3) / 36 >= 4 / 5` AND `valid_asymmetric_frames == 5 / 5`. | Corroborates non-collapsing polarity & asymmetric companion framing |
| `H5` | **Self-Reflexive Wen 4.0 / Dao Alignment (`S4`):** All `24` framework compounds are compositional (`24 / 24`), span `>= 4` distinct mechanisms, and rely on narrowing-only for strictly `< 1 / 2` of items. | `compositional(S4) / 24 == 1 / 1` AND `distinct_mechanisms(S4) >= 4` AND `narrowing_only(S4) / 24 < 1 / 2`. | Audits self-reflexivity of Wen 4.0 / Dao vocabulary |
| `H6` | **Naive Universal Compositional Decomposition (Falsification Control):** Claims `>= 19 / 20` (`95%`) of Modern Chinese disyllabic nouns (`S1`) AND disyllabic entries (`S1–S4`) are compositionally decomposable (`is_compositional == True`), justifying embedding surface decomposition into the formal kernel. | `non_comp(S1) / 60 <= 1 / 20` AND `non_comp(S1∪S2∪S3∪S4) / 180 <= 1 / 20`. | **Anti-confirmation falsification gate** (expected **`DEFEATED`**, enforcing `readonly_ui_lens_only`) |
