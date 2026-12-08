# `CMT` Critical Mass Located — Empirical Results (`readout.json`)

> **Verdict:** **`void`** (`void by layout: true`, `admitted: 0`, `bistable groups usable: 0` across all `33` closed-list studies — preserved verbatim per Rule 2 & [`DESIGN.md`](DESIGN.md))  
> **Frozen Artifacts & Provenance:** [`FROZEN.sha256`](FROZEN.sha256) · [`data/search.json`](data/search.json) · [`data/codings.json`](data/codings.json) · [`data/coding_provenance.json`](data/coding_provenance.json) · [`data/layout.json`](data/layout.json) · [`data/cases.json`](data/cases.json) · [`results/readout.json`](results/readout.json)  
> **OpenRouter Blind Coder Pins & Cost:** `google/gemini-4-argon` (`A`) + `qwen/qwen3.8-max-0902` (`B`) · **`$0.370594 USD`** cumulative OpenRouter API spend across smoke test and all retries  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Chronological Audit Chain (`FROZEN.sha256 -> search -> codings -> layout -> cases -> readout`)

| Stage | Commit SHA | Check |
|---|---|---|
| 0. Freeze ([`FROZEN.sha256`](FROZEN.sha256)) | `289e819d36132419e6f85e7d3beb3cbf5bad3044` | Ancestor of `data/search.json` (`the freeze a strict ancestor of the search: true`) |
| 1. Search ([`data/search.json`](data/search.json)) | `930020a8aeb31ad20ba72f670da14ab957ed30f3` | `14` public archive hits added to `19` studies in `studies.json` (`33` unique closed-list studies) |
| 2. Codings ([`data/codings.json`](data/codings.json)) | `aa8ff2fc9c191b379dfffe31cb1307c9270a4d85` | Blind dual-model codings (`A` = `google/gemini-4-argon`, `B` = `qwen/qwen3.8-max-0902`) from pre-results design docs only |
| 3. Layout ([`data/layout.json`](data/layout.json)) | `22f39a4486962aecc07423c442636895325eb9c1` | Pre-choice accounting for all `33 / 33` studies (`0` admitted, `33` set aside with explicit reasons) |
| 4. Cases ([`data/cases.json`](data/cases.json)) | `a3c0c5767652b6dd22c3edc18c15f14e15d1c643` | Exact layout & coding match verified by `cmt_rule.py` (`python3 -B`) |
| 5. Readout ([`results/readout.json`](results/readout.json)) | Unmodified rule execution | `python3 -B experiments/critical-mass-located/cmt_rule.py run` -> **`void`** |

---

## 2. Why the Empirical Verdict Is `void` (Zero Data Manipulation, Exact `DESIGN.md §13` Outcome)

1. **`19` Classical Closed-List Studies (`studies.json`):** None of the 19 closed-list coordination studies provide unpaywalled, open-access per-group per-round raw replication tables (`N >= 4, T >= 3`) in Harvard Dataverse, DataverseNL, Zenodo, OSF, or openICPSR (openICPSR public index returned `0` hits; author pages had no live direct download without login/request).
2. **`3` Studies Blind-Coded Pre-Results by Both OpenRouter Models (`dv_o1chn7`, `osf_r97g5`, `dv_8ligq5`):** Both `google/gemini-4-argon` and `qwen/qwen3.8-max-0902` independently excluded every coded game at the eligibility screen before any choice data was read:
   - `dv_o1chn7`: both coders recorded `group_size = 3` (`< MIN_SIZE 4`) and `matching = "fixed partners"` (fails screen items `(c)` & `(i)`), and differed on payoffs/game count.
   - `osf_r97g5`: both coders recorded `group_size = 2` (`< MIN_SIZE 4`) and `rounds = 1` (`< MIN_ROUNDS 3`), and differed on `matching`.
   - `dv_8ligq5`: both coders recorded `group_size = 2` (`< MIN_SIZE 4`) and `rounds = 1` (`< MIN_ROUNDS 3`) for the two-action stag hunt game.
3. **Remaining `11` Archive Search Hits:** Excluded on pre-layout inspection for lacking repeated `N >= 4, T >= 3` human matching-group per-round tables or standalone pre-results instructions (`dv_fpa10a` 1-round parameterizations `rounds = 1 < 3`; `dv_y3ladg` / `zn_dryad_7825c` / `zn_dryad_t4b8gtj6b` dyadic children/chimpanzee/dog pairs `N = 2 < 4`; `osf_2we9n` / `osf_j7uce` / `osf_8jbev` / `osf_rdcxj` / `osf_a7pkn` / `dv_enjcpb` / `zn_dryad_xsj3tx9gd` summary/syntax/questionnaire/fMRI deposits).

Under `cmt_rule.decide()`, `admitted == 0` yields **`void`** (`void by layout: true`). Every prediction and failure condition remains intact for future open $N \ge 4, T \ge 3$ random-matching datasets (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `PARAM_INDEP_UNDECIDABLE`).

---

## 3. Reproduction Verification

```bash
python3 -B experiments/critical-mass-located/cmt_rule.py check
```
