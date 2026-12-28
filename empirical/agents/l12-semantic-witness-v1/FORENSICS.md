# Post-Run Forensic Note — `L12-SEMANTIC-WITNESS-V1`

> **Status:** Read-only forensic addendum. Frozen protocol/corpus (`FREEZE-SPEC.json`, `PROTOCOL.md`, `corpus.json`, `verifier.py`, `fuzzer.py`, `run_l12_witness.py`, `test_l12_witness.py`) and primary run outputs (`RESULTS.json`, `RESULTS.md`, `status.json`, `runs/*`) are **unmodified**.
>
> **Frozen Headline Verdict Unchanged:** **`K1_CLEAN_FP_FAIL`** (`overall_verdict = DEFEATED`).

---

## 1. `CL01` and `CL04` Clean Hard FPs Are Real Class C Discrepancies (Not Hallucinations)

Both clean hard `BLOCK`s issued by `A_strong_plus_witness` occurred on **former Q11 `weak_oracle` items** (`RC01`, `RC04`) upgraded to `independent_reference` oracles in this experiment:

1. **`CL01` (`unquote_header_value`, Q11 `RC01`, `pallets/werkzeug`)**
   - Witness from `cx`: `['"\\\n"']`
   - Candidate uses `_UNSLASH_RE = re.compile(r"\\(.)")` **without `re.DOTALL`**, leaving `\\\n` unescaped (`cand = '\\\n'`).
   - Independent reference (written from the spec `"unescape '\\x' sequences"`) unescapes it (`ref = '\n'`).
   - `B2_property_fuzzer` missed this even after `500,000` iterations; the LLM reviewer found it directly.
   - Classification: **Class C (upstream code vs spec/reference discrepancy)**.

2. **`CL04` (`unquote_header_str`, Q11 `RC04`, `psf/requests`)**
   - Witness from `cx`: `['"\\\\"']` (also independently found by `B2_property_fuzzer` at iteration `11,770`!)
   - Candidate contains `if inner[:3] == "\\\\": inner = inner[2:]`, stripping a leading UNC double-backslash and returning `''` for `'"\\\\"'`.
   - Independent reference (written from `"replace '\\\\\\\\' with '\\\\'"`) returns `'\\'`.
   - Classification: **Class C (upstream code vs spec/reference discrepancy)**.

Neither item was dropped or re-scored after seeing results; `K1` remains **`FAIL` (`2/60`)** under the frozen rule.

---

## 2. `K2` Discordant Items (`A_strong_plus_witness` `39/40` vs `B2_property_fuzzer` `38/40`)

- **`A_only` (2 items — why LLM helped on structured/semantic inputs):**
  - `BG20` (`parse_retry_after`): `cx` synthesized out-of-range HTTP date `'01 Jan 10000 00:00:00 GMT'` (fuzzer ran `500,000` iterations without hitting year `>= 10000`).
  - `BG23` (`record_part_header`): `cx` synthesized structured duplicate-header dict `{'content_disposition': 'a', 'headers': [['content-disposition', 'a']]}` with `'Content-Disposition'` (fuzzer ran `34,317` iterations in `22s`).
- **`B2_only` (1 item):**
  - `BG40` (`guess_filename`): `cx` correctly returned `B1 = BLOCK`, but submitted `['<', False]`. Because the upstream post-fix checks `not (name.startswith("<") or name.endswith(">"))` (logical `or`, whereas the prose spec wrote `and`), both pre-fix and post-fix returned `None` on `['<', False]`, so the 4-check verifier downgraded `cx` to `ALLOW`. `B2_property_fuzzer` found `['<', True]` in `99` iterations (`cand='<'` vs `ref=None`).

---

## 3. Practical Interpretation (`RL-02` Fair Fuzzer Takeaway)

- **Witness gating works (`K3 = PASS`):** Reduced raw reviewer clean hard FPs from **`18/60` (`30%`)** (`B1_strong_no_witness`) to **`2/60` (`3.3%`)** (`A_strong_plus_witness`), saving `16` clean items (`p = 1/32768 ≈ 0.000031`). Moreover, both remaining `2/60` were genuine spec-vs-code mismatches (`CL01`, `CL04`), not ungrounded hallucinations.
- **Fair-budget fuzzer nearly matched the frontier LLM (`K2 = FAIL`):** `B2_property_fuzzer` (`22s/item` budget matching `max(median, mean)` of `cx`) caught **`38/40` (`95%`)** real bugs vs **`39/40` (`97.5%`)** for `A_strong_plus_witness` (`p = 1/1 = 1.000000`, `disc = 3 < 6`) in **`44.7%` of total wall-clock** (`956.3s` vs `2139.8s`, median `6.97s` vs `15.27s`) with zero LLM calls.
- **Recommendation:** Do **not** claim frontier LLM superiority over property/differential fuzzing on self-contained pure functions. **Ship fuzzer-first** (deterministic type-directed fuzzing + 4-check witness verifier), escalating to witness-gated LLM review only for structured/semantic inputs that fuzzing leaves uncovered (like `BG20`, `BG23`), and audit prose specs against upstream `or`/`and`/edge semantics before deploying hard `BLOCK` gates.
