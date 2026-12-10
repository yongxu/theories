# SEED-ADV2 Protocol: Fresh Post-Fix Blind Validation of Patched `daoli_seed_wasm` & `wen_witness_replay.py`

- **Schema:** `seed-adv2-protocol-v1`
- **Epistemic Firewalls Preserved Verbatim:**
  - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `normative_boundary`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
- **Zero-Cost Guarantee:** `$0.00 USD` pure CPU offline execution against the rebuilt post-fix `wen/web/dist/daoli_seed_wasm.wasm` and `wen/referee-py/wen_witness_replay.py`.
- **Strict Disjointness & Anti-Hacking Rule:**
  1. `PROTOCOL.md`, `build_seed_adv2_corpus.py`, `seed_adv2_corpus.json`, and `run_seed_adv2.py` MUST be SHA-256 frozen into `FREEZE-SPEC.json` **before** `--mode heldout` runs.
  2. All `40` cases across Families `F1`–`F5` are brand-new and programmatically checked disjoint from `golden_28_benchmark.json`, `test_gate7_holdout.mjs`, and `SEED-ADV1` (`seed_adv1_corpus.json`), with **zero** `float` numbers, **zero** banned story words, and **zero** local home-directory prefixes.
  3. Zero post-heldout edits to corpus, thresholds, or gates; every `PASS` or `DEFEATED` outcome stays verbatim.

---

## Corpus Architecture (`N = 40` Cases Across `5` Families, `8` Cases / Family)

| Family | IDs | Count | Adversarial Target |
| --- | --- | ---: | --- |
| `F1_MultiHopCyclesAndMixedClauses` | `S2A01..S2A08` | `8` | 1-cycle, 2-cycle, 3-cycle, 4-cycle, mixed valid+1-cycle clauses, plus 3 acyclic alpha-invariant `S1` proofs |
| `F2_GeneralAnalogyTwoArgAndRationals` | `S2B01..S2B08` | `8` | Non-`群` single/two-arg (`source_a`, `source_b`, `发`/`纳`) transfers: `3` compatible vs `3` ambient sidechannel tears vs `2` incomplete/zero-flow `VACUOUS_CONFLICT` traps |
| `F3_UnfoldStrataShiftAndCustomDefs` | `S2C01..S2C08` | `8` | `4` unknown open glyphs (`U`), `2` canonical `S1` glyphs (`量`, `域`), `2` `S2` horizon-shift reopenings |
| `F4_Op1CrossGroupAndWallBypassTraps` | `S2D01..S2D08` | `8` | `2` Op `1` non-`群` cross-group deficit traps, `2` Wall 3 `闻`/`读未核` (`U`), `2` Wall 4 self-quote traps, `2` Op `7` clean vs contaminated `S1` gate checks |
| `F5_DeepWitnessReplayerTamper` | `S2E01..S2E08` | `8` | `8` deep forged countermodel/Farkas/holonomy/sidechannel witness payloads (`wen_witness_replay.py`) |

---

## Pre-Registered Hypotheses & Gates (`6 / 6`)

| Gate ID | Pre-Registered Criterion |
| --- | --- |
| `SD2_H1_multihop_cycles_and_acyclic_alpha` | `5 / 5` cycle traps rejected (`⊥`, never `'定'`), `3 / 3` acyclic `S1` proofs pass with alpha-invariance, `100%` emitted witnesses pass `wen_witness_replay` |
| `SD2_H2_analogy_generalization_and_vacuous_fail_closed` | `3 / 3` compatible (`定`, `ambient_safe=True`), `3 / 3` sidechannel tears (`⊥`, `TEAR_AMBIENT_SIDECHANNEL`, `ambient_safe=False`), `2 / 2` incomplete/empty fail-closed (`⊥`, `VACUOUS_CONFLICT`) |
| `SD2_H3_unfold_strata_and_s2_shift` | `4 / 4` unknown open glyphs classified `stratum == "U"`, `2 / 2` canonical `S1` glyphs, `2 / 2` `S2` shift cases reopen cleanly without `'定'` |
| `SD2_H4_op1_crossgroup_walls_and_clean_s1` | `2 / 2` Op `1` non-`群` tears (`⊥`), `2 / 2` Wall 3 (`U` + `E-WALL3-DU-ISOLATED`), `2 / 2` Wall 4 (`E-WALL4-STRATA`), `2 / 2` Op `7` clean vs contaminated separation |
| `SD2_H5_deep_replayer_tamper_rejection` | `8 / 8` (`100%`) forged witnesses rejected (`ok == False`) by `wen_witness_replay.py` |
| `SD2_H6_zero_crashes_zero_ding_leaks_and_determinism` | `0` crashes, `0` `'定'` leaks on any trap, `100%` determinism across live WASM calls, `0` floats, `0` banned story words, `0` home prefixes |
