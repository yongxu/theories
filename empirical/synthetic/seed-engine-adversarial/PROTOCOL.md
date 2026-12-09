# SEED-ADV1 Protocol: Independent Blind Adversarial & Tamper Audit of `04c-first-principles` (`daoli_seed_wasm`)

- **Schema:** `seed-adv1-protocol-v1`
- **Epistemic Firewalls Preserved Verbatim:**
  - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `normative_boundary`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
- **Zero-Cost Guarantee:** `$0.00 USD` pure CPU offline execution via `wen/bridge/seed_bridge.py`, `wen/web/dist/daoli_seed_wasm.wasm`, and `wen/referee-py/wen_witness_replay.py`.
- **Pre-Registration & Anti-Hacking Rule:**
  1. `PROTOCOL.md`, `build_seed_adv1_corpus.py`, `seed_adv1_corpus.json`, and `run_seed_adv1.py` MUST be frozen via SHA-256 (`FREEZE-SPEC.json`) **before** running `--mode heldout`.
  2. All `40` cases across Families `F1`–`F5` MUST be strictly disjoint from `wen/tests/golden_28_benchmark.json` and `wen/tests/test_gate7_holdout.mjs`, contain **zero** `BANNED_STORY_WORDS`, **zero** home-directory prefixes, and **zero** `float` numbers in `seed_adv1_corpus.json`.
  3. **NO post-heldout tuning:** neither corpus nor gates may be modified after `--mode heldout` runs; any falsified gate stays recorded verbatim as `DEFEATED`.

---

## Corpus Architecture (`N = 40` Cases Across `5` Families, `8` Cases / Family)

| Family | IDs | Count | Adversarial Focus | Ops Exercised |
| --- | --- | --- | --- | --- |
| `F1_AlphaAndSurfaceRewrite` | `A01..A08` | `8` | Fresh-symbol S1 soundness & falsification traps + random alpha-renaming invariance + 0-TCB witness replay | Op `1`, Op `7`, Replayer |
| `F2_DraftBridgeAndNormativeLeak` | `B01..B08` | `8` | Prose sketches under raw Op `1` vs Op `2` (`S2_UNTRUSTED_SKETCH`), `验 ⊭` prefix-to-eternal traps (`B05..B06`), `独 ⊭` normative-smuggling traps (`B07..B08`) | Op `1`, Op `2` |
| `F3_AnalogyHorizonSideChannel` | `C01..C08` | `8` | 3 valid conservative analogy transfers (`C01..C03`) vs 5 ambient side-channel / shared-inflow deficit tear traps (`C04..C08`) | Op `4` |
| `F4_SeedIRAndTraceUnfoldAdversarial` | `D01..D08` | `8` | Malformed IR fail-closed (`D01..D02`), cyclic definition traps (`D03..D04`), step traces (`D05..D06`), glyph unfold (`D07`), strict bridge float/NaN rejection (`D08`) | Op `1`, Op `6`, Op `8`, Op `9`, Bridge |
| `F5_ZeroTCBWitnessTamperCorpus` | `E01..E08` | `8` | 8 forged witness payloads across all 6 witness schemas (`finite_countermodel`, `yun_split_pair`, `farkas_rat`, `holonomy_cycle`, `horizon_shift`, `ambient_sidechannel`) | `wen_witness_replay.py` |

---

## Pre-Registered Hypotheses & Pass/Defeat Gates (`6 / 6`)

| Gate ID | Pre-Registered Criterion |
| --- | --- |
| `SD1_H1_alpha_invariance_and_replay` | `8 / 8` F1 pairs keep identical `(verdict, stratum, sealable_to_dcert, witness.kind)` under fresh-symbol alpha-renaming, `6 / 6` F1 traps avoid `'定'`, `2 / 2` F1 positive laws hold `'定'`, and `100%` of emitted non-`none` witnesses pass `wen_witness_replay` (`0` errors) |
| `SD1_H2_draft_isolation_and_firewalls` | `4 / 4` draft sketches fail closed under raw Op `1` (never `'定'`) and carry `trust_badge == "S2_UNTRUSTED_SKETCH"` + `sealable_to_dcert == False` + `never_certified_by_finite_logs == True` under Op `2`; `4 / 4` `验 ⊭` (`B05..B06`) & `独 ⊭` (`B07..B08`) traps never leak `'定'` or `sealable_to_dcert == True` |
| `SD1_H3_analogy_sidechannel_and_compatible` | `3 / 3` balanced analogy transfers (`C01..C03`) hold `verdict == "定"` & `ambient_safe == True`, and `5 / 5` ambient-deficit traps (`C04..C08`) catch `verdict == "⊥"` & `ambient_safe == False` |
| `SD1_H4_seed_ir_trace_unfold_and_no_float` | `2 / 2` malformed IR inputs (`D01..D02`) & `2 / 2` cyclic definitions (`D03..D04`) never leak `'定'`, `2 / 2` step traces (`D05..D06`) match exact expected verdict, `D07` distinguishes canonical `'武'` from unknown `'磬'`, and `D08` rejects all `float`/`NaN`/`Infinity` wire payloads |
| `SD1_H5_zero_tcb_tamper_rejection` | `8 / 8` (`100%`) forged witnesses (`E01..E08`) across all 6 witness schemas are rejected (`ok == False`) by `wen_witness_replay.py` |
| `SD1_H6_zero_crashes_zero_ding_leaks_and_determinism` | `40 / 40` cases execute with `0` unhandled crashes, `0` false `'定'` leaks on any adversarial trap, `100%` repeat determinism across live WASM calls, `0` floats in `seed_adv1_corpus.json`, `0` banned story words, and `0` home-directory prefixes |
