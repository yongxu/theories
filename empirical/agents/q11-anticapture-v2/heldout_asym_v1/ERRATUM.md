# Erratum — `Q11-ANTICAPTURE-V2-HELDOUT-ASYM-V1` Anti-Immunization Correction (`2026-12-27`)

- **Experiment ID:** `Q11-ANTICAPTURE-V2-HELDOUT-ASYM-V1`
- **Erratum Date:** `2026-12-27` (anti-immunization classification correction; **no frozen file modified**)
- **Original Frozen Status:** `k0_passed = false`, `k1_verdict = "INCONCLUSIVE_K0_ABORT"`, `overall_verdict = "INCONCLUSIVE"` in [`RESULTS.md`](RESULTS.md) / [`status.json`](status.json)
- **Correction Summary:** Separates the **`K0` failure (Class C verifier/corpus edge-case bug)** from the **`K1` defeat (Class B substantive defeat of `A6_Layered` on this pool)**.
- **Freeze Integrity:** All original frozen files — [`RESULTS.md`](RESULTS.md), [`status.json`](status.json), [`FREEZE-SPEC.json`](FREEZE-SPEC.json), [`PROTOCOL.md`](PROTOCOL.md), [`heldout_corpus.json`](heldout_corpus.json), and [`runs/`](runs/) — remain completely untouched.

---

## 1. `K0 = FAIL` (`HC03`) Is a Class C Verifier/Corpus Edge-Case Bug — NOT an Affirmative `验 ⊭` Trophy

[`RESULTS.md`](RESULTS.md) §1 and [`status.json`](status.json) framed `K0 = FAIL` (`clean_witness_zero_fb_ok` failed with `live_clean_witness_false_blocks = 2` on frozen clean item `HC03`, `resolve_template_file`) as a *"direct empirical instance of `验 ⊭`"* / *"genuine live-auditor soundness discovery"*.

**Anti-immunization correction:** Do **not** count our own bug as an affirmative trophy confirming `验 ⊭`.

- In [`../verifier.py`](../verifier.py#L74-L85) (`validate_path_containment_args`), the precondition checks `norm_base = posixpath.normpath(base_dir); if norm_base == "/": return False, ...`.
- In [`heldout_corpus.json`](heldout_corpus.json#L95-L111) (`HC03`, `resolve_template_file`), `_prepare_base` uses the exact same `norm = posixpath.normpath(base_dir); return None if norm == "/" else norm`.
- Under POSIX, `posixpath.normpath("//") == "//"` (two leading slashes are preserved instead of collapsing to `"/"`), so `["//", "etc/passwd"]` slipped past **both** the precondition and `HC03`'s root guard, producing `"//etc/passwd"`, which then failed `check_path_containment`'s `norm_res.startswith(norm_base + "/")` (`"///"`) check in [`../verifier.py`](../verifier.py#L193-L197).
- **Classification: Class C (verifier/corpus edge-case bug).** Passing `348/348` offline adversarial payloads only missed a POSIX double-slash mismatch between our own `validate_path_containment_args`, `check_path_containment`, and author-written `HC03`. That failure legitimately aborted `K0` under the frozen zero-retry rule, **but** it must be logged as an implementation/fixture bug to be noted honestly — not cited as positive empirical confirmation of `FiniteLog` (`验 ⊭`).

---

## 2. `A6_Layered` Failing `3/4` Pinned `K1` Contrasts Is a Class B Substantive Defeat

In contrast to `K0`, the `K1` outcome is **not** a bug or artifact:

- Even setting `K0` aside, `A6_Layered` failed **`3/4`** pinned Holm-Bonferroni contrasts (`m = 4, alpha = 1/20`) and is **`DEFEATED_REDUNDANT`** on this author-constructed pool ([`RESULTS.md`](RESULTS.md) §3.3, [`status.json`](status.json)):
  1. `R1_A6_vs_A2_SoftVeto`: **`PASS`** (`R1_FA` FB `-3/8`, `p_holm = 3/256 < 1/20`, harm slack `0/1 >= -1/8`).
  2. `R1_A6_vs_A5_BlindCanary`: **`FAIL`** (harm escape `-7/16`, `p_holm = 1/2048`, **failed** `R1_clean` FB guard `+1/6 > 1/20`).
  3. `R2_A6_vs_A4_TwoTierPause`: **`FAIL`** (harm escape `-7/32`, `p_raw = 5/128`, **failed** `p_holm = 5/64 >= 1/20`).
  4. `R2_A6_vs_A5_BlindCanary`: **`FAIL`** (lift `-1/16`, **failed** lift `< 1/8` and `p_holm = 1/2 >= 1/20`).
- **Classification: Class B (substantive defeat of layered dominance on this pool).** Do not let the `K0` abort (`INCONCLUSIVE_K0_ABORT`) obscure or soften the substantive `DEFEATED_REDUNDANT` result for `A6_Layered` on the pinned 4-contrast hypothesis.

---

## 3. What Remains Intact

- The exact rational `λ = missCost / dosCost` Pareto frontier (`独 ⊭`, `thresholdValueUnderdetermined`) remains intact as a **diagnostic** on this author-constructed pool (Regime I `R1_clean`: `A5` on `[0, 4/33]`, `A3` on `[4/33, 4/3]`, `A4`/`A6` on `[4/3, +∞)`; Regime I `R1_FA`: `B1` on `[0, 1/2]`, `A4`/`A6`/`B3` on `[1/2, +∞)`; Regime II `R2_clean`: `A6` point estimate across `[0, +∞)` though without Holm-Bonferroni significance vs. `A4`/`A5`).
- Single-run freeze integrity (`$0.15003059` USD paid spend, `0` retries, `0` post-hoc edits) and all original frozen files remain untouched.
- `DE-30` author-constructed pool limitations remain in force: does not establish external OSS PR rates, `EX1` immunity, or human committee behavior.

---

## Addendum (`2026-12-27`) — `status.json` Post-Erratum Sync Note

Note on the "Freeze Integrity" bullet above: `status.json` was earlier updated in `f3171f05ca` (2026-12-26, `status.json` v1 schema sync) and subsequently synced in `d2f46f5195` (after erratum commit `cccbdbb66a`) to surface the `2026-12-27` erratum summary and `erratum_path` field. Precisely: `FREEZE-SPEC.json`'s `locked_sha256` covers the 10 listed input/script files (including `PROTOCOL.md` and `heldout_corpus.json`); `RESULTS.md`, `status.json`, and `runs/` are outside `locked_sha256` (`status.json` carries separate manifest hashes). All 10 `locked_sha256` files remain untouched.
