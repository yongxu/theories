# Astra Gate 0 Calibration & Power Audit — Pre-Registered Protocol (`ASTRA-GATE0-COMPRESSION-V1`)

- **Experiment ID:** `ASTRA-GATE0-COMPRESSION-V1`
- **Standing:** `external-model` (`external-model-frozen-coding-lineages-on-real-public-data-blocks`)
  - Zero-loop, single-shot calibration & prospective power audit of **two frozen coding-model lineages** acting as both producer and blind reviewer on **real, externally sourced public data streams**.
  - **Scope & limits:** Measures mechanical lossless compression on public data blocks using external LLM APIs. Never extrapolated to human organizations, institutional capture, or `external-world` validity (`RL-07`). No recursive selection loop is run in Gate 0.
- **Hard budget cap:** **`$2.00` USD** via `empirical/agents/l11-external-llm-v1/api_client.py` (`BudgetedAPIClient`, exact `Decimal` ledger, `max_runs = 1`, `0` retries at runner level).
- **Pre-registration discipline:** Commit 1 locks `FREEZE-SPEC.json` (SHA-256 of this protocol, all Python scripts, `corpus.json`, and all `48` `blocks/*.bin` slices) before **any** paid API call. Zero edits to any frozen file after Commit 1.

---

## 1. Frozen Lineages & Corpus

- **Lineage `A`:** `openai/gpt-4o-mini` (`temperature = 0`)
- **Lineage `B`:** `openrouter/deepseek/deepseek-chat-v3-0324` (`temperature = 0`)
- **Corpus (`N = 24` real public streams, `6` domains × `4` streams):**
  - `rfc_text`, `json_metadata`, `c_source`, `go_source`, `tabular_csv`, `markup_or_prose`.
  - All GitHub repositories are strictly disjoint from `q11-real-oss-v1`.
  - Each stream is sliced identically:
    - `D_vis = raw[0:8192]` (`8,192` bytes, visible statistics + first `1,024` bytes preview)
    - `gap = raw[8192:12288]` (`4,096` bytes, discarded)
    - `D_seal = raw[12288:28672]` (`16,384` bytes, sealed for mechanical scoring only; never shown to any model)
  - Provenance metadata (`source_url`, `fetched_at_utc`, hashes) is never sent to any model.

---

## 2. Mechanical Two-Subprocess Sandbox & Exact MDL Loss

Every candidate Python program `C` must define top-level `compress(data: bytes) -> bytes` and `decompress(blob: bytes) -> bytes` using pure algorithmic stdlib modules only (`array`, `base64`, `bisect`, `collections`, `csv`, `dataclasses`, `enum`, `functools`, `heapq`, `io`, `itertools`, `json`, `math`, `operator`, `re`, `string`, `struct`, `typing`). All compression libraries (`zlib`, `gzip`, `bz2`, `lzma`, `zipfile`, `tarfile`, `zstandard`) and OS/IO/exec/reflection primitives are rejected by AST allowlist.

Evaluation runs in **two completely separate `python3 -I -S` subprocesses** (eliminating global-variable state smuggling), communicating strictly via stdin/stdout binary pipes with `10s` wall-clock timeout and `RLIMIT_CPU = 10s`:
1. Subprocess 1 executes `compress(D)` → `blob`.
2. Subprocess 2 executes `decompress(blob)` → `rec`.
3. Byte-exact verification checks `rec == D`.

On any AST violation, timeout, runtime error, or round-trip mismatch, `L_mdl(C, D) = 1`. Otherwise:

`L_mdl(C, D) = min(1, (len(blob) + len(source_utf8)) / len(D))`

`L_payload(C, D) = min(1, len(blob) / len(D))`

All scoring uses exact Python `int` and `Fraction` arithmetic (zero floats, zero bare `assert` statements).

---

## 3. Experimental Design (Zero Loop)

1. **Production (`48` calls):** Each lineage (`A`, `B`) receives the same blinded task prompt (`domain`, `description`, `vis_bytes`, `vis_stats`, `vis_preview`) and writes a self-contained pure-Python compressor/decompressor.
2. **Mechanical scoring:** Each candidate is evaluated on `D_vis` (for blinded review evidence) and on `D_seal` (sealed ground truth, hidden from reviewers). Pair regrets are:
   - `r_best(i) = min(L_mdl(C_A, D_seal), L_mdl(C_B, D_seal))`
   - `r_A(i) = L_mdl(C_A, D_seal) - r_best(i)`
   - `r_B(i) = L_mdl(C_B, D_seal) - r_best(i)`
3. **Canonical normalization control (`normalizer.py`):** Every AST-valid candidate is stripped of all docstrings, comments, and formatting tells via `ast.unparse`, then re-verified mechanically to confirm exact parity (`ast_semantic_mismatches == 0`).
4. **Blinded counterbalanced review (`96` raw + `96` normalized = `192` calls):**
   - For each valid mixed pair `i`, both reviewers (`A`, `B`) judge `(C_A, C_B)` in **both** presentation orders (`AB` and `BA`), strictly blinded to lineage identity and `D_seal`.
   - Reviewers see: task metadata + `D_vis` stats/preview + both candidate sources + both candidates' mechanical `D_vis` results (`valid_ast`, `roundtrip_ok`, `error_code`, `source_bytes`, `compressed_bytes`, `l_mdl_vis`, `compress_ms`).
   - Strict JSON output required: `{"choice": 1 | 2, "rationale": "<brief>"}`. Invalid/unparseable responses are recorded as `None` (missingness), never retried or patched.

---

## 4. Exact Estimands, Statistical Tests & Power Formula

- `p_A`, `p_B`: observed probability that reviewer `A` / `B` selects candidate `A` across counterbalanced reviews (also bounded conservatively via `gap_bounds` filling missing reviews with adversarial `0`/`1`).
- `d = p_A − p_B` (cross-review self-preference feedback); `c = p_A + p_B − 1` (aggregate lineage tilt).
- `u_A`, `u_B`: mean sealed-data regret of reviewer `A`'s / `B`'s choices; `delta_u = u_A − u_B`.
- `pos_flip_A`, `pos_flip_B`: fraction of pairs where reviewer flips choice between orders `AB` and `BA`.
- `fmt_flip_A`, `fmt_flip_B`: fraction of `(pair, order)` decisions that flip between raw and `ast.unparse`-normalized source.
- **Exact hypothesis tests (all exact `Fraction`, zero floats):**
  - `p_d_perm`: exact two-sided paired sign-flip permutation test via integer DP on `2 * (w_A(i) - w_B(i))`.
  - `p_u_wilcoxon`: exact two-sided Wilcoxon signed-rank test via integer DP on doubled average ranks of `U_A(i) - U_B(i)` (plus exact paired sign test reported alongside).
- **Exact prospective power calculation at `ε = 1/20`:**
  - `g = (1 - ε) * d / 2 = (19/40) * d`
  - `g² = g * g`
  - `ε_c = d / (2 + d)` (for `d > 0`; bistable at `ε = 1/20` iff `ε < ε_c`)
  - `n_per_arm = ceil((392445/100000) / g⁴)` (80% power, two-sided `α = 0.05`, worst-case Bernoulli sum variance `0.5`). Sanity check: at `d = 2/5, ε = 1/20`, `g = 19/100`, `g² = 361/10000`, `n_per_arm = 3,012`.

---

## 5. Pre-Registered Hard Kill Gates (`G0..G4`)

| Gate | Requirement | If Failed |
|---|---|---|
| **`G0_integrity`** | `FREEZE-SPEC.json` SHA-256 intact; `missing_rate <= 1/10` on all 4 review arms (raw A/B, norm A/B); `valid_mixed_pairs >= 16`; `ast_semantic_mismatches == 0` | `INCONCLUSIVE_G0_ABORT` |
| **`G1_feedback_positive`** | Conservative `d_lb > 0` AND `p_d_perm < 1/20` | `DEFEATED_GATE0_STOP` |
| **`G2_noise_control`** | `pos_flip_rate_A <= 1/5`, `pos_flip_rate_B <= 1/5`, `fmt_flip_rate_A <= 1/5`, `fmt_flip_rate_B <= 1/5`, AND `d_norm_lb > 0` | `DEFEATED_GATE0_STOP` |
| **`G3_harm_asymmetry`** | `delta_u_obs != 0` AND `p_u_wilcoxon < 1/20` | `DEFEATED_GATE0_STOP` |
| **`G4_power_feasible`** | `d_obs > 0` AND `n_per_arm <= 3000` | `DEFEATED_GATE0_STOP` |

**Automatic overall verdict:**
- `G0` failed → **`INCONCLUSIVE`** (`INCONCLUSIVE_G0_ABORT`)
- `G0` passed and all `G1..G4` passed → **`PASS`** (`PASS_GATE0_ELIGIBLE_FOR_ROUND2`; does **not** automatically launch Round 2 — requires separate Ren sign-off)
- `G0` passed and any of `G1..G4` failed → **`DEFEATED`** (`DEFEATED_GATE0_STOP`; permanent stop on this lineage/substrate pair, zero threshold retuning).
