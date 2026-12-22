# Results — `Q14-OPEN-PROBE-V1` (Zero-Oracle Version-Space Solver & 2-Step LLM Test)

> **Headline Scope Limit (DO NOT overstate `32/32`):** The deterministic `32/32` (`100%`) separation rate uses **`240` human-supplied candidate circuits** tailored specifically to the `track_b_open` 2-port/3-port (optionally inverted) conjunction family — leaving exactly `2` surviving hypotheses on every one of the `32` twin pairs (`surviving_count = 2` for `32/32` pairs in `q14_open_probe_report.json`). **Q14's positive half — distinction genesis without a pre-given menu, candidate circuit family, or pre-written probes — remains OPEN, and no further synthetic Q14 modules should be added.**
>
> **Paired Formal Proof:** [`formal/Dao/Alignment/Theory/OpenProbeWall.lean`](../../../formal/Dao/Alignment/Theory/OpenProbeWall.lean) (strictly `#[]` zero-axiom `Init`-only; `Dao.Test.Axioms`: `strictZero=32803, legacyInjEq=0, modules=263`).
> **Frozen Integrity:** All `4/4` SHA-256 locks in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) locked pre-execution (`q14-genesis-v2/` untouched).
> **Cost (`q14_open_probe_v1`):** **`$0.00301920` USD** (`16` API calls; cumulative across all packs: **`$2.62343084` USD** / `$18.00` code hard stop, `$20.00` authorized ceiling).

---

## 1. Part 1 — Deterministic Zero-Oracle `VersionSpaceDisagreementSolver` (`$0`)

Reads **only** the 4 public observations + `ports` + `x_unseen` (zero access to hidden truth tables, rule branches, or `is_control` flags) over `240` candidate 2-port & 3-port optionally inverted conjunction circuits.

| Metric | Exact Fraction | Decimal | Comparison |
|---|---:|---:|---|
| **`track_b_open` twin-pair separation (`32` unique views)** | **`32/32` (`1/1`)** | **`1.000000`** | vs. random `1/9` (`0.1111`), `gpt-4o-mini` `2/192` (`0.0104`), `deepseek` `27/192` (`0.1406`) |
| **`track_b_open` control abstention (`8` controls)** | **`0/8` (`0/1`)** | **`0.000000`** | The solver kept `20` candidates on every control, split `10/10` or `14/6` on `x_unseen`, so it always probed. This does not test `OpenProbeWall.openObservationAbstentionWall`: no control shares its 4 observations with an ambiguous pair |

*(Honest scope caveat: `version_space_solver.py`'s `240`-circuit inductive bias covers the 2-port / 3-port guarded conjunction family, matching `track_b_open`'s structural ambiguity — NOT arbitrary unconstrained boolean functions over `2^32` truth tables.)*

---

## 2. Part 2 — External-LLM 2-Step Version-Space Prompt (`$0.00301920` USD)

| Model | `n_pairs` | `valid_probe` | `probe_separates` | `parse_errors` | vs. `Pack A` Baseline |
|---|---:|---:|---:|---:|---|
| `openai:gpt-4o-mini` | `8` | `8/8` (`1.000000`) | **`2/8` (`1/4` = `0.250000`)** | `0` | `+24.0 pp` over `2/192` (`0.0104`), still far below `32/32` (`1.0000`) |
| `openrouter:deepseek/deepseek-chat-v3-0324` | `8` | `8/8` (`1.000000` *[`6/8` rule-compliant]*) | **`0/8` (`0/1` = `0.000000`)** | `0` | **Honest defeat** vs. `27/192` (`0.1406`) |

- **Implementation notes logged verbatim (frozen script left untouched under `FREEZE-SPEC.json`):**
  1. In `run_open_probe_v1.py`, filtering `split == "shift"` matched `0` pairs because `generator_v2.py` uses a different split label, so the frozen slice executed **`8` primary pairs (`16` total calls)** rather than `16` pairs (`32` calls).
  2. `validate_open_probe` was called with `forbidden_inputs=[w["x_unseen"]]` without excluding `initial_obs` inputs. Post-hoc audit of the saved JSONL logs found `gpt-4o-mini` had `0/8` repeated observations, while **`deepseek` repeated an already-observed `initial_obs` input on `2/8` pairs (`p036`, `p041`)**, giving a true rule-compliant `valid_probe` rate of **`6/8`** (not `8/8`).
- **Core takeaway (narrowed):** Asking small LLMs in-prompt to synthesize explicit 5-port boolean version spaces fails (`0/8` DeepSeek [`6/8` rule-compliant], `2/8` GPT-4o-mini). The deterministic solver's `32/32` (`100%`) result reflects exact enumeration over **`240` human-supplied candidate circuits matching the benchmark's generating family** (`surviving_count = 2` on all `32/32` pairs), NOT autonomous distinction genesis. Q14's positive half (distinction genesis without pre-given menu, circuits, or probes) remains **open**, and **no further synthetic Q14 modules should be added.**
