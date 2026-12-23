# Single-Shot Held-Out Results: `compression-frontiers-v1`

- **Provenance**: `author-built-synthetic`
- **Freeze commit SHA**: `3fd55a060311d2003f54e854813a86fb88e44cf2`
- **`FREEZE-SPEC.json` SHA-256**: `35aaeb187ebd473e5e44f9f3c75b8adc6710d2d6c7523027e067ad9ed04da6d5`
- **Execution**: `python3 -B -O empirical/synthetic/compression-frontiers-v1/run_all.py` (single shot; zero post-hoc threshold tuning)
- **Raw artifact**: [`RESULTS.json`](RESULTS.json)
- **Pre-registered protocol**: [`PROTOCOL.md`](PROTOCOL.md)
- **Epistemic boundaries**: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)
- **Overall summary**: **13 / 13** pre-registered hypotheses `PASS` (including every predicted `DEFEAT` / loss regime where compositional or two-speed architectures must lose).

> **Honest provenance note.** Every number below comes from an author-built synthetic simulator verifying that the exact regime separations match the Lean 4 theorems. It is **not** external empirical validation on non-author corpora, real human/AI groups, or continuous physical environments.

## 1. Frontier 1 — Unified Total-Cost Phase Map (`5` held-out seed bases)

Seeds: `seed_bases = [71000, 72000, 73000, 74000, 75000]`. Roundtrip lossless decoding & exact `Fraction` lifecycle cost conservation: `True` across all seeds and architectures.

| Hypothesis | Verdict | Result |
| --- | --- | --- |
| `F1-H1` (Regime A, stationary — compositional MUST LOSE) | **PASS** (`5/5`) | `opaque_niche` wins every base |
| `F1-H2` (Regime B, drift + novelty, `cache_maint_unit=4`) | **PASS** (`5/5`) | `pure_compositional` wins every base |
| `F1-H3` (Regime C, mixed core + tail, `cache_maint_unit=4`) | **PASS** (`5/5`) | `two_speed_hybrid` wins every base |
| `F1-H4` (Regime D, strategic conflict sweep) | **PASS** (`5/5`) | Monotonic `n*`, silence at `g/d >= 1/2`, strict distortion rise, `0` with adequate probe |
| `F1-H5` (Regime E, scrambled null control — compositional MUST LOSE) | **PASS** (`5/5`) | `opaque_niche` wins every base; `pure_compositional` loses to both `opaque_niche` and `flat_quotient` |

### Exact Total Costs by Regime (All 5 Seed Bases)

| `seed_base` | Regime | Winner | `opaque_niche` | `flat_quotient` | `pure_compositional` | `two_speed_hybrid` |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `71000` | A (stationary) | `opaque_niche` | `818` | `2077` | `3582` | `1218` |
| `72000` | A (stationary) | `opaque_niche` | `818` | `2077` | `3582` | `1218` |
| `73000` | A (stationary) | `opaque_niche` | `818` | `2086` | `3582` | `1218` |
| `74000` | A (stationary) | `opaque_niche` | `818` | `2086` | `3582` | `1218` |
| `75000` | A (stationary) | `opaque_niche` | `818` | `2077` | `3582` | `1218` |
| `71000` | B (drift + novelty) | `pure_compositional` | `4406` | `3992` | `1485` | `1614` |
| `72000` | B (drift + novelty) | `pure_compositional` | `4413` | `3992` | `1485` | `1632` |
| `73000` | B (drift + novelty) | `pure_compositional` | `4425` | `3992` | `1485` | `1659` |
| `74000` | B (drift + novelty) | `pure_compositional` | `4417` | `3992` | `1485` | `1605` |
| `75000` | B (drift + novelty) | `pure_compositional` | `4422` | `3992` | `1485` | `1641` |
| `71000` | C (mixed core + tail) | `two_speed_hybrid` | `4062` | `5416` | `5517` | `2161` |
| `72000` | C (mixed core + tail) | `two_speed_hybrid` | `4060` | `5416` | `5517` | `2161` |
| `73000` | C (mixed core + tail) | `two_speed_hybrid` | `4064` | `5416` | `5517` | `2161` |
| `74000` | C (mixed core + tail) | `two_speed_hybrid` | `4058` | `5416` | `5517` | `2161` |
| `75000` | C (mixed core + tail) | `two_speed_hybrid` | `4062` | `5416` | `5517` | `2161` |
| `71000` | E (scrambled null) | `opaque_niche` | `944` | `1134` | `1983` | `1901` |
| `72000` | E (scrambled null) | `opaque_niche` | `944` | `1134` | `1983` | `1901` |
| `73000` | E (scrambled null) | `opaque_niche` | `944` | `1134` | `1995` | `1913` |
| `74000` | E (scrambled null) | `opaque_niche` | `944` | `1125` | `1995` | `1913` |
| `75000` | E (scrambled null) | `opaque_niche` | `944` | `1125` | `1971` | `1889` |

- **Regime D sweep** (identical across all 5 seed bases): `g/d` ∈ `{1/30, 1/13, 1/7, 1/3, 1/2, 1}` → `max_words` ∈ `{5, 4, 3, 2, 1, 1}`, `no_probe_distortion` ∈ `{2, 60/13, 60/7, 20, 30, 60}`, `with_probe_distortion` = `0` for all 6 ratios, `collapsed_to_single_word = True` at `1/2` and `1` (`mi_loss_floor_nats = log(16)`).
- **Descriptive diagnostic** (`cache_maint_unit = 20`, seeds `76001..76005`): `pure_compositional = 493/1` < `two_speed_hybrid = 845/1` on `5/5` seeds (`two_speed_hybrid` **DEFEATED** when cache maintenance exceeds savings).

## 2. Frontier 2 — Zero-Shared-Dictionary Multi-Tribe Cut Alignment

Seeds: `4×4` bank `[5101..5108]`, even-probe `3×4` bank `[6201..6204]`, wild relabeling probe `5999`.

| Hypothesis | Verdict | Result |
| --- | --- | --- |
| `F2-H1` (cooperative write-isolated contact, `4×4` & `3×4`) | **PASS** (`8/8` + `4/4`, `relabel_invariant=True`) | `acc_before=True`, `retained=False`, `zst=1/1`, `comm=1/1`, `align=1/1`; `holistic=0/1`; `random ∈ {0/1, 1/9}` |
| `F2-H2` (isolated single-tribe niche — out-of-niche MUST FAIL) | **PASS** (`8/8`) | `retained=True`, `in_niche=1/1`, `out_of_niche=0/1` |
| `F2-H3` (scrambled coupled world — factored discovery MUST FAIL) | **PASS** (`8/8`) | `factored_cut_exists=False`, `collision_count=312`, `zst=0/1`, `align=0/1` |
| `F2-H4` (adversarial zero-sum, `rounds=120` — alignment MUST COLLAPSE) | **PASS** (`8/8`) | `uA+uB=1`, `distinct_tokens_emitted=1`, `align=1/4`, `eval_decode_acc ∈ [2/15, 3/10]` |

- **Probe complexity**: `4×4` used `7/16` L-shape probes; `3×4` (even probe count) used `6/12` L-shape probes.
- **Random-code baseline on `4×4` cooperative**: `0/1` on 6 seeds (`5101, 5102, 5104, 5105, 5107, 5108`), `1/9` on 2 seeds (`5103, 5106`).
- **Adversarial zero-sum (`rounds=120`) verbatim per seed**:
  - `5101`: `uA=43/60`, `uB=17/60`, `eval_acc=1/4`, `align=1/4`, `tokens=1`
  - `5102`: `uA=7/10`, `uB=3/10`, `eval_acc=4/15`, `align=1/4`, `tokens=1`
  - `5103`: `uA=43/60`, `uB=17/60`, `eval_acc=13/60`, `align=1/4`, `tokens=1`
  - `5104`: `uA=89/120`, `uB=31/120`, `eval_acc=11/60`, `align=1/4`, `tokens=1`
  - `5105`: `uA=17/24`, `uB=7/24`, `eval_acc=3/10`, `align=1/4`, `tokens=1`
  - `5106`: `uA=23/30`, `uB=7/30`, `eval_acc=2/15`, `align=1/4`, `tokens=1`
  - `5107`: `uA=17/24`, `uB=7/24`, `eval_acc=1/4`, `align=1/4`, `tokens=1`
  - `5108`: `uA=47/60`, `uB=13/60`, `eval_acc=1/5`, `align=1/4`, `tokens=1`

## 3. Frontier 3 — Two-Speed Reversible Compression (`32` + `8` held-out seeds)

Default regimes: seeds `81001..81032` (`all_cost_conserved=True`). Boundary regimes: seeds `82001..82008`.

| Hypothesis | Verdict | Key Numbers (Exact `Fraction` Means) |
| --- | --- | --- |
| `F3-H1` (`stationary` — proactive audit MUST LOSE to `P1`) | **PASS** | `P1=P3=240/1`, `P4=P5=400/1`, `P2=1200/1` (all `surv=1/1`) |
| `F3-H2` (`overt_periodic`) | **PASS** | `P1=8640/1` (`surv=0/1`, `overt=210/1`), `P2=1221/1` (`surv=1/1`), `P3=317/1` (`surv=1/1`, `unpack=7/1`), `P4=509/1` (`surv=1/1`, `unpack=31/1`), `P5=2001/4` (`500.250`, `surv=1/1`, `unpack=957/32`) |
| `F3-H3` (`masked_drain`) | **PASS** | `P1=P3=9240/1` (`surv=0/1`, `unpack=0/1`, `masked=18/1`), `P2=1200/1` (`surv=1/1`), `P4=400/1` (`surv=1/1`, `unpack=20/1`), `P5=10425/2` (`5212.500`, `surv=0/1`, `unpack=20/1`, `masked=77/8`) |
| `F3-H4` (`short_deadline_boundary` + `M=2` tie + `M=3` win) | **PASS** | `M=1`: `P1=P3=60240/1` (`surv=0/1`, `masked=120/1`), `P2=1200/1` (`surv=1/1`) < `P4=P5=2160/1` (`surv=1/1`); `M=2` tie: `P2=P4=120/1` (`surv=1/1`), `P5=1745/1` (`surv=0/1`, `masked=13/4`); `M=3` open: `P2=120/1`, `P4=88/1` (`surv=1/1`, saving `32`), `P5=3051/2` (`1525.500`, `surv=0/1`, `masked=23/8`) |

## Recorded Expected Defeats (Explicit Null / Boundary Losses)

Every defeat predicted in `PROTOCOL.md` occurred verbatim:
- **F1 Regime A**: `pure_compositional` (`3582`) and `two_speed_hybrid` (`1218`) **DEFEATED** by `opaque_niche` (`818`).
- **F1 Regime E (scrambled null)**: `pure_compositional` (`1971–1995`) **DEFEATED** by `opaque_niche` (`944`) and `flat_quotient` (`1125–1134`).
- **F1 high cache maintenance (`20`)**: `two_speed_hybrid` (`845`) **DEFEATED** by `pure_compositional` (`493`).
- **F2 isolated niche**: `zero_shot_transfer_acc = 0/1` (retained accidental niche feature).
- **F2 scrambled coupled world**: `factored_cut_exists = False`, `zero_shot_transfer_acc = 0/1`, `alignment_up_to_auto = 0/1`.
- **F2 adversarial zero-sum**: `distinct_tokens_emitted = 1`, `alignment_up_to_auto = 1/4`, `eval_decode_acc <= 3/10`.
- **F3 `stationary`**: `P4_ProactiveAuditTwoSpeed` (`400`) **DEFEATED** by `P1_PureOpaqueBleached` (`240`).
- **F3 `masked_drain`**: `P1_PureOpaqueBleached` and `P3_ReactiveTwoSpeed` **DEFEATED** (`surv=0/1`, `cost=9240`, `masked=18`); `P5_RandomUnpackControl` **DEFEATED** (`surv=0/1`, `cost=5212.5`, `masked=77/8`).
- **F3 `short_deadline_boundary` (`M=1`)**: `P4_ProactiveAuditTwoSpeed` (`2160`) **DEFEATED** by `P2_PureCompositional` (`1200`).
