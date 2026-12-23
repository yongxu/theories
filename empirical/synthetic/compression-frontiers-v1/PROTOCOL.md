# Pre-Registration Protocol: `compression-frontiers-v1`

- **Provenance**: `author-built-synthetic`
- **Epistemic boundaries**:
  - `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`): passing finite synthetic seeds never certifies general reality outside the modeled trajectory space.
  - `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`): optimal lifecycle cost under a chosen penalty vector does not entail which goals, weights, or stakeholders should count.
- **Branch base**: `fa0f3aa424` (barrel-wired commit `ccc09de487`).
- **Scope**: single-shot held-out synthetic evaluation of the three compression-communication frontiers against the exact Lean 4 theorems in:
  - Frontier 1: `formal/Dao/Core/Communication/TotalCostPhaseMap.lean` (`#[]`) & `formal/Dao/Analysis/Decision/UnifiedCommunicationCost.lean` (Mathlib 3-ax)
  - Frontier 2: `formal/Dao/Core/Communication/TribalCutAlignment.lean` (`#[]`)
  - Frontier 3: `formal/Dao/Core/Communication/TwoSpeedCompression.lean` (`#[]`)

## Held-Out Seed Schedule (Disjoint from Dev Tests)

| Frontier | Dev Test Seeds (Excluded) | Pre-Registered Held-Out Seeds |
| --- | --- | --- |
| F1 (`frontier1_phase_map.py`) | `seed_base=100` (`101, 202, 303, 404, 505`), `42`, `77` | `seed_bases = [71000, 72000, 73000, 74000, 75000]` (5 independent bases); maintenance-defeat diagnostic `seeds = [76001, 76002, 76003, 76004, 76005]` |
| F2 (`frontier2_tribal_alignment.py`) | `3, 5, 7, 11, 17, 42, 1337` | `4×4` bank: `[5101, 5102, 5103, 5104, 5105, 5106, 5107, 5108]`; even-probe `3×4` bank: `[6201, 6202, 6203, 6204]`; relabeling invariance probe: `5999` |
| F3 (`frontier3_two_speed.py`) | `0..24`, `42` | default 4 regimes: `list(range(81001, 81033))` (32 seeds); sandwich boundary (`M=2` tie, `M=3` win): `list(range(82001, 82009))` (8 seeds) |

## Falsifiable Hypotheses (Frozen Before Scoring)

Each hypothesis states both the predicted winner **and** the regime where compositional / two-speed architectures **must lose**. Any violation is recorded verbatim as `FAIL` (or `DEFEAT`); zero post-hoc threshold tuning is allowed.

### Frontier 1 — Unified Total-Cost Phase Map (`F1-H1..F1-H5`)

- **`F1-H1` (Stationary niche — compositional MUST LOSE)**: On Regime A across all 5 held-out seed bases, `opaque_niche` achieves strictly lower total lifecycle cost than both `pure_compositional` and `two_speed_hybrid` (and is the overall winner). All codecs pass lossless roundtrip and cost conservation.
- **`F1-H2` (High drift + combinatorial novelty)**: On Regime B (with shared `cache_maint_unit = 4`) across all 5 held-out seed bases, `pure_compositional` is the overall winner, strictly beating `opaque_niche`, `flat_quotient`, and `two_speed_hybrid`.
- **`F1-H3` (Mixed hot core + drifting novel tail)**: On Regime C (with shared `cache_maint_unit = 4`) across all 5 held-out seed bases, `two_speed_hybrid` is the overall winner, strictly beating both `opaque_niche` and `pure_compositional`.
- **`F1-H4` (Strategic conflict sweep)**: On Regime D across all 5 held-out seed bases and all 6 `g/d` ratios `(1/30, 1/13, 1/7, 1/3, 1/2, 1)`:
  1. Crawford-Sobel partition cap `n*` is non-increasing in `g/d` and satisfies `g/d * n*(n*-1) < 1 <= g/d * (n*+1)*n*`;
  2. For every `g/d >= 1/2`, `n* == 1` (`collapsed_to_single_word == True`) and `mi_loss_floor_nats == log(16)` (within `1e-12`);
  3. `no_probe_distortion` strictly increases with `g/d`;
  4. Adequate probe (`probe = 2 * bias`) gives `with_probe_distortion == 0`.
- **`F1-H5` (Scrambled bijection null control — compositional MUST LOSE)**: On Regime E (fitted nominal root weights via coordinate ascent, `ground_cost` at `1x`) across all 5 held-out seed bases, `pure_compositional` is NOT the winner and has strictly higher total cost than both `opaque_niche` and `flat_quotient`.

### Frontier 2 — Zero-Shared-Dictionary Multi-Tribe Cut Alignment (`F2-H1..F2-H4`)

- **`F2-H1` (Cooperative write-isolated contact, `4×4` & even-probe `3×4`)**: Across all 8 held-out `4×4` seeds (`probe_count = 7 < 16`) and all 4 held-out `3×4` seeds (`probe_count = 6 < 12`):
  - `accidental_before_contact == True`, `accidental_feature_retained == False`;
  - `zero_shot_transfer_acc == 1`, `zero_shot_comm_acc == 1`, `alignment_up_to_auto == 1`;
  - strictly beats both `holistic_zero_shot_acc` and `random_code_zero_shot_acc` on every seed.
  - Additionally, relabeling invariance on held-out seed `5999` yields bit-for-bit identical output dictionaries under wild injective Tribe B symbol relabeling and feature permutation `(2, 0, 1)`.
- **`F2-H2` (Isolated single-tribe niche — out-of-niche MUST FAIL)**: Across all 8 held-out `4×4` seeds, `accidental_feature_retained == True`, `in_niche_transfer_acc == 1`, and `zero_shot_transfer_acc == 0`.
- **`F2-H3` (Scrambled coupled world null control — factored discovery MUST FAIL)**: Across all 8 held-out `4×4` seeds, `factored_cut_exists == False`, `collision_count > 0`, `zero_shot_transfer_acc == 0`, and `alignment_up_to_auto == 0`.
- **`F2-H4` (Adversarial zero-sum signaling — alignment MUST COLLAPSE)**: Across all 8 held-out `4×4` seeds (`rounds = 120`), `sender_total_payoff + receiver_total_payoff == 1`, `distinct_tokens_emitted == 1`, `alignment_up_to_auto == 1/4`, and `eval_decode_acc < 1/2`.

### Frontier 3 — Two-Speed Reversible Compression (`F3-H1..F3-H4`)

- **`F3-H1` (Stationary regime — proactive audit MUST LOSE to pure opaque)**: Across all 32 held-out seeds on `stationary`, all policies satisfy cost conservation; `P1_PureOpaqueBleached` achieves strictly lower mean total cost than both `P4_ProactiveAuditTwoSpeed` and `P2_PureCompositional` (with `P3_ReactiveTwoSpeed` tying `P1` at zero overt shifts).
- **`F3-H2` (Overt periodic shift regime)**: Across all 32 held-out seeds on `overt_periodic`, `P1_PureOpaqueBleached` fails (`survival_rate == 0`), while `P3_ReactiveTwoSpeed` and `P4_ProactiveAuditTwoSpeed` both achieve `survival_rate == 1` and strictly lower mean total cost than both `P1_PureOpaqueBleached` and `P2_PureCompositional`.
- **`F3-H3` (Masked hidden drain regime)**: Across all 32 held-out seeds on `masked_drain`:
  - `P1_PureOpaqueBleached` and `P3_ReactiveTwoSpeed` both collapse (`survival_rate == 0`, `P3.mean_unpack_count == 0`, identical `mean_masked_breaches`);
  - `P4_ProactiveAuditTwoSpeed` achieves `survival_rate == 1` and strictly beats `P2_PureCompositional` on mean total cost;
  - `P4_ProactiveAuditTwoSpeed` matches `P5_RandomUnpackControl` on `mean_unpack_count` exactly and strictly beats `P5` on both `survival_rate` and `mean_total_cost`.
- **`F3-H4` (Short deadline `M=1` & sandwich tightness — two-speed MUST LOSE when window closed)**:
  - On `short_deadline_boundary` (`M=1`, `M*(c_slow - c_fast) = 4 <= 8 = c_unpack`) across 32 held-out seeds, `P2_PureCompositional` and `P4_ProactiveAuditTwoSpeed` both survive, and `P2` strictly beats `P4` on mean total cost.
  - On boundary tie (`M=2`, `2*4 == 8`) across 8 held-out seeds, `P4` survives and ties `P2` identically.
  - On boundary open (`M=3`, `3*4 = 12 > 8`) across 8 held-out seeds, `P4` survives and strictly beats `P2` by `8 * 4 = 32` per horizon.

## Descriptive Diagnostics (Non-Gating)

- F1 maintenance-overhead defeat check: `cache_maint_unit = 20` on held-out seeds `[76001..76005]` (confirming `pure_compositional < two_speed_hybrid` when maintenance exceeds savings).

## Freeze & Execution Rule

1. `freeze.py write` generates `FREEZE-SPEC.json` locking SHA-256 hashes of `PROTOCOL.md`, `run_all.py`, `frontier1_phase_map.py`, `frontier2_tribal_alignment.py`, and `frontier3_two_speed.py`.
2. This protocol, runner, freezer, and `FREEZE-SPEC.json` are committed **before** `run_all.py` executes.
3. `run_all.py` verifies `FREEZE-SPEC.json` before running, refuses to overwrite an existing `RESULTS.json`, and runs **exactly once**.
