# Erratum (`genesis-seam-a-v1` · 2026-12-23)

> **Status of frozen artifacts:** `FREEZE-SPEC.json`, `PROTOCOL.md`, `run_seam_a.py`, and `results/summary.json` remain **byte-for-byte unchanged** (`Rule 2`). All five original pre-registered hypothesis verdicts (**`H1 DEFEATED`, `H2 PASS`, `H3 DEFEATED`, `H4 PASS`, `H5 PASS`**; overall **`MIXED`**) stand verbatim. This erratum corrects **overstated interpretations** and one **demonstrably false causal explanation** uncovered by independent read-only review (**Claude Opus `high`** + **Codex Astra `gpt-6.3-astra/high`**).

---

## 1. P0-1 · "Retained orthogonal residual drives recovery" is retracted

- **Original overstated claim** (`RESULTS.md` §1, `status.json`, `GENESIS-FOUNDATION.zh.md`): credited pre-shift residual retention (`R_perp`) as causally necessary for recovering from `0/20` to `14–15/20` survival.
- **Why it is wrong**:
  1. In `run_seam_a.py`, `residual_basis` is simply the orthogonal complement of `u1_hat` (no learned features are retained in it), and every arm except `B2`/`B3` continues receiving the full ambient input `x` at every step.
  2. Comparing `Arm` vs `B2`/`B3` confounds pre-shift retention with **complementary input access, parameter count, nonlinear adaptation, optimizer, training schedule, and probe budget**.
  3. **Exploratory post-hoc check by Claude Opus** (20 new seeds `7001–7020`, **NOT pre-registered**, run in-memory without touching frozen artifacts):
     - `Arm` / `B1` as published: `20/20` / `20/20` survived (median final MSE `0.346` / `0.374`)
     - Residual erased, complement recomputed after alarm: **`18/20`** survived (median final MSE `0.421`)
     - Raw `x`, no residual at all, random probes: **`16/20`** survived (median final MSE `0.421`)
     - Residual kept, **no probes**: **`2/20`** survived (median final MSE `2.122`)
     - Residual kept, **no probes**, same extra training: **`3/20`** survived (median final MSE `1.633`)
     - `B2` / `B3` as published: `0/20` / `0/20` survived (median final MSE `2.546` / `2.628`)
- **Corrected claim**:
  > Learners barred from the new input directions cannot recover (`B2`/`B3`: `0/20`). Learners with access to the full input and `48` paid probes usually do (`14–15/20` held-out). Choosing probes by ensemble disagreement (`QBC`) was **not shown** to beat random probing (`H1`/`H3` `DEFEATED`). This experiment does **not** establish causal necessity of pre-shift residual retention, autonomous inquiry formation, or `Q14` progress.

---

## 2. P1-3 · Demonstrably false explanation of `B3`'s `22.8` mean probes

- **Original false claim** (`RESULTS.md:55`, `status.json:6`): attributed `B3_ErasedResidualActive`'s mean `22.8` probes (instead of `48.0`) to mid-probing `PC1` bankruptcy.
- **Verified ground truth** (independently checked directly on `results/summary.json`):
  - **All 20/20 `B3` episodes finished all 6 probe rounds long before bankruptcy.**
  - For the **`12` seeds with `r1_dim == 1`**: every seed used exactly **`6` probes** (`12 × 6 = 72`), minimum gap `bankrupt_step - alarm_step = 134` steps.
  - For the **`8` seeds with `r1_dim == 2`**: every seed used exactly **`48` probes** (`8 × 48 = 384`), minimum gap `bankrupt_step - alarm_step = 113` steps.
  - Weighted mean: `(72 + 384) / 20 = 456 / 20 = 22.8`.
- **Actual root cause**: in `run_seam_a.py`, the angular diversity selector (`abs(dot(u, c)) < DIVERSITY_MAX_ABS_DOT`, with fallback still rejecting `abs(dot) > 0.9999`) leaves only **one** feasible candidate per round on a 1D subspace (`{+1, -1}`). The loop still incremented `rounds_done`, exiting after 6 probes total.
- **Impact on `H2`**: the numerical outcome survives (even the 8 `dim=2` `B3` seeds that used all `48` probes had `0/8` survival and lost to `Arm`), though `H2` remains a comparison against input-barred baselines (see §3).

---

## 3. Additional Scope & Statistical Qualifications (`P1` / `P2`)

1. **`H2` is an input-barring ceiling check, not a competitive baseline**: `U2` is independent of what `B2`/`B3` can observe, so their error cannot drop below the target variance (`median 2.443` held-out; they scored `2.496` and `2.550`). The `p = 1/1048576` sign-test value reflects this design constraint, not an algorithmic breakthrough. Also `B2`'s reported `0.000` `U2` alignment is imposed by lacking an ensemble rather than measured.
2. **`H4` is deterministic reserve arithmetic**: `W1` runs identically to `Arm` with `72` less initial reserve (`120 → 48`). Every `W1` survival outcome equals `min_reserve(Arm) > 82 = 10 + 72`.
3. **`H1` / `H3` power**: `DEFEATED` stands under the frozen rule, but `N = 20` at `α = 0.01` has low statistical power (~12% at a true 65% win rate) — read as **"not shown"**, not proof of zero advantage.
4. **`H5` narrow negative control**: with no alarms triggered, both arms execute identical code (two of three criteria tie automatically), and the Wilson 95% upper bound for `0/20` false alarms is `0.1611 > 0.15`.
5. **Commit provenance**: pre-registration freeze commit `9326105c06` and results commit `f230c7edbe` were share-branch commits; their exact `main` counterparts (identical contents) are **`0edbd40860`** (freeze) and **`58527e0c68`** (results).
6. **Implementation / metadata disclosures**:
   - `r1_dim` distribution is `12` seeds at `1`, `8` seeds at `2` (not only median `1.0`).
   - Consolidation is hard-coded to steps `180–220` before fixed `T_SHIFT = 250`, and the learner shares the base RNG seed used to construct the hidden basis (no hidden variable `U1`/`U2`/`T_SHIFT` is consulted in code).
   - "Final MSE (`T=580`)" in `RESULTS.md` is evaluated at `bankrupt_step` for failed runs.
   - `spec_payload_sha256` covers the canonical `code_sha256` map only and is not verified at runtime.
7. **`docs/LOOP.md` `L11` boundary**: `genesis-seam-a-v1` is a bounded synthetic adaptation/resource experiment — **not** evidence for the open positive half of `Q14`, and **no `v2` is initiated** without a separate protocol justifying why a pre-registered no-residual / no-probe comparison would answer an open question worth testing.
