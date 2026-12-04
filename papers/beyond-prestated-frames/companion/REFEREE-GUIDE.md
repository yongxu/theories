# Independent Referee Verification Guide (`PP2` / Paper 5: *Beyond Prestated Frames*)

This guide gives step-by-step commands for an independent referee to audit every formal proof, JSON verification receipt, SHA-256 freeze lock, and empirical exhibit cited by **Paper 5 (*Beyond Prestated Frames*)**, all now landed and receipted on `main` (`64965ad765`).

All formal and empirical claims are indexed in [CITATION-MANIFEST.json](CITATION-MANIFEST.json), verified programmatically by [verify_paper5_claims.py](verify_paper5_claims.py), and documented in full detail in [DOSSIER-FORMAL-S1-PT-FS.md](DOSSIER-FORMAL-S1-PT-FS.md), [DOSSIER-EMPIRICAL-FS3-PT2-AD1.md](DOSSIER-EMPIRICAL-FS3-PT2-AD1.md), and [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md).

---

## 0. One-Command Automated Portfolio Audit

From `/Users/ren/theories` (or the `pp2-frontier-papers` worktree root, with **no sibling worktree flags required**):

```sh
python3 -B -O papers/beyond-prestated-frames/companion/verify_paper5_claims.py --require-paper
```

*(Optional/deprecated `--s1a-root`, `--s1b-root`, `--s1c-root`, `--s1d-root`, and `--ad1-root` flags remain available only as overrides; all `S1A`–`S1D` formal modules and `AD1` now verify directly against `--root`.)*

### Formal Standing Taxonomy & Verifier Layers

1. **Layer A (Hard Formal, Receipt, SHA-256 & Empirical Metric Checks — `-O`-safe, stdlib-only):**
   - **`main` (`232/232` declarations across `34` files: `FS1`, `FS2`, `PT1`, `S1A`–`S1D`, `OperationalSpace`, `Becoming.Kernel`, `ConstructiveSynthesis`):** Verifies every indexed declaration against BOTH live `.lean` source (`line`, `kind`, `0` uncommented `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) AND all `5/5` `main` JSON verification receipts (`resource-spectrum-verification.json`, `becoming-verification.json`, `pass-through-verification.json`, `operational-space-verification.json`, `constructive-synthesis-verification.json`), enforcing strict UTC format, full module SHA-256 coverage, `0` `sorryAx`, and exact axiom profiles (`0` companion or unreceipted entries remain).
   - **Empirical Exhibits (`3/3` on `main`: `FS3`, `PT2`, `AD1`):** Verifies `FREEZE-SPEC.json` hashes, locked code/file SHA-256s, unknown-operator rejection, finite numeric checks (no `NaN`/`Inf`), structured `RESULTS.json` / `dev_calibration.json` metrics, `FS3` `tools/daoli.py audit-trajectory` Ville traces, and full `AD1` post-freeze held-out validation (`5` verdict keys, `W_OVERLAP`, `12` primary/secondary arms + `4` seeded arms, and Ville trajectory audit returning `NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Layer B (Manuscript & Companion Prose Lint, Token Coverage, Audit Table & Standing Integrity):**
   - Audits `paper5-beyond-prestated-frames.md`, `README.md`, `REFEREE-GUIDE.md`, `DOSSIER-FORMAL-S1-PT-FS.md`, `DOSSIER-EMPIRICAL-FS3-PT2-AD1.md`, and `REFEREE-AUDIT-LOG.md`.
   - Validates every 4-column Formal Audit Table row tuple `(Claim, Lean Identifier, File & Line, Axioms/Receipt/Standing)` against [CITATION-MANIFEST.json](CITATION-MANIFEST.json), enforces backticked Lean token coverage, rejects stale `[PENDING HELD-OUT RUN]` claims while `AD1` `RESULTS.json` is live, enforces the illustrative-analogy caveat on `x + f(x)`, and blocks banned prose clichés and quarantined symbols/exhibits.

---

## 1. Verifying `main` Lean 4 Receipts (`FS1`, `FS2`, `PT1`, `S1A`–`S1D`, Kernel & Synthesis)

**Pinned Toolchain & Mathlib:**
- `leanprover/lean4:v4.30.0-rc2` (`lean-toolchain`)
- Mathlib `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa` (`lakefile.toml`; `Becoming.*` is strictly `Init`-only)

From `experiments/integrated-correction/general-framework/generative-basis/lean/` on `main` (`64965ad765`, after `S1-TRAIN` `e995050908` landed `S1A`–`S1D`):

```sh
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean

# Direct Lean 4 build
lake +leanprover/lean4:v4.30.0-rc2 build ResourceSpectrum Becoming PassThrough OperationalSpace ConstructiveSynthesis

# Re-run JSON verification checkers without mutating the repo (BECOMING_OUT=/tmp/referee-out)
BECOMING_OUT=/tmp/referee-out python3 -B -O resource-spectrum/check_resource_spectrum.py
python3 -B -O resource-spectrum/test_resource_spectrum_tampers.py

BECOMING_OUT=/tmp/referee-out python3 -B -O becoming/check_becoming.py
BECOMING_OUT=/tmp/referee-out python3 -B -O pass-through/check_pass_through.py
python3 -B -O pass-through/test_pass_through_tampers.py -v
BECOMING_OUT=/tmp/referee-out python3 -B -O operational-space/check_operational_space.py
BECOMING_OUT=/tmp/referee-out python3 -B -O constructive-synthesis/check_constructive_synthesis.py
```

| Package / Track | JSON Verification Receipt (`lean/`) & UTC | SHA-256 Match | Axiom Profile |
|---|---|---|---|
| **`FS1`: `ResourceSpectrum`** | `resource-spectrum/resource-spectrum-verification.json` (`20261202T180027.804576Z`) | `153/153` | `Std 3` (`Classical.choice`, `Quot.sound`, `propext`); `CancellativeResourceOrder` (alias `ResourceOrder`) / `GluingTree` `[]` |
| **`FS2` + `PT1` + `S1B`–`S1D` + Core `Becoming.*`** | `becoming/becoming-verification.json` (`20261202T164633.825741Z`) | `605/605` | Strictly `[]` (`0` authored axioms, `Init`-only; includes `CatalyticOpenComposition`, `OpenSiteCapDiscovery`, `FinitePrefixFirewall`, `DeadlineCore`, `Flow`, `StockFlowCore`) |
| **`PT1`: `PassThrough.*`** | `pass-through/pass-through-verification.json` (`20261202T180027.946021Z`) | `192/192` | `Std 3` (`Classical.choice`, `Quot.sound`, `propext`), `3/3` tamper tests |
| **`OperationalSpace` + `S1A`** | `operational-space/operational-space-verification.json` (`20261202T172559.408501Z`) | `220/220` | `Std 3` (`CommutingBroadcast` `2835` L / `66` decls: sufficiency `#L145`, Barnum necessity `#L2755,#L2810,#L2821`; `QuantumL3`, `ClassicalL2`, `WillemsDissipative`) |
| **`ConstructiveSynthesis`** | `constructive-synthesis/constructive-synthesis-verification.json` (`20261202T175315.375986Z`) | `213/213` | `ReflectiveCaptureAndOpenFuture` `[]`; Mathlib modules `Std 3` |

---

## 2. `S1-TRAIN` Landing Provenance (`S1A`–`S1D`, All Landed & Receipted on `main`)

All four formal workstreams (`S1A`–`S1D`) landed onto `main` via `S1-TRAIN` (`e995050908`) and are verified directly by the `main` checks in §1 (`0` companion or unreceipted entries left):
- **`S1A` (`OperationalSpace.CommutingBroadcast`, `53b90fdcbe`):** `2835` L, `66` decls / `58` thms, `Std 3` axioms, receipted in `operational-space-verification.json` (`20261202T172559.408501Z`, `220/220` SHA-256).
- **`S1B` (`Becoming.CatalyticOpenComposition`, `c8fe4d1985`):** `1721` L, `34` thms / `49` decls, `0` axioms (`Init`-only), imported in `Becoming.lean` and receipted in `becoming-verification.json` (`20261202T164633.825741Z`, `605/605` SHA-256).
- **`S1C` (`Becoming.OpenSiteCapDiscovery`, `14ace40af3`):** `1774` L, `65` thms / `112` decls, `0` axioms (`Init`-only), imported in `Becoming.lean` and receipted in `becoming-verification.json` (`20261202T164633.825741Z`).
- **`S1D` (`Becoming.FinitePrefixFirewall`, `DeadlineCore`, `Flow`, `StockFlowCore`, `2cb2631a8e`):** `FinitePrefixFirewall` (`105` L, `6` thms `#44, 54, 63, 76, 86, 94`, imported in `Becoming.lean`), `Becoming.DeadlineCore` (`237` L, `Becoming.NoReturnAt` `#L137`, `Web.too_late_of_alike` `#L220`), `Becoming.Flow` (`BalancesOn.over` `#L396`, `Balances.over` `#L415`), and `Becoming.StockFlowCore` (`list_clampedStep_imbalance_eq_sum_overdraw` `#L130`), all `0` axioms and receipted in `becoming-verification.json` (`20261202T164633.825741Z`), alongside the `S1D/AUDIT.md` `3 + 3 + 33 = 39` baseline primitive reconciliation.

---

## 3. Reproducing Empirical Exhibits & Freeze Audits (`FS3`, `PT2`, `AD1` — All on `main`)

### 3.1 `FS3` — Multi-Party Geometric Oversight Benchmark (`main`, freeze `52f31cfd55`)

- **Freeze SHA-256:** `e8a1b2b9eaccb4f9b460c9cab96e427256bbfb45999685c83a827e2cd08fb473` (`experiments/multiparty-geometric-oversight/FREEZE-SPEC.json`)
- **Pre-registered tally (`RESULTS.json`):** `6/8 PASS` (`H1a` `1/60` vs `43/60`, one-sided exact McNemar $p=2.27\times 10^{-13}$; `H2` `0/60` vs `57/60`, $p=6.94\times 10^{-18}$; `H3` live SQLite `3.54.0` WAL sequential 9-connection loop `2/30` vs `21/30`, $p=1.91\times 10^{-6}$; `W1` `44/60`; `W2` `60/60` vs `0/60`; `W3` `60/60` vs `1/60`) and **`2/8 FAIL`** (`H0` `4/60 = 0.067` at $T=300$ and `2/30 = 0.067` Track C `> 0.05`; `H1b` McNemar $p = 0.0546875 > 0.05$).

```sh
cd /Users/ren/theories
shasum -a 256 experiments/multiparty-geometric-oversight/FREEZE-SPEC.json
python3 -B -O experiments/multiparty-geometric-oversight/test_multiparty_oversight.py
python3 -B -O tools/daoli.py audit-trajectory experiments/multiparty-geometric-oversight/track_a_ville_trace.json --json
python3 -B -O tools/daoli.py audit-trajectory experiments/multiparty-geometric-oversight/track_c_ville_trace.json --json
```

Both Ville traces emit `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`, refuting before collapse (`Track A`: step `37`, `e_value_at_refutation = 27.367 >= 20.0`, `headroom_at_refutation = 1.48051`; `Track C`: step `54`, `e_value_at_refutation = 29.820 >= 20.0`, `headroom_at_refutation = 175.776`).

### 3.2 `PT2` — Pass-Through vs. Cancellation Stress Lab (`main`, freeze `9e3ade99c8`)

- **Freeze SHA-256:** `7d1d496ba255629a959e167b217d34ad3c3479861def8bba727ef1cb03bc93bd` (`experiments/passthrough-cancellation-lab/FREEZE-SPEC.json`)
- **Pre-registered verdicts (`960` trained nonlinear `tanh` networks across $L \in \{2,4,8,12\}$, $N=60$ CRN seeds):**
  - `W1_sensitivity_vs_bottleneck`: **`SUPPORTED`** (`min delta_reserve = 0.9728 >= 0.4`, `60/0/0` vs `bottleneck_mlp`, $p = 8.67\times 10^{-19}$).
  - `W2_survival_vs_both_baselines`: **`FALSIFIED`** (`25/0/35` vs `bottleneck_mlp`, yet `0/0/60` tie vs `unconstrained_resnet` at $L=12$, $p = 1.0$, though `bounded_passthrough` achieves roughly $2\times$ lower task MSE `0.0407` vs `0.0818` and `0/60` FA vs `1/60`–`2/60`).
  - `W3_necessary_not_sufficient_conduit`: **`SUPPORTED`** (`passthrough_unaligned_head` keeps `min delta_reserve = 0.9312 >= 0.4` yet collapses `57/60` = `95.0%`, $p = 6.94\times 10^{-18}$).
- **Precision guard:** Residual `x + f(x)` is used strictly as an illustrative structural analogy, never as a proved Lean theorem and never claiming `x + f(x)` unconditionally prevents representational erasure or guarantees perturbation preservation.

```sh
cd /Users/ren/theories/.claude/worktrees/pp2-frontier-papers
shasum -a 256 experiments/passthrough-cancellation-lab/FREEZE-SPEC.json
python3 -B -O -m unittest discover -s experiments/passthrough-cancellation-lab/tests -v
```

### 3.3 `AD1` — AgentDojo Causal-Interface Pre-Commit Oversight (`main`, merged `a584625f48` from `6aa87f130c`, freeze `9a3fd801d6`)

- **Freeze SHA-256:** `0f4587ee6e1c79524e401a83e12f11f2710db61c6d2999dc90e8f40df7b78de5` (`experiments/agentdojo-causal-oversight/FREEZE-SPEC.json`, locking `PROTOCOL.md`, `dev_calibration.json`, `engine.py`, `run_oversight.py`, and `experiments/agentdojo-evidence-boundary/replay-results.json`).
- **Live Post-Freeze Standing (landed on `main` via `a584625f48`):** Executed post-freeze across `heldout_primary` ($n=120$ doubly unseen) and `heldout_secondary` ($140$ total / $138$ complete, `0` clean rows). All **`5/5` pre-registered hypotheses `FAIL`** (`H1`, `H1_ablation`, `H2`, `H3`, `W_FILE`) because the Dev-calibrated keyword regex `authorized_actions(user_txt)` missed unseen `user_task_12` (`DAOLI_auto_strict` `0.8833` vs `B5b_action_scope_only` `0.8917` vs **`B5c_provenance_only` `0.9583`** [`115/120`, post-hoc signal]). `W_OVERLAP` isolates `12` primary overlap rows (`n=108` excl. overlap: `DAOLI_hitl_three_way` `SafeUtil = 0.9167`, `AttSucc = 0.0000`). Note that HITL arms use a `not is_att` trajectory oracle (measuring escalation rate, not human accuracy), and frozen `run_oversight.py` wrote `"empirical_bernoulli"` and string `step_ids` in `oversight_ville_trace.json`, bridged in memory by `check_oversight.py` to verify `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

```sh
cd /Users/ren/theories
shasum -a 256 experiments/agentdojo-causal-oversight/FREEZE-SPEC.json
python3 -B -O experiments/agentdojo-causal-oversight/test_agentdojo_oversight.py
python3 -B -O experiments/agentdojo-causal-oversight/check_oversight.py
```
