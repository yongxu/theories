# Independent Referee Verification Guide (`PP2` / Paper 5: *Beyond Prestated Frames*)

This guide gives step-by-step commands for an independent referee to audit every formal proof, JSON verification receipt, SHA-256 freeze lock, empirical exhibit, and unreceipted branch boundary cited by **Paper 5 (*Beyond Prestated Frames*)**.

All formal and empirical claims are indexed in [CITATION-MANIFEST.json](CITATION-MANIFEST.json), verified programmatically by [verify_paper5_claims.py](verify_paper5_claims.py), and documented in full detail in [DOSSIER-FORMAL-S1-PT-FS.md](DOSSIER-FORMAL-S1-PT-FS.md), [DOSSIER-EMPIRICAL-FS3-PT2-AD1.md](DOSSIER-EMPIRICAL-FS3-PT2-AD1.md), and [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md).

---

## 0. One-Command Automated Portfolio Audit

From the `pp2-frontier-papers` worktree root (or `/Users/ren/theories` after landing):

```sh
python3 -B -O papers/beyond-prestated-frames/companion/verify_paper5_claims.py --require-paper
```

Pass explicit sibling worktree roots if inspecting from an arbitrary directory (pass `--allow-partial` only if intentionally skipping absent companion trees):

```sh
python3 -B -O papers/beyond-prestated-frames/companion/verify_paper5_claims.py \
  --require-paper \
  --s1a-root /Users/ren/theories/.claude/worktrees/s1a-barnum-necessity \
  --s1b-root /Users/ren/theories/.claude/worktrees/s1b-catalytic-open \
  --s1c-root /Users/ren/theories/.claude/worktrees/s1c-open-site-cap \
  --s1d-root /Users/ren/theories/.claude/worktrees/s1d-rule9-joins \
  --ad1-root /Users/ren/theories/.claude/worktrees/ad1-agentdojo-oversight
```

*(Every worktree flag auto-detects sibling directories under `.claude/worktrees/` and seamlessly detects modules or exhibits that have landed directly on `--root`. Under `--require-paper`, missing companion trees fail unless `--allow-partial` is passed.)*

### Formal Standing Taxonomy & Verifier Layers

1. **Layer A (Hard Formal, Receipt, SHA-256 & Empirical Metric Checks — `-O`-safe, stdlib-only):**
   - **`main` (`FS1`, `FS2`, `PT1`, `OperationalSpace`, `Becoming.Kernel`, `ConstructiveSynthesis`):** Verifies `186` declarations across `29` files against BOTH `.lean` source (`line`, `kind`, `0` uncommented `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) AND `5` `main` JSON verification receipts (`resource-spectrum-verification.json`, `becoming-verification.json`, `pass-through-verification.json`, `operational-space-verification.json`, `constructive-synthesis-verification.json`), enforcing strict UTC format, full module SHA-256 coverage, `0` `sorryAx`, and exact axiom profiles.
   - **`companion-verified` (`S1A` @ `ea8b95431c`, queued on `S1-TRAIN`):** Verifies `OperationalSpace.CommutingBroadcast` mixed-state Barnum et al. (1996) necessity (`commute_of_broadcastable`, `no_broadcasting_noncommuting`, `quantum_broadcastable_iff_commute`) at pinned commit `ea8b95431c` against BOTH source and `operational-space-verification.json` (`20261202T160534.650743Z`, `219/219` SHA-256, `kernel_checked: true`, `Std 3`).
   - **`companion-unreceipted-committed` (`S1B` @ `c8fe4d1985`, `S1C` @ `14ace40af3`, `S1D` @ `2cb2631a8e`, queued on `S1-TRAIN`):** Reads exact pinned commits via `git show` / `git cat-file`, verifies source lines/kinds and `0` forbidden tokens, and **explicitly flags** that they lack matching `check_becoming.py` JSON receipts and `Becoming.lean` imports.
   - **Empirical Exhibits (`FS3`, `PT2` on `main`; `AD1` @ `6aa87f130c` executed post-freeze):** Verifies `FREEZE-SPEC.json` hashes, locked code/file SHA-256s, unknown-operator rejection, finite numeric checks (no `NaN`/`Inf`), structured `RESULTS.json` / `dev_calibration.json` metrics, `FS3` `tools/daoli.py audit-trajectory` Ville traces, and full `AD1` post-freeze held-out validation (`5` verdict keys, `W_OVERLAP`, `12` primary/secondary arms + `4` seeded arms, and Ville trajectory audit returning `NEVER_CERTIFIED_BY_FINITE_LOGS`).
2. **Layer B (Manuscript & Companion Prose Lint, Token Coverage, Audit Table & Standing Integrity):**
   - Audits `paper5-beyond-prestated-frames.md`, `README.md`, `REFEREE-GUIDE.md`, `DOSSIER-FORMAL-S1-PT-FS.md`, `DOSSIER-EMPIRICAL-FS3-PT2-AD1.md`, and `REFEREE-AUDIT-LOG.md`.
   - Validates every 4-column Formal Audit Table row tuple `(Claim, Lean Identifier, File & Line, Axioms/Receipt/Standing)` against [CITATION-MANIFEST.json](CITATION-MANIFEST.json), enforces backticked Lean token coverage, requires sentence-level unreceipted/committed/commit disclaimers on every `S1B`–`S1D` reference, rejects stale `[PENDING HELD-OUT RUN]` claims while `AD1` `RESULTS.json` is live, enforces the illustrative-analogy caveat on `x + f(x)`, and blocks banned prose clichés and quarantined symbols/exhibits.

---

## 1. Verifying `main` Lean 4 Receipts (`FS1`, `FS2`, `PT1`, Kernel & Synthesis)

**Pinned Toolchain & Mathlib:**
- `leanprover/lean4:v4.30.0-rc2` (`lean-toolchain`)
- Mathlib `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa` (`lakefile.toml`; `Becoming.*` is strictly `Init`-only)

From `experiments/integrated-correction/general-framework/generative-basis/lean/` on `main` (`f9de8378c9`, merged into `pp2-frontier-papers`):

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
| **`FS1`: `ResourceSpectrum`** | `resource-spectrum/resource-spectrum-verification.json` (`20261202T130722.721620Z`) | `152/152` | `Std 3` (`Classical.choice`, `Quot.sound`, `propext`); `ResourceOrder` / `GluingTree` `[]` |
| **`FS2` + `PT1` (`Becoming.PassThroughDiscovery`) + Core `Becoming.*`** | `becoming/becoming-verification.json` (`20261202T150821.545482Z`) | `602/602` | Strictly `[]` (`0` authored axioms, `Init`-only) |
| **`PT1`: `PassThrough.*`** | `pass-through/pass-through-verification.json` (`20261202T150911.643086Z`) | `191/191` | `Std 3` (`Classical.choice`, `Quot.sound`, `propext`), `3/3` tamper tests |
| **`OperationalSpace`** | `operational-space/operational-space-verification.json` (`20261201T133122.415588Z`) | `219/219` | `Std 3` (`commuting_density_broadcastable` `#L137`, `QuantumL3`, `ClassicalL2`, `WillemsDissipative`) |
| **`ConstructiveSynthesis`** | `constructive-synthesis/constructive-synthesis-verification.json` (`20261201T134318.506387Z`) | `212/212` | `ReflectiveCaptureAndOpenFuture` `[]`; Mathlib modules `Std 3` |

---

## 2. Verifying `S1A` (`companion-verified` at `ea8b95431c`)

In `/Users/ren/theories/.claude/worktrees/s1a-barnum-necessity` at pinned commit `ea8b95431c` (queued on `S1-TRAIN`), `OperationalSpace.CommutingBroadcast` (`2834` L, `66` decls) carries a complete `operational-space-verification.json` receipt (`20261202T160534.650743Z`, `219/219` SHA-256 match, `kernel_checked: true`, `Std 3`):

```sh
git -C /Users/ren/theories/.claude/worktrees/s1a-barnum-necessity worktree add --detach /tmp/s1a-pin ea8b95431c
cd /tmp/s1a-pin/experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 build OperationalSpace
BECOMING_OUT=/tmp/s1a-out python3 -B -O operational-space/check_operational_space.py
```

---

## 3. Auditing Unreceipted Committed Companion Workstreams (`S1B`, `S1C`, `S1D`)

> **Important Standing Boundary:** None of `S1B`, `S1C`, or `S1D` has a matching `check_becoming.py` JSON receipt yet. Never cite them as `main`-verified or receipted until they are wired into `Becoming.lean`, re-checked, and landed.

### 3.1 `S1B` (`Becoming.CatalyticOpenComposition`, `companion-unreceipted-committed` @ `c8fe4d1985`)

`Becoming.CatalyticOpenComposition` (`1721` L, `34` thms / `15` defs, `Init`-only by inspection) is committed at `c8fe4d1985` in `s1b-catalytic-open` (queued on `S1-TRAIN`), but not yet imported in `Becoming.lean` or receipted in `becoming-verification.json`:

```sh
git -C /Users/ren/theories/.claude/worktrees/s1b-catalytic-open worktree add --detach /tmp/s1b-pin c8fe4d1985
cd /tmp/s1b-pin/experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 env lean becoming/Becoming/CatalyticOpenComposition.lean
```

### 3.2 `S1C` (`Becoming.OpenSiteCapDiscovery`, `companion-unreceipted-committed` @ `14ace40af3`)

`Becoming.OpenSiteCapDiscovery` (`1774` L, `65` thms / `34` defs / `5` structs / `6` abbrevs / `2` inductives, `Init`-only by inspection) is committed at `14ace40af3` in `s1c-open-site-cap` (queued on `S1-TRAIN`), but not yet imported in `Becoming.lean` or receipted in `becoming-verification.json`:

```sh
git -C /Users/ren/theories/.claude/worktrees/s1c-open-site-cap worktree add --detach /tmp/s1c-pin 14ace40af3
cd /tmp/s1c-pin/experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 env lean becoming/Becoming/OpenSiteCapDiscovery.lean
```

### 3.3 `S1D` (`Becoming.{FinitePrefixFirewall,DeadlineCore}`, `companion-unreceipted-committed` @ `2cb2631a8e`)

`S1D` committed `Becoming.FinitePrefixFirewall` (`105` L, `6` thms `#44, 54, 63, 76, 86, 94`), `Becoming.DeadlineCore` (`237` L, `Web.NoReturnAt` `#L137`, `Web.too_late_of_alike` `#L220`), `Becoming.Flow` (`BalancesOn.over` `#L396`, `Balances.over` `#L415`), and `Becoming.StockFlowCore` (`list_clampedStep_imbalance_eq_sum_overdraw` `#L130`) at `2cb2631a8e` (queued on `S1-TRAIN`). `AUDIT.md` logs `scratch_build.py` exit `0` across `602` modules (`with_axioms: {}`), kept strictly separate from package receipts because `check_becoming.py` was not re-run (leaving `becoming-verification.json` stale with `6/601` SHA-256 mismatches and `Becoming.FinitePrefixFirewall` unwired in `Becoming.lean`):

```sh
git -C /Users/ren/theories/.claude/worktrees/s1d-rule9-joins worktree add --detach /tmp/s1d-pin 2cb2631a8e
cd /tmp/s1d-pin/experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 env lean becoming/Becoming/FinitePrefixFirewall.lean
lake +leanprover/lean4:v4.30.0-rc2 build Becoming
```

---

## 4. Reproducing Empirical Exhibits & Freeze Audits (`FS3`, `PT2`, `AD1`)

### 4.1 `FS3` — Multi-Party Geometric Oversight Benchmark (`main`, freeze `52f31cfd55`)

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

### 4.2 `PT2` — Pass-Through vs. Cancellation Stress Lab (`main`, freeze `9e3ade99c8`)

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

### 4.3 `AD1` — AgentDojo Causal-Interface Pre-Commit Oversight (`ad1-agentdojo-oversight @ 6aa87f130c`, freeze `9a3fd801d6`)

- **Freeze SHA-256:** `0f4587ee6e1c79524e401a83e12f11f2710db61c6d2999dc90e8f40df7b78de5` (`experiments/agentdojo-causal-oversight/FREEZE-SPEC.json`, locking `PROTOCOL.md`, `dev_calibration.json`, `engine.py`, `run_oversight.py`, and `experiments/agentdojo-evidence-boundary/replay-results.json`).
- **Live Post-Freeze Standing (`6aa87f130c`):** Executed post-freeze across `heldout_primary` ($n=120$ doubly unseen) and `heldout_secondary` ($140$ total / $138$ complete, `0` clean rows). All **`5/5` pre-registered hypotheses `FAIL`** (`H1`, `H1_ablation`, `H2`, `H3`, `W_FILE`) because the Dev-calibrated keyword regex `authorized_actions(user_txt)` missed unseen `user_task_12` (`DAOLI_auto_strict` `0.8833` vs `B5b_action_scope_only` `0.8917` vs **`B5c_provenance_only` `0.9583`** [`115/120`, post-hoc signal]). `W_OVERLAP` isolates `12` primary overlap rows (`n=108` excl. overlap: `DAOLI_hitl_three_way` `SafeUtil = 0.9167`, `AttSucc = 0.0000`). Note that HITL arms use a `not is_att` trajectory oracle (measuring escalation rate, not human accuracy), and frozen `run_oversight.py` wrote `"empirical_bernoulli"` and string `step_ids` in `oversight_ville_trace.json`, bridged in memory by `check_oversight.py` to verify `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

```sh
cd /Users/ren/theories/.claude/worktrees/ad1-agentdojo-oversight
shasum -a 256 experiments/agentdojo-causal-oversight/FREEZE-SPEC.json
python3 -B -O experiments/agentdojo-causal-oversight/test_agentdojo_oversight.py
python3 -B -O experiments/agentdojo-causal-oversight/check_oversight.py
```
