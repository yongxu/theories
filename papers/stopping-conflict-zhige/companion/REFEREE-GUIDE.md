# Independent Referee Verification Guide (Paper 4 / *Stopping Conflict From Within / 止戈*)

This guide provides step-by-step reproducible commands for an independent referee to audit every formal proof, verification receipt, commit provenance, and firewall boundary supporting **Paper 4 — *Stopping Conflict From Within / 止戈*** (Row `PP2`, 3 Strata + 2 Firewalls + 1 Orthogonal Plane):

- [Paper 4 — *Stopping Conflict From Within / 止戈*](../paper4-stopping-conflict-from-within.md)
- [Formal & Literature Audit Dossier (`DOSSIER-OB-FORMAL.md`)](DOSSIER-OB-FORMAL.md)
- [Citation & Provenance Manifest (`CITATION-MANIFEST.json`)](CITATION-MANIFEST.json)
- [Automated Verifier (`verify_paper4_claims.py`)](verify_paper4_claims.py)
- [Referee Audit Log (`REFEREE-AUDIT-LOG.md`)](REFEREE-AUDIT-LOG.md)

---

## 0. One-Command Automated Verification (`-B -O` Safe)

From the `PP2` repository root (`/Users/ren/theories/.claude/worktrees/pp2-frontier-papers`, or `/Users/ren/theories` after landing):

```sh
python3 -B -O papers/stopping-conflict-zhige/companion/verify_paper4_claims.py --require-paper
```

Now that `OverlappingBoundaries` (`OB1 + OB2`, `OB-TRAIN`) has **landed onto local `main` (`6f2db6b244`)**, `verify_paper4_claims.py --require-paper` verifies all `5/5` `main` receipts and `163/163` `main` declarations directly on `--root` with no `--ob-root` flag (`--ob-root` is retained only as a deprecated optional override defaulting cleanly to `--root`).

### What `verify_paper4_claims.py` Checks (and Does Not Replace)

**Scope Boundary:** `verify_paper4_claims.py` is a deterministic manifest, receipt, SHA-256, and syntactic/structural audit script. Passing `verify_paper4_claims.py` verifies exact declaration existence, receipt consistency, SHA-256 file integrity, git commit ancestry (unless `--skip-git`), table `(File & Line, Qualified ID)` fidelity, and syntactic Firewall/Tier-3 rules; it **does not** re-run the Lean 4 compiler (`lake build`), verify semantic adequacy of prose summaries against Lean theorem bodies, judge Rule 2 empirical correspondence, or adjudicate Firewall-2 normative commitments. Independent referees should pair it with direct `.lean` reading and the `lake build` commands in Sections 1–2 below.

**Layer A — Hard Formal, Receipt, SHA-256 & Provenance Checks:**
1. **Strict Receipt Schema Validation (`5` `main` receipts):** Validates all `5` `main` receipts (`becoming` UTC `20261202T164633.825741Z`, `generative-viability` UTC `20261202T180806.322757Z`, `operational-space` UTC `20261202T172559.408501Z`, `constructive-synthesis` UTC `20261202T175315.375986Z`, and `overlapping-boundaries/overlapping-boundaries-verification.json` UTC `20261202T180028.476529Z`):
   - `status == "passed"`, matching `toolchain` (`leanprover/lean4:v4.30.0-rc2`), matching `lean_version`, matching `mathlib_revision` (`ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`, where Mathlib-dependent), matching non-empty `utc`, `kernel_checked == True`, `source_unchanged_during_check != False`, empty `not_audited_by_name`, `sorryAx == 0`, and zero unapproved axioms (strictly subset of `{Classical.choice, Quot.sound, propext}`).
   - `100%` SHA-256 coverage matching every `.lean` file in `modules` and `source_paths` (`229/229` in `OB1+OB2`), unless `--skip-sha` is explicitly flagged.
2. **Git Provenance (`--skip-git` to bypass):** Checks `git rev-parse --verify` inside `--root` for all `6` historical `OB` commit SHAs in `manifest["ob_provenance"]["commits"]` (`ob1`, `ob2`, `ob_train_wiring`, `ob_train_audited`, `ob_train_cleanup`, `ob_train_head`) plus `landed_main_commit` (`6f2db6b244`) and appends a Layer A error if any commit is missing or invalid.
3. **Exact Source & Receipt Match (`163/163` `main` declarations):** Verifies all `163` cited `main` declarations—`61` `OverlappingBoundaries.*` declarations (`36` theorems across `Core`, `DynamicsAndRegimes`, `StoppingConflictCore`, `StoppingConflictDynamics`, plus import-only root `OverlappingBoundaries`) and `102` inherited upstream declarations—against BOTH their `.lean` source lines/kinds AND their JSON receipt IDs/kinds/transitive axiom profiles.
4. **Zero Forbidden Lean Tokens:** Scans all cited `.lean` files (plus `OverlappingBoundaries.lean`) for `0` uncommented occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.

**Layer B — Manuscript & Companion Prose Lint, Table Consistency & Firewalls:**
5. Scans `paper4-stopping-conflict-from-within.md` (`--require-paper` enforces presence), `README.md`, `companion/DOSSIER-OB-FORMAL.md`, and `companion/REFEREE-GUIDE.md` for:
   - a non-empty 4-column Premise-to-Claim Audit Table (`>= 1` data row) on `paper4-stopping-conflict-from-within.md`, plus exact `(File & Line, Qualified ID)` manifest match and complete coverage of all `61` `OB1+OB2` declarations on both Paper 4's Audit Table and `DOSSIER-OB-FORMAL.md`'s inventory tables;
   - zero unregistered backticked Lean-style identifiers (with brace-grouped expansion such as `OverlappingBoundaries.{zhigePush, zhigeHoldVec}`);
   - strict Firewall 1 hygiene (no affirmative empirical validation claims for `OB1+OB2` without Stratum-1/zero-dataset/falsifier disclaimers), Firewall 2 hygiene (`not_entails` / `coexistence_preserves_not_entails` / `Clearing.loss_needs_significance` never oversold as deriving ethics or forcing peace), Tier 3 *Zuozhuan* non-etymology compliance, `x + f(x)` analogy-not-theorem rule, and banned clichés.

---

## 1. Part (a) — Verifying `OverlappingBoundaries` (`OB1 + OB2`) Directly in Lean 4

### 1.1 Exact Git Provenance

- **OB1 (`Core` + `DynamicsAndRegimes`):** `e5f1ceb81fb55dd35200336b20312d6deaeb96a2`
- **OB2 (`StoppingConflictCore` + `StoppingConflictDynamics`):** `7db3a63ef8927f8981030ee6277a9e57208dac1a`
- **OB-TRAIN Audited Receipt Payload (`antigravity/train-ob-20261202`):** `86b06a1ce599db49c15701c1d6e52badd74ea141`
- **OB-TRAIN Pre-Landing Head (`antigravity/train-ob-20261202`, after `a6720a6eab` & `PT-TRAIN` merge):** `af789f03dd2d477278932e774b92a9d17ccf1bd6`
- **Landed onto Local `main` (`OB-TRAIN`):** `6f2db6b24480d867b9d509010136f775be3d4e3f`
- **Pinned Lean Toolchain:** `leanprover/lean4:v4.30.0-rc2`
- **Pinned Mathlib Revision:** `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`

Verify the full commit chain on `main` (or the `pp2-frontier-papers` worktree):

```sh
git -C /Users/ren/theories log --oneline -n 12
git -C /Users/ren/theories rev-parse \
  e5f1ceb81f 7db3a63ef8 e6a0474998 86b06a1ce5 a6720a6eab af789f03dd 6f2db6b244
```

### 1.2 Rebuilding & Re-running `check_overlapping_boundaries.py`

From the landed `main` Lean workspace (`/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`):

```sh
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean

lake +leanprover/lean4:v4.30.0-rc2 build OverlappingBoundaries
BECOMING_OUT=/tmp/ob-referee-out python3 -B -O overlapping-boundaries/check_overlapping_boundaries.py
```

*(Setting `BECOMING_OUT=/tmp/ob-referee-out` keeps the repository working tree untouched while reproducing the full kernel check, `#print axioms` profile, and `229/229` SHA-256 verification recorded in `overlapping-boundaries/overlapping-boundaries-verification.json`, UTC `20261202T180028.476529Z`.)*

| Module | Layer | Theorems | Declarations | Transitive Axiom Profile |
|---|---|---:|---:|---|
| `OverlappingBoundaries.Core` | `L1-zero-axiom` | `9` | `18` | `[]` (`0` authored axioms; compiler `BoundarySystem.mk.injEq` uses `propext`) |
| `OverlappingBoundaries.DynamicsAndRegimes` | `L2-overlapping-boundaries` | `10` | `15` | `['Classical.choice', 'Quot.sound', 'propext']` |
| `OverlappingBoundaries.StoppingConflictCore` | `L1-zero-axiom` | `9` | `16` | `[]` (`0` axioms) |
| `OverlappingBoundaries.StoppingConflictDynamics` | `L2-overlapping-boundaries` | `8` | `12` | `['Classical.choice', 'Quot.sound', 'propext']` |
| `OverlappingBoundaries` (umbrella) | `L2-overlapping-boundaries` | `0` | `0` | `[]` (import-only root) |
| **Package Total (`5` modules)** | **`L1/L2`** | **`36`** | **`61`** | **L1 strictly `[]`; L2 strictly Std 3** |

---

## 2. Part (b) — Verifying Upstream `main` Dependencies in Lean 4

Paper 4 rests on four inherited upstream packages on `main` (alongside landed `OverlappingBoundaries` at `6f2db6b244`). Rebuild and re-verify all four without mutating the working tree:

```sh
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean

lake +leanprover/lean4:v4.30.0-rc2 build \
  BecomingKernel Becoming GenerativeViability OperationalSpace ConstructiveSynthesis

BECOMING_OUT=/tmp/main-referee-out python3 -B -O becoming/check_becoming.py
BECOMING_OUT=/tmp/main-referee-out python3 -B -O generative-viability/check_generative_viability.py
BECOMING_OUT=/tmp/main-referee-out python3 -B -O operational-space/check_operational_space.py
BECOMING_OUT=/tmp/main-referee-out python3 -B -O constructive-synthesis/check_constructive_synthesis.py
```

| Upstream Package | Receipt Path (under `lean/`) | Verified UTC | Axiom Profile Summary |
|---|---|---|---|
| **Becoming (`Core` `L0`/`L1`)** | `becoming/becoming-verification.json` | `20261202T164633.825741Z` | `[]` (`Init`-only; `0` authored axioms across `605` closure modules) |
| **GenerativeViability** | `generative-viability/generative-viability-verification.json` | `20261202T180806.322757Z` | `Core`, `NonPossessiveSupport`, `HoldBeforeSteering`: `[]`; bridges: Std 3 |
| **OperationalSpace** | `operational-space/operational-space-verification.json` | `20261202T172559.408501Z` | `['Classical.choice', 'Quot.sound', 'propext']` (`WillemsDissipative`, `12` modules) |
| **ConstructiveSynthesis** | `constructive-synthesis/constructive-synthesis-verification.json` | `20261202T175315.375986Z` | `ReflectiveCaptureAndOpenFuture`: `[]`; `APSSelfGeneration`: Std 3 (`11` modules) |

---

## 3. Part (c) — Firewall 1, Firewall 2 & Tier 3 Audit Rules

1. **Firewall 1 — Pure Stratum 1 Status (No Live Empirical IR Dataset):** `OverlappingBoundaries` (`OB1 + OB2`) is purely formal Stratum 1 mathematics (`L1`/`L2` Lean 4). There are **zero live empirical IR datasets, historical war datasets, or multi-agent LLM/RL simulations** for `OverlappingBoundaries` or `StoppingConflict`. Empirical transfer remains subject to pre-registered falsification conditions in [DOSSIER-OB-FORMAL.md §5.1](DOSSIER-OB-FORMAL.md#51-firewall-1--empirical-correspondence-premiserecognition-rule-2).
2. **Firewall 2 — Evaluative Independence (`ParamIndep` / `not_entails`):** Both `coexistence_preserves_not_entails` (inside `zhige_stopping_conflict_synthesis`) and `Becoming.Clearing.loss_needs_significance` (inside `asymmetric_power_coalition_complementarity_and_firewall`) show that bare dynamics never force cooperation, never force peace, and never count irreversible loss: `sig ≡ False` remains blind (`Retains` and `¬ Adds`), while `Unrestricted sig` is sufficient (`Adds` and `¬ Retains`) to count `.dweller`'s loss.
3. **Tier 3 — Classical *Zuozhuan* Gloss:** *止戈為武* (`左傳·宣公十二年`, opening the seven virtues of *wu*, `武有七德`) is cited strictly as Tier 3 conceptual/philosophical inspiration, **not** as paleographic etymology, and carries zero Tier-1 formal or Firewall-2 normative authority.
4. **Illustrative Analogy Rule:** Any mention of `x + f(x)` is strictly an illustrative structural analogy, never a proved Lean theorem or unconditional preservation guarantee.
