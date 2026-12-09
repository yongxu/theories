# Lean 4 Proof Library (`leanprover/lean4:v4.30.0-rc2`)

Constructive and Mathlib-backed machine-checked formalization for **Theory of Becoming (`Seeing the Way`)**, built around a zero-axiom `Init`-only relational kernel (`Becoming.*`), an operational/measure-theoretic `OperationalSpace` bridge (`Mathlib`), and modular domain lenses verified under strict anti-drift, axiom-audit, and tamper-suite gates.

For conceptual navigation and theorems-to-claims mapping, see:
- [`KERNEL.md`](../../../../../theories/becoming/KERNEL.md) · [`08-METHOD.md`](../../../../../theories/becoming/chapters/08-METHOD.md) · [`LIVING-LENSES.zh.md`](../../../../../theories/becoming/LIVING-LENSES.zh.md) · [`LEAN-INDEX.md`](../../../../../theories/becoming/results/LEAN-INDEX.md)
- Machine-readable manifests: [`lean-architecture.json`](lean-architecture.json) · [`periphery-manifest.json`](periphery-manifest.json) · [`becoming/becoming-verification.json`](becoming/becoming-verification.json) · [`lakefile.toml`](lakefile.toml)

---

## Architecture & Layer Stack

| Tier | Package / Root | Axiom Policy | Scope & Role |
|---|---|---|---|
| **L0-kernel** (`9` modules) | [`becoming/Becoming/Kernel/`](becoming/README.md) | **Zero axioms** (`Init` only) | Closed core spine: `GenerativeCore`, `Becoming.Prelude`, `Becoming.CoreHelpers`, `Becoming.Kernel.{Modal,PredicateIteration,DissipativeOpen,Enriched,Diagonal,FiniteCounting}` |
| **L1-discrete** (`Becoming`, `596` core / `619` closure) | [`becoming/Becoming.lean`](becoming/Becoming.lean) | **Zero axioms** (`Init` only) | Full constructive relational dynamics spine (`Viability`, `Optimum`, `SeamLoop`, `EndogenousDetectionRace`, `EndogenousOrder`, etc.) + instance/application ring |
| **L0-universal** | [`operational-space/`](operational-space/OperationalSpace.lean) | Standard Mathlib (`propext`, `Quot.sound`, `Classical.choice`) | Substrate-independent `Base`-norm DPI, Willems dissipative small-gain, four matrix-free Tier `+1` classicality predicates, and general finite-dimensional Barnum no-broadcasting |
| **L2-continuous** | `ProbabilityCore`, `ObservationalChannels`, `RealDynamics`, `ResourceSpectrum`, etc. | Standard Mathlib | Quantitative KL-DPI / Donsker–Varadhan, Krylov spectral stabilization, continuous Lyapunov / Willems dynamics, slowing-down, free-energy bridges |
| **L3-operator** | `QuantumOperatorLayer`, `UmegakiDPI`, `QuantumMultiBody`, `UniversalKernel` | Standard Mathlib | Finite-dimensional Type I C\*-subalgebras, CPTP channels, Petz–Barnum–Knill recovery, commutant-drain splits, Umegaki DPI |
| **Constructive / Bridges** (`periphery-manifest.json`, `137` active modules) | Domain lenses & `Bridges` (`94` Mathlib + `43` `Init`-only) | Per-receipt strict audit | Organized by open situational lenses along the **Four-Pillar Warp**: `P1` Observation & Closure (*观与盲*) · `P2` Persistence & Dissipation (*存与耗*) · `P3` Gluing & Anti-Scalarity (*合与阻*) · `P4` Growth & Plural Unfolding (*展与开*) |

Every theorem keeps its verified premises and explicit epistemic boundaries explicit (`验 ⊭`: finite observation cannot certify eternal safety; `独 ⊭`: descriptive dynamics cannot entail normative ought).

---

## Verification & Anti-Drift Tooling

All commands run from the repository root against toolchain [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.30.0-rc2`):

```sh
# 1. Core Becoming spine + tamper suites
make lean-check

# 2. Stale/tamper status across all active periphery packages (read-only)
make lean-check-stale
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-tampers

# 3. Targeted or stale-only periphery rebuilds
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --stale-only --jobs 1 --light-jobs 1 --tampers keep
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --module OperationalSpace --tampers keep

# 4. Cross-package duplicate theorem ratchet & Foundation Freeze contract
python3 -B -O tools/research/check_duplicate_theorems.py --check
python3 -B -O tools/research/check_foundation_freeze.py --strict-post-surgery
```

Build scratch/incremental targets using [`becoming/scratch_build.py`](becoming/scratch_build.py) (`Init`-only core) or APFS CoW worktrees via `tools/machine/worktree.py` (without cloning `.lake` over network).

---

## Historical Replay & Early October Sources

The top-level `.lean` entrypoints beside this file (including [`GenerativeCore.lean`](GenerativeCore.lean), [`OutcomeContinuation.lean`](OutcomeContinuation.lean), [`GenerativeOutcomeModel.lean`](GenerativeOutcomeModel.lean), [`GenerativeFiniteInquiryModel.lean`](GenerativeFiniteInquiryModel.lean), and [`GENERATIVE-CORE-LEAN.md`](../../../../../theories/becoming/history/GENERATIVE-CORE-LEAN.md)) and sibling directories (`deeper/`, `inquiry-root/`, `learning/`, `noninstrumental-concern/`, `systems-complexity/`, `acquired-perspective/`, `naturalism/`, `universal-ethics/`) record earlier October 2026 Lean `4.29.1` constructive stages.

<a id="archived-verification-runs"></a>
### Archived verification runs

The local salvage ref `refs/salvage/pre-run-storage-migration` preserves retired `*-checks` run bundles at commit `857fc1d55` (referenced by the [31 October 2026 run summary](history/preserved-evidence/becoming/becoming/20261031T125855.282103Z/README.md) from `7396ceddb`). Extract any archived run directory cleanly into a temporary folder with:

```sh
run=experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-checks/20261031T125855.282103Z
dest=$(mktemp -d)
git archive refs/salvage/pre-run-storage-migration "$run" | tar -x -C "$dest"
printf '%s\n' "$dest/$run"
```

Note that `history/preserved-evidence/vh/*/manifest.json` and [`history/MANIFEST.json`](history/MANIFEST.json) preserve provenance hashes for retired batch runs whose large snapshots were moved to `refs/salvage/pre-run-storage-migration` in `2762ae8cb`.

<a id="historical-replay"></a>
### Historical replay

To reproduce an October 2026 Lean `4.29.1` stage cleanly from its pinned sources without altering current receipts:

```sh
revision=c7fca166a4308f646a05ad6b95838b572edcce2e
basis=experiments/integrated-correction/general-framework/generative-basis
view=$(mktemp -d)
git archive "$revision" AGENTS.md "$basis" experiments/shared-renewal-capability | tar -x -C "$view"
python3 "$view/$basis/lean/replay_before_axiom_removal.py" core-tree
```

Supported replay targets in [`replay_before_axiom_removal.py`](replay_before_axiom_removal.py) are `core`, `sufficiency`, `core-tree`, `receipts`, `acquisition`, `connected`, `applicability`, `nondual`, and `pretraining`; replay artifacts under `legacy-replays/` verify that current canonical sources and receipts remain untouched.

---

## Scope Discipline

Formal verification guarantees conditional deductive validity relative to stated definitions and axioms; it never establishes empirical premise matching (`PremiseRecognition`, Rule 2), eternal inductive soundness beyond finite logs (`NEVER_CERTIFIED_BY_FINITE_LOGS`), or normative necessity (`not_entails`).
