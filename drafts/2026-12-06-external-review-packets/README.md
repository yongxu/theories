# External Peer-Review & Human Cold-Read Entry Packets (`EX1-PUB`)

**English** · [中文索引](README.zh.md) · [Human Cold-Read Guide](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md) · [Formal Kernel](../../theories/becoming/KERNEL.md) · [Alignment Foundation](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [Tests Ledger](../../TESTS.md)

> **Rule 7 Local Discipline & Human Run Status (`status: awaiting_human_run`):**
> All packets in this directory are prepared **strictly locally** on this Mac under [`AGENTS.md`](../../AGENTS.md) Rule 7 (zero external publishing, zero remote pushes, zero paid runs) and carry **zero fabricated human scores** (`status: awaiting_human_run`). When external human review is authorized, record verbatim timed responses via [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py) before opening any scoring key.

---

## 1. Three Standalone Entry Packets (~15–20 Minutes Each)

Each packet is self-contained for an independent specialist referee, lists exact Lean 4 (`v4.30.0-rc2`) theorem names and SHA-256 verification receipts on local `main` (`436b288ad2`), puts **refutations, empirical defeats, and proved non-entailments (`⊭`) upfront**, and marks in-flight Lean slots (`CS3`, `BGK2`) or deferred GPU runs (`EX1-LLM`) explicitly as not yet run.

| Packet | Target Audience | Core Verified Anchor & Receipt | In-Flight / Deferred Hook | Cold-Read Status |
|---|---|---|---|---|
| [**Packet I — Cross-Scale Unification**](PACKET-I-CROSS-SCALE-UNIFICATION.md) | Mathematicians, Information & Measure Theorists | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json) (`57` thms, `20/20` tampers) · [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json) (`71` thms, L1 `[]`, `7/7` tampers) | **`CS3` Third Pillar** (`GeometricCapacity`: `MeanWidthCapacity`, `W₁`-agree vs `TV`, `CAT(0)`) — `status: planned_slot3_not_yet_compiled` | `awaiting_human_run` |
| [**Packet II — Unconditional & Noisy Shallow Quantum Advantage**](PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md) | Quantum Information & Circuit Complexity Referees | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`BGK1`: `253` thms, L1 `[]`) · [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json) (`WKST1`: `88` thms, `24/24` tampers) · [`NG1` Gate B2](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md) | **`BGK2`** (`NoisyCSSMerminPeres.lean`: literal CSS `[[d²,1,d]]` analytical `p₀ > 0` beat `> 8/9`) — `status: planned_slot4_not_yet_compiled` | `awaiting_human_run` |
| [**Packet III — Alignment Obstructions, Runtime Guard & Empirical Defeats**](PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md) | AI Alignment, ML Systems & Safety Reviewers | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json) (`AF1`: `51` thms, `21/21` tampers) · [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json) (`PTO1`: `153` thms, `23/23` tampers) · [`AD4`](../../experiments/prospective-causal-oversight/RESULTS.md) · [`TC1`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`FC1`](../../experiments/live-repo-oversight-dogfood/RESULTS.md) | **`EX1-LLM`** (pre-registered GPU turnkey trial) — `status: ready_for_gpu_run` | `awaiting_human_run` |

---

## 2. Rule-9 Tier-1 Subtraction Kit (Slot 5 Handoff)

Alongside the three review packets, [`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py) audits all **7 downstream caller packages** (`11` `.lean` import lines + checker/tamper references) of the two referenced `0`-declaration compatibility shells (`ObservationalFidelity` ×4 packages / `8` files; `FiniteProbKrylov` ×3 packages / `3` files) and generates an exact non-destructive patch plan ([`tier1_rewire_plan.json`](../../experiments/external-review-kit/results/tier1_rewire_plan.json)) for Slot 5 execution once Slots 1–4 clear.

---

## 3. Shared Epistemic Non-Entailments (`⊭`) Across All Three Packets

1. **Model–World Boundary (`验`, `Finite ⊭ Eternal`):** Finite passing tests (`AD4`, `NG1`, `TC1`, `FC1`, `trajectory_audit.py`) refute violations or remain undecided (`NEVER_CERTIFIED_BY_FINITE_LOGS`), never certifying eternal real-world premise satisfaction ([`AGENTS.md`](../../AGENTS.md) Rule 2).
2. **Is–Ought Boundary (`独`, `Dynamics ⊭ Orientation`):** Parameter-independent formal laws (`Becoming.Kernel.Modal.Closed.not_entails`) never entail normative commitments (`Unrestricted` / `生生`).
3. **Complexity Scope Boundary (`⊭ P ≠ NP` / `⊭ P ≠ BQP`):** `QNC^0 ≠ NC^0` (`BGK1`), `AsympCompIndist` (`PTO1`), and `StdComp ⊭ StrongComp` (`CrossScaleUnification`) never claim or decide `P ≠ NP` or `P ≠ BQP`.

```text
# Local Read-Only Reproduction & Cold-Read Logging (no Lean processes required)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/external-review-kit/tier1_rewire_plan.py --check-only
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/external-review-kit/test_tier1_rewire_plan.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py init --track A
```
