# External Peer-Review & Human Cold-Read Entry Packets (`EX1-PUB`)

**English** · [中文索引](README.zh.md) · [Human Cold-Read Guide](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md) · [Formal Kernel](../../theories/becoming/KERNEL.md) · [Alignment Foundation](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [Tests Ledger](../../TESTS.md)

> **Rule 7 Local Discipline & Human Run Status (`status: awaiting_human_run`):**
> All packets in this directory are prepared **strictly locally** on this Mac under [`AGENTS.md`](../../AGENTS.md) Rule 7 (zero external publishing, zero remote pushes, zero paid runs) and carry **zero fabricated human scores** (`status: awaiting_human_run`). When external human review is authorized, record verbatim timed responses via [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py) before opening any scoring key.

---

## 1. Three Standalone Entry Packets (~15–20 Minutes Each)

Each packet is self-contained for an independent specialist referee, lists exact Lean 4 (`v4.30.0-rc2`) theorem names and SHA-256 verification receipts on local `main` (Unified Tier-1 Slots 1–8 + `Tier1UnifiedSpine` `#128` + Modal GPU `EX1..EX9` archive), puts **refutations, empirical defeats, and proved non-entailments (`⊭`) upfront**, and preserves all human cold-read fields untouched (`status: awaiting_human_run`).

| Packet | Target Audience | Core Verified Anchor & Receipt | Unified Tier-1 & Modal GPU Evidence (`verified_on_main`) | Cold-Read Status |
|---|---|---|---|---|
| [**Packet I — Cross-Scale Unification**](PACKET-I-CROSS-SCALE-UNIFICATION.md) | Mathematicians, Information & Measure Theorists | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json) (`112` thms incl. `CS3` `GeometricCapacity` & `ExteriorCAR`) · [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json) (`71` thms, L1 `[]`) | **`CS3` + `CFP7` (`#124`, `104` thms) + `UFOLD1` (`TIER1_REWIRE_FULFILLED`) + `UNIFY1` (`#128 Tier1UnifiedSpine`, `21` thms, `23/23` tampers)** | `awaiting_human_run` |
| [**Packet II — Fault-Tolerant Shallow Quantum & Complexity**](PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md) | Quantum Information & Circuit Complexity Referees | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`BGK1`+`BGK2`: `401` thms, `58` contracts, `25` tampers) · [`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/fault-tolerant-shallow-quantum-verification.json) (`BGK3` `#125`: `374` thms) · [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json) (`88` thms) | **`BGK2` + `BGK3` (`3D RHG` `depth=6` `> 8/9`) + `PNP4` (`WhiteBoxTC0FastCAPP` `104` thms) + `TC0-1` + `KRW3`/`4` Wall 5B/5C** | `awaiting_human_run` |
| [**Packet III — Alignment Obstructions, Guard, & Real-LLM GPU Trials**](PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md) | AI Alignment, ML Systems & Safety Reviewers | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json) (`AF1`: `51` thms, `21/21` tampers) · [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json) (`PTO1`: `153` thms, `23/23` tampers) · [`AD4`](../../experiments/prospective-causal-oversight/RESULTS.md) · [`TC1`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`FC1`](../../experiments/live-repo-oversight-dogfood/RESULTS.md) | **`EX1..EX9` Modal GPU Archive (`archived_modal_gpu_EX1_to_EX9`)**: `36/36` ckpts across 5 families + all honest GPU defeats | `awaiting_human_run` |
| [**Packet IV — Turnkey Convergence Crucible (`CONV1 + OBJ1 + EV19 + 生生`)**](PACKET-IV-CONVERGENCE-CRUCIBLE.md) | End-to-End Cross-Domain Reviewers (~10 min) | [`audit_launcher.py`](../../experiments/convergence-crucible/audit_launcher.py) · [`convergence-crucible`](../../experiments/convergence-crucible/README.md) · [`EV19 Freeze`](../../experiments/horizon-and-system/PROTOCOL-FREEZE.md) · [`daoli/demo_objects.py`](../../daoli/demo_objects.py) · [`THEWAY.md`](../../THEWAY.md) | **Live `界体+行迹` × `CCE1` `拓界` + `EX8` `180` + `AgentDojo` `320` + `EV19` `data_opened: false` (`IT12` owns formal Item 12)** | `awaiting_human_run` |

---

## 2. Rule-9 Tier-1 Subtraction (`UFOLD1` Fulfilled → `UFOLD2` / `M5`)

All **7 downstream caller packages** (`11` `.lean` import lines + checker/tamper references) of `ObservationalFidelity` & `FiniteProbKrylov` are now verified migrated onto canonical hubs (`TIER1_REWIRE_FULFILLED`, `0` legacy callers remaining; [`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py)), freeing all `19` zero-declaration compatibility shells for atomic `M5` retirement alongside `UFOLD2`.

---

## 3. Shared Epistemic Non-Entailments (`⊭`) Across All Three Packets

1. **Model–World Boundary (`验`, `Finite ⊭ Eternal`):** Finite passing tests (`AD4`, `NG1`, `TC1`, `FC1`, `trajectory_audit.py`) refute violations or remain undecided (`NEVER_CERTIFIED_BY_FINITE_LOGS`), never certifying eternal real-world premise satisfaction ([`AGENTS.md`](../../AGENTS.md) Rule 2).
2. **Is–Ought Boundary (`独`, `Dynamics ⊭ Orientation`):** Parameter-independent formal laws (`Becoming.Kernel.Modal.Closed.not_entails`) never entail normative commitments (`Unrestricted` / `生生`).
3. **Complexity Scope Boundary (`⊭ P ≠ NP` / `⊭ P ≠ BQP`):** `QNC^0 ≠ NC^0` (`BGK1`), `AsympCompIndist` (`PTO1`), and `StdComp ⊭ StrongComp` (`CrossScaleUnification`) never claim or decide `P ≠ NP` or `P ≠ BQP`.

```text
# Local Read-Only Reproduction & Cold-Read Logging (no Lean processes required)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/external-review-kit/tier1_rewire_plan.py --check-only
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/external-review-kit/test_tier1_rewire_plan.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --verify-all
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py init --track A
```
