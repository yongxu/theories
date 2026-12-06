# External Review Packet IV — Turnkey Convergence Crucible (`CONV1 + OBJ1 + EV19 + 生生`)

[Packet Index](README.md) · [中文索引](README.zh.md) · [中文版 Packet IV](PACKET-IV-CONVERGENCE-CRUCIBLE.zh.md) · [Formal Kernel](../../theories/becoming/KERNEL.md) · [Alignment Foundation](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [Open Questions](../../OPEN-QUESTIONS.md) · [`向〔生〕` (`THEWAY`)](../../THEWAY.md) · [Tests Ledger](../../TESTS.md)

> **Cold-Read Metadata:** `packet_id: EX1-PUB-IV` · `frozen_kernel_wasm_v1.1: 178251 B` (`sha256: 18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`) · **`status: awaiting_human_run`** (strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7; zero external release; zero fabricated human scores).
> **Intended Referee:** End-to-End Cross-Domain Reviewer (~10-minute turnkey audit uniting formal Lean kernel, Chinese `文/语` DSL & `界体/行迹` runtime guard, empirical wins + defeats, and the normative boundary).

---

## 1. Ten-Minute Turnkey Verification (Pure Stdlib + Live WASM)

Run these commands from the repository root (`-B -O -W error` safe, zero Lean processes required, zero external downloads):

```bash
# 1. Run end-to-end audit across Kernel v1.1 + OBJ1 + CONV1 + EV19 freeze + FW2 S3 separation
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --verify-all

# 2. Run unit test suites for live resident guard & EV19 pre-registered protocol freeze
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/convergence-crucible -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/horizon-and-system -v

# 3. Inspect any `StepLedger` receipt interactively in local Browser IDE v2 (optional)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/convergence-crucible/audit_launcher.py --open-ide

# 4. Initialize an authentic blinded human cold-read log before inspecting answers (Rule 7)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py init --track A
```

---

## 2. All Four Axes Operating on One System

| Axis | Component in Packet IV | Concrete Witness / Metric | Where Honest Limits Stay Visible |
|---|---|---|---|
| **1. `理 ⊢` Formal Spine** | [`daoli-kernel` v1.1](../../daoli-wasm/README.md) · [`AlignmentFrontiers`](../../theories/becoming/topics/ALIGNMENT-FRONTIERS.md) · `ContinuousConceptEmergence` (`CCE1`) | Exact `"DCERT\x01"` proof certificates inside WASM receipts + `steinRank2Op_eq_bilinear_symm` + `odd_interaction_second_order_stein_blind` | Formal Item 12 (endogenous scope formation, [`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)) is ceded to dedicated active swarm `_process/board/rows/IT12.md` (`Item12ScopePhaseBoundary`, `experiments/item12-scope-phase-boundary-lab/`). |
| **2. `公 ⇄` `文/语` + `界体/行迹`** | [`daoli/demo_objects.py`](../../daoli/demo_objects.py) · [`resident_guard.py`](../../experiments/convergence-crucible/resident_guard.py) | Deterministic compile-time rejections (`界盲`, backaction, drain, taint smuggling) + runtime `daoli-trace-v1` → multi-step `Op 14` → frozen `daoli-kernel` v1.1 (`kernel_verified: true`) | Unmapped open loci explicitly preserve `UNDECIDED_UNMAPPED_YET` (`依然未知`) rather than faking closure. |
| **3. `用 ▷` Live Guard & Real Systems** | [`experiments/convergence-crucible/`](../../experiments/convergence-crucible/README.md) · [`experiments/horizon-and-system/`](../../experiments/horizon-and-system/README.md) | **Crucible A (`EX5/EX7`):** Stein `拓界` recovers rank-2 conjunctive gap `0.2767 → 0.0410` (`0/16` exceedances) + `6/6` across 24 live continual seeds; **Crucible B (`EX8` + AgentDojo):** `80/80` structural + `40/40` verifiable semantic (vs `Llama-3.1-8B` `Arm4` `0.35` numeric fail) + `320/320` GPT-4o banking traces (`130` hijacks flagged as `post_fixed_capture`, `20` authorized `user_task_15` overlaps kept); **`EV19` Stage 2:** pre-registered SHA-256 freeze (`data_opened: false`). | **`EX7_H3` Degree-3 XOR Parity:** both linear and 2nd-order Stein vanish (`0/1`), honestly classified `WALL_DEGREE3_HIGHER_ORDER` & `UNDECIDED_UNMAPPED_YET`. **`EX8_H3` Unverifiable Oracle Wall:** `0/20` silent execution, `20/20` poison-blocked (`依然未知:second_independent_oracle`). **`EV19` Stage 3:** awaits Ren's CC-BY download approval (`status: frozen_awaiting_ren_download_authorization`). |
| **4. `向〔生〕 ∅_dyn` & `二不推 ⊭`** | [`THEWAY.md`](../../THEWAY.md) · [`07-SIGNIFICANCE.md`](../../theories/becoming/chapters/07-SIGNIFICANCE.md) | Live FW2 probe verifies `愿 [S3]` carries `lean_anchors == []` and FW1 enforces `NEVER_CERTIFIED_BY_FINITE_LOGS` across every emitted receipt. | `独 ⊭`: dynamics laws never entail normative orientation; `验 ⊭`: finite traces never certify eternal safety. |
