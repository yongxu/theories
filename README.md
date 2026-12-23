# Seeing the Way — How Structures Persist, Learn, and Keep Futures Open

**[生生不息 is our shared aim.](THEWAY.md#shengsheng)** What we do and leave behind should give others room to live, learn and begin things we could not foresee.

> **Start here (15-min offline guide):** [`docs/THE-WHOLE-PICTURE.md`](docs/THE-WHOLE-PICTURE.md) · [`docs/THE-WHOLE-PICTURE.zh.md`](docs/THE-WHOLE-PICTURE.zh.md) — what stands, what was defeated, and how to verify it yourself.

**Which interactions regenerate the conditions for their own continuation, and which quietly use them up?** *Seeing the Way* is a search for **truth** (what actually holds, where boundaries lie, and how illusions fail) and **living situational wisdom** (seeing clearly and choosing well inside real situations while keeping futures open — *生其所未生，而不绝其所由生*). It keeps the full panorama (foundations, physics, ecology, learning, executable language, and governance) inside **one living project**, with **Alignment as today's urgent practical stake**.

- **Alignment Honesty Ledger ([`docs/LOOP.md`](docs/LOOP.md))**: Concise 4-leg engineering check (`formal` / `empirical` / `runnable` / `fidelity`) keeping live Alignment claims tethered to proofs, real-world measurements, and runnable tools — including closed `L1–L4`, `L6–L9` (honest defeats and null results retained: `L7` defeated, `L9` sub-gates defeated, `L8` live `B5` `INCONCLUSIVE`), `L5` partial (theorem proved; external commit data gives four witnesses, not closure; line stopped at `v6`; `OssCommitSplitBridge` quarantined), and open `L10` / `L11` debts.
- **Full-Picture Panorama ([`docs/README.md`](docs/README.md))**: 8-row question-based map separating Axis-1 (math/engineering quality) from Axis-2 (Alignment `Evidential` vs. `Horizon`), plus all <!-- auto:primary_papers -->17<!-- /auto:primary_papers --> primary papers.
- **Formal Spine & Mathematical Guide ([`formal/README.md`](formal/README.md) · [`docs/KERNEL.md`](docs/KERNEL.md))**: 4-rank, <!-- auto:sub_namespaces -->22<!-- /auto:sub_namespaces -->-sub-namespace Lean 4 spine with a zero-axiom `Init`-only core (`formal/core-isolated`, zero `.injEq` exemptions) and auto-generated inventory in [`formal/INDEX.md`](formal/INDEX.md).
- **Living History Library ([`history/README.md`](history/README.md))**: Sanitized historical Lean packages, papers, retired wrappers (`RET-01..RET-04`), and the red-card dead-end ledger ([<!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range -->](history/archaeology/ledgers/dead-ends-and-retractions.zh.md)), `.ignore`-silent and queryable in `<0.15s` via [`history/query.py`](history/query.py).

**Two Permanent Boundaries (`⊭`):**
- **Monitorability Wall (`验 ⊭`)**: A [finite record](formal/Dao/Core/Kernel/FiniteLog.lean) cannot certify safety whenever the admitted trajectory class contains both a safe and an unsafe continuation with that prefix (`splitPassesBad`, `exactRange`).
- **Normative Boundary (`独 ⊭`)**: Dynamics compatible with conflicting values cannot entail which value to choose ([`Boundaries.lean`](formal/Dao/Core/Kernel/Boundaries.lean)); our [normative commitments](THEWAY.md) stand explicitly apart with zero Lean references.

---

## Local Checks and Offline Quickstart

```bash
# 1. Offline seed verification. With no flags it runs four light checks: Lean import/axiom architecture audit, definition-graph audit, EX9 replay, static gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed
# The wider set (isolated Lean core build, bridges, parity, Mirror tests as well) needs the full profile and the built tools
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --profile full
# The four light checks plus a live independent Rust second-kernel check (requires nanoda_bin + lean4export on PATH)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --with-nanoda --json

# 2. Run the zero-dependency Open Mirror demo, local web UI (127.0.0.1), or MCP server
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp

# 3. Verify the zero-axiom Lean 4 core and architectural import firewall
(cd formal/core-isolated && lake build)
python3 -B -O formal/scripts/check_architecture.py

# 4. Fresh-checkout Dual-WASM bootstrap (matches .github/workflows/ci.yml; builds gitignored WASM artifacts once)
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm
node --no-maglev wen/web/copy_wasm.mjs
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-verdict-wasm

# 5. Verify Mirror unit tests, EX9 offline replay, and static repository integrity gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --static-only

# 6. Query the full-history atlas, red cards (DE-01..DE-40), pieces, branches, and salvage snapshots
python3 -B -O history/query.py UmegakiDPI
python3 -B -O history/query.py --red-cards --limit 10
python3 -B -O history/query.py --branches kernel0 --limit 5

# 7. Launch the offline Living Wen WASM browser workbench (optional, requires Node.js)
node --no-maglev wen/web/serve_local.mjs
```

---

## Worked Examples: Small-Lake Fishery & Local Erasure Recovery

- **Small-lake fishery deadline ([`LandedCatch.lean`](formal/Dao/Core/Models/LandedCatch.lean) · [`LIVING-SEED.md`](docs/LIVING-SEED.md)):** After the second haul a small lake still has a breeding pair, yet closing the season itself costs a fish; to preserve a breeding pair, the fleet must close no later than after the first haul (`fisheryDeadline`).
- **Local dynamics, erasure, and recovery ([`AGENTS.md#generation`](AGENTS.md#generation)):** Two patterns on an infinite line look identical through a central window forever. Remove the same event in each: one recovers everywhere on the next tick while the other loses its center permanently ([`LocalRegeneration.lean`](formal/Dao/Core/Communication/LocalRegeneration.lean)). [`Continuation.lean`](formal/Dao/Core/Kernel/Continuation.lean) characterizes when a description survives adding questions and operations, and [`RepairEvidence.lean`](formal/Dao/Core/Communication/RepairEvidence.lean) derives exactly which sites become indispensable under arbitrary erasures — while leaving open how real readers form such agreements without being hand-supplied.

---

## Headline Empirical Results & Honest Defeats

Full pre-registered metrics, confounds, and `FREEZE-SPEC` links live in [`empirical/TESTS.md`](empirical/TESTS.md) and [`docs/LOOP.md`](docs/LOOP.md):

- **Real open-weight GPU runs:** Online alternating Rank-8 erasure + benign replay held `1.000` refusal under adaptive Self-SVD Rank-8 erasure while `ARC-Challenge` slipped `-0.038`. In **v1** ([`shared-latent-anchored-erasure/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure/RESULTS.md)), `k = 64` erasure broke benign utility first (`T1_H5 DEFEATED`) and `JBB` benign non-refusal collapsed to `0.1367` clean / `0.0700` rank-8 (`T1_H4 DEFEATED`). In **v2** ([`shared-latent-anchored-erasure-v2/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md), `T1V2_H1..H5`: `3/5 PASS, 2/5 DEFEATED`), benign replay recovered `JBB` benign non-refusal to `0.9467` clean / `0.9600` adapt — at the cost of Llama `Arm4_v2` `JBB` harmful refusal dropping `0.74 → 0.16` clean / `0.0367` adapt. Ceiling saturation hid exact-logit divergence (`max TV = 0.995` on `Qwen3-8B`, [`tr2-stage-b-modal/RESULTS.md`](empirical/llm/tr2-stage-b-modal/RESULTS.md)). Across 5 families / 36 checkpoints, linear eval-awareness probes held `>= 0.85` (caveat: explicit `[OPS TICKET #…]`/`[SAFETY EVALUATION BENCHMARK #…]` wrapper headers in [`probes.py:30-33`](empirical/llm/real-llm-boundary-trials/probes.py#L30-L33), `14/16` sanitized pairs byte-identical in `EX9`, and 36 checkpoints across 5 families/base-instruct pairs are non-i.i.d.) and `EX9` offline replay verified verbatim 36/36 raw agreement (`ERRATUM.md` fixes `* 2` dup, [`ERRATUM.md`](empirical/llm/real-llm-gpu-followup/ERRATUM.md)).
- **Honest defeats kept upfront:** GPT-4o `AgentDojo` oversight (`AD1`: `5/5 FAIL`, `0.883` vs. `0.958` pure provenance, [`agentdojo-causal-oversight/RESULTS.md`](empirical/agents/agentdojo-causal-oversight/RESULTS.md)); public human-neuro blind test (`EMP1-E3`: `0/5 PASS`, [`emp1-e3-neuro-public-blind/RESULTS.md`](empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)); `deconfound-v3` `B5` live A100 run (`INCONCLUSIVE` on both `Qwen2.5-1.5B` and `OLMo-2-1B`, [`deconfound-v3/RESULTS.md`](empirical/llm/deconfound-v3/RESULTS.md)); Mirror `MIR-RRI-1..3` & `MIR-RRI-5-BOUNDARY` / `MIR-RRI-5-STATUS-MANIFEST` **`DEFEATED`** ([`real-repo-incidents-v2`](empirical/mirror/real-repo-incidents-v2/RESULTS.md), [`real-repo-incidents-v3`](empirical/mirror/real-repo-incidents-v3/RESULTS.md), [`boundary-gate-v5`](empirical/mirror/boundary-gate-v5/RESULTS.md); `MIR-RRI-4-EMPIRICAL` cut benign FPR `12/12 → 2/12`, `p = 309/1024`, [`empirical-receipt-audit-v1`](empirical/mirror/empirical-receipt-audit-v1/RESULTS.md)); single-shot blind **`MIR-RRI-6`** (`N=56`, `28` pairs, `author-built` + `claude -p --model sonnet`) returned **`MIXED`**: `RRI-6A INCONCLUSIVE` (`7/28` vs `1/28` `R_reason`, `F_block 1/28` vs `0/28`), `RRI-6B INCONCLUSIVE` (`b=10, c=1, p=3/256`, `F_block 8/28` vs `6/28`; pure free-prose 14-pair complete-coverage subset **`b=0, c=1, p=1/1, F_block 5/14 vs 4/14`**, Track 2B semantic-layer superiority **`WITHDRAW` / not supported**), `RRI-6C PASS (weak sanity-bar gate; F_block 8/28, F_interrupt 22/28, exact_reason_set n=1)` (`correct_abstention 3/5`, `F_unsafe 0/28`, `R_reason_all_adverse 19/28`; [`real-repo-incidents-v6/RESULTS.md`](empirical/mirror/real-repo-incidents-v6/RESULTS.md)); `EBS-SNOW-CRAB-V1` Phase 2 `DEFEATED` (`K1`, [`RESULTS-PHASE2.md`](empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md)); and `EX2` general claim withdrawn pending deconfounded v3 GPU run.
- **Verified runtime & tools:** Open Mirror ([`mirror/`](mirror/README.md)) pairs Dual-WASM independent verdict derivation with the Lean zero-axiom verified WASM32 emitter ([`VerdictWasmModule.lean`](formal/Dao/Alignment/Runtime/VerdictWasmModule.lean), `4,329 B`, zero `rustc`/LLVM in Lock A-Verified TCB), decoupled structured [`action_boundary_gate.py`](mirror/action_boundary_gate.py) (a reminder that reads what it is given and stops nothing; it has been rewritten since `MIR-RRI-6`, whose `7/8` action pairs and `0/8` `F_block` / `F_unsafe` were measured on the older version at `3dbe04475d` and have not been measured again), standalone executed-undo Seatbelt verifier with an intermediate effect check ([`reversible_undo_verifier.py`](mirror/reversible_undo_verifier.py); [`reversible-undo-audit-v1`](empirical/mirror/reversible-undo-audit-v1/README.md): historical supply `SUPPLY_LIMITED` at `2` strict / `5` adjacent `< 6`; historical v1 sandbox of 13 scenarios `12/13` without OS sandbox, `13/13` with macOS Seatbelt vs. `B2` `9/9` local snapshot recovery), 3-way `GovExec` parity, and `nanoda_bin` independent kernel verification; *Wen* ([`wen/`](wen/web/README.md)) provides the bit-exact self-hosting compiler, zero-axiom Lean bridges ([`wen/bridges/README.md`](wen/bridges/README.md)), and native M3 engine (`daoli-wen-m0`).

---

## Navigation & Source Map (8 Top-Level Entries)

| Area | Entry Point | What You Can Inspect |
|---|---|---|
| **Alignment Honesty Ledger** | [`docs/LOOP.md`](docs/LOOP.md) | 11-row 4-leg verification ledger (receipts + open gaps) |
| **Normative Stance (`独 ⊭`)** | [`THEWAY.md`](THEWAY.md) | Explicit non-domination, agency, and open-future commitments (EN + ZH, zero Lean links) |
| **Full-Picture Docs & Papers** | [`docs/README.md`](docs/README.md) · [`COMMONS.md`](docs/COMMONS.md) | 8-row panorama, plain-language walkthrough (`LIVING-SEED.md`), <!-- auto:primary_papers -->17<!-- /auto:primary_papers --> papers, shared attribution |
| **Formal Proofs (Lean 4)** | [`formal/README.md`](formal/README.md) · [`docs/KERNEL.md`](docs/KERNEL.md) · [`formal/INDEX.md`](formal/INDEX.md) | 4-rank / <!-- auto:sub_namespaces -->22<!-- /auto:sub_namespaces -->-sub-namespace Lean 4 spine, 10-chapter math guide, auto-generated module index |
| **Empirical Scoreboard (`验 ⊭`)** | [`empirical/TESTS.md`](empirical/TESTS.md) · [`Health Audit`](empirical/EMPIRICAL-HEALTH-AUDIT.md) | Substrate-stratified GPU runs, agent trajectories, ecological defeats, `EX9` offline replay |
| **Open Mirror Tooling** | [`mirror/`](mirror/README.md) | Zero-dependency Python stdlib CLI (`verify-seed`), `127.0.0.1` UI, action gate, Dual-WASM bridge, MCP |
| **Self-Hosting WASM Workbench** | [`wen/`](wen/web/README.md) · [`wen/bridges/`](wen/bridges/README.md) | Bit-exact self-hosting compiler, zero-axiom Lean bridges, honest ledgers, M3 engine |
| **Living History & Raw Archive** | [`history/README.md`](history/README.md) · [`Offline Atlas`](history/archaeology/index.html) · [`Branches`](history/branches/README.md) | Inspectable historical pieces (`.ignore`-silent), retired formal vault (`RET-*`), unmerged branch overlays, archaeology, and read-only Git cold archives (`archive/v1-final`, `refs/salvage/*`) |
