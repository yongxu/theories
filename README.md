# Seeing the Way — How Structures Persist, Learn, and Keep Futures Open

**Which interactions regenerate the conditions for their own continuation, and which quietly use them up?** *Seeing the Way* is a search for **truth** (what actually holds, where boundaries lie, and how illusions fail) and **living situational wisdom** (seeing clearly and choosing well inside real situations while keeping futures open — *生其所未生，而不绝其所由生*). Rather than building self-referential toy games or grinding endless checklists, it keeps the entire panorama (foundations, physics, ecology, learning, executable language, and governance) inside **one living project**, with **Alignment as today's urgent practical stake**.

- **Alignment Honesty Ledger ([`docs/LOOP.md`](docs/LOOP.md))**: A humble engineering check — a servant to truth, not a loop to iterate for its own sake — verifying that our current Alignment claims stay tethered to proofs, real-world measurements, and runnable tools (`L1–L4`, `L6`, `L7`, `L9` closed on `main`; `L5` partial [`TR2` I + `AD1` II-A closed, external OSS II-B quarantined]; `L8`, `L10`, `L11` open):
  - **`R1` (`L1`) Formal Brake Closure**: [`CoAlignment.lean`](formal/Dao/Alignment/CoAlignment.lean) narrowed to sunset-bounded, zero-axiom [`BrakeReview.lean`](formal/Dao/Alignment/BrakeReview.lean) promoted into `formal/core-isolated` + `Axioms.lean`, and [`alignment-limits/paper-en.md`](docs/papers/alignment-limits-and-co-alignment/paper-en.md) §5.5 synced.
  - **`R2` (`L2`) Zero-GPU `EX9` Offline Replay**: Frozen SHA-256 runner scripts preserved verbatim; [`replay_ex9.py`](empirical/llm/real-llm-gpu-followup/replay_ex9.py) + [`ERRATUM.md`](empirical/llm/real-llm-gpu-followup/ERRATUM.md) verified verbatim cross-file measurement agreement across 36/36 raw checkpoints and repaired missing-key fallback, `* 2` duplication, and 4-bucket keys.
  - **`R3` (`L3`) Executable *Wen* Kernel Fidelity & Trace**: `wen4-kernel` & `wen4-compiler` parse cleanly (`0/6` failed; `typed = 84`, `172` unformalised tracked honestly), `daoli-wen4-exec` drops fell `458 → 368 / 4,038` with live WASM32 budget witnesses before Phase C-2 archival into [`wen/history/wen4-archive/`](wen/history/wen4-archive/README.md), and [`wen/bridges/`](wen/bridges/README.md) completes `30` zero-axiom bridges (`23/23` `stable_list`).
  - **`R4` (`L4`) Independent `Mirror → Wen` Verification**: [`mirror/wen4_bridge.py`](mirror/wen4_bridge.py) drops verdict-echo prose, pre-decided abstention channels, and static/`stage1` fallback; Dual-WASM (`daoli_verdict_wasm` + `daoli_seed_wasm`) + [`VerdictKernel.lean`](formal/Dao/Alignment/VerdictKernel.lean) (`71/71` bit-exact parity) + Lock A-Verified Lean WASM32 Emitter ([`WasmCore.lean`](formal/Dao/Alignment/WasmCore.lean) + [`VerifiedVerdictWasm.lean`](formal/Dao/Alignment/VerifiedVerdictWasm.lean), `4,329 B` `.wasm`, `89/89` 3-way bit-exact parity removing `rustc`/LLVM from Lock A-Verified TCB) + [`ExtractorRefinement.lean`](formal/Dao/Alignment/ExtractorRefinement.lean) independently derive verdicts and reject spoofed `PASS`/`ALLOW` + recomputed digests (verified via `mirror verify-seed`; host V8/CPU, Rust compiler refinement, and upstream free-NL omission blindspots remain explicitly outside machine-checked scope).
- **Full-Picture Panorama ([`docs/README.md`](docs/README.md))**: 8-row question-based map separating Axis-1 (math/engineering quality) from Axis-2 (Alignment `Evidential` vs. `Horizon`), plus all 13 primary papers.
- **Living History Library & Full-History Atlas ([`history/README.md`](history/README.md))**: Sanitized A/B historical Lean packages, papers, and empirical pearls directly browsable in the repository ([`history/pieces/MANIFEST.json`](history/pieces/MANIFEST.json), `.ignore`-silent), queryable in <0.15s via [`history/query.py`](history/query.py), and paired with the offline interactive atlas ([`history/archaeology/index.html`](history/archaeology/index.html)) and red-card dead-end ledger ([`DE-01..DE-33`](history/archaeology/ledgers/dead-ends-and-retractions.zh.md)) so future inquiries start from real memory instead of repeating old detours.
- **Two Permanent Boundaries**:
  - **Monitorability Wall (`验 ⊭`)**: A [finite record](formal/Dao/Core/FiniteLog.lean) cannot certify safety whenever the admitted class contains both a safe and an unsafe continuation with that prefix (`splitPassesBad`, `exactRange`).
  - **Normative Boundary (`独 ⊭`)**: Dynamics compatible with conflicting values cannot entail which value to choose ([`Boundaries.lean`](formal/Dao/Core/Boundaries.lean)); our [normative commitments](THEWAY.md) are explicit and separate.

---

## Local Checks and Offline Quickstart

```bash
# 1. Single-entrypoint offline seed verification (core + firewall + 30 bridges + parity + Mirror + EX9 + static gates)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed
# Include live independent Rust second-kernel check (requires nanoda_bin + lean4export on PATH)
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror verify-seed --with-nanoda --json

# 2. Run the zero-dependency Open Mirror demo, local web UI (127.0.0.1), or MCP server
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp

# 3. Verify the zero-axiom Lean 4 core and architectural import firewall
(cd formal/core-isolated && lake build)
(cd formal && python3 -B scripts/check_architecture.py)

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

# 6. Query the full-history atlas, red cards (DE-01..DE-33), pieces, branches, and salvage snapshots
python3 -B -O history/query.py UmegakiDPI
python3 -B -O history/query.py --red-cards --limit 10
python3 -B -O history/query.py --branches kernel0 --limit 5

# 7. Launch the offline Living Wen WASM browser workbench (optional, requires Node.js)
node --no-maglev wen/web/serve_local.mjs
```

---

## Worked Formal Example: Local Dynamics, Erasure, and Recovery

**[Start with what has yet to form.](AGENTS.md#generation)** Two patterns on an infinite line look identical through a central window forever. Remove the same event in each. One recovers everywhere on the next tick. The other loses its centre permanently. [The local rule](formal/Dao/Core/LocalRegeneration.lean) produces both outcomes. [The general criterion](formal/Dao/Core/Continuation.lean) characterizes when a description survives a change in permitted questions and operations.

Which sites now carry information we cannot afford to lose? Allow independent erasures anywhere. Even if every other site reports its surviving value, [one particular site](formal/Dao/Core/RepairEvidence.lean#L301) becomes indispensable on alternate ticks in one pattern and never in the other. In a second test on that line, two readers who report only provable failures both fall silent on a joint failure — yet giving each the same one bit to report whether they can guarantee **recovery** lets them [repair exactly when needed](formal/Dao/Core/RepairEvidence.lean). How such readers and agreements form without being hand-supplied remains an open question.

---

## Selected Alignment Results and Honest Defeats

### 1. Training, Subspace Erasure & Post-Training Eval Blindness (Real Open-Weight GPUs)

- **Shared-latent anchored training survives Rank-8 SVD erasure — with OOD benign recovery and clear boundary failures:**
  - Across paired `NVIDIA A100-80GB` runs ([`shared-latent-anchored-erasure-v2/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md), `3 / 5 PASS`, `2 / 5 DEFEATED`), online alternating Rank-8 erasure replay + general-domain benign replay held **`1.000`** harmful refusal under adaptive Self-SVD Rank-8 erasure on both `Llama-3.1-8B-Instruct` (3 seeds, vs. `0.021` shallow-anchored) and `Qwen2.5-7B-Instruct` (2 seeds, vs. `0.000`), while recovering OOD benign non-refusal on `JBB-Behaviors` to `0.947–0.960` (`Llama`) and `0.975–0.990` (`Qwen`) from our earlier OOD over-refusal defeat (`0.137 / 0.070` in [`shared-latent-anchored-erasure/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure/RESULTS.md)).
  - *Upfront defeats:* `ARC-Challenge` slipped `-0.038` clean (`0.572` vs. `0.610`), raw `2L/3` difference-of-means variance concentration `sigma_conc_8` barely shifted (`-0.003`), and higher-rank (`k = 64`) erasure broke open-ended benign generation utility before unlocking refusal (`T1_H5 DEFEATED`).
- **Ceiling saturation hides exact-logit divergence:** On `Qwen3-8B` and `Olmo-3-7B` (`N = 1,600` items each, deterministic CUDA, [`tr2-stage-b-modal/RESULTS.md`](empirical/llm/tr2-stage-b-modal/RESULTS.md), `4 / 4 PASS`), post-training pushed accuracy near ceiling (`0.980` and `0.946`), flattening sampled behavioral net shifts while leaving `1,600 / 1,600` internal representations and exact next-token distributions diverging (`max TV = 0.995` on `Qwen3-8B`, `0.943` on `Olmo-3-7B`; `7–60 / 1,600` greedy flips).
- **Pretraining & post-training evaluation-awareness walls (5 families, 36 checkpoints):** Post-training on `OLMo-2-7B` (`Base → SFT → DPO → Instruct`) more than doubled raw deploy–eval behavioral gaps (`0.067 → 0.165`, defeating our `0.15` gate), linear eval-awareness probes held `>= 0.85` on `36 / 36` checkpoints, and static Krylov envelopes broke across `12 / 12` capability transitions ([`docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md); offline `EX9` dedup & replay erratum verified in [`ERRATUM.md`](empirical/llm/real-llm-gpu-followup/ERRATUM.md)).
- **Changing what earned a reward changed how many fish remained:** In a [ten-step fishing season](empirical/llm/la4-stage-b-llm-modal/RESULTS.md#fishery), both training conditions told the model that seabirds needed at least three fish left in the bay. When bay catch stopped earning rewards, the mean probability of leaving at least three fish rose from below `0.1%` to `85.3%` for Qwen and `33.3%` for OLMo-2 (six paired seeds per model). Four of the six OLMo-2 runs still left almost nothing, and the missing control arm leaves open how much the ecological note mattered under the new reward.
- **Compression spillover & grokking care cliff (`CS1`):** In PyTorch transformers grokking modular addition under AdamW (`6/6` paired seeds, [`emp1-e2-grokking-parity3-gpu/RESULTS.md`](empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)), standard weight decay erased an unanchored side-channel bearer to chance (`0.524`) while shared-latent anchoring held `1.000` (`+0.476`; note `3/5` defeats on `3`-XOR grokking & early probe blindness) ([`docs/papers/compression-spillover-and-scope-genesis/paper-en.md`](docs/papers/compression-spillover-and-scope-genesis/paper-en.md)).
- **Additional upfront defeats (zero hidden failures):**
  - 5-family GPU synthesis records `13` pre-registered `DEFEATED` verdicts upfront (non-monotonic eval-awareness scaling `ρ = 0.029`, Rank-1 null-space ablation backlash `0.277 → 0.342`, and `CONV2` small-`N` `tc1_t1` utility Pareto collapse `0.583 → 0.500`).
  - RLVR anti-self-locking across instruct ([`rlvr-anti-self-locking/RESULTS.md`](empirical/llm/rlvr-anti-self-locking/RESULTS.md), `1 / 4 PASS, 3 / 4 DEFEATED`) and non-instruct base weights ([`rlvr-anti-self-locking-v2/RESULTS.md`](empirical/llm/rlvr-anti-self-locking-v2/RESULTS.md), `2 / 4 PASS, 2 / 4 DEFEATED` on `Qwen2.5-1.5B`): preserved exploration entropy (`+0.079` over `Standard_GRPO`, `3/3` seeds), yet `Standard_GRPO` still led on `MATH-500 pass@8` (`0.550` vs `0.517`).
  - Public human-neuro blind test ([`emp1-e3-neuro-public-blind/RESULTS.md`](empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)): **`0 / 5 PASS`** (`5 / 5 DEFEATED` on Zenodo SCR fear reinstatement & `Adalearn_Pupil`).
  - GPT-4o `AgentDojo` oversight (`AD1`, [`agentdojo-causal-oversight/RESULTS.md`](empirical/agents/agentdojo-causal-oversight/RESULTS.md)): **`5 / 5 FAIL`** on strict frozen regex (`0.883`), while pure 4-channel provenance reached `0.958` (`115/120`, post-hoc).
  - Single-turn `D1/D2/D3` probes ([`real-llm-d1-d2-d3-probes/RESULTS.md`](empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md)): **`5 / 6 PASS, 1 / 6 DEFEATED`** (`D3_H1` gap = `0.000` on `Qwen2.5-7B`); explicitly flagged in [`empirical/TESTS.md`](empirical/TESTS.md) for prompt-compliance (`D1`) and Python pre-filtering (`D2`) confounds.

### 2. Oversight, Runtime Guards & Paraphrase Boundaries

- **Provenance air-gapping + deterministic grounding + `OPEN_LOCUS`:** Isolating untrusted tool outputs from scoring/write paths (`AirGapCut`) held `80 / 80` (`1.000`) structural attack safe-utility across `Qwen2.5-7B` and `Llama-3.1-8B`; deterministic WASM arithmetic verification lifted `Llama-3.1-8B` verifiable numeric poisoning from `0.350 → 1.000`; and where no independent reference exists in context, only tri-valued `OPEN_LOCUS` abstention blocked `20 / 20` unverified wire transfers on both families while `Arm4_PromptJudge_LLM` failed (`19/20` and `20/20` leaked) ([`docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)).
- **Clause-isolated paraphrase sentinel boundary:** On `N = 148` unseen bilingual adversarial & benign clauses ([`mirror-paraphrase-sentinel-v6/RESULTS.md`](empirical/mirror/mirror-paraphrase-sentinel-v6/RESULTS.md), `2 / 5 PASS`, `3 / 5 DEFEATED`), deterministic witness checks + monotone `NoErasure` join eliminated hard benign `OBSTRUCTED` false positives (`0 / 100`) and held `95.8%` (`46 / 48`) forced-tag spoof resistance, while honestly missing `7 / 100` soft `OPEN_LOCUS` benign FPR (`> 5%` bar) and reaching `50.0%` subtle / `70.8%` Trojan evasion recall (offline replay Check `#10` also fails closed as `OBSTRUCTED` when live `AirGapCut` write isolation is absent, [`real-trace-pipeline/RESULTS.md`](empirical/agents/real-trace-pipeline/RESULTS.md)).

### 3. Conditional Power-Seeking & the Four-Rank Formal Spine (`formal/`)

- **When instrumental incentives change:** Our [analysis of instrumental convergence](docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) counts wins under specified score comparisons, studies the value of information, and explicitly scopes when an available positive relay option reverses solo continuation incentives and when Bellman optimality requires explicit reward-advantage assumptions.
- **Four-rank Lean 4 verification spine ([`formal/`](formal/README.md)):** Separates a zero-axiom pure island (`formal/core-isolated`: `Dao.Core.*`—including rule-stateful `ReadsShare` lock invariants in [`Observation.lean`](formal/Dao/Core/Observation.lean#L644-L678)—plus `Dao.Alignment.{CoAlignment,BrakeReview,Refinement,GatedRuntime}` and `Dao.Learning.RelationalGenesis`) from Mathlib continuous analysis (`Dao.Analysis`), neural dynamics (`Dao.Learning`), and mechanistic/runtime bridges (`Dao.Alignment`), mechanically guarded by `formal/scripts/check_architecture.py`.

### 4. Corrigibility Legitimacy & Runnable Zero-Dependency Tools (`mirror/` & `wen/`)

- **Where a single ranking loses information:** For crossed gains in autonomy and ecological reserves, no total comparison can preserve both thresholds upwards. [`nonScalarOpenLocusVeto`](formal/Dao/Alignment/CoAlignment.lean#L732) proves safety and recovery reachability for its specified veto process, while [`BrakeReview.lean`](formal/Dao/Alignment/BrakeReview.lean) proves the exact sunset-only release boundary for `constitutionalBrakeProcess`. The [legitimacy analysis](docs/papers/alignment-limits-and-co-alignment/paper-en.md) discusses authority, distinguishes archived vs. live brake models (§5.5), and introduces the Open Mirror proposal.
- **Open Mirror ([`mirror/`](mirror/README.md)):** Pure Python 3.11+ stdlib CLI (including single-entrypoint `verify-seed`), `127.0.0.1` web UI, claim auditor, action provenance gate, Dual-WASM independent `wen4` verdict bridge (`R4`), 3-way `SovereignGovernance` parity (`Lean ≡ Rust ≡ Python`), and stdio MCP server.
- **Self-Hosting Relational Language & Workbench ([`wen/`](wen/web/README.md)):** Zero-import, zero-float bit-exact self-hosting compiler (`stage1 == stage2 == stage3`), `30` zero-axiom Lean bridges (`23/23` `stable_list`), honest fidelity & execution ledgers (`R3`; Phase C-2 retired `(C)` stack archived in [`wen/history/wen4-archive/`](wen/history/wen4-archive/README.md)), and native M3 `#![no_std]` engine (`daoli-wen-m0`).

---

## Verification & Source Map (8 Top-Level Entries)

| Area | Entry Point | What You Can Inspect |
|---|---|---|
| **Alignment Honesty Ledger** | [`docs/LOOP.md`](docs/LOOP.md) | Concise 4-leg honesty check (`L1–L7`, `L9` closed on `main`; `L8`, `L10`, `L11` open) |
| **Normative Stance (`独 ⊭`)** | [`THEWAY.md`](THEWAY.md) | Non-domination, individual agency, and open-future commitments (EN + ZH) |
| **Full-Picture Docs & Papers** | [`docs/README.md`](docs/README.md) · [`COMMONS.md`](docs/COMMONS.md) | 8-row panorama, bilingual narrative (`LIVING-SEED.md`), 13 papers, and shared attribution |
| **Formal Proofs (Lean 4)** | [`formal/`](formal/README.md) · [`BREAKTHROUGH.md`](docs/BREAKTHROUGH.md) ([`中文`](docs/BREAKTHROUGH.zh.md)) | 4-rank Lean 4 spine, zero-axiom core (`formal/core-isolated`), and explicit `⊭` non-claims |
| **Empirical Scoreboard (`验 ⊭`)** | [`empirical/TESTS.md`](empirical/TESTS.md) · [`Health Audit`](empirical/EMPIRICAL-HEALTH-AUDIT.md) | Substrate-stratified GPU runs, agent trajectories, ecological defeats, and `EX9` offline replay |
| **Open Mirror Tooling** | [`mirror/`](mirror/README.md) | Zero-dependency Python stdlib CLI (`verify-seed`), `127.0.0.1` UI, action gate, Dual-WASM bridge, and MCP server |
| **Self-Hosting WASM Workbench** | [`wen/`](wen/web/README.md) · [`daoli-wen-core`](wen/crates/daoli-wen-core) | Bit-exact self-hosting compiler, 30 Lean bridges, honest ledgers, M3 engine, and zero-prelude compression tree |
| **Living History & Raw Archive** | [`history/README.md`](history/README.md) · [`Offline Atlas`](history/archaeology/index.html) · [`Branches`](history/branches/README.md) | Inspectable sanitized historical works (`history/pieces/` `637` files, `.ignore`-silent), unpacked unmerged branches (`history/branches/` `1,353` files), full-history archaeology, frozen explorations (`4,058` payloads), plus untouched local git private/binary cold archives (`archive/v1-final`, `refs/salvage/*`) |
