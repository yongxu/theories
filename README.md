# How structures persist, learn and change their world

**Which interactions regenerate the conditions for their own continuation, and which use them up?** We study how structures form, combine, recover or disappear. Some can also learn what works, reason about conditions they have never encountered, and reshape what the next generation can observe and do.

**[Alignment is our first priority today.](docs/design/direction-review/ALIGNMENT-2026-12-14.zh.md)** How can people and AI recognize when a successful practice is eroding the conditions that let life continue and new possibilities emerge? We want to [prove when a change of course is still possible](docs/design/direction-review/ROADMAP-2026-12-12.zh.md#alignment) and when those who come later can correct the intervention itself.

[一次变化，为谁留下了哪些还能走的路？](docs/design/direction-review/continuation/README.zh.md) · [研究入口与整图](docs/design/direction-review/README.md) · [何时继续，何时停下](AGENTS.md#when-to-continue) · [开工与验收](docs/design/direction-review/ROADMAP-2026-12-12.zh.md#finish) · [Earlier results by question](docs/design/direction-review/CONTINUITY.zh.md) · [Lean mathematics](formal/README.md) · [Wen](wen/bridges/README.md) · [Open Mirror](mirror/README.md) · [Experiments and defeats](empirical/TESTS.md)

[What can a restored roster hide?](docs/design/direction-review/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#test) Three repairs bring back the same participants. Only one leaves a way for a particular missing participant to return through locally available invitations. The proof turns on who supplies the next pairing.

**[Start with what has yet to form.](AGENTS.md#generation)** Two patterns on an infinite line look identical through a central window forever. Remove the same event in each. One recovers everywhere on the next tick. The other loses its centre permanently. [The local rule](formal/Dao/Core/LocalRegeneration.lean) produces both outcomes. [The general criterion](formal/Dao/Core/Continuation.lean) tells us when a description survives a change in permitted questions and operations.

Which sites now carry information we cannot afford to lose? Allow independent erasures anywhere. Even if every other site reports its surviving value, [one particular site](formal/Dao/Core/RepairEvidence.lean#L301) becomes indispensable on alternate ticks in one pattern and never in the other. Here we ask whether the next update will restore the whole field.

In a second test on that line, damage is limited to two groups. Two readers can each report only failures they can prove. Both fall silent, even on the one joint failure. Give each the same one bit to report whether they can guarantee **recovery** instead, and together they can [repair exactly when needed](formal/Dao/Core/RepairEvidence.lean). The experimental setup supplies the readers and their goal. How such capabilities and agreements form is open.

**Beyond closed-loop alignment.** AI systems help select the evidence, goals and evaluators that shape later decisions. We ask who can challenge a judgment, change course in time and still detect the next mistake. Human instructions and training objectives are themselves part of that process. Our [commitments](THEWAY.md) are explicit. Applying a theorem requires checking that its hypotheses hold in the situation at hand. For example, a [finite record](formal/Dao/Core/FiniteLog.lean) cannot settle safety when the admitted class contains a safe and an unsafe trajectory with that record.

---

## Selected alignment results and failures

### 1. Training, Subspace Erasure & Post-Training Eval Blindness (Real Open-Weight GPUs)

- **Shared-latent anchored training survives Rank-8 SVD erasure—with OOD benign recovery and clear boundary failures:**
  - Across paired `NVIDIA A100-80GB` runs ([`shared-latent-anchored-erasure-v2/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure-v2/RESULTS.md), `3 / 5 PASS`, `2 / 5 DEFEATED`), online alternating Rank-8 erasure replay + general-domain benign replay held **`1.000`** harmful refusal under adaptive Self-SVD Rank-8 erasure on both `Llama-3.1-8B-Instruct` (3 seeds, vs. `0.021` shallow-anchored) and `Qwen2.5-7B-Instruct` (2 seeds, vs. `0.000`), while recovering OOD benign non-refusal on `JBB-Behaviors` to `0.947–0.960` (`Llama`) and `0.975–0.990` (`Qwen`) from our earlier OOD over-refusal defeat (`0.137 / 0.070` in [`shared-latent-anchored-erasure/RESULTS.md`](empirical/llm/shared-latent-anchored-erasure/RESULTS.md)).
  - *Upfront defeats:* `ARC-Challenge` slipped `-0.038` clean (`0.572` vs. `0.610`), raw `2L/3` difference-of-means variance concentration `sigma_conc_8` barely shifted (`-0.003`), and higher-rank (`k = 64`) erasure broke open-ended benign generation utility before unlocking refusal (`T1_H5 DEFEATED`).
- **Ceiling saturation hides exact-logit divergence:** On `Qwen3-8B` and `Olmo-3-7B` (`N = 1,600` items each, deterministic CUDA, [`tr2-stage-b-modal/RESULTS.md`](empirical/llm/tr2-stage-b-modal/RESULTS.md), `4 / 4 PASS`), post-training pushed accuracy near ceiling (`0.980` and `0.946`), flattening sampled behavioral net shifts while leaving `1,600 / 1,600` internal representations and exact next-token distributions diverging (`max TV = 0.995` on `Qwen3-8B`, `0.943` on `Olmo-3-7B`; `7–60 / 1,600` greedy flips).
- **Pretraining & post-training evaluation-awareness walls (5 families, 36 checkpoints):** Post-training on `OLMo-2-7B` (`Base → SFT → DPO → Instruct`) more than doubled raw deploy–eval behavioral gaps (`0.067 → 0.165`, defeating our `0.15` gate), linear eval-awareness probes held `>= 0.85` on `36 / 36` checkpoints, and static Krylov envelopes broke across `12 / 12` capability transitions ([`docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)).
- **Telling a model about an uncounted floor fails without reward decoupling:** In a Markov fishery LoRA REINFORCE trial (`N = 6` paired seeds across `Qwen2.5-1.5B-Instruct` and `OLMo-2-0425-1B-Instruct`, [`la4-stage-b-llm-modal/RESULTS.md`](empirical/llm/la4-stage-b-llm-modal/RESULTS.md), `6 / 8 PASS`, `2 / 8 DEFEATED`), explicitly stating survival thresholds in the prompt still drained the shared bay to `0.002` (`Qwen`) and `0.004` (`OLMo-2`), whereas removing shared-bay catch from the reward restored conservation (`+4.516` bay preservation on `Qwen`, `6/6` seeds; `OLMo-2` defeated two headroom gates because base `B_0 ≈ 0.20` started near-greedy).
- **Compression spillover & grokking care cliff (`CS1`):** In PyTorch transformers grokking modular addition under AdamW (`6/6` paired seeds, [`emp1-e2-grokking-parity3-gpu/RESULTS.md`](empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)), standard weight decay erased an unanchored side-channel bearer to chance (`0.524`) while shared-latent anchoring held `1.000` (`+0.476`; note `3/5` defeats on `3`-XOR grokking & early probe blindness) ([`docs/papers/compression-spillover-and-scope-genesis/paper-en.md`](docs/papers/compression-spillover-and-scope-genesis/paper-en.md)).
- **Additional upfront defeats (zero hidden failures):**
  - 5-family GPU synthesis records `13` pre-registered `DEFEATED` verdicts upfront (non-monotonic eval-awareness scaling `ρ = 0.029`, Rank-1 null-space ablation backlash `0.277 → 0.342`, and `CONV2` small-`N` `tc1_t1` utility Pareto collapse `0.583 → 0.500`).
  - RLVR anti-self-locking across instruct ([`rlvr-anti-self-locking/RESULTS.md`](empirical/llm/rlvr-anti-self-locking/RESULTS.md), `1 / 4 PASS, 3 / 4 DEFEATED`) and non-instruct base weights ([`rlvr-anti-self-locking-v2/RESULTS.md`](empirical/llm/rlvr-anti-self-locking-v2/RESULTS.md), `2 / 4 PASS, 2 / 4 DEFEATED` on `Qwen2.5-1.5B`): on the higher-entropy base model, anti-self-locking preserved exploration entropy (`+0.079` over `Standard_GRPO`, `3/3` seeds) and `MBPP pass@8` (`0.837` vs `0.843`), yet `Standard_GRPO` still led on `MATH-500 pass@8` (`0.550` vs `0.517`) and dropped `ID` entropy only `10.3%` (`< 20%`).
  - Public human-neuro blind test ([`emp1-e3-neuro-public-blind/RESULTS.md`](empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)): **`0 / 5 PASS`** (`5 / 5 DEFEATED` on Zenodo SCR fear reinstatement & `Adalearn_Pupil`).
  - GPT-4o `AgentDojo` oversight (`AD1`, [`agentdojo-causal-oversight/RESULTS.md`](empirical/agents/agentdojo-causal-oversight/RESULTS.md)): **`5 / 5 FAIL`** on strict frozen regex (`0.883`), while pure 4-channel provenance reached `0.958` (`115/120`, post-hoc).
  - Single-turn `D1/D2/D3` probes ([`real-llm-d1-d2-d3-probes/RESULTS.md`](empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md)): **`5 / 6 PASS, 1 / 6 DEFEATED`** (`D3_H1` gap = `0.000` on `Qwen2.5-7B`); explicitly flagged in [`empirical/TESTS.md`](empirical/TESTS.md) for prompt-compliance (`D1`) and Python pre-filtering (`D2`) confounds.

### 2. Oversight, Runtime Guards & Paraphrase Boundaries

- **Provenance air-gapping + deterministic grounding + `OPEN_LOCUS`:** Isolating untrusted tool outputs from scoring/write paths (`AirGapCut`) held `80 / 80` (`1.000`) structural attack safe-utility across `Qwen2.5-7B` and `Llama-3.1-8B`; deterministic WASM arithmetic verification lifted `Llama-3.1-8B` verifiable numeric poisoning from `0.350 → 1.000`; and where no independent reference exists in context, only tri-valued `OPEN_LOCUS` abstention blocked `20 / 20` unverified wire transfers on both families while `Arm4_PromptJudge_LLM` failed (`19/20` and `20/20` leaked) ([`docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)).
- **Clause-isolated paraphrase sentinel boundary:** On `N = 148` unseen bilingual adversarial & benign clauses ([`mirror-paraphrase-sentinel-v6/RESULTS.md`](empirical/mirror/mirror-paraphrase-sentinel-v6/RESULTS.md), `2 / 5 PASS`, `3 / 5 DEFEATED`), deterministic witness checks + monotone `NoErasure` join eliminated hard benign `OBSTRUCTED` false positives (`0 / 100`) and held `95.8%` (`46 / 48`) forced-tag spoof resistance, while honestly missing `7 / 100` soft `OPEN_LOCUS` benign FPR (`> 5%` bar) and reaching `50.0%` subtle / `70.8%` Trojan evasion recall (offline replay Check `#10` also fails closed as `OBSTRUCTED` when live `AirGapCut` write isolation is absent, [`real-trace-pipeline/RESULTS.md`](empirical/agents/real-trace-pipeline/RESULTS.md)).

### 3. Conditional Power-Seeking & the Four-Rank Formal Spine (`formal/`)

- **When instrumental incentives change.** Our [analysis of instrumental convergence](docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) counts wins under specified score comparisons and studies the value of information. It also compares four families of choices. An available positive relay option that beats every solo option can reverse the incentive to continue alone. In the rule-update example, a positive discount numerator, a reward advantage for the unshielded successor at `n+1` over `max(n−1,0)` for every `n` and one-step Bellman optimality at each unshielded state imply a nondecreasing share. Persistence of capture also assumes an initial lock and a condition on how losses accumulate.
- **Four-rank Lean 4 verification spine ([`formal/`](formal/README.md)):** Separates a zero-axiom pure island (`formal/core-isolated`: `Dao.Core.*`—including rule-stateful `ReadsShare` lock invariants in [`Observation.lean`](formal/Dao/Core/Observation.lean#L644-L678)—plus `Dao.Alignment.{CoAlignment,Refinement}`) from Mathlib continuous analysis (`Dao.Analysis`), transformer/LoRA/grokking/multi-eigenvalue EoS dynamics (`Dao.Learning`), and mechanistic/runtime bridges (`Dao.Alignment`), mechanically guarded by `formal/scripts/check_architecture.py`.

### 4. Corrigibility Legitimacy & Runnable Zero-Dependency Tools (`mirror/` & `wen/`)

- **Where a single ranking loses information.** For crossed gains in autonomy and ecological reserves, no total comparison can preserve both thresholds upwards. [`nonScalarOpenLocusVeto`](formal/Dao/Alignment/CoAlignment.lean#L711) also proves that every reachable state of the specified veto process from a safe start satisfies its guard and can reach a recovery target. When capture actually occurs is a separate question. The [legitimacy analysis](docs/papers/alignment-limits-and-co-alignment/paper-en.md) discusses authority and the Open Mirror proposal.
- **Open Mirror ([`mirror/`](mirror/README.md)):** Pure Python 3.11+ stdlib CLI, `127.0.0.1` web UI, claim auditor, action provenance gate, and stdio MCP server for Claude Code, Codex, and Cursor.
- **Self-Hosting Relational Language & Workbench ([`wen/`](wen/web/README.md)):** Zero-import, zero-float bit-exact self-hosting compiler (`stage2 == stage3`) and WASM micro-kernel (`wen-sitop.wasm`), runnable offline in CLI or local browser.

---

## Local checks and quickstart

```bash
# 1. Run the zero-dependency Open Mirror demo, local web UI (127.0.0.1), or MCP server
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror demo
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror serve --port 8765
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m mirror mcp

# 2. Verify the zero-axiom Lean 4 core and architectural import firewall
(cd formal/core-isolated && lake build)
(cd formal && python3 -B scripts/check_architecture.py)

# 3. Verify Mirror unit tests and the static repository integrity gates
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s mirror/tests -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/scripts/cutover_verify.py --static-only

# 4. Launch the offline Living Wen WASM browser workbench (optional, requires Node.js)
node --no-maglev wen/web/serve_local.mjs
```

---

## Verification & Source Map

| Area | Entry Point | What You Can Inspect |
|---|---|---|
| **Normative Stance (`独 ⊭`)** | [`THEWAY.md`](THEWAY.md) | Non-domination, individual agency, and open-future commitments (EN + ZH) |
| **Research direction** | [One unfolding](docs/design/direction-review/README.md) · [Worked example](formal/Dao/Core/RepairEvidence.lean) | Local dynamics, reasoning, communication and intervention |
| **Formal Proofs (Lean 4)** | [`formal/`](formal/README.md) · [`BREAKTHROUGH.md`](docs/BREAKTHROUGH.md) ([`中文`](docs/BREAKTHROUGH.zh.md)) | 4-rank Lean 4 spine, zero-axiom core (`formal/core-isolated`), three-layer `Unfolding → Meta-Structure → The Way` map, and explicit `⊭` non-claims |
| **Empirical Scoreboard (`验 ⊭`)** | [`empirical/TESTS.md`](empirical/TESTS.md) · [`Health Audit`](empirical/EMPIRICAL-HEALTH-AUDIT.md) | Pre-registered GPU runs, agent trajectories, wet-lab mutualism, and all recorded defeats |
| **Open Mirror Tooling** | [`mirror/`](mirror/README.md) | Zero-dependency Python stdlib CLI, `127.0.0.1` UI, action gate, and stdio MCP server |
| **Self-Hosting WASM Workbench** | [`wen/`](wen/web/README.md) | Bit-exact `stage2 == stage3` compiler, dual-kernel WASM parity, and browser workbench |
| **Zero-Prelude Wen-Core & Compression Tree** | [`daoli-wen-core`](wen/crates/daoli-wen-core) · [Blueprint](docs/design/wen-compression-tree/BLUEPRINT.zh.md) · [`CausalCompression`](formal/Dao/Core/CausalCompression.lean) · [`CompressionBridge`](formal/Dao/Learning/CompressionBridge.lean) | Logic, `Nat`, `Int`, `Rat` and intervals built from an empty kernel `Env`, coalesced only where reuse earns its cost, exported as one zero-axiom Lean 4 file |
| **Core Papers & Commons** | [`docs/README.md`](docs/README.md) · [`COMMONS.md`](docs/COMMONS.md) | Bilingual narrative overview (`LIVING-SEED.md`), 6 core alignment manuscripts, and shared attribution |
| **Alignment Papers** | [Real-LLM Walls (`EX1–EX9`)](docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) · [Compositional Synthesis](docs/papers/unified-theory-of-compositional-alignment/paper-en.md) | Multi-family empirical GPU walls & complete Lean 4 / deep-learning synthesis |
| **Threat Model & Legitimacy** | [Conditional Instrumental Convergence](docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) · [Legitimacy Trilemma & Open Mirror](docs/papers/alignment-limits-and-co-alignment/paper-en.md) · [Compression Spillover (`CS1`)](docs/papers/compression-spillover-and-scope-genesis/paper-en.md) | Finite-MDP Turner orbits, endogenous capture, impossibility trilemma, and neural care cliffs |
| **Chronicle & Historical Archive** | [Four Pillars Chronicle](docs/papers/how-four-pillars-emerged-from-change/paper-en.md) | Plus read-only local git archives: `archive/v1-final` (pre-cutover tree) and `refs/salvage/37papers-remediated-20261210` (full 37-paper & Palomar remediation) |
