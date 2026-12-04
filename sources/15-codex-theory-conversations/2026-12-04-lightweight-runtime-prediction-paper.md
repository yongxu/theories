# Ren: Executable Plan & Theoretical Prediction Paper for the Lightweight Alignment Runtime (`PP7`)

4 December 2026, ~22:27–22:34 WIB. Ren's words in Antigravity Desktop chat in `/Users/ren/theories` (conversations `4bce5837-6719-421e-ad04-3d70b7590afd` → `989e2953-2c48-460c-b9ba-c2bb1810915a`), kept verbatim with his punctuation preserved; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-04T22:27:30+07:00`) — Closing the CGG4 F2/F4 Net-Gain Gap with a Lightweight Runtime

> 详细说一下：下一步如果想让这份回答从“理论与架构完备”迈向“工程界无法忽视的硬战绩”，最值得集中火力打穿的，就是正面拿下 CGG4 暴露出的 F2/F4 净收益之战：把最锋利的纯通道来源 + 跨轮污点账本 + 随时有效证伪做成极轻量运行时，在真实 Agent / 训练闭环上打出比现有基线更高的安全效用与更低延迟。

### Message 2 (`2026-12-04T22:34:40+07:00`) — Complete Boundary Theory, Executable Plan, and Pre-Registered Prediction Paper (Deferred Execution)

> 我觉得我们首先要先想好完备的计划，把这些做好。如果在形式化证明上还可以推进到边界，我们把它们做好。然后我们把这个 plan 做成一个我们可执行的 plan。但是我们现在不做这个 plan，这个 plan 会变成一篇我们的 paper，然后我们告诉大家，如果这个是这样的，我们就会得到这样的结果。这是我们对它的一个预测。我们现在不需要做它，它不是我们当下最重要的工作的一部分，但是它的理论要完备。

### Message 3 (`2026-12-04T23:05:20+07:00`) — Complete Formal Proofs, Rust/WASM Engine & Non-Training Benchmarks; Keep Model-Training Runs Deferred as Theoretical Predictions (`PP7 v2`)

> 可以继续形式化证明和继续升级我们的编译器，就是 Lean 和 Rust 的代码。可以搞定的不需要训练模型的，我们就搞定。剩下的对于模型的训练以及训练会带来的可能的结果，我们只要把它们列出来就好，把它作为对于理论的一种预测就好。

## AI reading (not Ren's words)

- Establishes Board Row `PP7` (`order: 154`) in isolated worktree `.claude/worktrees/pp7-lightweight-runtime-prediction` (`antigravity/pp7-lightweight-runtime-prediction-20261204`), strictly local (`AGENTS.md` Rule 7) and strictly file-disjoint from `PP6` (`order: 153`, Paper 15) and `CGG1`–`CGG5`:
  1. **Machine-Checked Boundary Theory (`experiments/lightweight-runtime-theory/lean/`):** Standalone `Init`-only `0`-axiom Lean 4 (`v4.30.0-rc2`) package `LightweightRuntimeTheory` pushing every claim of the lightweight two-tier runtime to its exact mathematical boundary and converse wall (`TieredRouting`, `DualTaintAndDAG`, `AnytimeVilleAndRollback`, `PredictionContract`, plus `PP7 v2` additions `FineGrainedTaint` and `RLHFLineageAndReanchor`), verified with `Lean.collectAxioms == []` across all environment constants.
  2. **Standalone Zero-Float `#![no_std]` Rust + Zero-Import `wasm32` Engine (`experiments/lightweight-runtime-theory/rust/`):** `daoli-lrt` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero floats, zero external crates) and `daoli-lrt-wasm` (`wasm32-unknown-unknown`, `0` host/WASI imports, `Ops 0..6`).
  3. **Completed Non-Training Benchmarks (`experiments/lightweight-runtime-theory/bench/`):** Deterministic real-WASM evaluations on the frozen `320`-row `AgentDojo` trace archive (`experiments/agentdojo-evidence-boundary/replay-results.json`) and the `240`-scenario `M1`–`M6` non-training suite (including negative walls).
  4. **Deferred Model-Training Predictions (`papers/lightweight-runtime-net-gain-prediction/`):** Live LLM tool-calling loops and live neural RLHF / GRPO training runs remain explicitly deferred (`DEFERRED_PREDICTION_ONLY`, `NEVER_CERTIFIED_BY_FINITE_LOGS`) and are presented solely as conditional formal predictions (`P1`–`P6`) with pre-registered defeat criteria (`D1`–`D4`).
