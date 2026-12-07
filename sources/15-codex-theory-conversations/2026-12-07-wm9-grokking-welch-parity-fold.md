# 2026-12-07 — Grokking, Welch Scaling Phase Wall, Parity-3 Order Reduction & Round 2 Strengthening (`WM9`)

- **Date:** 2026-12-07 03:06–12:03 WIB (Asia/Bangkok)
- **Context:** Ren's verbatim messages in Antigravity Desktop chat in `/Users/ren/theories` (`e3e2e9e7-57de-4556-aeff-870c49bc36d6`), kept verbatim with punctuation preserved; AI context separated.
- **Role:** Verbatim source record per `AGENTS.md` Rule 5.

## Ren's verbatim words

### Turn 1

> 这个我们的其他工作有什么最新进展吗？ 
> 真开放难题：非凸全局相变（Grokking / 缩放律 / EX7_H3 Parity-3）
>
> 到底卡在哪里： 仓库现有的定理（NeuralCognitiveDynamics/PrecisionAndEoS、SuperpositionInterference 以及刚写的 NeuralLanguageBridge）全都是局部或稳态的——我们证明了“一旦字典满足稀疏相干界 
> 2
> 𝛿
> <
> 𝑆
> 𝜏
> 2δ<Sτ，就能无损凝聚出公共符号 X元”，却还没有解释非凸梯度流在什么条件下，会从高干涉的局部记忆态，突然相变跳入低相干、可组合的算法电路（Grokking 的本质）。
> 为什么 EX7_H3 败了： 在 EX7-GPU 中，2-clause 合取隐匿已被 Rank-8/16 子空间消融打穿（0.2767 → 0.0410）；但 3-clause 异或 A XOR B XOR C 在 6-epoch Rank-16 LoRA 上自己就学不动（p3_raw_gap = 0.0362 < 0.15），同时线性探针跌至随机水平（0.40625 / 0.09375）。这正撞上了高阶奇偶性在低秩梯度流里的鞍点/统计查询壁垒。
> 最小可检验切入点： 用模加法或 
> 𝑘
> k-奇偶性的 Grokking 小模型直接追踪字典相干度 
> 𝜇
> (
> 𝑡
> )
> μ(t) 与稀疏度 
> 𝑘
> (
> 𝑡
> )
> k(t)，检验泛化相变瞬间是否正好对应 
> 2
> 𝛿
> (
> 𝑡
> )
> 2δ(t) 跨过 
> 𝑆
> 𝜏
> Sτ 临界线——把“涌现相变”直接拉进我们已有的可证伪几何框架。
>
> 不是模型不够强，而是两类界：EX8 语义投毒 vs. 不可验证预言机墙
>
> EX8-GPU 的数据其实暴露出两层截然不同的现实：
> EX8_H2（可验证数值投毒，DEFEATED）是架构缺口，可补： Arm3_AirGapCut 在结构攻击上双模型 1.000，但在 Llama-3.1-8B 数值投毒上仅 0.35，且用同一个 8B LLM 做语义自审（Arm4_Hybrid）增益为 +0.0。这说明“让神经模型自己用提示词核对结构化数值”极不可靠，解法不是继续调 prompt，而是把确定性符号/数值解析器（如 daoli-wasm 契约校验）直接接入工具参数流。
> unverifiable_oracle_wall（任务本身无参照数值）是永恒信息壁： 两模型、全部 5/5 臂均得分 0.000。它不是待攻克算法，而是 agree_refutes_closed_cert 在真实 LLM 上的直接落地——缺少第二个独立见证信道时，任何系统在信息论上必盲。

### Turn 2

> 真正仍然空着、最值得下一步直接打穿的，就是你提到的 “在 Grokking 小模型上实测并形式化非凸梯度流跨过 
> 2
> 𝛿
> (
> 𝑡
> )
> <
> 𝑆
> 𝜏
> 2δ(t)<Sτ 的全局相变机制”（以及缩放律相变与高阶奇偶性突破）。
>
> 有思路和方向吗？明确吗？

### Turn 3

> 我们先把理论做完，然后理论如果需要实验的时候我们可以做个实验，但是先把我们的 Lemma 做完整，看看我们能不能在证明上把这些都完美地解决。 

### Turn 4

> /swarm 最优雅的推进打法： 可以把它做成一个高度收束的联合推进——先用预注册 CPU 实验把 1（Grokking 相干比 
> 𝜌
> wc
> /
> 𝜌
> rms
> ρ
> wc
> 	
>
> /ρ
> rms
> 	
>
>  追踪）+ 2（
> (
> 𝑑
> ,
> 𝑓
> ,
> 𝜆
> )
> (d,f,λ) 相图）+ 3（3-Parity 的 3 阶切片 vs. 中间符号降阶）先跑出真数据（看哪里 PASS、哪里打脸 DEFEATED），再把经受住反例检验的机制写进 Lean 4（避免先在 Lean 里假设一个被真实 AdamW 打脸的过紧前提）。
>
> 但是这个也很有道理，我觉得我们可以平行同步推进。 

### Turn 5

> 折叠进主仓，然后进行下一轮理论补强。理论补强的时候思考一轮，看看我们怎样才可以把缺乏的都补上，然后同时也可以看看最新的进展。 

### Turn 6

> Please look at progress. Are you all done?

### Turn 7

> 好的，请启动并完成。 

## AI context (not Ren's words)

- AI-written context note (7 December 2026):
  - Executed as a two-round parallel `/swarm` (`lean-grokking-scaling`, `lean-parity-order`, `lab-grokking-scaling`, `lab-parity-order`, `verifier`, `monitor`) culminating in `WM9` (`antigravity/wm9-grokking-welch-parity-20261207`), cleanly rebased onto `main @ d3efb36eeb` (`HC-TRAIN-132`, deduplicated against `WM6`'s `WorldModelLanguage.NonlinearDecomposition`):
    1. Round 1 confronted `0`-axiom `Init`-only Lean 4 lemmas against two SHA-256 pre-registered CPU boundary labs (`lab12_grokking_scaling` and `lab3_parity_order`), discovering that real AdamW groks exclusively via signed/RMS cancellation (`ρ_rms ≈ 0.51 < 1` while worst-case `ρ_wc ≈ 6.08 > 1`), with `t_cross_rms` leading `t_grok` by ~1,264 steps and `H4b_gen_beats_low_f_wd1_mem` honestly `DEFEATED` below `f_c`.
    2. Round 2 subtractive fold & theory strengthening adds `WorldModelLanguage.GrokkingScaling` (Welch bound, `k`-sparse capacity wall, data-fraction norm flip, hypercube RMS/Chebyshev majority recovery `O(1/√N)`, coupled ratio crossing + precursor lead-lag, joint `(d, f)` capacity–data phase cone) and `WorldModelLanguage.ParityOrderReduction` (arbitrary-degree Walsh orthogonality, 3rd-order & general iterated degree-`k` Stein slice contraction, exponential `d^(k-2)` dilution wall, CoT order-2 reduction & noise-robust mid-layer Stein-2 oversight), plus promoted pre-registered labs `experiments/grokking-scaling-phase-lab/` and `experiments/parity-order-reduction-lab/`.
  - Strictly local on this Mac per `AGENTS.md` Rule 7.
