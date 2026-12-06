# 外部同行评审与人类冷读入口包（`EX1-PUB` 中文索引）

[English](README.md) · **中文索引** · [15 分钟人类冷读指南](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.zh.md) · [形式内核](../../theories/becoming/KERNEL.zh.md) · [对齐基石](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [检验总账](../../TESTS.md)

> **规则七本地纪律与人类实测状态（`status: awaiting_human_run`）：**
> 本目录全部材料严格遵循 [`AGENTS.md`](../../AGENTS.md) 规则七，**仅在本机保留**（零对外发布、零 `git push`、零付费运行），且**绝不伪造或回填任何人类评分**（统一保持 `status: awaiting_human_run`）。待获准开展真实人类评审时，请先用 [`coldread_logger.py`](../../experiments/human-coldread-confrontation/coldread_logger.py) 锁定原文回答的 SHA-256 哈希，再开启评分标准。

---

## 一、三份独立同行评审冷读包（每份约 15–20 分钟）

| 评审包 | 面向读者 | 已在 `main` 核验的核心底座与回执 | 队列中待建／待算力挂钩 | 冷读状态 |
|---|---|---|---|---|
| [**Packet I — 跨尺度大统一**](PACKET-I-CROSS-SCALE-UNIFICATION.md) | 数学家、范畴论与测度论审稿人 | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json) · [`CrossScaleUnification`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/cross-scale-unification-verification.json)（`57` 定理）· [`EndogenousDiscovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/endogenous-discovery/endogenous-discovery-verification.json)（`71` 定理，L1 `0` 公理） | **`CS3` 第三支柱**（`GeometricCapacity`：`MeanWidthCapacity`、`W₁`-agree 对比 `TV`、`CAT(0)`）— `status: planned_slot3_not_yet_compiled` | `awaiting_human_run` |
| [**Packet II — 无条件与含噪浅层量子优势**](PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md) | 量子信息与电路复杂度审稿人 | [`QuantumShallowAdvantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json)（`BGK1`：`253` 定理，L1 `0` 公理）· [`QuantumAC0Advantage`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json)（`WKST1`：`88` 定理）· [`NG1` Gate B2](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md) | **`BGK2`**（`NoisyCSSMerminPeres.lean`：字面 CSS `[[d²,1,d]]` 解析亚阈值 `p₀ > 0` 超越 `8/9`）— `status: planned_slot4_not_yet_compiled` | `awaiting_human_run` |
| [**Packet III — 形式对齐壁垒、运行时护轨与诚实败局**](PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md) | AI 对齐与系统安全审稿人 | [`AlignmentFrontiers`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json)（`AF1`：`51` 定理）· [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json)（`PTO1`：`153` 定理）· [`AD4`](../../experiments/prospective-causal-oversight/RESULTS.md) · [`TC1`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md) · [`FC1`](../../experiments/live-repo-oversight-dogfood/RESULTS.md) | **`EX1-LLM`**（预注册 GPU 交钥匙实验）— `status: ready_for_gpu_run` | `awaiting_human_run` |

---

## 二、规则九 Tier-1 减法改接方案（Slot 5 交接包）

配套交付的 [`tier1_rewire_plan.py`](../../experiments/external-review-kit/tier1_rewire_plan.py) 已对两个仍被引用之零声明兼容壳（`ObservationalFidelity` ×4 包 / `8` 文件；`FiniteProbKrylov` ×3 包 / `3` 文件）完成全量静态审计，并同步扫出下游包检查器（`check_crypto_closure.py`、`check_endogenous_discovery.py` 等）中的冻结路径/白名单联动项，生成只读 JSON 方案 [`tier1_rewire_plan.json`](../../experiments/external-review-kit/results/tier1_rewire_plan.json)，供 `CC2` 在 Slots 1–4 清空后于 Slot 5 无缝执行。

---

## 三、三份评审包共守的三道非蕴含火墙（`⊭`）

1. **模型—世界边界（`验 ⊭`）：** 任何有限日志或仿真检验（`NEVER_CERTIFIED_BY_FINITE_LOGS`）只能证伪或存疑，永不证明永恒前提成立。
2. **是—应当边界（`独 ⊭`）：** 与评价参数无关的动力学定理永不自动蕴含规范伦理承诺。
3. **复杂度边界（`⊭ P ≠ NP` / `⊭ P ≠ BQP`）：** 浅层电路分离与条件不可区分界均不假定也不判定 `P ≠ NP` 或 `P ≠ BQP`。
