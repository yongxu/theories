# 超越哥本哈根诠释的量子本体基础（`BEYOND-COPENHAGEN-FOUNDATIONS` · `CFP6`）

[首页](../../../README.md) · [English](BEYOND-COPENHAGEN-FOUNDATIONS.md) · [英文学术论文（EN）](../../../papers/beyond-copenhagen-ontic-foundations/paper-en.md) · [论文说明](../../../papers/beyond-copenhagen-ontic-foundations/README.md) · [形式化内核 `KERNEL`](../KERNEL.zh.md) · [规范总图 `CANONICAL-MAP`](CANONICAL-MAP.md) · [因果流物理](CAUSAL-FLOW-PHYSICS.md) · [因果空间与投影](CAUSAL-SPACES-AND-PROJECTIONS.md) · [必然规律与信息损失](INEVITABLE-LAWS-AND-LOSS.zh.md) · [道 `THEWAY`](../../../THEWAY.md) · [测试账本 `TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md) · [工作板](../../../_process/BECOMING-WORKBOARD.md)

*2026 年 12 月 4 日（工作项 `CFP6` · 预留编号 `paper18`，锚定于 [Ren 12 月 4 日指示](../../../sources/15-codex-theory-conversations/2026-12-04-beyond-copenhagen-ontic-foundations.md)，与前期 `CFP1`–`CFP3` 及同轨兄弟工作 `MultiObserverNoGo` / `CFP4` / `paper16`、`QuantumUniqueness` / `CFP5` / `paper17` 共同构成完整的后哥本哈根三支柱图景）。*

> **核心结构论断（三支柱后哥本哈根全景 · 严格三层认知边界）：** 本仓库的量子基础研究以机器验证的条件定理与显式反模型取代了传统哥本哈根教科书中未加形式化的经典切割预设，同时在经验欠决定处严格保留诠释自由（`stage4_measurement_interpretation_firewall`）：在前期 `CFP1`–`CFP3`（退相干挤压、Reeb–Wolf 熵产生 `Σ > 0`、投影层级与测量诠释标签防火墙）以及兄弟工作 `MultiObserverNoGo`（`CFP4`：`4` 模块、审计后 `105` 定理 / `59` 定义 / `9` 类型；形式化 Bong–Brukner 局域友善性 `oneFriend_lf_chsh_le_two`、Englert 相位桥与 Frauchiger–Renner 四量子比特矛盾 `frauchiger_renner_nogo`）和 `QuantumUniqueness`（`CFP5`：`6` 模块、`221` 定理、`71/71` `HeadlineContracts`、`25/25` 篡改检验，形式化信息因果性 $\implies 2\sqrt{2}$、两副本 `LO2`、Boxworld 连续单量子比特路径禁行与 `8` 个离散单比特对称、`D=3` 布洛赫球唯一性 `five_regime_funnel_witness_holds`、`prBox_multi_pillar_obstruction`）之外，本包 [`QuantumOnticFoundations`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean)（`CFP6`）在 Lean 4 中完成四项条件本体定理的机器验证：**（1）离散原子权重下的任意夹角 PBR $\psi$-本体定理**；**（2）Peres–Mermin 魔方态无关语境性（量子恒为 `6` vs 非语境 `≤ 4`，在匹配 `within` 与 `Respects` 下以 0 公理对接 `Becoming.LinearGluing`）**；**（3）Busch 有限维 POVM Gleason 玻恩规则唯一性（无谱定理）**；**（4）两 Kraus 指针退相干半群与可见度可证伪上界（`Γ ≤ -log v_obs / t`、`CZ` 实现及 `|+⟩` 输入下 `Σ > 0`）**。同时每项定理均配有显式反模型壁垒（**防火墙 1**），并以 **防火墙 2（生生）** 严格区分动力学规律与价值承诺。

---

## 1. 超越哥本哈根的三支柱架构图（`CFP1`–`CFP6`）

```mermaid
flowchart TD
    Core["同一因果关系展开（际 / 及）· 结构纹理「理」· 在展开内部见道「见道」"]

    subgraph P1["支柱 I：退相干、视界与多观测者禁行定理"]
        CFP13["CFP1–CFP3：CausalFlowPhysics · CausalSpaceProjection · InevitableLaws<br/>CZ 挤压退相干 · Reeb–Wolf Σ > 0 · Englert V²+D² ≤ 1 · 诠释标签防火墙"]
        CFP4["同轨兄弟 CFP4（MultiObserverNoGo · paper16）<br/>Bong–Brukner 局域友善性（AOE + LocalAgency）· Frauchiger–Renner 四比特矛盾"]
    end

    subgraph P2["支柱 II：操作主义原则重构量子力学"]
        CFP5["同轨兄弟 CFP5（QuantumUniqueness · paper17）<br/>信息因果性 ⇒ 2√2 · 两副本 LO2 · Boxworld 连续路径禁行 · D=3 布洛赫球 GPT 唯一性"]
    end

    subgraph P3["支柱 III：CFP6 QuantumOnticFoundations（本包 · paper18）"]
        M1["1. PBR ψ-本体定理<br/>离散权重振幅比 t ∈ (0,1] n-副本 IVT + 2-副本<br/>壁垒：n=1 Fin 3 (Z,X) 反模型 + Fin 2 确定性见证"]
        M2["2. Peres–Mermin 魔方语境性<br/>任意量子态得分恒为 6 vs 经典 ≤ 4 · 0 公理 LinearGluing<br/>壁垒：5/6 上下文可满足（情境性分裂）"]
        M3["3. Busch POVM 玻恩规则唯一性<br/>Gram 引理 P ≤ (Tr P)·I ⇒ ∃! 密度算符 ρ<br/>壁垒：d=2 单比特 {0,1} 非玻恩正交投影赋值"]
        M4["4. 客观坍缩与退相干定量壁垒<br/>两 Kraus 半群 · Γ ≤ -log v_obs / t · |+⟩ 下 Σ > 0<br/>壁垒：仅读 Z 指针或 t=0 时完全盲视"]
    end

    FW1["防火墙 1（规则 2 · 经验对应）<br/>坍缩不可探测窗口（traceDist < ε）· 离散制备独立性与 POVM 可加性前提"]
    FW2["防火墙 2（ParamIndep · metaethical_firewall_universal）<br/>纯粹本体/退相干律省略 (Γ,r_C) 且永不蕴涵「生生」"]

    Core --> P1 & P2 & P3
    M1 & M2 & M3 & M4 -. "严格受限于" .-> FW1
    M1 & M2 & M3 & M4 -. "独立并立于" .-> FW2
```

---

## 2. 四大模块机器验证结果与诚实边界

| 模块（Lean 4） | 已证明的结构与本体定理 | 显式反模型与边界壁垒 | 经验识别前提（防火墙 1） | 诚实的开放前沿 |
|---|---|---|---|---|
| [`PBRTheorem.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/PBRTheorem.lean) | 具体两副本（`\|0⟩, \|+⟩`）反可区分排斥；一般振幅比 $t \in (0, 1]$ $n$-副本 IVT 相位存在性与 `H^{⊗ n} D_β` 无共享点 `OnticOverlapWitness`（离散原子权重 `HasSum`） | **单副本壁垒**（`single_copy_epistemic_overlap_possible`）：`Fin 3` 单副本模型复现单副本 $Z$ 与 $X$ 概率且重迭 `1/2`；`Fin 2` 确定性 `ψ`-本体见证 `deterministicOnticPBRModel_reproducesBorn` 证伪空前提质疑 | 离散原子制备权重（`HasSum`）及多副本联合检验中的**制备独立性**（`M.prodWeight`） | 连续无原子测度空间、无穷维场论及逆因果/非独立漏洞 |
| [`ContextualityMagicSquare.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ContextualityMagicSquare.lean) | 9 个 $4 \times 4$ 厄米对合泡利算符；**任意** `DensityState (Fin 4)` 魔方得分恒为 `6`；非语境 `±1` 赋值及凸组合上界 `≤ 4`；在匹配 `within` 与 `Respects` 下以 `0` 公理对接 `Becoming.Gluing` 与 `LinearGluing` | **5/6 可满足壁垒**（`peres_mermin_five_contexts_satisfiable`, `peres_mermin_operational_situational_split`）：舍弃任一线 `d` 即存在满足其余 5 条三元组乘积期望的经典赋值（`Situational` 分裂） | 跨全部 6 条对易线的非语境统一赋值与相容测量校准 | 连续变量 Kochen–Specker 定理与实验探测效率漏洞 |
| [`BornRuleUniqueness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/BornRuleUniqueness.lean) | 无需谱定理、仅用 Gram 分解 + Cauchy–Schwarz + 标量平移锥分解证明 `P ≤ (Tr P).re • 1`；有限维 `EffectProbabilityMeasure n` 存在唯一密度态 `ρ` 实现 `m(E) = Tr(ρE)`；并对接无矩阵 `OperationalSpace.Effect` | **单比特（`d = 2`）非玻恩壁垒**（`qubit_projective_nonborn_valuation_exists`）：构造 `Fin 2` 正交投影上 `{0, 1}` 确定性赋值（末位按 `-Im P_01` 破平局，满足补余可加性），没有任何 `DensityState (Fin 2)` 能给出该概率 | **完整 POVM 效应可加性**（覆盖带噪混叠效应，而非仅限锐利正交投影） | 无穷维 III 型冯·诺依曼代数及单次频次涌现机制 |
| [`ObjectiveCollapseBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations/ObjectiveCollapseBounds.lean) | 两 Kraus 指针退相干半群 `collapseChannel`；可见度 `exp(-Γ t)` 对接 `InevitableLaws.fringeVisibility`；上界 `Γ ≤ -log(vObs)/t`；`CZ` Stinespring 等价与 `∣+⟩` 下 Reeb–Wolf `Σ > 0`；外加一维加热公式 `> 0`；幺正 vs 退相干分裂并立 `stage4` 防火墙 | **指针/零时刻盲区壁垒**（`collapse_blind_on_pointer_only_or_zero_time`）：只读 `Z` 指针或 `t = 0` 对所有 `Γ ≥ 0` 完全盲视；**省参尺度防火墙**（`collapse_scale_paramIndep_firewall`）：`PureUnitaryStructureLaw` 省略 `(Γ, r_C)` | 干涉仪孤立幺正标定与经误差校验的可见度下界 $0 < v_{\rm obs} \le e^{-\Gamma t}$ | 无穷维空间 CSL/DP 引力坍缩模型与环境噪声底线 |
| [`QuantumOnticFoundations.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/QuantumOnticFoundations.lean) | 可驻留联合规律 `QuantumOnticLaw cfg`（含 `cfg.d`）总成包内四模块；**防火墙 1** 坍缩不可探测窗口（`traceDist < ε`）及 `bellReleaseTrace`；**防火墙 2**（`OperationalSpace.metaethical_firewall_universal` 与 `ParamIndep`） | 任何正精度 `ε > 0` 下均有足够小的正 `Γ` 落入 `traceDist < ε` 窗口，无法以有限次实验绝对排除非零坍缩 | 有限经验对应（规则 2）只能证伪过大 `Γ`，无法从有限前缀证明「永远无坍缩」 | 开放伦理方向「生生」坦诚并立于物理法则之外，不偷渡为定理 |

---

## 3. 与 `CGG v3.0`（`CognitiveSubstrate` · `W2`/`W3` 宿主机桥接边界）的架构解释性对照

- **解释性结构对照（与本包机械证明分离）：** `CGG2`（`CognitiveSubstrate`，已落地 `main` @ `46b92b9616`，包内 `118` 条定理；连同 `CGG1` [`158` 条] 与 `CGG3` [`55` 条] 共计 `331` 条另案溯源之 `0` 公理定理）对 `125` 条 Ring 1–3 代表定理进行了实证测试（`39` 条核心吸收、`31` 条扩展吸收共 `70` 条、`26` 条需 Mathlib 宿主机桥接、`29` 条停在 `W2` 连续实分析与 `W3` 复半正定算子谱硬墙）。
- **`CFP6` 恰好标定了同一条结构接缝：** `ContextualityMagicSquare` 的 `Becoming.LinearGluing`/`Gluing` 粘合禁行留在严格的 `0` 公理 `[]` 层；`BornRuleUniqueness` 用初等 Gram 分解 `L * Lᴴ` + Cauchy–Schwarz 证明 `psd_le_trace_smul_one`，在不调用全谱定理的前提下导出 Busch 唯一性（压缩了 `W3` 接口需求）；而 PBR 任意角 IVT 相位存在性与 `collapseChannel`（`exp`/`log` 与 `|+⟩` 下 Reeb–Wolf `Σ > 0`）则居于 `W2`/`W3` Mathlib 宿主机桥接层。`LiveCognition` 中的 `surprise_witnesses_blindness` 与 `refine_splits_blind_fiber`，正与 5/6 魔方纤维分裂及仅读 `Z` 指针盲区形成操作对偶。

---

## 4. 本地可复现检验命令（`AGENTS.md` 规则 7：仅在本地运行）

```bash
# 1. 从干净快照全量编译全部 5 个 QuantumOnticFoundations 模块，执行 Lake --no-build
#    上游轨迹与叶节点 .olean 校验、内核公理与语法前提审计、45 条 HeadlineContracts、
#    全仓冻结路径校验以及 21 项强制篡改与语义壁垒对抗测试
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py

# 2. 基于已生成校验回执快速复核文件完整性与摘要（不重跑 21 项篡改构建）
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ontic-foundations/check_quantum_ontic_foundations.py --check-only

# 3. 核验全部 45 条定理引证、源码与校验脚本实时 SHA-256、未截断 Lean 表头、
#    全部 21 项篡改结果、零失效相对链接以及与论文 paper-en.md §6.2 的逐一同步
python3 -B -O papers/beyond-copenhagen-ontic-foundations/verify_citations.py --strict-lines --gate
```
