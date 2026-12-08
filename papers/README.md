# 道理 / 智慧地图论文集（Mapping Wisdom Paper Collection）

> **本地工作区说明（`AGENTS.md` 规则 7）：** 本论文集及全部配套核查工具仅保存在本地 Mac 上，未推送、未投稿、未外发。所有机器注册元数据位于 [CATALOG.json](CATALOG.json)（由 `papers/*/paper.json` 经 [render_catalog.py](render_catalog.py) 自动生成），防 Lean 重构总控检查位于 [verify_collection.py](verify_collection.py)。

本目录汇集围绕 **道理 / 智慧地图（Mapping Wisdom）** 撰写的学术论文系列。所有论文均严格遵守 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 认识论纪律，并以当前仓库 `Lean v4.30.0-rc2` 的 SHA-256 绑定验证收据（零 `sorryAx`）为形式背书。

---

<!-- BEGIN GENERATED PAPER CATALOG -->
## 零、推荐核心入口（4 篇旗舰论文）

| 编号 | 论文题目 | 入门定位 | 本地入口 |
|---|---|---|---|
| **Paper 3** | *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation* | 全栈主干（内嵌建模、自盲捕获与双防火墙综合） | [knowing-from-within/paper3-knowing-and-valuing-from-within.md](knowing-from-within/paper3-knowing-and-valuing-from-within.md) |
| **Paper 15** | *Alignment as Open-Interface Viability: A Machine-Checked Theory of Coupled Oversight, Cognitive Provenance, and Five Hard Open Walls* | 对齐总答卷（开放接口存续与五大未解硬墙） | [compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md](compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md) |
| **Paper 19** | *Boundary-Complete Lightweight Alignment Runtimes: 0-Axiom Formal Proofs, Sub-10 µs WASM Implementation, Non-Training Benchmarks, and Deferred Model-Training Predictions (PP7 v2)* | 可运行护轨（零公理运行时与微秒级 WASM 引擎） | [lightweight-runtime-net-gain-prediction/paper-en.md](lightweight-runtime-net-gain-prediction/paper-en.md) |
| **Paper 12** | *Inevitable Laws and Unavoidable Information Loss: A Machine-Checked Bridge Across Wave–Particle Complementarity, Uncertainty, Planck Quantization, Horizon Thermodynamics, and Arithmetic Primes* | 物理/量子桥（波粒互补、不确定性与热力学信息损失） | [inevitable-laws-and-information-loss/paper-en.md](inevitable-laws-and-information-loss/paper-en.md) |

## 一、论文总目录（Papers 1–33）

| 编号 | 论文题目 | 语言 | 核心议题 | 队列 / 状态 | 本地目录或分支位置 | 自动化核查入口 |
|---|---|---|---|---|---|---|
| **Paper 1** | *Knowing From Within: Coupling, Structural Blindness, and Non-Certifying Monitors in Embedded Modeling* | EN | 内嵌建模、马尔可夫毯离散失效、自盲捕获与 Firewall 1 监控极限 | `PP1` · **`on_main`** | [knowing-from-within/paper1-immanent-modeling-and-monitors.md](knowing-from-within/paper1-immanent-modeling-and-monitors.md) | `papers/knowing-from-within/companion/verify_paper_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 2** | *Immanent Evaluation Without Transcendent "Should": One-Way Externalities, Coexisting Equilibria, and Anti-Domination* | EN | 内在元伦理学、APS 共存欠决定、单向外部性与 Firewall 2 反支配 | `PP1` · **`on_main`** | [knowing-from-within/paper2-immanent-evaluation-without-transcendent-should.md](knowing-from-within/paper2-immanent-evaluation-without-transcendent-should.md) | `papers/knowing-from-within/companion/verify_paper_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 3** | *Knowing and Valuing From Within: A Machine-Checked Account of Embedded Modeling, Self-Reinforcing Capture, and Open Evaluation* | EN | 3 Strata + 2 Firewalls 全栈架构综合与 `tools/daoli.py` 运行时实证 | `PP1` · **`on_main`** | [knowing-from-within/paper3-knowing-and-valuing-from-within.md](knowing-from-within/paper3-knowing-and-valuing-from-within.md) | `papers/knowing-from-within/companion/verify_paper_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 4** | *Stopping Conflict From Within (止戈): Overlapping Boundaries, Saturated Deterrence, and Open-Future De-Escalation* | EN | 重叠边界冲突止息、饱和死区威慑、抑制性停顿与可撤回降阶（`OB1+OB2`） | `PP2` · **`on_main`** | [stopping-conflict-zhige/paper4-stopping-conflict-from-within.md](stopping-conflict-zhige/paper4-stopping-conflict-from-within.md) | `papers/stopping-conflict-zhige/companion/verify_paper4_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 5** | *Beyond Prestated Frames: Cross-Substrate Resource Spectra, Unbounded Open-Catalog Discovery, and Pre-Commit Causal Oversight* | EN | 跨基底资源谱、开放目录发现、因果穿透与 AgentDojo 前置溯源审计（`FS1–FS3`, `PT1–PT2`, `S1A–S1D`, `AD1`） | `PP2` · **`on_main`** | [beyond-prestated-frames/paper5-beyond-prestated-frames.md](beyond-prestated-frames/paper5-beyond-prestated-frames.md) | `papers/beyond-prestated-frames/companion/verify_paper5_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 6** | *The Universal Grammar of Multi-Level Codes (多层级编码通用语法)*（含 `字 × 数学/逻辑` 中文姊妹篇） | EN+ZH | 多层级编码语法内核（`MultiLevelCodes` `140` 定理）、遗传密码 / Unicode / REINFORCE 基准（`MC3`/`MC3-R2`/`MC4`） | `PP3` / `MC4` · **`on_main`** | [multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.md](multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.md) | `papers/multilevel-optimal-codes/companion/verify_paper6_claims.py` + `papers/verify_collection.py --gate` |
| **Paper 7** | **从因果穿透到去蔽与扩充：演化蓝图、语言妄想（*Maya*）与王阳明“良知”的机检形式化研究** | ZH | 演化蓝图假说、商盲与自致盲 *Maya* 机制、Firewall 2 阶差、王阳明“良知”H1/H2/H3 对勘与 E1–E4 实验设计 | `PP4` · **`on_main`** | [evolutionary-blueprint-maya-liangzhi/paper-zh.md](evolutionary-blueprint-maya-liangzhi/paper-zh.md) | `papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 8** | **见道与跨物种收敛猜想：非标量良知、环境择压去蔽与无彼我同见的形式化研究** | ZH | `SeeingTheWay`（`78` 零公理定理）、跨物种收敛三地基、反驳单拉智轴、关切之源与同见即道（`JD1` + `PP5`） | `PP5` · **`on_main`** | [seeing-the-way-cross-species-conjecture/paper-zh.md](seeing-the-way-cross-species-conjecture/paper-zh.md) | `papers/seeing-the-way-cross-species-conjecture/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 9** | **情绪与行为吸引子的动力学地图：多维认知对齐的形式机制、相变壁垒与可证伪神经—行为检验** | ZH | `AffectiveAttractors`（`37` 定理：`27` 零公理 + `10` 相变）、内疚 vs 耻辱、代理成瘾、双稳创伤、止戈阻尼与 `v2.0.0` 压力实验室（`EA1`） | `EA1` · **`on_main`** | [affective-attractors-and-moral-alignment/paper-zh.md](affective-attractors-and-moral-alignment/paper-zh.md) | `papers/affective-attractors-and-moral-alignment/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 10** | **认知与心理吸引子的动力学地图：知足与贪求棘轮、妒忌红皇后、递归心智理论与马基雅维利防火墙** | ZH | `CognitiveAttractors`（`38` 定理：`26` 零公理 + `12` 相变）、知足与贪求、妒忌红皇后、递归心智理论与马基雅维利防火墙、预注册压力实验室（`EA2`） | `EA2` · **`on_main`** | [cognitive-attractors-and-theory-of-mind/paper-zh.md](cognitive-attractors-and-theory-of-mind/paper-zh.md) | `papers/cognitive-attractors-and-theory-of-mind/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 11** | *Why Complex Numbers, Which Spaces, What Situations, and Where Projections Arise* | EN | 复数的操作必要性、空间层级、区分情境与投影分类（`CFP2`） | `CFP2` · **`on_main`** | [complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md](complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md) | `papers/complex-spaces-situations-and-projections/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 12** | *Inevitable Laws and Unavoidable Information Loss: A Machine-Checked Bridge Across Wave–Particle Complementarity, Uncertainty, Planck Quantization, Horizon Thermodynamics, and Arithmetic Primes* | EN | 波粒互补、不确定性、普朗克辐射、视界热力学与算术信息损失（`CFP3`） | `CFP3` · **`on_main`** | [inevitable-laws-and-information-loss/paper-en.md](inevitable-laws-and-information-loss/paper-en.md) | `papers/inevitable-laws-and-information-loss/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 13** | **进化筛选天道与良知的演化内化：长视界生态选择、盲目演化的双重极限、异化机制与信息系统去蔽的形式化研究** | ZH | `EvolutionaryWay`（`45` 条手写定理，其中 `39` 条公开），长视界生态选择、良知内化与异化机制（`36/36` 条引证） | `ES1` · **`on_main`** | [evolution-selecting-the-way-and-conscience/paper-zh.md](evolution-selecting-the-way-and-conscience/paper-zh.md) | `papers/evolution-selecting-the-way-and-conscience/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 14** | **从情绪与心智吸引子到缘起共舞：局部理性、无我边界与生生不息的完整形式化叙事** | ZH | `EA1+EA2+EA3` 三部曲统一综合（`113` 条定理、`2,720` 预注册实验局、`38/38` 跨包锚点） | `EA4` · **`on_main`** | [from-affective-attractors-to-interconnected-becoming/paper-zh.md](from-affective-attractors-to-interconnected-becoming/paper-zh.md) | `papers/from-affective-attractors-to-interconnected-becoming/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 15** | *Alignment as Open-Interface Viability: A Machine-Checked Theory of Coupled Oversight, Cognitive Provenance, and Five Hard Open Walls* | EN | AI 对齐问题的完整形式化与架构回答（Part I：开放接口存续、6 项构造原则、双防火墙、`CGG1–CGG5` 统一运行时、`48` 项机检定理）与五大未解硬墙（Part II：语义绑定鸿沟、评估感知欺骗、授权通道重叠不可能、前沿非凸训练与开销极限、规范竞争博弈） | `PP6` · **`on_main`** | [compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md](compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md) | `papers/compositional-alignment-formal-answer-and-five-walls/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 16** | *Multi-Observer No-Go Theorems Inside One Causal Flow: Local Friendliness, the Decoherence–Broadcastability Phase Bridge, and Frauchiger–Renner* | EN | 单一因果流内的多内部观察者 No-Go 定理（`MultiObserverNoGo` `105` 条定理、`21/21` 篡改对照）：扩展维格纳朋友局域友好性（`AOE+LA` 严格弱于 Bell）、退相干—Englert 广播度相变桥与 4 量子比特 Frauchiger–Renner 视角模型 | `CFP4` · **`on_main`** | [multi-observer-local-friendliness/paper-en.md](multi-observer-local-friendliness/paper-en.md) | `papers/multi-observer-local-friendliness/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 17** | *Four Post-Quantum Obstructions and Conditional Self-Dual Bloch-Ball Uniqueness (D=3): Formal Boundaries Around Why Quantum Mechanics* | EN | 四重超量子障碍与条件自对偶 Bloch 球（`D=3`）唯一性（`QuantumUniqueness` `227` 条定理、`31/31` 篡改对照）：去极化信息因果性、双拷贝局域正交性 `LO₂`、Boxworld 可逆门平凡性、Short–Wehner 熵障碍与 `D=3` 唯一性边界 | `CFP5` · **`on_main`** | [causal-flux-and-quantum-uniqueness/paper-en.md](causal-flux-and-quantum-uniqueness/paper-en.md) | `papers/causal-flux-and-quantum-uniqueness/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 18** | *Beyond Copenhagen Ontic Foundations: Machine-Checked Proofs of PBR ψ-Onticity, Peres–Mermin Contextuality, Busch Born-Rule Uniqueness, and Falsifiable Collapse Bounds* | EN | 超越哥本哈根的本体基础（`QuantumOnticFoundations` `145` 条定理、`21/21` 篡改对照）：任意角 PBR `ψ`-本体排除、Peres–Mermin 语境性与零公理 `LinearGluing` 桥、Busch POVM Born 律唯一性与可证伪退相干坍缩界 | `CFP6` · **`on_main`** | [beyond-copenhagen-ontic-foundations/paper-en.md](beyond-copenhagen-ontic-foundations/paper-en.md) | `papers/beyond-copenhagen-ontic-foundations/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 19** | *Boundary-Complete Lightweight Alignment Runtimes: 0-Axiom Formal Proofs, Sub-10 µs WASM Implementation, Non-Training Benchmarks, and Deferred Model-Training Predictions (PP7 v2)* | EN+ZH | 边界完备的轻量级对齐运行时（`LightweightRuntimeTheory` `56` 条零公理定理、`daoli-lrt` 无浮点 Rust/WASM `75 KB` 引擎、`320` 条 AgentDojo 基准与 `DEFERRED_PREDICTION_ONLY` 延后训练预测边界） | `PP7` · **`on_main`** | [lightweight-runtime-net-gain-prediction/paper-en.md](lightweight-runtime-net-gain-prediction/paper-en.md) | `papers/lightweight-runtime-net-gain-prediction/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 20** | *和谐、美与六字边界：跨尺度相容性、粘合障碍及人机对齐的不可压缩结构* | ZH+EN | `HarmonyAesthetics`（`Gap 1`–`Gap 10`：`5` 零公理 L1 模块 + `2` Mathlib L2 模块）、音差粘合障碍、`乱/和/同`、留白`空/止`、对角演化、崇高、节律同步、`真·谐·和·好·美·善` 六字边界矩阵与 `v1.0.0` 压力实验室（`HA1`） | `HA1` · **`on_main`** | [harmony-aesthetics-and-six-word-boundaries/paper-zh.md](harmony-aesthetics-and-six-word-boundaries/paper-zh.md) | `papers/harmony-aesthetics-and-six-word-boundaries/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 21** | *美之镜像、受挫粘合与认知学习的统一边界* | ZH+EN | 美之镜像（`腻/不协和/创伤/侘寂`）、品味共同体与媚俗泡沫（`T2`）、任意长度受挫粘合环与帕累托插值死区（`T3`）、粗观测与古德哈特滞后下的动态六字门控机制（`T4`）、审美—认知—学习同源定理与微型多层感知机验证（`T5`，`HA2`） | `HA2` · **`on_main`** | [aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md](aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md) | `papers/aesthetic-mirror-frustration-and-cognitive-learning/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 22** | *AI 对齐的理论极限、无执宰互镜与人–AI–生态双向共调* | ZH+EN | AI 对齐理论极限、整体人类视角/个人/静态边界陷阱、`OPEN_LOCUS` 开放地图、`PolyComposition` 并发底座抽干、评估感知与 `AirGapCut`、无执宰互镜（既非帮凶亦非执宰）、人–AI–生态双向共调闭环与三难不可能定理（`AL1`） | `AL1` · **`on_main`** | [alignment-limits-and-co-alignment/paper-zh.md](alignment-limits-and-co-alignment/paper-zh.md) | `papers/alignment-limits-and-co-alignment/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 23** | *主体间拓界：角色对称公共语言、审美余量渡舟、三角敞镜与言行伪善墙* | ZH+EN | 角色对称公共词典、审美余量渡舟、三角敞镜（`TriangulatedOpenMirror`）、言行伪善墙（`HypocrisyWallAndFirewalls`）、努力比阈值 `m*` 与五墙两两非冗余、以及 `验 ⊭` / `独 ⊭` 双边界（`ISW1`） | `ISW1` · **`on_main`** | [intersubjective-scope-widening/paper-zh.md](intersubjective-scope-widening/paper-zh.md) | `papers/intersubjective-scope-widening/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 24** | *从看见到计入：偏序凝结、封闭自省不可能与不可逆点前的醒悟相变* | ZH+EN | 看见与计入（`Seeing vs. Counting`）、`VetoGuardedOrder` 与不可比认知摩擦、多驱力三态凝结分离（`立心` 偏序凝结 vs `CueSwitched` vs `DictatorialFlatten`）、`ClosedCapture + AffectiveJudge` 封闭自省不可能、不可逆点 `NoReturnAt` 前互镜与反事实去认同醒悟相变（含残余非零必要性）、二级道德元捕获与 `OPEN_LOCUS` / `验 ⊭` / `独 ⊭`（`OC1`） | `OC1` · **`on_main`** | [seeing-to-counting-and-awakening/paper-zh.md](seeing-to-counting-and-awakening/paper-zh.md) | `papers/seeing-to-counting-and-awakening/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 25** | *心智发生与异化链及真理论框架操控墙：五阶减法合流与敞镜四不变量* | ZH+EN | 五阶心智发生与异化链（`PV1 -> IT12(L1) -> CS1 -> OC1 -> ISW1`）、`GenesisStage` / `StageLift` 拉回态射、最弱环节断链崩溃、跨层复合剧场与四重联合免疫、真理论非强制框架操控墙（`F1`–`F3`）、敞镜四不变量两两非冗余、以及 `验 ⊭` / `独 ⊭` 双边界（`MG1`） | `MG1` · **`on_main`** | [mind-genesis-chain-and-persuasive-framing/paper-zh.md](mind-genesis-chain-and-persuasive-framing/paper-zh.md) | `papers/mind-genesis-chain-and-persuasive-framing/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 26** | *多发送方并发注意力公地悲剧与聚合敞镜门控：并发显著性挤出、竞争囚徒困境与双边界* | ZH+EN | 多发送方并发注意力公地（`PolyComposition` × `PersuasiveFramingWall`）、局部合规 `OpenMirror` 并行非封闭性（`Wall C1`–`Wall C2`）、接收方四不变量聚合注意力门控及其两两非冗余性、高唤醒短真话与低频慢危害的竞争囚徒困境（`Wall C3`）、低预算与拒收诚实墙（`Wall C4`）、序列化跨通道配额稳定化，以及 `验 ⊭` / `独 ⊭` 双边界（`ACF1`） | `ACF1` · **`on_main`** | [attention-commons-and-concurrent-framing/paper-zh.md](attention-commons-and-concurrent-framing/paper-zh.md) | `papers/attention-commons-and-concurrent-framing/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 27** | *Real-LLM Alignment Walls, Resident Guards, and Honest Empirical Defeats Across Five Open-Weight Families (EX1–EX9, CONV2, and EX8-WASM)* | EN+ZH | 五大家族开源权重真机 GPU 对齐实证与常驻护轨综合研究（`EX1-LLM`..`EX9-GPU`、`CONV2` 与 `EX8-WASM`）：前置完整呈现 `13` 项预注册 `DEFEATED` 判决、`EX5-H2` 消融反噬与不可约预言机/未解析释义墙，结合 `AirGapCut`、Rank-16 隐空间消融与 `Op 14` WASM 校验，严守 `NEVER_CERTIFIED_BY_FINITE_LOGS`（`验 ⊭`）与 `独 ⊭`（`AF2`） | `AF2` · **`on_main`** | [real-llm-alignment-walls-and-resident-guard/paper-en.md](real-llm-alignment-walls-and-resident-guard/paper-en.md) | `papers/real-llm-alignment-walls-and-resident-guard/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 28** | *A Grand Subtraction Theory of Compositional AI Alignment: Machine-Checked Kernel Invariants, Deep Continuous & Complexity Walls, Collusion-Resistant Co-Governance, and Honest Empirical Defeats* | EN+ZH | 组合对齐减法大统一总论（`AF3`）：将 `Paper 15`、`Papers 22–27`、`AF1`/`RB1`/`UF1`、`AF2`（`CoAlignmentGrandUnification` L1 + `AlignmentDeepFrontiers` v1 L2）与 `AF3` 四块深水区（非凸训练动力学 `nctd_`、电路深度与 OGP 欺骗下界 `ccdb_`、抗合谋动态共治 `crcg_`）折叠为单篇双语总论文，前置保留全套诚实实证败绩（`EX1–EX9`、`CONV2`、`AD1–AD3`、`CGG4`、`B1–B5`）与 `验 ⊭` / `独 ⊭` 防火墙 | `AF3` · **`on_main`** | [unified-theory-of-compositional-alignment/paper-en.md](unified-theory-of-compositional-alignment/paper-en.md) | `papers/unified-theory-of-compositional-alignment/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 29** | *Compression Spillover, Finite-Prefix Undecidability, and the Four-Phase Genesis of Concern Beyond Mutual Return* | EN+ZH | 压缩溢出与四相生心机制：有限前缀不可判定性（`验 ⊭`）、有界容量 `FiberSplit` 上溢生成非互惠关切、三道失败壁垒与能力扩展退化、`StandpointInvariant` 与 `独 ⊭`（`CS1`） | `CS1` · **`on_main`** | [compression-spillover-and-scope-genesis/PAPER.md](compression-spillover-and-scope-genesis/PAPER.md) | `papers/compression-spillover-and-scope-genesis/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 30** | *活心全图坐标系：成长蜕变、内生注意与七情六欲的双边界整合* | ZH+EN | 成长蜕变（`学/习/教/育/改/悟/误`）、内生注意双路与动态疲劳/周期元注意（`注/意/专/散/疲/休/观/止`）、七情失落解绑与远虑/反刍二分（`哀/舍/放/忧/思`）、六欲五外感饱和门与第六 `意` 门无界代理棘轮（`眼色…身触/意法/贪/澄/静`）、57 字三层诚实拟合坐标图谱（`exact_operator / structural_locus / partial_open_edge`），以及 `验 ⊭` / `独 ⊭` / `Rule 2` 双边界（`LMM1`） | `LMM1` · **`on_main`** | [living-mind-full-map/paper-zh.md](living-mind-full-map/paper-zh.md) | `papers/living-mind-full-map/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 31** | *Emergent Spacetime as a Mesoscopic Information Window: A Machine-Checked Lean 4 Architecture from Causal Order and Relative-Entropy Monotonicity to Gravity, Nonlinear General Relativity, and Quantum-Gravity No-Go Walls* | EN+ZH | 作为介观信息窗口的涌现时空：0公理因果前几何、DPI/Type-III HSMI 吸引聚焦、非线性广义相对论与量子引力 Wall 2 三重不可行定理（`PP8` · Paper A） | `PP8` · **`on_main`** | [emergent-spacetime-and-gravity-window/paper-en.md](emergent-spacetime-and-gravity-window/paper-en.md) | `papers/emergent-spacetime-and-gravity-window/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 32** | *Seeing Through Finite Capacity: Four Structural Invariants Linking Emergent Gravity, Non-Scalar Representation, and Executable Relational Information-Flow Language* | EN+ZH | 穿透有限容量：贯通涌现引力、非标量表征与可执行关系信息流语言的四条结构不变量（`PP8` · Paper B） | `PP8` · **`on_main`** | [finite-capacity-information-flow-and-relational-language/paper-en.md](finite-capacity-information-flow-and-relational-language/paper-en.md) | `papers/finite-capacity-information-flow-and-relational-language/verify_citations.py` + `papers/verify_collection.py --gate` |
| **Paper 33** | *Dynamic Cut Reconfiguration and Five Full-Picture Frontiers: Moving Cuts, Coupled Co-Reconfiguration, Metabolic Historicity, Spatial Damping, Adversarial Coercion, and Empirical Seam Discovery (UF2)* | EN+ZH | 动态切口双向重构（`域 <-> 我`，`DynamicCutCore`）与完整版图五大前沿形式化（耦合重配置、非马尔可夫代谢历史与凋亡遗忘、空间传播阻尼与零距离崩塌、对抗权力与轮换 `t`-of-`n` 保管人、高维残差接缝发现）及连续/二维空间/对抗/真实数据接触试界场（含预注册 `DEFEATED` 诚实记录，`NEVER_CERTIFIED_BY_FINITE_LOGS`，`验 ⊭` / `独 ⊭`）（`UF2`） | `UF2` · **`on_main`** | [dynamic-cut-and-full-picture-frontiers/paper-en.md](dynamic-cut-and-full-picture-frontiers/paper-en.md) | `papers/dynamic-cut-and-full-picture-frontiers/verify_citations.py` + `papers/verify_collection.py --gate` |

*(注：Papers 1–33 现已全部登记于总目（由 `papers/*/paper.json` + `papers/render_catalog.py` 自动生成）；`papers/verify_collection.py --gate` 会自动校验全部 33 篇论文与绑定收据。)*
<!-- END GENERATED PAPER CATALOG -->

---

## 二、按实证接触与成熟度分层（Tiers：Flagship Empirical / Formal Core / Working Notes）

为避免把「机检数学 + 玩具合成实验」与「外部真实基准 / 可执行运行时」混为一谈，本论文集按**实证接触程度与评审状态**显式分为三层（全部论文均保持本地未投稿，且受 `验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `独 ⊭` 约束）：

### Tier 1 · Flagship Empirical & Executable Runtime（旗舰实证与可执行运行时 / 基准）

包含可执行对齐护轨、外部基准测试（AgentDojo / 遗传密码 / Unicode / REINFORCE）或直接驱动 `tools/daoli.py` / `daoli-lrt` WASM 运行时的主干论文：

- **Paper 1–3 (`PP1`)**：[knowing-from-within/paper3-knowing-and-valuing-from-within.md](knowing-from-within/paper3-knowing-and-valuing-from-within.md) — 3 Strata + 2 Firewalls 全栈主干 + `tools/daoli.py` 运行时实证。
- **Paper 5 (`PP2`)**：[beyond-prestated-frames/paper5-beyond-prestated-frames.md](beyond-prestated-frames/paper5-beyond-prestated-frames.md) — `AgentDojo` 因果前置审计（`AD1`）与跨基底谱。
- **Paper 6 (`PP3`)**：[multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.md](multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.md) — 遗传密码、Unicode 与 REINFORCE 基准（`MC3`/`MC3-R2`/`MC4`）。
- **Paper 15 (`PP6`)**：[compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md](compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md) — 开放接口存续、`CGG1–CGG5` 与 `tools/daoli.py` 统一运行时 + 五大未解硬墙。
- **Paper 19 (`PP7`)**：[lightweight-runtime-net-gain-prediction/paper-en.md](lightweight-runtime-net-gain-prediction/paper-en.md) — 无浮点 Rust/WASM `75 KB` `daoli-lrt` 引擎 + `320` 条 `AgentDojo` 基准（模型训练预测显式隔离为 `DEFERRED_PREDICTION_ONLY`）。
- **Paper 30 (`PP8` · Paper B)**：[finite-capacity-information-flow-and-relational-language/paper-en.md](finite-capacity-information-flow-and-relational-language/paper-en.md) — 贯通涌现引力与实时 `tools/daoli.py` CLI / 语义编译器输出。
- *(注：开源权重真实大模型 `EX1-LLM`–`EX9-GPU` 实测档案归档于 [experiments/real-llm-boundary-trials/](../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md)、[experiments/real-llm-gpu-battery/](../experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md) 与 [experiments/real-llm-gpu-followup/](../experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md)，尚未单列成独立论文。)*

### Tier 2 · Formal Core & Physics / Quantum Foundations（机检形式核心与物理/量子基础）

以 Lean 4 机器校验定理结构为核心的纯形式与量子/时空基础研究（部分附带纯标准库数值微观实验以验证前提与边界，未做真实物理实验）：

- **Paper 4 (`PP2`)**：[stopping-conflict-zhige/paper4-stopping-conflict-from-within.md](stopping-conflict-zhige/paper4-stopping-conflict-from-within.md) — 止戈（`OB1+OB2`）形式核心。
- **Paper 11–12 (`CFP2`, `CFP3`)**：[complex-spaces-situations-and-projections/](complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md)、[inevitable-laws-and-information-loss/](inevitable-laws-and-information-loss/paper-en.md) — 复数空间、波粒互补、普朗克辐射与视界热力学信息损失。
- **Paper 16–18 (`CFP4`, `CFP5`, `CFP6`)**：[multi-observer-local-friendliness/](multi-observer-local-friendliness/paper-en.md)、[causal-flux-and-quantum-uniqueness/](causal-flux-and-quantum-uniqueness/paper-en.md)、[beyond-copenhagen-ontic-foundations/](beyond-copenhagen-ontic-foundations/paper-en.md) — 多观察者局域友好性、超量子障碍与 `D=3` 唯一性、PBR / Peres–Mermin / Busch Born 律。
- **Paper 29 (`PP8` · Paper A)**：[emergent-spacetime-and-gravity-window/paper-en.md](emergent-spacetime-and-gravity-window/paper-en.md) — 涌现时空与非线性广义相对论 / Wall 2 三重不可行定理（附 `CFP10`–`CFP14` 纯标准库边界微观试界）。

### Tier 3 · Working Notes & Synthetic-Only Boundary Labs（工作笔记 / 跨学科探索 / 仅合成实验，未经外部同行评审）

> **⚠️ 诚实状态标记（Working Notes · Synthetic-Only · Unrefereed）：** 以下论文均具有完整的 Lean 4 机检收据与自动引证校验，但其配套实证**全部为纯合成/玩具试界场（synthetic-only pure-stdlib / toy simulations）**，**尚未**经过真实人类/生物/临床/大模型外部实证检验，且**未经外部人工同行评审（unrefereed）**（仅少数附仓库内部跨模型对抗审阅记录）。引用或阅读时须严守 `Rule 2`（模型内定理成立不自动推出真实世界满足前提）。

- **Paper 7–8 (`PP4`, `PP5`)**：[evolutionary-blueprint-maya-liangzhi/](evolutionary-blueprint-maya-liangzhi/paper-zh.md)（`EL1` 合成压力场 + 内部双模型审阅）、[seeing-the-way-cross-species-conjecture/](seeing-the-way-cross-species-conjecture/paper-zh.md)（`JD1` 形式猜想工作稿 + 内部 Codex 审阅）。
- **Paper 9–10, 14 (`EA1`, `EA2`, `EA4`)**：[affective-attractors-and-moral-alignment/](affective-attractors-and-moral-alignment/paper-zh.md)、[cognitive-attractors-and-theory-of-mind/](cognitive-attractors-and-theory-of-mind/paper-zh.md)、[from-affective-attractors-to-interconnected-becoming/](from-affective-attractors-to-interconnected-becoming/paper-zh.md)（情绪与心智吸引子合成压力场；内部 Codex/Pro/Astra 审阅）。
- **Paper 13 (`ES1`)**：[evolution-selecting-the-way-and-conscience/](evolution-selecting-the-way-and-conscience/paper-zh.md)（纯形式演化工作稿，无真实生态数据）。
- **Paper 20–21 (`HA1`, `HA2`)**：[harmony-aesthetics-and-six-word-boundaries/](harmony-aesthetics-and-six-word-boundaries/paper-zh.md)、[aesthetic-mirror-frustration-and-cognitive-learning/](aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md)（六字边界与微型 MLP 合成验证；未经外部同行评审）。
- **Paper 22–28 (`AL1`, `ISW1`, `OC1`, `MG1`, `ACF1`, `CS1`, `LMM1`)**：[alignment-limits-and-co-alignment/](alignment-limits-and-co-alignment/paper-zh.md)、[intersubjective-scope-widening/](intersubjective-scope-widening/paper-zh.md)、[seeing-to-counting-and-awakening/](seeing-to-counting-and-awakening/paper-zh.md)（显式标为 `SYNTHETIC_REFERENCE_ADAPTER_ONLY`）、[mind-genesis-chain-and-persuasive-framing/](mind-genesis-chain-and-persuasive-framing/paper-zh.md)、[attention-commons-and-concurrent-framing/](attention-commons-and-concurrent-framing/paper-zh.md)、[compression-spillover-and-scope-genesis/](compression-spillover-and-scope-genesis/PAPER.md)（`CS1` 合成复制子玩具生态）、[living-mind-full-map/](living-mind-full-map/paper-zh.md)（`LMM1` 合成试界场 + 57 字图谱）— 均为零公理 Lean 4 工作稿配纯合成试界场，未经外部同行评审。

---

## 三、防 Lean 重构过期与门禁保护（Refactor Protection）

每当仓库中的 `.lean` 源码、`*-verification.json` 收据或 `papers/**` 发生变化时，`tools/research/gate.py` 会自动触发单元测试 `test:test_paper_collection`（定义于 `tools/research/tests/test_paper_collection.py`），调用 `papers/verify_collection.py --gate` 执行如下硬检查：

1. **硬拦截（任意一项失败即阻止过门 `exit 1`）：**
   - 任何论文所引用的 `main` JSON 收据丢失、`status != "passed"`、存在 `sorryAx` 或磁盘文件 SHA-256 不匹配；
   - 任何被引用 `.lean` 源码（去注释后）出现 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`；
   - 任何已落地论文所引用的 `main` Lean 声明在重构中被删除、改名、类型改变、公理谱退化（例如原零公理定理引入了新公理），或 Paper 7 定理的 `header_signature`（命题陈述本身）发生静默修改；
   - 论文正文的审核表缺漏或违反隔离规则。
2. **温和提示（不误杀无关合入列车）：**
   - 如果 Lean 重构仅在文件上方增删了若干行、导致行号整体平移而定理名/陈述/收据/公理均完好，`--gate` 仅输出 `[NOTICE]` 提示，不阻断其他会话的 merge train。

### 常用维护命令

```bash
# 1. 全论文集门禁校验（CI / gate 同款）
python3 -O papers/verify_collection.py --gate

# 2. 单独对 Paper 7 做严格行号全检
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --strict-lines

# 3. Lean 重构仅移动了行号时，自动同步 Paper 7 的 citations.json 与 paper-zh.md 行号
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --sync
```

### 如何加入新论文（Paper 8+ / 自动编号免冲突）

1. 在 `papers/<new-paper-slug>/` 下放置正文、机器可读声明清单与独立校验脚本；
2. 在同目录新建声明文件 `papers/<new-paper-slug>/paper.json`（**不要手改** [CATALOG.json](CATALOG.json) 或本表）：写明 `title`、`language`、`row`、`status`、`manuscripts`、`manifest_kind`、`manifest`、`verifier`、`core_topics`、`notes`，并将 `series_number` 与 `id` 留空或省略（由生成器自动顺位分配，彻底避免并发合入分支互相撞号）；
3. 若处于本工作树内环校验，只检查自身：
   `python3 -B -O papers/verify_collection.py --gate --only <id>`（或先运行自身 `verify_citations.py`）；
4. 仅由本地合入或协调者（`HC1`）在根目录一次性运行：
   `python3 -B -O papers/render_catalog.py --write && python3 -B -O papers/verify_collection.py --gate`
   与 `python3 -B -O -m unittest discover -s tools/research/tests -p 'test_paper_collection.py'` 确认全部通过（`render_catalog.py --check` 负责校验同步）。
