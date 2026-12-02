# 多层级系统符号最优表达与演化内核：字基形式化规约 (`MultiLevelCodes`)

> **原则（2026-12-03）：** 本规约以**单字（`字`）**为概念基核；无精确对应汉字时，直接以**数学、逻辑与形式化符号**表达，避免以英文自然语言概念替代结构本质。每一命题严格锚定至已机检的 Lean 4 声明（`MultiLevelCodes.Core` 零公理 `[]`；`MultiLevelCodes.Dynamics` 标准公理 `[propext, Classical.choice, Quot.sound]`）。

---

## 一、原子字核与形式逻辑基元 (`字 × 数学/逻辑`)

| `字` | 形式数学/逻辑定义 | 含义与类型作用 | Lean 4 对应锚点 |
|---|---|---|---|
| `境` | $C$（上下文指标集） | 区分协作/存续成败的环境条件 | `live : C → S → Prop` |
| `态` | $S$（系统内部局部状态） | 子系统或个体所处的微观状态 | `S : Type v` |
| `存` | $\mathrm{Live} : C \to S \to \mathrm{Prop}$ | 态 $s$ 在境 $c$ 下能否延续/协作成立 | `Kernel.Modal.ContextEq live` |
| `符` | $\Sigma$（有限或可组合符号集合） | 跨个体/跨层传递的公共表达媒介 | `Sym : Type w`, `alph : List Sym` |
| `码` | $q : S \to \Sigma$ | 从局部态到符号的编码映射 | `MinimalCanonicalCode.encode`, `ExactSummary` |
| `商` | $S / {\sim_{\mathrm{ctx}}}$，其中 $s \sim_{\mathrm{ctx}} t \iff \forall c,\, \mathrm{Live}(c, s) \leftrightarrow \mathrm{Live}(c, t)$ | 仅合并「一切境下存续等效」之态的最小等价类 | `MinimalCanonicalCode`, `minimalCode_universal_factorization` |
| `盲` | $\exists s, t \in S,\; q(s) = q(t) \land \neg(s \sim_{\mathrm{ctx}} t)$ | 码过粗，把一存一亡之态压成同符（商盲） | `alphabet_too_small_forces_blindness` |
| `耗` | $\mathrm{Upkeep} : \mathbb{N} \to \mathbb{N}$（单调），$B_{\mathrm{surf}}, B_{\mathrm{dec}}$ | 习得、传递、维护符号集合所需代价 | `upkeep`, `surfaceTotalBurden`, `decoupledTotalBurden` |
| `限` | $\mathrm{cap} \in \mathbb{N}$ 或 $B \in \mathbb{R}$ | 系统能量、记忆或代际传递容许上限 | `flat_vocabulary_hits_capacity_wall` |
| `合` | $\otimes : (u, v) \mapsto u \mathbin{+\!+} v$ 且 $\mathrm{Lifts}(J, q)$ | 子系统先编码再合成 $\equiv$ 先合成再编码 | `CompEncoder`, `concatJoining`, `lifts_concatJoining` |
| `漂` | $\delta = \mathrm{driftLoss} - \mathrm{decoupledStep}$ | 多群落/跨代际局部表层漂移产生的失配损耗 | `EcologyParams.driftLoss`, `decoupledStep` |
| `频` | $\lambda = \mathrm{crossFreq}$ | 跨群落、跨方言或跨层级交互的频率 | `EcologyParams.crossFreq` |
| `脱` | $\lambda > \lambda^* = \frac{\mathrm{semInit} - \mathrm{surfInit}}{\mathrm{driftLoss} - \mathrm{decoupledStep}}$ | 符号从局部表层语音/权重解耦并直指 `商` 的相变 | `decoupling_phase_transition_iff`, `real_decoupling_critical_rate` |
| `锁` | $\forall i, j,\, X_t(i, m) = X_t(j, m) \implies \forall k,\, X_{t+k}(i, m) = X_t(i, m)$ | 演化动力学停在路径依赖的共享不动点（含冗余或过粗） | `shared_code_lockin_preserves_redundancy` |
| `偏` | $b > 0$（博弈激励偏移量） | 发送者目标相对于接收者真值目标的偏差 | `SenderIC3`, `CSPartition b N a` |
| `塌` | $b \ge 2$（离散）或 $b \ge \frac{1}{4}$（连续）$\implies \text{常值动作}$ | 利益分歧越阈导致廉价谈话分辨率坍缩为噪音/废话 | `large_bias_forces_babbling_only`, `crawford_sobel_quarter_bias_forces_babbling` |
| `探` | $\exists c \in \mathrm{Bool},\; \mathrm{auditCatches}(\mathrm{facade}(c)) = \mathrm{true}$ | 不预先声明的私有主动挑战，在崩塌前抓获伪装 | `private_probe_restores_honest_resolution` |
| `开` | $\neg \mathrm{SealingConstraint}(\mathrm{ext}) \land \mathrm{Kernel}$ | 余量充足时允许引入新可区分态而不封死演化接口 | `living_symbol_system_cannot_seal` |
| `值` | $\mathrm{Worth} : V \to \mathrm{Prop}$ | 规范性/伦理价值判断（跨防火墙 II，不由动力学推出） | `symbol_optimality_never_entails_worth` |

---

## 二、五大核心定理骨架 (`PROVED` 形式化全貌)

### 1. 最小 `商` 泛性质与通信「甜点三明治」（`Core` §1，`[]` 零公理）

- **下界与 `盲` 壁**：对任一两两 $\sim_{\mathrm{ctx}}$ 可分的witness列 `xs`，任何覆盖 `xs` 的精确码 `q` 必满足 $|\mathrm{xs}| \le |\mathrm{alph}|$（`exactProtocol_alphabet_lower_bound`）；反之 $|\mathrm{alph}| < |\mathrm{xs}| \implies \neg \mathrm{ExactSummary}(\mathrm{live}, q)$（`alphabet_too_small_forces_blindness`）。
- **泛性质（Universality I）**：任一其他精确编码 $q' : S \to \Sigma'$（具截面 $\mathrm{rep}'$），必存在**唯一**遗忘映射 $\pi : \Sigma' \to \Sigma$ 使得 $\pi \circ q' = \mathrm{mc.encode}$（`minimalCode_universal_factorization`）。任意两个最小规范码之间存在唯一保结构互逆双射（`minimalCodes_unique_up_to_iso`）。
- **三明治定理**：在单调 `耗` 与 `限` 约束下，若粗码触 `盲`、细码破 `限`、中码既精确又可行，则严格成立
  $$|\mathrm{alph}_{\text{coarse}}| < |\mathrm{alph}_{\text{mid}}| < |\mathrm{alph}_{\text{fine}}|$$
  （`communication_sweet_spot_sandwich`，具体见证 `sweetSpot_concrete_witness`：`2 < 3 < 5`）。

### 2. 多层级指数壁与 `合` 核脱困（`Core` §2 `[]` + `Dynamics` §2 `[propext, Classical.choice, Quot.sound]`）

- **扁平词表必撞 `限`**：对深度 $k$、每层 $(m+1)$ 分支的多层级上下文 `levelLive k`，任何扁平精确码须满足
  $$(m + 1)^k \le |\mathrm{alph}|$$
  （`flat_hierarchy_alphabet_exponential_lower_bound`）。对任意 $m \ge 1$ 与任意有限容量 $\mathrm{cap}$，至多到深度 $k = \mathrm{cap} + 1$ 必然撞穿容量上限（`flat_vocabulary_hits_capacity_wall`）。实数比特版：$\log_2((m+1)^k) = k \log_2(m+1)$ 必超任意实数预算 $B$（`flat_hierarchy_log_bits_vs_compositional`）。
- **`合` 核同态保真且与深度无关**：由单射原子核 `CompEncoder` 经列表拼接同态 $\mathrm{encode}(u \mathbin{+\!+} v) = \mathrm{encode}(u) \mathbin{+\!+} \mathrm{encode}(v)$ 生成的组合码，自动提升拼接（`Joining.Lifts concatJoining`），在**所有**层级深度 $k$ 上均保持 `ExactSummary`，且文法维护 `耗` 恒为 $(m + 1) + \mathrm{opUpkeep}$；只要 $(m+1) + \mathrm{opUpkeep} < (m+1)^k$ 即严格胜过所有扁平精确词表（`compositional_code_escapes_exponential_wall`，见证 `compositional_vs_flat_witness`：`4 < 16`；比特见证 `log_bits_concrete_witness`：`3 < 4`）。

### 3. 语义解耦相变（`Core` §3 `[]` + `Dynamics` §1 `[propext, Classical.choice, Quot.sound]`）

比较**表层绑定码** $B_{\mathrm{surf}} = c_{\mathrm{surf}} + \lambda \cdot d_{\mathrm{drift}}$ 与**语义解耦码** $B_{\mathrm{dec}} = c_{\mathrm{sem}} + \lambda \cdot d_{\mathrm{dec}}$：
- **精确相变线**：当 $c_{\mathrm{surf}} < c_{\mathrm{sem}}$ 且 $d_{\mathrm{dec}} < d_{\mathrm{drift}}$ 时，存在严格正临界频率
  $$\lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}} > 0$$
  使得 $B_{\mathrm{dec}} < B_{\mathrm{surf}} \iff \lambda > \lambda^*$，反之 $B_{\mathrm{surf}} < B_{\mathrm{dec}} \iff \lambda < \lambda^*$（`real_decoupling_critical_rate`；离散整除精确门槛 `decoupling_critical_threshold`）。
- **零漂/单群同化退化**：若暴烈同化或同质环境抹平差异（$d_{\mathrm{drift}} \le d_{\mathrm{dec}}$），则对**一切** $\lambda \ge 0$ 恒有 $B_{\mathrm{surf}} < B_{\mathrm{dec}}$（`zero_drift_always_favors_surface`、`real_zero_drift_always_favors_surface`）。
- **多群并存长时必 `脱`**：若群体数 $G \ge 2$ 未被同化且跨代交互 $\lambda = (G - 1)\cdot T$，则存在有限时间阈值 $E_0$，凡 $T \ge E_0$ 必严格进入解耦相（`cross_community_drift_drives_decoupling`）。

### 4. 四重演化与博弈限制：`锁`、`塌`、`探`、`开`（`Core` §4 `[]` + `Dynamics` §3）

1. **`锁`（`Becoming.SharedCodes` 接入，`[]`）**：相互听取动力学一旦全部一致即永驻不动点（`shared_code_lockin_preserves_redundancy`），故演化收束态常保留历史冗余；强行统一过粗符号若抹除外部保留项，则体系内部永无从恢复被抹除的区分（`overcoarse_imposition_loses_and_needs_outside`）。
2. **`塌`（廉价谈话分辨率坍缩）**：
   - 离散三态 `State3`（`[]` 零公理）：`偏` $b = 0$ 时真话可稳（`aligned_full_revelation_equilibrium`）；$b \ge 1$ 破坏完全揭示（`misaligned_breaks_full_revelation`）；$b \ge 2$ 迫使**一切**信号均衡坍缩为常值动作（`large_bias_forces_babbling_only`）。
   - 连续 Crawford–Sobel (1982)（`Dynamics` §3）：$N$ 区间划分满足 $a_k = k a_1 + 2 b k (k - 1)$（`crawford_sobel_closed_form`）与上界 $2 b N (N - 1) < 1$（`crawford_sobel_partition_ceiling`）；故 $b \ge \frac{1}{4}$ 时必彻底 `塌` 缩为无信息废话（`crawford_sobel_quarter_bias_forces_babbling`），而 $0 < b < \frac{1}{4}$ 时构造性存在严格降损的双区间信息均衡（`crawford_sobel_two_interval_exists`）。
3. **`探`（`Becoming.PerformativeRecognition` 接入，`[]`）**：对抗只模仿表层的通道盲伪装，不预先声明的二元私有挑战必在存量耗尽前抓获伪装，而诚实条件响应保在存续核 `Kernel` 内（`private_probe_restores_honest_resolution`）。
4. **`开`（`OpenOntology.Core` 接入，`[]`）**：任何持余量的活系统皆可构造锚定保核的非封死扩张（`living_symbol_system_cannot_seal`），故永恒不变的只能是`合`与`开`的协议元结构，而非静态封死的词表。

### 5. 防火墙 II：`码`/`脱` 最优不蕴含 `值`（`Core` §5 `[]`）

任何仅依赖系统参数 `EcologyParams` 而不随规范参数 $v \in V$ 变化的符号最优律 `optLaw`，无论满足与否，永不能推出任一伦理或族群优越性命题 `Worth v`（`symbol_optimality_never_entails_worth`、`decoupling_never_entails_community_worth`）。

---

## 三、边界声明与跨领域对应（`PROVED` vs. `Rule 2 经验对照`）

- **已机检证明（`PROVED`）**：上述 61 条定理（`Core` 50 条零公理 `[]`；`Dynamics` 11 条标准公理）在任意满足其前件的抽象系统上成立，不依赖具体生物、文字或神经网络基质。
- **经验对照（`Rule 2`：模型与现实对应需外在验证并保留反例）**：
  - *生物演化*：`态`/`符` $\leftrightarrow$ 基因型–化学信号；`合` $\leftrightarrow$ 有限碱基与少数保守发育通路（Wnt/Notch 等）的组合复用；`锁` $\leftrightarrow$ 遗传密码子冻结偶然；`塌` $\leftrightarrow$ 群体内寄生/癌细胞信号欺骗；`探` $\leftrightarrow$ 多信号免疫校验。
  - *汉字 vs. 拼音文字*：`脱` 相变 $\lambda > \lambda^*$ $\leftrightarrow$ 多方言长期共存、口语未灭绝且跨地域/跨代协同极高时，语义–语音解耦且二维`合`构的语素文字占优；反之跨语系短期通商或低漂移单语环境由低入门成本的表音字母占优（待多群落计算仿真冻结预测检验）。
  - *AI 多智能体协作协议*：单模型潜空间（`表层绑定`） vs. 跨模型/跨代际/人机长期协同（`解耦组合公共符号层`）；奖励偏移 $b \ge \frac{1}{4}$ 时的语言谄媚/空洞化（`塌`）与基于可执行私探（`探`）恢复可信通信。
- **未证明边界（`OPEN`）**：开放式新颖性中全新的 $\Sigma_0$ 原子核如何在无预设状态空间下内生涌现，仍属公开科学前沿；一切历史文字学或生物学具体因果断言仍须各自领域实证检验，不可由纯结构定理越界替代。
