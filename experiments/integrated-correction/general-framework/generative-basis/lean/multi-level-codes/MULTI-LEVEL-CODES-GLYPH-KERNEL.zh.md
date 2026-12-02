# 多层级系统符号最优表达与演化内核：字基形式化规约 (`MultiLevelCodes` · `DL2` 30 根字核对齐版)

> **原则（2026-12-03，`MC1` + `MC2`）：** 本规约严格以**单字（`字`）**为概念基核，并直接对齐 `DL1`/`DL2` 的 **30 根字核 DAG**（复用 `界`、`态`、`合`、`耗`、`限`、`失`、`选`、`代`、`义`、`验` 等 10 枚 `DL2 根字`，不另造同义分叉）；无精确对应单字时，直接以**数学、逻辑与形式化符号**表达，避免以英文自然语言替代结构本质。所有命题均已锚定至 Lean 4 机检声明（`Core` 与 `Learning` 严格零公理 `[]`；`Dynamics` 标准 Mathlib 公理 `[propext, Classical.choice, Quot.sound]`）。

---

## 一、原子字核与形式逻辑基元 (`DL2` 根字 × 派生字 × 数学/逻辑)

| `字` | 谱系归属 | 形式数学/逻辑定义 | 含义与结构角色 | Lean 4 对应锚点 |
|---|---|---|---|---|
| `界` | `DL2 根字` (`R1`) | $C$（上下文指标集），等价划分 $\sim_{\mathrm{ctx}}$ | 区分协作/存续成败的观测与环境划分境（替代旧 `境`） | `live : C → S → Prop`, `Kernel.Modal.ContextEq` |
| `态` | `DL2 根字` (`R1`) | $S$（局部态空间） | 子系统或个体所处的微观状态 | `S : Type v`, `State3` |
| `合` | `DL2 根字` (`R1`) | $\otimes : (u, v) \mapsto u \mathbin{+\!+} v$，且 $\mathrm{Lifts}(J, q)$ | 组合运算与跨层保真提升（先编后合 $\equiv$ 先合后编） | `CompEncoder`, `concatJoining`, `lifts_concatJoining` |
| `耗` | `DL2 根字` (`R2`) | $\mathrm{Upkeep} : \mathbb{N} \to \mathbb{N}$（单调），$B_{\mathrm{surf}}, B_{\mathrm{dec}}$ | 习得、传递、维护符号集合的结构性代价 | `upkeep`, `surfaceTotalBurden`, `decoupledTotalBurden` |
| `限` | `DL2 根字` (`R2`) | $\mathrm{cap} \in \mathbb{N}$ 或 $B \in \mathbb{R}$ | 能量、记忆、样本带宽或迭代容许上限 | `flat_vocabulary_hits_capacity_wall` |
| `失` | `DL2 根字` (`R2`) | $\mathrm{MSE},\; \Delta_{\mathrm{drift}} = d_{\mathrm{drift}} - d_{\mathrm{dec}}$ | 跨界失配误差、期望二次损失或漂移损 | `distSq`, `driftLoss`, `crawford_sobel_two_interval_exists` |
| `选` | `DL2 根字` (`R3`) | $\mathrm{BestResponse},\; \mathrm{IC},\; \mathrm{ExactSummary}$ | 通过接口或激励做出的协议选择 | `ReceiverBR3`, `SenderIC3`, `ExactSummary` |
| `代` | `DL2 根字` (`R4`) | $t \in \mathbb{N}$（世代步），`IteratedCompTrace` | 代际传递世系与演化迭代 | `IteratedCompTrace`, `atomicExemplars` |
| `验` | `DL2 根字` (`R5`) | `Rule 2`（经验对应与先冻结可证伪实验） | 有限前缀/仿真的经验检验，非永恒证立 | `check_multi_level_codes.py`, `FREEZE-SPEC.json` |
| `义` | `DL2 根字` (`R5`) | $\mathrm{Worth} : V \to \mathrm{Prop}$（正交于动力学） | 规范性与伦理价值参量（防火墙 II 隔离，替代旧 `值`） | `symbol_optimality_never_entails_worth` |
| `存` | `派生` (`L1 谓词`) | $\mathrm{Live} : C \to S \to \mathrm{Prop}$ | 态 $s$ 在境 $c$ 下能否延续/协作成立 | `Kernel.Modal.ContextEq live` |
| `符` | `派生` (`符号域`) | $\Sigma$（有限或可组合符号集合） | 跨个体/跨层传递的公共表达媒介 | `Sym : Type w`, `alph : List Sym` |
| `码` | `派生` (`映射`) | $q : S \to \Sigma$ | 从局部态到符号的编码映射 | `MinimalCanonicalCode.encode` |
| `商` | `派生` (`泛对象`) | $S / {\sim_{\mathrm{ctx}}}$ | 仅合并 $\sim_{\mathrm{ctx}}$ 等效态的最小规范商 | `MinimalCanonicalCode`, `minimalCode_universal_factorization` |
| `盲` | `派生` (`障碍`) | $\exists s, t,\; q(s)=q(t) \land \neg(s \sim_{\mathrm{ctx}} t)$ | 码过粗，把一存一亡之态压成同符（商盲） | `alphabet_too_small_forces_blindness`, `memorizer_blind_on_unseen_combination` |
| `脱` | `派生` (`相变`) | $\lambda > \lambda^* := \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}}$ | 符号从表层绑定解耦直指 `商` 的临界相变 | `decoupling_phase_transition_iff`, `real_decoupling_critical_rate` |
| `锁` | `派生` (`不动点`) | $\forall i, j,\, X_t(i,m)=X_t(j,m) \implies X_{t+k}=X_t$ | 演化停在路径依赖的共享吸引子（含冗余或过粗） | `shared_code_lockin_preserves_redundancy` |
| `偏` | `派生` (`激励参量`) | $b > 0$（发送者相对于真值目标的偏移） | 博弈双方利益分歧度 | `SenderIC3`, `CSPartition b N a` |
| `塌` | `派生` (`退化壁`) | $b \ge 2$（离散）或 $b \ge \frac{1}{4}$（连续）$\implies \text{常值动作}$ | 分歧越阈导致廉价谈话分辨率坍缩为废话 | `large_bias_forces_babbling_only`, `crawford_sobel_quarter_bias_forces_babbling` |
| `探` | `派生` (`主动审计`) | $\exists c \in \mathrm{Bool},\; \mathrm{auditCatches}(\mathrm{facade}(c)) = \mathrm{true}$ | 不预先声明的私有主动挑战，在崩塌前抓获伪装 | `private_probe_restores_honest_resolution` |
| `开` | `派生` (`非封死`) | $\neg \mathrm{SealingConstraint}(\mathrm{ext}) \land \mathrm{Kernel}$ | 余量充足时允许引入新可区分态而不封死协议 | `living_symbol_system_cannot_seal` |
| `通` | `派生` (`MC2 泛化`) | $\forall w \in \mathrm{allWords}(k,m),\; q(w) = q_0(w)$（含未见组合） | 把握原子核与 `合` 律之真理解（零样本组合泛化） | `compositional_understanding_zero_shot_generalization` |
| `瓶` | `派生` (`MC2 瓶颈`) | $|\mathrm{samples}| \le \mathrm{cap}_{\mathrm{sample}} \ll (m+1)^k$ | 代际传递样本带宽瓶颈 | `flat_language_collapses_under_bottleneck`, `bottleneck_selects_compositional_over_flat` |
| `扩` | `派生` (`MC2 细化`) | $\mathrm{AgreeWide} \subseteq \mathrm{AgreeCoarse}$ 且非封死 | 反射性细化符号划分以修复 `盲` 并保持 `开` | `symbol_refinement_repairs_blind_split` |

> **纯数学/逻辑符号（不勉强造单字）**：$\lambda^*$（临界交互率）、$b \ge \frac{1}{4}$（Crawford–Sobel 坍缩阈值）、$(m+1)^k$（$k$ 层指数态数）、$\log_2((m+1)^k) = k\log_2(m+1)$（比特标度分离）。

---

## 二、五大核心定理骨架 (`Core` `[]` + `Dynamics` `[propext, Classical.choice, Quot.sound]`)

### 1. 最小 `商` 泛性质与通信「甜点三明治」（`Core` §1，`[]` 零公理）
- 对任一两两 $\sim_{\mathrm{ctx}}$ 可分集合 `xs`，任何覆盖 `xs` 的精确码必满足 $|\mathrm{xs}| \le |\mathrm{alph}|$（`exactProtocol_alphabet_lower_bound`）；反之必陷 `盲`（`alphabet_too_small_forces_blindness`）。
- **泛性质**：任何精确码 $q'$ 必唯一地经由遗忘映射 $\pi$ 分解到最小规范商 `MinimalCanonicalCode`（`minimalCode_universal_factorization`），且任意两个最小规范码之间存在唯一互逆双射（`minimalCodes_unique_up_to_iso`）。
- **甜点三明治**：粗码 `盲`、细码破 `限`、中码精确可行时，严格成立 $|\mathrm{alph}_{\text{coarse}}| < |\mathrm{alph}_{\text{mid}}| < |\mathrm{alph}_{\text{fine}}|$（`communication_sweet_spot_sandwich`，见证 `sweetSpot_concrete_witness`：`2 < 3 < 5`）。

### 2. 多层级指数壁与 `合` 核脱困（`Core` §2 `[]` + `Dynamics` §2）
- $k$ 层 $(m+1)$ 分支体系下，扁平精确码须满足 $(m+1)^k \le |\mathrm{alph}|$（`flat_hierarchy_alphabet_exponential_lower_bound`），必在 $k = \mathrm{cap}+1$ 撞穿任意有限容量 `限`（`flat_vocabulary_hits_capacity_wall`），比特代价 $k\log_2(m+1)$ 超越任意有限比特预算 $B$（`flat_hierarchy_log_bits_vs_compositional`）。
- `CompEncoder` 经列表拼接同态提升拼接（`Joining.Lifts concatJoining`），全深度保持 `ExactSummary`，文法维护 `耗` 恒为 $(m+1) + \mathrm{opUpkeep}$（`compositional_code_escapes_exponential_wall`，见证 `4 < 16`、`3 < 4` bits）。

### 3. 语义解耦相变（`Core` §3 `[]` + `Dynamics` §1）
- 当 $c_{\mathrm{surf}} < c_{\mathrm{sem}}$ 且 $d_{\mathrm{dec}} < d_{\mathrm{drift}}$ 时，存在严格正临界频率 $\lambda^* = \frac{c_{\mathrm{sem}} - c_{\mathrm{surf}}}{d_{\mathrm{drift}} - d_{\mathrm{dec}}} > 0$，使得 $B_{\mathrm{dec}} < B_{\mathrm{surf}} \iff \lambda > \lambda^*$（`real_decoupling_critical_rate`、`decoupling_critical_threshold`）。
- 零漂/单群同化（$d_{\mathrm{drift}} \le d_{\mathrm{dec}}$）时表层编码恒胜（`zero_drift_always_favors_surface`）；多群并存且 $\lambda = (G - 1)\cdot T$ 时必在有限期 $E_0$ 后进入解耦相（`cross_community_drift_drives_decoupling`）。

### 4. 四重演化与博弈限制：`锁`、`塌`、`探`、`开`（`Core` §4 `[]` + `Dynamics` §3）
1. **`锁`**：共享听取达一致即永驻不动点（`shared_code_lockin_preserves_redundancy`），抹除外部留存则过粗区分不可自内恢复（`overcoarse_imposition_loses_and_needs_outside`）。
2. **`塌`**：离散 `State3` 在 $b \ge 2$ 时全坍缩为常值动作（`large_bias_forces_babbling_only`，`[]`）；连续 `[0,1]` 划分满足 $2bN(N-1)<1$（`crawford_sobel_partition_ceiling`），$b \ge \frac{1}{4}$ 时必彻底 `塌` 缩为废话（`crawford_sobel_quarter_bias_forces_babbling`），而 $0 < b < \frac{1}{4}$ 存在严格降 `失` 双区间均衡（`crawford_sobel_two_interval_exists`）。
3. **`探`**：私有不预先声明挑战在崩塌前抓获通道盲伪装（`private_probe_restores_honest_resolution`）。
4. **`开`**：余量充足的活符号体系必可作保核非封死扩张（`living_symbol_system_cannot_seal`）。

### 5. 防火墙 II：`码`/`脱` 最优不蕴含 `义`（`Core` §5 `[]`）
- 仅依赖 `EcologyParams` 的动力学最优律永不能推出任何 `Worth v` 规范性或文化优越性命题（`symbol_optimality_never_entails_worth`）。

---

## 三、新增内核：`通`、`瓶`、`扩`（`MultiLevelCodes.Learning` · `MC2` 严格零公理 `[]`）

### 6. 真理解 vs. 死记、迭代学习瓶颈、与反射性符号细化

1. **真理解（`通`）vs. 表层死记（`盲`）**：
   - 只要训练样本数满足 $|\mathrm{seen}| + 1 < (m+1)^k$，必可构造出两个未见却上下文不等价的组合态 $w_1 \ne w_2$（`two_unseen_combinations_exist`），任何有限查表记忆器 `memoCode` 必将二者压成同一回退符号而触发商盲（`memorizer_blind_on_unseen_combination`）。
   - 反之，任何仅从 $m+1$ 个原子暴露上复原出单射核的 `CompEncoder`，无需再见其余复合样本，即在**一切** $w \in \mathrm{allWords}(k, m)$ 上零样本精确匹配真值编码并保持 `合` 与 `ExactSummary`（`compositional_understanding_zero_shot_generalization`，见证 `understanding_vs_memorizer_witness`：`4` 例记忆必盲 vs. `2` 原子复原全部 `16` 组合）。
2. **迭代学习瓶颈（`瓶`，Kirby 代际传递选择压）**：
   - 当代际样本上限满足 $\mathrm{sampleCap} + 1 < (m+1)^k$ 时，扁平词表在**第一代**即丧失上下文精确性（`flat_language_collapses_under_bottleneck`）。
   - 反之，只需每代传递 `atomicExemplars m`（恰好 $m+1$ 个单原子样本），任何满足原子保真的代际传递链 `IteratedCompTrace` 在**所有世代** $t \in \mathbb{N}$ 与**所有深度** $k \in \mathbb{N}$ 上永葆全空间精确表达（`compositional_language_survives_bottleneck_forever`、`bottleneck_selects_compositional_over_flat`，见证 `bottleneck_separation_witness`：`2` 样本通过瓶颈保全 `8` 态）。
3. **反射性符号细化（`扩`）**：
   - 接入 `Kernel.Modal.widening_refines_separates` 与 `living_symbol_system_cannot_seal`：面对粗划分所掩蔽的生死分离 $(u_1, u_2)$，细化后的符号等价关系 `AgreeWide ⊆ AgreeCoarse` 既保留一切旧有可靠证书、又严格切分 $(u_1, u_2)$，并保持开放可扩接口（`symbol_refinement_repairs_blind_split`）。

---

## 四、边界声明与经验检验入口 (`Rule 2`)

- **已机检证明（`PROVED`）**：`MultiLevelCodes.Core` + `MultiLevelCodes.Learning` + `MultiLevelCodes.Dynamics` 全套定理均已通过 `-O` 校验与语义负向篡改测试，不依赖具体生物、文字或神经网络基质。
- **经验对照与预注册仿真（`Rule 2`）**：汉字演化（多方言长期共存与高跨代协同 $\lambda > \lambda^*$ vs. 腓尼基表音贸易）、生物演化（保守组合发育通路 vs. 冻结偶然/寄生欺骗）、AI 多智能体协议（潜空间表层绑定 vs. 解耦公共符号层、奖励偏置坍缩与私探恢复）均属结构假说与对照检验对象，由 `experiments/multi-level-codes-lab/` 事前冻结预测执行定量压力测试并如实保留一切失败边界。
