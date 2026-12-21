# 深度量子梳探针总汇：非笛卡尔因果网、经典极限与「格」的不可约边界

> **总纲地位与源流：** 本总汇集成 Deep Comb Probe 全部三轨专题勘探（[`01`](./01-causal-comb-and-optics-collapse.md)、[`02`](./02-classical-limit-and-heng-duality.md)、[`03`](./03-ge-irreducibility-and-open-frontiers.md)）与对抗性全量核验（[`04`](./04-adversarial-audit.md)），旨在用当代量子信息与范畴论最锋利的工具——**因果对称幺半范畴上的余归纳量子梳（$\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$）与非笛卡尔效应代数**——对 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 所定案之零包袱“道本体 `14+2`”实施一次不留情面的深水压测。
>
> **体例与认知地板（“地面活水 + 地下岩床”）：**
> - **正典严格统一：** 全文无例外采用零包袱单字正典——`域化境合 | 同非凡有 | 动施迭量(零·益·不逾) | 称愿` + 四壁 `理 · 验 · 愿 · 闻`、`子(母) ↔ 蕴`、`归 ∘ 契 ∘ 属`、`图册 / 覆境 / 贯 / 阻 / 戾` 与 `和 / 齐同 / 乱`（`缕`、`群`-作载体、`读`、`不越`、`投` 均已退场）。
> - **地面活水、岩床沉底：** 正文五幕清透呈现数学本质、结构张力与物理边界，不夹代码与路径噪音；全部经机检核实的 Lean 声明、行号、公理等级与数值反例完整沉于文末**地下岩床 `[B1]–[B4]`**。
> - **认识论标签铁律：** 全文逐项标明 **`[模内已证]`**（明分 `0`-ax `Init` 核与 `Mathlib 3`-ax）、**`[条件]`**、**`[论证]`**、**`[开放]`** 或 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 自由承担，硬锁零 Lean 锚点），严守 **`验 ⊭`** 与 **`独 ⊭`**。

---

## 引子：为什么拿“量子梳”反打我们自己的 `14+2` 本体？

当一个思想体系自称把“复杂适应系统的最底层规律”收束进 `14` 枚本体原子与 `2` 枚模式翼时，它必须经受住最危险的反问：**在根本非笛卡尔、不存在无损复制（No-Cloning）且测量必扰动的真实量子因果世界里，这套看似带着集合映射色彩的“窗口·原像·谓词·存续”框架，会不会当场碎裂？还是反过来，连整个 `14+2` 都可以被吸进一条“因果对称幺半范畴上的量子梳（$\mathbf{CoComb}$）”里，净减到只剩一个母结构？**

压测的结果既不是“碎裂”，也不是“伪简化成 `1` 个盒子”，而是一幅极其清醒、彼此咬合的三层透明地形：
1. **向内折叠：** `域 · 化 · 合 · 境 · 动 · 施` 与隐含微观原像 `蕴`，在单步与有限步层面确实精准折叠为因果对称幺半范畴上的开放梳与余端私密线 $M$；其操作代槽位嵌套精确实现 `子(母) ↔ 蕴` 的纵向自相似与内弛豫护盾；
2. **向上照亮经典涌现：** 对象级 Lawvere 等同 `同 = Σ_Δ(⊤)`、无先验双伴随 $\Sigma_v \dashv v^* \dashv \Pi_v$ 与布尔合取 `∧`，并非宇宙最底层的原初物，而是沿 `CPTP → CommCPTP ≅ Stoch_diag ↪ Stoch → Det → 14+2` 投影链在退相干与交换限制下**经典涌现**的结构；在量子深层，取代它们的分别是“操作不可分辨零点（`d = 0`）”、“先验依赖的 Petz/Bayes 恢复通道”与“Löwner 序区间上的顺序积 $\omega$-下降链”；
3. **向外划清三道硬边界：** `P1 ≡ P2` 只在孤立态对与零外部补给（`supply = 0`）的窄带上成立；四壁之 `格`（`称 · 验 · 愿 · 闻`）抵死抗拒任何内部自模拟、层析统计或耗散选择的吞并；因此完整宇宙本体实为 **`3` 个不可约母结构属**，同时在 `(3+1)`D 局域商起源与真正创维的开放新颖性前诚实停步于 `[开放]`。

---

## 第一幕 · 因果之梳与四道断裂：单槽光学能收下什么，绝不能硬吞什么

### 1.1 把六原子折进开放因果梳，却被四道真实缝隙拦住

取一个**因果对称幺半范畴** $\mathcal{C}_{\text{causal}} = (\mathcal{C}, \otimes, I, \mathrm{del})$：单位对象 $I$ 为终对象，每个对象配唯一归一化丢弃态射 $\mathrm{del}_X : X \to I$（满足 $\mathrm{del}_Y \circ f = \mathrm{del}_X$），一般**不存在**自然对角复制 $\Delta_X : X \to X \otimes X$ `[模内已证]` + `[条件]` `[B1]`。在其上，一个从状态边界 $(S, S')$ 到介入槽 $(A, B)$ 的**单槽幺半光学（1-Slot Optic）**定义为余端：
$$\mathbf{Optic}_{\mathcal{C}}((S, S'), (A, B)) \;\;:=\;\; \int^{M \in \mathcal{C}} \mathcal{C}(S, M \otimes A) \;\times\; \mathcal{C}(M \otimes B, S').$$

一对表示元 $\langle l, r \rangle$ 以惊人的几何贴合度收拢了六枚原子与`蕴` `[条件]` + `[论证]`：
- **`域` 与 `化` / `而`：** 载体对象 $S, M, A, B, S'$ 与非交换保迹复合态射；
- **`合`：** 非笛卡尔幺半积 $\otimes$（只许 `del` 丢弃边缘，不许偷配 $\Delta$）；
- **`境` 与 `蕴`：** 窗口读出 $p := (\mathrm{del}_M \otimes \mathrm{id}_A) \circ l : S \to A$ 揭示表象；余端私密记忆线 **$M$ 正是未被读出而向后承载的微观原像 `蕴`**（双自然商自动认定“外部不可分辨的内部微重构等价”）；
- **`动` 与 `施`：** 槽口接入默认机制 $\mu : A \to B$ 即成被动步 `动`；在槽口外科覆写为干预通道 $m' : A \to B$ 即为 `施`。

```mermaid
flowchart LR
  S["里/初态 S"] -->|"l : S → M ⊗ A"| Split{"分出私密线 M (蕴) 与窗 A (境)"}
  Split -->|"私密留存 M (不可消除)"| Join["后腿 r : M ⊗ B → S'"]
  Split -->|"暴露槽口 A"| Slot["介入槽 (A → B): 默认机制 μ (动) / 外科覆写 m' (施)"]
  Slot -->|"返还 B"| Join
  Join --> S2["后态 S'"]
```

然而，一旦把目光从理想化单步示意图移向仓库已机检的定理，**“全理论就是一枚朴素单槽光学”会在四处精确破裂** `[模内已证]` + `[论证]` `[B1]`：

| 断裂点 | 朴素光学的隐藏预设 | 真实非笛卡尔与组合系统的精确反击 | 认识论地位 |
| :--- | :--- | :--- | :---: |
| **断口 A · 因果序与记忆** | 无记忆单步；或可借 $\Delta$ 把读出前态 $S$ 复制一份绕过槽口 | ① 无自然 $\Delta$ 令朴素透镜死亡，残余 $M$ 强制携带测量反作用与跨步非马尔可夫潜耗，升格为线性序 **$N$-槽量子梳**；<br>② 过程矩阵（不定因果序）与控制论**同步代数循环反馈**均溢出单向无环量子梳的偏序约束。 | `[模内已证]`<br>+ `[论证]` |
| **断口 B · `施` 不免费** | 以为拆出 $M \otimes A$ 就自动保证对 $(A, B)$ 动刀不污染旁路 | **绝对不会！** 若无额外帧律/隔离条件，旁道比特可在两步内击穿 `Gfp` 存续，全局动作商亦挡不住兄弟通道腐败；而在有限维 Type I 量子代数中，只要经典扇区 $|\Lambda| \ge 2$ 且维数可变，**连全局 Hilbert 张量积 $H_A \otimes H_{A'}$ 都不存在**。`施` 的写隔离必须作为显式换位子约束（$\mathrm{Kraus}(\Psi) \subseteq \mathcal{A}'$）或 `ModularWriteIsolated` 独立成立。 | **`[模内已证]`** |
| **断口 C · 边缘盲区大统一** | 以为边缘通道 $\mathrm{del}_M$ 与局部无信号相容足以拼出全局联合态 | 两枚全局正交的纠缠 Bell 态具有**完全相同的双边偏迹与经典计算基联合分布**；局部无信号一致（`PairwiseOverlapConsistent`）在底层表现为 `GluingBundle`（`MobiusTriCycle` / `Specker` / `Square` 的零阶支撑 `P3 环戾`），在量子/随机层升格为违背 CHSH `≤ 2` 达 $2\sqrt{2}$ 的**一阶分布 `P3 环戾`**——二者同属“语境覆境预层上的无联合截面障碍”。 | **`[模内已证]`**<br>+ `[论证]` |
| **断口 D · 逆变 `衡` 不可压扁** | 试图把所有关系压成前向态射 $S \to S'$ | 谓词拉回 $v^*$（海森堡伴随 $f^*$）天生是**逆变**的；一般因果映射没有规范前向逆截面，否则无需依赖参考先验态的 Petz 恢复通道。 | `[模内已证]`<br>+ `[论证]` |

### 1.2 操作代 `上下` 嵌套与“静态充要 vs 动态护盾不对称”

当把 $n$ 枚底层微梳插入宏观外梳的各个槽位时，由单幺半积结合律与 Fubini 同构自动合并残余线：**$M_{\text{tot}} \cong M_{\text{out}} \otimes \bigotimes_{i=1}^n M_{\text{in},i}$** `[论证]`。这在数学上与零公理核中通过 `CoupledZiWeb` 证明的**嵌套原像法则** $(p_2 \circ p_1)^{-1}(c) = \bigsqcup_{b \in p_2^{-1}(c)} p_1^{-1}(b)$ 同源同构 `[模内已证]` `[B1]`：
- 满足 `P1`（闭蕴）、`P2`（耗不逾补）、`P3`（多境环贯无戾）与 `P4`（提格）的一族微 `子`，相合出与底层**完全同型**的大 `子`，实现 `微子 ↠ 中子 ↠ 宏子` 无限纵向自相似；
- 在纵向三尺度上显出深刻不对称：宏观命运**静态**闭合当且仅当微层与中层同时不裂（内蕴上透与跨蕴合透两条漏缝均不可饶恕）；但**动态**闭合却只需充分条件——只要微扰动造成的中层撕裂全部被关在 $M_{\text{out}}$ 内部弛豫、不刺穿宏观窗口边界，宏观 `子` 仍可 `100%` 动态闭合！

---

## 第二幕 · `P1 ≡ P2` 的精确窄桥与无布尔幂集的非笛卡尔共归纳

### 2.1 `P1 (DPI) ≡ P2 (零补给耗散)` 到底在哪里成立，又在哪里断裂？

源码已双向证成一项精确桥接定理：**在任意线性对称距离空间上，一族自映射全部满足非扩张数据处理不等式（`P1`），当且仅当它可以被实现为一个作用在态对 $(x, y)$ 上、以距离为储蓄函数且外部补给恒为零（`supply = 0`）的 Willems 耗散系统（`P2`）** `[模内已证]` `[B2]`。

但这绝不意味着“耗散动力学生成于信息单调性”。一旦跨出“**孤立态对相对可分辨度 + `supply = 0`**”这条窄桥，`P1` 与 `P2` 立即在三条前线上分道扬镳 `[模内已证]` + `[论证]` `[B2]`：
1. **`supply > 0` 非平衡稳态维持：** `P1` 只刻画无驱动下双轨向零距离被动趋同；而一切活 `子` 都在抵抗内在持续消耗（`draw > 0`）以守住正存续底线，**必须依赖外部净补给 `renewal ≥ draw > 0`**。反向地，一旦允许强正反馈（$\gamma_1\gamma_2 > 1$），态存储量每两步指数膨胀逃逸一切有限安全区。
2. **离散有限步 `竭` vs 二进 Zeno 渐近：** 严缩 `DPI`（$0 < c < 1$）仅让距离渐近趋零；而 `P2` 判定“无补必竭”高度敏感于标尺结构——离散 `Nat` 或具统一正步耗下界 $\delta$ 的标尺必在有限步触底，但在连续二进有理标尺上，$R_0 = 1, \mathrm{supply} = 0, \mathrm{draw}_t = 2^{-(t+1)} > 0$ 的轨迹恒有 $R_t = 2^{-t} > 0$ 永不归零！
3. **单体态对 `P1` vs 多主体 `P2` 公共池：** `P1` 无法表达“甲把乙抽穿”的耦合外部性；多节点耗散网（满足 $n$ 节点 M-矩阵小增益条件）允许局部节点暂透支而靠全网加权供需平衡维持，但同时也暴露出“加权总和达标却局部某成员被抽干”的均化盲区，逼出活 `子` 的非补偿底线。

### 2.2 失去布尔幂集 $\mathcal{P}(S)$ 时，如何写 `守`（`Gfp`）与 `竭`？

在零公理核心里，`Gfp` 依靠幂集 `S → Prop` 的完备布尔格（Knaster–Tarski 任意并）以及可自由读取的逐点合取 `guard x ∧ Box R K x`（隐含对角 $\Delta$）。但在 `BaseNormSpace` 与 $\mathbf{CPTP}$ 上，操作观察者唯一能实施的测试是序区间效应 $[0, I] \subseteq \mathrm{Herm}(\mathcal{H})$——而依据 **Kadison 反格定理**，非对易量子效果区间 $([0, I], \le_{\text{Löwner}})$ **根本不是格**！任意下确界或并通常不存在。

因此，非笛卡尔 `CoComb` 上的 `守` 与 `竭` 必须分化为三条精确轨道 `[模内已证]` + `[条件]` + `[论证]` `[B2]`：
1. **闭环量子通道（顺序积海森堡 $\omega$-下降链）：** 对任意操作守卫效果 $G \in [0, I]$（可为非锐利模糊测量），以顺序积代替布尔合取，定义单调算子：
   $$\Psi_G(E) := \sqrt{G}\,\Phi^*(E)\,\sqrt{G}, \qquad E_0 := G,\quad E_{n+1} := \Psi_G(E_n).$$
   无需完备格，仅由正性与 $\Phi^*(I)=I$ 即得单调下降链 $I \ge G = E_0 \ge E_1 \ge E_2 \ge \dots \ge 0$；在有限维下其强极限 $E_\infty := \lim_{n\to\infty} E_n$ 精确满足：对一切后不动点 $K \le \Psi_G(K)$ 均有 $K \le E_\infty$（**无需完备格的 $\omega$-最大不动点**）。其对偶在态空间上内生切出闭凸不变面 **$\mathcal{K}_{\text{守}}(\Phi, G) := \{\rho \mid \mathrm{Tr}(\rho E_\infty) = 1\}$**（因 $\mathrm{Tr}(\rho G) = 1$ 迫使 $\sqrt{G}\rho\sqrt{G} = \rho$，从而 $\mathrm{Tr}(\Phi(\rho)E_\infty) = 1$）；而 $\mathrm{Tr}(\rho E_\infty) < 1$（或 $E_\infty = 0$）则标志确定性存续的必然破裂（`竭`）。
2. **一般非内积 `BaseNormSpace`（Willems 充分凸不变面）：** 既无 Hilbert 平方根也无紧性时，Willems 储蓄函数子水平集 $\{x \mid V(x) \le R\}$ 在态空间上给出线性可检验的**充分凸存续核** `[模内已证]`。
3. **开放交互梳（$\mathrm{del}$-兼容射影极限终余代数 $\mathbf{CoComb}_\nu$）：** 无穷时域开放梳定义为其 $T$-步有限梳沿未来丢弃投影 $\pi_T : \mathbf{Comb}_{T+1} \to \mathbf{Comb}_T$ 的射影极限 $\varprojlim_T \mathbf{Comb}_T$（因无后向传信，截断与未来测试态无关）。（无穷维非紧 $\omega$-极限存在性与交替博弈双极不动点仍属 `[开放]`。）

---

## 第三幕 · 经典投影链、无 $\Delta$ 下的「`蕴`」与「`同`」、以及退相干边界

### 3.1 四阶三缝的经典投影链

从最一般量子操作范畴通向 `14+2` 构造性核心，并不是一条平滑的同态滑梯，而是一条**四阶三缝**的精确下降链 `[模内已证]` + `[论证]` `[B3]`：

```mermaid
flowchart TB
  CPTP["CPTP (量子基范空间 · 非对易效应 · 无物理 Δ)"] -->|"1. 可广播 ⇔ 对易；对角限制"| CommCPTP["CommCPTP (对角态 diagState / 中心子代数)"]
  CommCPTP -->|"2. 等距对角桥 (traceDist = tvDist · CK 加法非模糊 max)"| Stoch["Stoch (经典单纯形 · Δ 仍不自然)"]
  Stoch -->|"3. Dirac 确定核 + ε=0 精确坍缩 (Δ 恢复自然性)"| Det["Det (确定性交换方块 · Mathlib 3-ax)"]
  Det -->|"4. 剥除实数/Quot 与 Propext/Choice"| Core["14+2 构造核 C₀ (0-ax Init: View, 归∘契∘属, 子↔蕴)"]
```

链条上暴露出**三道不可粉饰的接缝**（绝不能偷渡成无缝等价）`[模内已证]` + `[论证]`：
- **接缝 1 · `0`-ax 构造核 vs Mathlib `3`-ax 经典分析：** Lift 1 自身（`boolScale`、`discreteDist`、`pullDist` 及其保守嵌入与拉回自然性）完全零公理 `[]`；自 Lift 2 的 `realScale`、`tvQuasiDist` 与量子矩阵起正式进入 `Classical.choice / propext / Quot.sound`。同时 `14+2` 商像采用显式 setoid 核商而非 `Quot`，其裂蕴 `QueV` 必须构造显式见证对而非空口否定全称量词。
- **接缝 2 · `Prop` 谓词 vs `[0, 1]` 凸效应：** 在量子层，非锐利模糊效应**不交换也能存在联合表**（如 $E = \frac{1}{2}(I+\frac{1}{2}X)$ 与 $F = \frac{1}{2}(I+\frac{1}{2}Z)$）；降到经典 `Stoch` 后，一切效应（仍是 $[0,1]$ 模糊权重）全部联合相容。唯有过“**锐利幂等投影 + 态坍缩至 Dirac 点质量**”两道门，才能抵达 `14+2` 的二值谓词判断 `Inner → Prop`。
- **接缝 3 · `施` 与 `量` 的拓扑换壳：** `施` 从量子“测量扰动与换位子代数边界 $\mathcal{A}/\mathcal{A}'$”，逐级换壳为 `Stoch` 下的“分布边际写隔离”，最终在 $\varepsilon=0$ Dirac 核上精确坍缩为 `14+2` 的“逐点写隔离”；`量` 从算子迹距与量子 $\chi^2_1$ 换壳为全变差拟度量 `tvDist`，再于极端离散化下退为仅有“同/异”的 `boolScale`——正因二值尺度装不下耗散储备余裕与非 Zeno 下界，`14+2` 必须显式保留独立的三元组 `OrderedScale (零, 益, 不逾)`。

### 3.2 非笛卡尔 `衡` 与 `蕴`：从无先验双伴随到先验 Petz/Bayes 对偶

在 `14+2` 中，窗口映射 $v : \text{里} \to \text{表}$ 免费赠送无先验三重伴随 $\Sigma_v \dashv v^* \dashv \Pi_v$。进入 `CPTP` 后：
- **薛定谔–海森堡对偶 $\mathrm{Tr}(\Phi(\rho) E) = \mathrm{Tr}(\rho \Phi^\dagger(E))$ 保住了 `v*`（`Effect.pullback`）**，且保序、保凸、保联合相容性 `[模内已证]`；
- 但因为效应格非布尔且通道伴随非自由投影，**无先验的 $\Sigma_v$ 与 $\Pi_v$ 普遍消失** `[论证]`。它的物理与概率替身是**显式依赖参考先验态 $\sigma$ 的 Petz 转置恢复通道 $\mathcal{R}_{\sigma, \Phi}$**（在对角经典核上严格特化为古典贝叶斯逆推 `bayesRecover`）`[模内已证]` `[B3]`。
- **必须铭记的数学警告（不可越界）：** 古典 Bayes–Petz 满足 Pinsker–相对熵跌落界 $\frac{1}{2}\|p - R_{q,K}(Kp)\|_1^2 \le \Delta D_{\mathrm{KL}}$（且 $\Delta D_{\mathrm{KL}} = 0 \implies$ 精确恢复）；但**将其直接照搬到非交换 `CPTP` 是错误的**——在 $2\times 2$ 完全 $Z$-退相干上存在明确数值证伪反例（$\frac{1}{2}\|\rho - \mathcal{R}_{\sigma,\Phi}(\Phi(\rho))\|_1^2 \approx 0.379793 > 0.357628 \approx \Delta D$，违例隙 $+0.022164$）`[模内已证]`/`[实测]`！在无 Lieb 凹性与旋转平均 Petz 的区间内，真正可靠的是 **Barnum–Knill 二次纠缠保真度界**（紧致且非平庸次优）与基于 Schur 补的 **量子 $\chi^2_1$ DPI 及余裕界**。

当通道面对互不对易的可观测量（如 $X$ 与 $Z$ 无联合 POVM 表、Lüders 测 $Z$ 必摧毁 $X$ 相干性）时，`14+2` 的原像家族与五重认知位态精确分裂并推广如下 `[论证]`（锚定 `[模内已证]` `[B3]`）：
- **`蕴` 四族谱：** `蕴` 升格为通道原像凸态切片 $\Phi^{-1}(\tau)$ 与子代数换位子自由度；**`同蕴`** 为 $\mathrm{traceDist}(\Phi(\rho_1),\Phi(\rho_2)) \le \varepsilon$；**`闭蕴`** 对应 $E \in \operatorname{Im}(\Phi^\dagger)$、无扰动测量（$[P_k, B]=0$）或 Petz 充分性；**`裂蕴`** 严格分出**纤维隐匿裂蕴**（同像异期望）与**非对易语境裂蕴**（无联合分布、测一必扰另一）；**`探蕴`** 对应拓宽子代数边界 $\mathcal{A} \hookrightarrow \widetilde{\mathcal{A}}$ 治盲，或承担反作用的语境测量与弱测量妥协。
- **`缺` 的三重结构：** 在 `CPTP` 里，`缺` 不再只是“宏观同窗里藏着不同微观态（纤维盲区 `缺`）”，还新增了“非对易可观测量缺少合取算子载体（语境不相容 `缺`）”与“叠加态/模糊 POVM 取 $(0,1)$ 中间期望（凸概率 `缺`）”，共同与“值域空集 `EmptyV`”及“全正交证伪 `FalseV`”构成完备位态。

### 3.3 杀手级裁定：没有复制 $\Delta$ 时，Lawvere 等同 `同 = Σ_Δ(⊤)` 是原初还是涌现？

在笛卡尔超教义里，等同由对角与左伴随生成：$\mathrm{Eq}_X := \Sigma_\Delta(\top_X)$。然而在 `CPTP` 中可广播态充要于矩阵对易，普适物理复制 $\Delta$ 根本不存在；甚至在经典 `Stoch` 中，复制核也不是自然变换（公平硬币 $\Delta \circ f \neq (f \otimes f) \circ \Delta$，`0 ≠ 1/4`）。这逼出一刀不可妥协的本体二分 `[模内已证]` + `[论证]` `[B3]`：
1. **元层/操作外延同一（`baseDist(ρ, σ) = 0`，等价于 Leibniz 全效应统计一致）是全层普遍的元公设：** 在 `CPTP`、`Stoch` 与 `14+2` 全部成立（由迹距与 $\ell^1$ 分离性以及 Helstrom 界担保）。
2. **对象级内部笛卡尔等同谓词（`同_obj = Σ_Δ(⊤)`，自带自由复制、平行合取与无扰读取）并非最底层宇宙原初物：** 它在 `CPTP` 不存在，在 `Stoch` 不自然，**唯当系统经由退相干/交换限制投影至 $\mathbf{CommCPTP} \to \mathbf{Stoch}_{\mathrm{diag}} \to \mathbf{Det}$ 时，才作为经典宏观世界与 `14+2` 构造核里的有效涌现结构诞生**！这也解释了为什么我们的基底 `OperationalSpace` 必须把“区分度 `QuasiDist` 与 DPI”而非“可复制 `Δ`”放到最底。

### 3.4 退相干的严格认识论边界

| 阶段 | 已核实机制与地位 | 不可越界的真边界 |
| :--- | :--- | :--- |
| **给定指针基后的退相干数学** | **`[模内已证]`**：控制态可逆记录耦合约化后精确等于 `pinch` 退相干；部分退相干以 $(1-t)$ 抹除相干并在 $t=1$ 恢复联合相容。 | 全部在有限维与外部事先给定 `basisProj` 签名下成立。 |
| **多观察者经典共识（Quantum Darwinism 核心）** | **`[条件]`**：**若**系统–环境划分对某指针基具备无反作用记录耦合且丢弃环境，则系统态落入可广播对易谱域、守住 $|\mathrm{CHSH}| \le 2$。 | 必须预先假定**哪一种**张量分解 $\mathcal{H}_S \otimes \mathcal{H}_E$ 与指针基。 |
| **优选切分、`(3+1)`D 与无穷维量子场** | **`[开放]`**：何以从裸 Hilbert 空间中选出特定局域张量切分、低熵初态（Past Hypothesis）与 `(3+1)`D 局域商，以及无秩-1 原子投影的 Type III 相对论场论退相干与真活 `子` 自发涌现，均未解决。 | **绝不把矩阵对角化吹成解释了经典宇宙起源。** |

---

## 第四幕 · 「格」的四重不可约性、三大母结构计数与双外部开放前沿

### 4.1 四路钢人反扑全数击穿：为什么 $\mathbf{CoComb}$ 吞不掉「格」？

哪怕赋予 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$ 最强的可编程梳、过程层析与耗散反馈能力，企图将四壁之 `格`（`称 · 验 · 愿 · 闻`）吞并进因果梳内部的四条最强路线仍然被机检定理逐一击碎 `[模内已证]` + `[论证]` `[B4]`：

1. **企图（A）以内部通用自模拟梳消解 `称`（`StrictQuote`）→ 击穿：** 任何试图在同一层级内完成无损自指/自判定的系统，同时撞上 **Lawvere 同层对角不可说墙**（凡有移动变换即存在同层家族说不出的对角偏移；同层封闭约束必把旧层裂蕴拖垮扩展层；同层自引用空居）与**量子不可广播 + Breuer 局域自测盲区**（非对易态不可同时无损读出；真子代数对换位子耗散彻底失明）。自引用**只能**外在地通过严格升格 `v < n` 成立。
2. **企图（B）以有限量子层析与浓度界消解 `验 ⊭` → 击穿：** 零公理有限前缀防火墙证成**一切健全（sound）的有限前缀监视器都必在迟发坏轨上放行**；量子/随机 $\varepsilon$-商定量版同样证成**永远无法从有限观测前缀签发永恒有效证书**；进一步，退火 Ville 检测或层析均依赖外部未验的平滑/漂移假定，而我们在精确相变模型上机检证出**当未知非马尔可夫漂移达到临界半径 $\eta \ge \eta^* = e^\mu - 1$ 时，KL 检测率跌破零而彻底失明**。层析永远只是 `[条件]` 护卫，绝非 `理 [S1]`。
3. **企图（C）以自由能原理 / 自维持 / 量子达尔文主义消解 `愿`（`独 ⊭`）→ 击穿：** 四重机检墙联合封死“从事实推应当”的偷渡：
   - 泛参数独立性墙（动力学若对规范参数盲，则永推不出规范目标）；
   - 实数贴现与随机风险反转（动力学无法排除任意极度近视的几何贴现，亦无法在“最大化期望”与“守住最坏底线”间裁决）；
   - **量子局域边际耦合价值全盲定理**：哪怕把价值更新与策略直接耦合进局域量子反馈，只要演化保局域边际，从全局正交的 `bellPhiPlus` 与 `bellPhiMinus` 出发的一切时刻局域读数、价值轨道与动作序列**完全重合**，彻底失明；
   - **存续中性（`ClosedCapture`）**：只读内部份额的自盲闭环（病理性 **`齐同`**）哪怕掏空外部共享底座，其内部锁定态仍可按动力学规律无限存续；而量子达尔文主义至多解释“何种信息被放大”，永推不出 [`THEWAY.md`](../../../THEWAY.md) 珍视多声部之 `和` 与向未知未来敞开的自由承担（**`【立】`**）。
4. **企图（D）以高噪声物理通道消解 `闻 [U]` → 击穿：** `验 [S2]` 通道必然携带对靶系统物理自由度的校准绑定与误差界；而 `闻 [U]` 是**无校准物理模型、无误差界保证的外来符号声称/提示词**。若将其降格为低权重通道，堆叠多数表决便可洗白入侵；因此 `闻` 必须保持与 `理 · 验 · 愿` 之间的**严格双向隔离**，并在假言沙箱 `临` 中遵守**污点单调保留的假言卫生律**（不可回滚洗白）。

### 4.2 拒绝强行凑整：母结构精确计数裁定为「3」（线性切片下缩为「2+」）

剥去范畴记法上把任意三元组硬打包进一个符号的“语法装箱术”（Count = `1` 乃伪统一，因对称幺半配线与 `格` 之四重禁止性边界毫无共同生成律），把 $\mathbf{Gr}_{\text{格}} \curvearrowright \mathbf{CoComb}$ 放入仓库完整的 `0`-ax `14+2` 本体中做精确剖析，答案严丝合缝地落定为 **`3` 个不可约母结构属** `[模内已证]` + `[论证]` `[B4]`：

| 母结构属 | 精确数学本质 | 对应 `14+2` 原子 | 为什么不可再减？ |
| :--- | :--- | :--- | :--- |
| **母结构 I · 因果过程与梳基** | 对称幺半因果配线范畴配观测丢弃与写隔离槽位干预 | **`域 · 化 · 境 · 合` + `动 · 施`** | 载体上的 `境`、被动演化 `动` 与外科写隔离 `施` 已被零公理有限反模型逐一证立独立。 |
| **母结构 II · 纤维态–效对偶与余归纳标尺** | 纤维超教义（$\Sigma_v \dashv v^* \dashv \Pi_v$）+ 非直谓 `Lfp/Gfp` + 有序加性标尺（经象方程 `⋈_lax` 耦合 I） | **`同 · 非 · 凡 · 有` + `迭 · 量(零·益·不逾)`** | 零公理下无 $[0,1]$ 标量与效应对偶，`量` 的加法不由偏序决定、`动` 不定有限耗竭（Zeno 边界）；**唯有预限在 $[0,1]$ 线性 `CPTP/Stoch` Effectus 切片且隐去一般标尺时，其线性态–效对偶部分才融并进母结构 I（`2+`）**。 |
| **母结构 III · 外部四壁边界分级（`Gr_格`）** | 正交薄范畴 `{理 n} ⊔ {验, 愿, 闻}` 配严格升格 `v < n` 与双防火墙 | **`称 · 愿` + `理 · 验 · 愿 · 闻`** | 四路钢人反扑全数击穿，永远立于因果演进之外划界守门。 |

### 4.3 两条必须敬畏的外部 `[开放]` 前沿

即使这三大母结构全部合拢，整套理论依然在自然宇宙的两堵硬墙外止步 `[开放]` `[B4]`：
1. **从有限维 Type I 子代数 / 离散因果集到 `(3+1)`D 连续时空局域性：** 现有模型把古典扇区直和指标 $(\Lambda, I, J)$ 作为外部输入，对时空维数本身完全盲目；真实 AQFT 依赖无限维 Type III$_1$ 因子与微因果网，而“**高维量子希尔伯特空间凭什么第一性原理机制同时涌现出极低初态熵（Past Hypothesis）与低纠缠 `(3+1)`D 局域张量商**”，依然是基础物理的终极未决之谜（已有研究只给出条件性的 `(3+1)`D 可存续物理窄窗）。
2. **固定签名梳之外的“真正创维开放新颖性”：** 任何固定范畴上的梳都必须预先声明有限或既定类型签名；“扩展治盲”也只是翻出原环境矩阵里早已预留的未读自由度。而生命共生、科学概念创生与对称性破缺新序参量所带来的**态空间维数与类型宇宙本身的动力学生成**（且不作弊地预先埋入无穷大万能垃圾桶寄存器），同时保持 `P3` 跨层环贯，依然是超越固定签名 `CoComb` 的第二个硬核 `[开放]` 前沿。

---

## 第五幕 · 遵循规则 4 的仓内减法落位裁决

依据 [`AGENTS.md`](../../../AGENTS.md) 规则 4（“顺道做减法，优先用更深的母定理把旧结果收为特例，不在旁边并列”），本次深潜探针给出简洁零冗余的工程归位 `[论证]` `[B4]`：
1. **零新增平行塔，零增肥 `L0`：** 绝不在 `formal/` 下另立 `CoComb` 独立分支，更**严禁**把需要实数迹、矩阵或张量积的 `CoComb` 塞进 `0`-ax `Init`-only 的 `Dao.Core`——事实上，`Dao.Core` 的无类型关系 `Process`、写隔离干预与双极不动点原本就比线性 `CPTP` 梳更普遍、更基础。
2. **双层屋顶的精确分工：**
   - **`Dao.Core`（`L0` `0`-ax `14+2` + `Gr_格`）：** 永久守住最纯净的关系版组合骨架、纤维超教义、双极标尺与不可约四壁；
   - **`Dao.Analysis` & `QuantumOperatorLayer`（`Rank 1` `Mathlib 3`-ax）：** 作为 `14+2` 沿两阶同心提升落入连续实分析、基范空间 `BaseNormSpace`、Willems 闭环网络与有限维量子 Type I 子代数开放组件的**具体分析深顶**——未来一切高阶量子梳组合引理均直接折入 `Dao.Analysis.Operational` 与 `OpenComponent` 接口，不另建重塔；
   - **`THEWAY.md`（`【立】`）：** 永守零 Lean 锚点与 `独 ⊭`，让存在者在看清自锁（`齐同`）与复调生成（`和`）的真实几何后，自由选择让生命与未来保持敞开。

---

## 附录 · 地下岩床：全量机检锚点与公理总账 `[B1]–[B4]`

> 说明：本附录集中安放正文全部定理锚点、源码行号与公理等级（均经 [`04-adversarial-audit.md`](./04-adversarial-audit.md) 交叉核验为 `0` 死链、`0` 幻觉、`0` 错标）；`WenLi/*` 源码中沿用的早期标识符（如 `lu_*`、`.du`）仅作代码符号锚定，其正典本体概念依 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 已正名为 **`蕴`** 与 **`闻`**。

### `[B1]` 因果梳、四大断口与操作代嵌套（第一幕）
- **无自然复制与离散恢复：** `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean`)（Lift 2 `Mathlib 3`-ax）：`stoch_copy_not_natural_witness` (`L182`)、`det_copy_natural` (`L208`)、`prob_composition_not_fuzzy_max_witness` (`L228`)、`lift1_pullback_natural` (`L121`, `0`-ax)。
- **写隔离不免费（`施` 断口 B）：**
  - `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`)（`0`-ax `Init`）：`equivHom_factorizes_gui_qi_shu` (`L243`)、`ShuEmbed` (`L434`)、`ReadoutIsolated` (`L445`)、`writeIsolated_shu_transfers_law` (`L451`)、`ambient_sidechannel_refutes_naive_shu_transfer` (`L535`)；
  - `ScaleRenormalization/SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean`)（`0`-ax `Init`）：`ModularWriteIsolated` (`L71`)、`GlobalActionQuotient` (`L107`)、`passive_closed_not_entails_surgical_quotient` (`L323`)、`global_action_not_entails_modular_isolation` (`L392`)；
  - `QuantumOperatorLayer/SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean`)（`Mathlib 3`-ax）：`SectorIdx` (`L45`)、`localSubalgebra` (`L57`)、`commutantSubalgebra` (`L237`)、`centerAlgebra` (`L626`)、`typeI_commutant_eq` (`L665`)、`typeI_center_eq_span_centralProj` (`L916`)、`condExpChannel` (`L1064`)、`edgeLaw` (`L1652`)、`composedSubalgebraComponent` (`L1869`)、`commutantChannel_preserves_local` (`L1884`)、`commutant_drain_blind_to_local` (`L2345`)、`widening_subalgebra_heals_blindness` (`L2645`)、`l3_commutant_drain_viability_split` (`L2959`)、`l3_commutant_widening_heals` (`L2991`)。
- **边缘不相容大统一（断口 C）：**
  - `WenLi/GluingBundle.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean`)（`0`-ax `Init`）：`HorizonAtlas` (`L45`)、`GlobalSection` (`L61`)、`LocalTriviality` (`L83`)、`PairwiseOverlapConsistent` (`L88`)、`mobius_tricycle_locally_valid_no_global` (`L396`)、`specker_horizon_locally_valid_no_global` (`L467`)、`square_horizon_locally_valid_no_global` (`L542`)、`twisted_atlas_refutes_flat_lueV` (`L638`)、`overlap_conflict_gives_queV` (`L656`)；
  - `QuantumOperatorLayer/BellBlindness.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/BellBlindness.lean`)（`Mathlib 3`-ax）：`bell_traceDist_eq_one` (`L228`)、`bell_local_marginals_blind_and_global_orthogonal` (`L253`)、`bell_compBasis_contrasts_joint_marginal` (`L289`)、`lhv_chsh_le_two` (`L340`)、`separable_chsh_le_two` (`L440`)、`bell_chsh_eq_two_sqrt_two` (`L574`)、`bell_not_separable` (`L610`)、`tsirelson_chsh_tight` (`L864`)。
- **`子 ↔ 蕴` 操作代嵌套与护盾不对称：** `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（`0`-ax `Init`）：`zi_coherence_iff_lu_no_split` (`L392`)、`nestedPreimageFactorization` (`L498`)、`lowerFateSplitUnshieldable` (`L513`)、`mesoSplitInducesMacroSplit` (`L526`)、`staticShieldingIffTwoLevelClosed` (`L558`)、`dynamicXiangVerticalComp` (`L585`)、`verticalShieldedVsLeakedSplitWitness` (`L605`)、`CoupledZiWeb` (`L645`)、`CoupledZiWeb.toMacroZi` (`L724`)、`zi_compose_emerges_macro_zi` (`L780`)、`ziVerticalTwoStageIteration` (`L892`)、`pillarThreeTwistDefeatsMacroZi` (`L1077`)。

### `[B2]` `P1 ≡ P2` 边界与非笛卡尔共归纳（第二幕）
- **窄等价（`supply = 0`）：** [`Dao.Analysis.Operational`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean)（`Mathlib 3`-ax）：`BaseNormSpace` (`L99`)、`State` (`L241`)、`strictPosNotImpliesSeparated` (`L380`)、`PositiveUnitMap` (`L413`)、`baseSeminormDpi` (`L450`)、`dpiIsZeroSupplyDissipativity` (`L1238`)、`pairDissipativeIffNonExpansive` (`L1253`)；对应源包 `Base.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L233-L629`) 与 `DPIAsDissipation.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DPIAsDissipation.lean#L105-L179`)。
- **三大分歧带与 Zeno / 小增益：**
  - `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（`0`-ax `Init`）：`ziRetentiveReplenishPreservesFloor` (`L153`)、`ziDiscreteUnfedExhausts` (`L210`)、`ziArchimedeanUniformStepExhausts` (`L267`)、`zenoDyadicDrawInfiniteRunWitness` (`L351`)、`pillarTwoDrainDefeatsMacroZi` (`L1020`)；
  - [`Dao.Analysis.Operational`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) & `WillemsDissipative.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/WillemsDissipative.lean`)（`Mathlib 3`-ax）：`WillemsDissipative.sublevelCertifiesKernel` (`Operational.lean#L765`)、`CyclicNetwork` (`Operational.lean#L808` / `WillemsDissipative.lean#L210`)、`CyclicNetwork.toWillemsDissipative` (`Operational.lean#L852`)、`smallGainGtOneEscapes` (`Operational.lean#L1157` / `small_gain_gt_one_escapes` `WillemsDissipative.lean#L768`)、`reserve_headroom_certifies_kernel` (`WillemsDissipative.lean#L823`)、`nNodeSmallGainNetwork` (`WillemsDissipative.lean#L886`)、`nNode_small_gain_certifies_kernel` (`WillemsDissipative.lean#L921`)。
- **核心 `Gfp` 参照：** [`Dao.Core.Persistence`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（`0`-ax `Init`）：`Gfp` (`L43`)、`gfpFixed` (`L65`)、`Lfp` (`L98`)；操作效果区间定义见 `Base.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L732`) 与 [`Operational.lean`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean)。

### `[B3]` 经典投影链、Petz 恢复、无 $\Delta$ 之 `同` 与退相干界（第三幕）
- **第一降（交换/对角网关）：** `CommutingBroadcast.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean`)（`Mathlib 3`-ax）：`basisBroadcastChannel` (`L86`)、`commuting_density_broadcastable` (`L145`)、`quantum_broadcastable_iff_commute` (`L2821`)；`SharpCompatibility.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SharpCompatibility.lean`)：`sharp_joint_iff_commute` (`L243`)、`sharp_effect_joint_iff_commute_all` (`L268`)；`ClassicalFamilies.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/ClassicalFamilies.lean`)：`joint_with_basis_iff_diagonal` (`L117`)、`all_pairs_joint_iff_subsingleton` (`L196`)、**`unsharp_joint_without_commuting` (`L285`)**；`DiagonalImage.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/DiagonalImage.lean`)：`commutes_with_diagonals_iff_classical` (`L74`)。
- **第二至四降与三缝：**
  - `QuantumL3.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumL3.lean`)（`Mathlib 3`-ax）：`quantum_isSeparated` (`L130`)、`l3_no_universal_broadcasting_via_operational_dpi` (`L1014`)、`l3_commutative_recovers_l2` (`L1059`)；
  - `QuantumCommutativeBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumCommutativeBridge.lean`)（`Mathlib 3`-ax）：`diagState_traceDist_eq_tvDist` (`L55`)、`diagState_chi2_eq_pearson` (`L104`)、`kernelToKraus_applyDensity_diag` (`L239`)、`petz_specializes_to_bayes` (`L277`)、`diagonal_state_obeys_chsh_two` (`L499`)、`commutative_subalgebra_induced_openComponent` (`L536`)；
  - `SimplexBase.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/SimplexBase.lean`) & `ClassicalL2.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/ClassicalL2.lean`)（`Mathlib 3`-ax）：`classical_isSeparated`、`l2_all_effects_joint_compatible`、`l2_projective_instrument_nondisturbing`、`l2_bipartite_chsh_bounded`、`l2_universal_broadcastable`；
  - `QuantitativeLift.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/QuantitativeLift.lean`)：Lift 1（`axioms: []` `0`-ax）`boolScale` (`L60`)、`discreteDist` (`L77`)、`lift1_conservative_embedding` (`L92`)、`pullDist` (`L112`)、`lift1_pullback_natural` (`L121`)；Lift 2（`Mathlib 3`-ax）`lift2_tv_is_lift1_enrichment` (`L150`)、`lift2_dirac_eps_zero_iff_commuting` (`L247`)、`lift2_dirac_surgical_isolation_pointwise` (`L286`)、`lift2_zero_eps_recovers_exact_quotient` (`L306`)。
- **非笛卡尔 `衡`、Petz 边界与不相容逻辑：**
  - `Classicality.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean`)（`Mathlib 3`-ax）：`Effect.eval_pullback` (`L116`)、`abs_effect_diff_le_baseDist` (`L164`)、`binaryEffectCompatible_pullback` (`L235`)、`incompatible_implies_instrument_disturbs` (`L382`)；
  - `IncompatibleObservables.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean`)（`Mathlib 3`-ax）：`pauli_xz_no_joint_povm` (`L310`)、`luders_preserves_measured` (`L384`)、`luders_nondisturb_iff_commute` (`L395`)、`noncommuting_luders_disturbs` (`L510`)、`l3_pauli_not_joint_povm_compatible` (`L1019`)；
  - `PetzRecovery.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean`)（`Mathlib 3`-ax）：`petzChannel` (`L647`)、`petz_is_cptp` (`L686`)、`petz_fixes_reference` (`L698`)、`petz_condExp_exact_recovery` (`L1083`)、`petz_ampDamp_nonrecovery_witness` (`L1506`)、`barnum_knill_petz_bound` (`L1962`)、`barnum_knill_strict_suboptimality_witness` (`L2106`)、`chi2_data_processing` (`L2890`)、`traceNorm_sq_le_chi2` (`L2941`)、`classical_bayes_petz_recovery_bound` (`L3574`)、`kl_zero_exact_reversibility` (`L3684`)；反例警诫见 `PetzRecovery.lean#L36-L37` 与 `PAPER-ATTACK.md` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/PAPER-ATTACK.md#L251-L260`)。
- **退相干锚点：** `Dephasing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean`)（`Mathlib 3`-ax）：`pinch` (`L23`)、`riesz_pullback` (`L66`)、`pinched_effects_joint` (`L84`)、`recording_reduces_to_pinch` (`L97`)、`partialPinch` (`L105`)、`partial_same_diag_distance` (`L120`)、`partialPinch_zx_joint_iff` (`L143`)；`0`-ax 控制碎片见 `Becoming/Dephasing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Dephasing.lean#L97-L123`)（`controlDensity`, `recordBranch`）。

### `[B4]` 「格」四壁不可约性、母结构计数与外部开放前沿（第四至五幕）
- **墙 1 · `称`：** [`Dao.Core.Openness`](../../../formal/Dao/Core/Kernel/Openness.lean)（`0`-ax `Init`）：`gapUnsaid` (`L55`)、`Unfolds.neverReturns` (`L151`)、`sealingBlocksDiagonalExtension` (`L359`)；`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)（`0`-ax）：`StrictQuote` (`L706`)、`ge_diagonal_po_ge` (`L718`)；`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`)（`0`-ax）：`wall4_quote_sound_lift` (`L349`)、`wall4_no_self_quotedRef` (`L357`)。
- **墙 2 · `验 ⊭`：** [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`0`-ax `Init`）：`soundPrefixMonitorPassesBad` (`L69`)、`prefixMonitorRefutesClosedCert` (`L79`)；`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L471`) `wall1_prefix_split_refutes_eternal_cert`；`EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`)（`Mathlib 3`-ax）：`eps_quotient_t_step_tv_bound` (`L237`)、`concrete_eta_star_phase_witness` (`L513`)、`eps_quotient_never_certifies_eternal` (`L576`)。
- **墙 3 · `愿 / 独 ⊭`：** [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`0`-ax）：`ParamIndep.notEntails` (`L174`)；`EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L617`) `eps_quotient_not_entails_normative`；`EvaluativeFirewallBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean`)（`Mathlib 3`-ax）：`real_myopia_not_entails` (`L131`)、`real_stochastic_expected_vs_floor_reversal` (`L211`)、`quantum_local_marginal_coupled_value_blind` (`L349`)、`quantum_local_marginal_cannot_split_bell_action` (`L420`)；[`Dao.Core.Observation`](../../../formal/Dao/Core/Kernel/Observation.lean#L598-L670) `Unread` / `Locked` / `lockedStays` 与 `Becoming/ClosedCapture.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean#L389`) `lock_outlives_loss`（`0`-ax）。
- **墙 4 · `闻 [U]`：** `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L645-L701`)（`0`-ax）：`du_isolated_out` (`L677`)、`du_isolated_in` (`L680`)、`modeEffectHom_du_isolated` (`L701`)；`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean#L374`) `non_sealable_u`；`WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1389`) `linRollbackPreservesViabilityAndForkHygiene`。
- **母结构不可约独立见证与外部前沿锚点：**
  - `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`)（`0`-ax）：`scaleAdd_not_determined_by_order_witness` (`L654`)、`passiveDynamics_not_determine_intervention` (`L678`)、`valueFiber_split_witness` (`L706`)；
  - `DiscreteCausalSpacetime/CausalOrderAndProperTime.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean`)（`0`-ax `Init`）：`properTime_reverse_triangle` (`L405`)、`spacelike_no_causal_path` (`L1048`)、`spacelike_cannot_influence` (`L1089`)；
  - [`FULL-PICTURE.zh.md`](../operator-fiber-full-picture/FULL-PICTURE.zh.md#L125-L152)（加密混沌反例与 `(3+1)`D 条件窄窗）；[`Dao.Core.lean`](../../../formal/Dao/Core.lean)、[`Dao.Analysis.lean`](../../../formal/Dao/Analysis.lean)、[`THEWAY.md`](../../../THEWAY.md)、[`AGENTS.md`](../../../AGENTS.md)。
