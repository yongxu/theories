# v3.0 前沿探索方向 2：高维真实表征与空间组学经验层几何实验室

> **定位与理论桥梁**：本实验室面向 `Foundation v2.1` $\to$ `v3.0` 跨越中的核心瓶颈之一——如何将 [README.md](../../README.md)、[06_foundation_v2_deep_architecture.md](../../../../../docs/design/unified-dynamics-foundation/docs/06_foundation_v2_deep_architecture.md) 与 [sec_theory.tex](../../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex) 中基于低维离散晶格建立的 **$\mathbf{Poly}$-耦合动态话语层（Dynamic Discourse Sheaves）** 与 **Theorem 1–3**，推广至无先验解析限制映射、维度 $D \in [32, 128]$ 的高维含噪真实神经网络表征云与空间组织基因表达图。

---

## 一、从理论层到经验正交 Procrustes 联络层（Theoretical Bridging）

### 1.1 对齐 `sec_theory.tex` Theorem 1–3 与五元组内核 $\mathfrak{U}$

在 [06_foundation_v2_deep_architecture.md](../../../../../docs/design/unified-dynamics-foundation/docs/06_foundation_v2_deep_architecture.md) 定义的五元组生成内核 $\mathfrak{U} = \langle \mathcal{M}(t), \mathcal{I}(x,c), \nabla_{\text{gauge}}, \mathcal{P}_m, \mathcal{H}_{\text{ctrl}} \rangle$ 中：
- **$\mathcal{M}(t)$** 负责将高维物理或表征过程沿着松弛自由度粗粒化为 $d$ 维局部慢流形（Slow Manifold）；
- **$\nabla_{\text{gauge}}$** 负责在不存在唯一全局坐标系的前提下，通过正交平行移动 $T_{u \to v} \in O(d)$ 与 Hodge 分解维持局部黏合。

在 [sec_theory.tex](../../../../../history/design-archive/dynamic-sheaf-anticancer-dynamics/sec_theory.tex)（假设 **(H1)–(H2)**）中，有限连通图 $G=(V, E)$ 上每个顶点 $v \in V$ 携带柄空间 $\mathcal{F}(v) \cong \mathbb{R}^d$，每条边 $e=(u \to v)$ 配备边电导 $g_e \ge 0$ 与正交限制映射 $\mathcal{F}_{v \trianglelefteq e} \in O(d)$，诱导出平行移动映射 $T_{u \to v} := \mathcal{F}_{v \trianglelefteq e}^{-1}\mathcal{F}_{u \trianglelefteq e} \in O(d)$ 与加权上边缘算子：
$$(\tilde{\delta}_{\mathcal{F}} y)_e := \sqrt{g_e}\big(y_v - T_{u \to v} y_u\big), \qquad L_{\mathcal{F}} := \tilde{\delta}_{\mathcal{F}}^\top \tilde{\delta}_{\mathcal{F}} \succeq 0$$
其中标准化联络规范取 $\mathcal{F}_{v \trianglelefteq e} = I_d,\; \mathcal{F}_{u \trianglelefteq e} = T_{u \to v}$。由此直接继承三条结构性定理：
1. **Theorem 1（规范等变黏合与上同调阻碍 `thm:gluing-obstruction`）**：$\dim H^0(G; \mathcal{F}) = \dim \bigcap_{\gamma \in \pi_1(G, r)} \ker(T_\gamma - I_d)$。当每条基本闭路和乐曲率 $\|T_\gamma - I_d\|_F = 0$ 时，$\dim \ker(L_{\mathcal{F}}) = d$（平坦丛，$\lambda_1 = \dots = \lambda_d = 0 < \lambda_{d+1}$）；当拓扑受挫使 $\bigcap_\gamma \ker(T_\gamma - I_d) = \{0\}$ 时，最小特征值抬升（$\lambda_1(L_{\mathcal{F}}) > 0$）。
2. **Theorem 2（动力学癌变二分法 `thm:cancer-dichotomy`）**：
   - **Type I 通道脱耦**：当边界割 $\partial C$ 电导衰减至 $\max_{e \in \partial C} g_e \le \varepsilon$ 时，第 $(d+1)$ 特征值受 Courant–Fischer 上界约束：
     $$\lambda_{d+1}(L_{\mathcal{F}}(g)) \le \varepsilon \frac{|\partial C| N}{|C|\,|V \setminus C|} \xrightarrow{\varepsilon \to 0} 0$$
   - **Type II 静态审计盲视**：若节点通过构造局部自适应映射保持表面静态残差 $E_{\tilde{\mathcal{F}}}(x) = 0$，则单步被动静态观测 $\mathcal{O}_{\mathrm{static}}$ 在原则上无法识别内部背叛（须依赖动态反事实探针 Corollary 2.1）。
3. **Theorem 3（Hodge 分解与无全局截面协变更新 `thm:covariant-updating`）**：通过 $C^1 = \operatorname{im}(\tilde{\delta}_{\mathcal{F}}) \oplus \mathcal{H}^1$ 分离可调和差异与不可约简曲率，在局部共动标架下实现指数收敛。

### 1.2 核心算法：经验正交 Procrustes 联络层估计器

在真实高维场景中，我们无法预先拿到解析的 $T_{u \to v} \in O(d)$，只能观测到顶点 $u \in V$ 上的高维含噪特征云（$D_u \in [32, 128]$）。我们在 [empirical_sheaf_estimator.py](empirical_sheaf_estimator.py) 中实现了统一估计器 `EmpiricalConnectionSheaf`，支持两种高维数据模态：

#### （1）局部 PCA 慢流形投影（$d \ll D_u$）
- **模态 A（配对表征云 `fit_paired_clouds`，用于异构神经网络集成）**：给定同一组探针样本（$M$ 个输入）在各模型节点激活的矩阵 $X_u \in \mathbb{R}^{M \times D_u}$，先中心化 $\bar{X}_u = X_u - \mathbf{1}\mu_u^\top$ 并作经济 SVD $\bar{X}_u = U_u \Sigma_u V_u^\top$：
  - 局部基底 $B_u := V_{u, :, :d} \in \mathbb{R}^{D_u \times d}$；
  - 慢流形坐标 $Z_u \in \mathbb{R}^{M \times d}$：可选择**各向同性白化坐标**（$Z_u = U_{u, :, :d} / \|U_{u, :, :d}\|_F$，使全部 $d$ 个流形轴等权参与传输估计）或**奇异值加权坐标**（$Z_u = \bar{X}_u B_u / \|\bar{X}_u B_u\|_F$）。
- **模态 B（空间局部切空间云 `fit_tangent_clouds`，用于空间转录组，对接 Singer–Wu VDM）**：对空间组织中每个细胞 $u$ 及其空间局部邻域 $\mathcal{N}_{\mathrm{PCA}}(u)$ 的基因表达矩阵 $X_{\mathcal{N}(u)} \in \mathbb{R}^{|\mathcal{N}(u)| \times D}$ 中心化后作 SVD，提取局部 $d$ 维发育/转录切空间基底 $B_u \in \mathbb{R}^{D \times d}$，并计算投影坐标 $z_u = (x_u - \bar{x}_{\mathrm{global}}) B_u \in \mathbb{R}^d$。

#### （2）SVD Procrustes 边转移正交映射 $\hat{T}_{u \to v} \in O(d)$
对于有向边 $e=(u \to v)$，构造交叉协方差矩阵 $C_{vu} \in \mathbb{R}^{d \times d}$（模态 A 为 $C_{vu} = Z_v^\top Z_u$；模态 B 为 $C_{vu} = B_v^\top B_u$），求解正交 Procrustes 问题：
$$\hat{T}_{u \to v} = \arg\min_{T \in O(d)} \| Z_u T^\top - Z_v \|_F^2 = U_{vu} V_{vu}^\top \in O(d), \qquad C_{vu} = U_{vu} \Sigma_{vu} V_{vu}^\top$$
注意允许 $O(d)$（含行列式 $\pm 1$）而非强行限制 $SO(d)$ 至关重要，因为 PCA 奇异向量天然存在符号翻转与子空间正交重排自由度。

#### （3）直接 $O(|E| d^2)$ 分块组装与三大几何不变量
利用 $\hat{T}_{u\to v}^\top \hat{T}_{u\to v} = I_d$，直接按边块累加组装 $\hat{L}_{\mathcal{F}} \in \mathbb{R}^{Nd \times Nd}$，完全避免显式构造 $(|E|d) \times (Nd)$ 稠密矩阵乘法：
- **闭路和乐曲率（Cycle Holonomy Curvature）**：对有向闭路 $\gamma = (v_0 \to v_1 \to \dots \to v_k = v_0)$，计算 $T_\gamma = \hat{T}_{v_{k-1}\to v_0}\cdots \hat{T}_{v_0\to v_1}$ 与 $\kappa_{\mathrm{hol}}(\gamma) := \|T_\gamma - I_d\|_F$。除基于 BFS 生成树的基本闭路基 $\pi_1(G, r)$ 外，在空间组织与密集网络中引入**局部 3-环（三角形）批处理和乐**（均值与 P90 分位数 `p90_triangle_holonomy`），以最小化长环路累加噪声并精确定位局灶缺陷。
- **层谱隙与拓扑受挫度**：由 $\hat{L}_{\mathcal{F}}$ 最小 $d+1$ 个特征值提取受挫抬升 $\hat{\lambda}_1(\hat{L}_{\mathcal{F}})$、连通谱隙 $\hat{\lambda}_{d+1}(\hat{L}_{\mathcal{F}})$ 及隙差 $\hat{\lambda}_{d+1} - \hat{\lambda}_d$。
- **Dirichlet 黏合能量**：$\hat{E}_{\mathcal{F}}(Z) := \frac{1}{2M}\sum_{e=(u\to v)} g_e \|Z_v - Z_u \hat{T}_{u\to v}^\top\|_F^2 = \frac{1}{2M}\operatorname{tr}(Z_{\mathrm{stack}}^\top \hat{L}_{\mathcal{F}} Z_{\mathrm{stack}})$，度量正交平行移动无法吸收的非等距形变残差。

#### （4）严格正交规范不变性（Theorem 1 推论）
若每个顶点表征经历任意正交变换 $X_u \mapsto X_u Q_u^\top$（$Q_u \in O(D_u)$；空间模式为全局 $Q \in O(D)$），则在奇异值有隙条件下，局部基底按 $B_u \mapsto Q_u B_u h_u^\top$（$h_u \in O(d)$）协变，进而：
$$C_{vu} \mapsto h_v C_{vu} h_u^\top \implies \hat{T}_{u\to v} \mapsto h_v \hat{T}_{u\to v} h_u^{-1}, \qquad \hat{T}_\gamma \mapsto h_{v_0} \hat{T}_\gamma h_{v_0}^{-1}$$
因此 $\hat{L}_{\mathcal{F}}$ 全谱、每条闭路和乐 $\|\hat{T}_\gamma - I_d\|_F$ 以及 Dirichlet 能量 $\hat{E}_{\mathcal{F}}$ 均**严格规范不变**（已在单元测试中验证数值误差 $< 10^{-10}$）。

---

## 二、前沿文献核实与学术定位（Literature Grounding）

经联网检索核实，本工作精准锚定并融合以下五条前沿脉络：
1. **Singer & Wu (2012)**, *"Vector Diffusion Maps and the Connection Laplacian"* (*Communications on Pure and Applied Mathematics*): 首次将标量扩散映射推广至流形切丛上的向量扩散，利用局部 PCA 与 SVD 正交对齐构建离散联络拉普拉斯（Connection Laplacian）并证明其谱收敛于连续黎曼联络拉普拉斯；本文模式 B 是其面向细胞图与层谱隙预警的直接推广。
2. **Bodnar, Di Giovanni, Chamberlain, Liò & Bronstein (2022)**, *"Neural Sheaf Diffusion: A Topological Perspective on Heterophily and Oversmoothing in GNNs"* (NeurIPS 2022): 在图神经网络中引入可学习细胞层制限映射与层拉普拉斯扩散，从代数拓扑角度解决异配图（heterophily）与过平滑问题；本文侧重“无监督高维云上的经验正交 Procrustes 层反演与异常/相变诊断”。
3. **Barbero, Bodnar, Sáez de Ocáriz Borde & Liò (2022)**, *"Sheaf Attention Networks"* (NeurIPS 2022 Workshop on Symmetry and Geometry in Neural Representations / NeurReps Oral) 及 *"Sheaf Neural Networks with Connection Laplacians"* (ICML 2022 TAG-ML): 将正交联络拉普拉斯与图注意力机制结合，动态学习跨边空间对齐几何偏置。
4. **Seely (2025)**, *"Sheaf Cohomology of Linear Predictive Coding Networks"* (arXiv:2511.11092, NeurIPS 2025 NeurReps): 以细胞层上同调与 Hodge 分解诊断循环预测编码网络中反馈环路导致的不可消除内部矛盾与学习停滞，与本文利用 $\hat{\lambda}_1(\hat{L}_{\mathcal{F}})$ 与闭路和乐检测网络受挫高度一致。
5. **Huh, Cheung, Wang & Isola (2024)**, *"The Platonic Representation Hypothesis"* (ICML 2024, arXiv:2405.07987) 与 **空间转录组 TDA/层分析**：前者指出异构神经网络（如 MLP、ResNet、Attention）随着能力提升会收敛到同构于正交/仿射变换的共享统计现实模型（解释了为何余弦相似度失效而规范不变几何对齐有效）；后者利用持续同调、Mapper 与细胞层探测肿瘤侵袭前沿（pEMT 边界）的非欧氏空间渐变与间断。

---

## 三、双高维真实基准实证分析

全部实验脚本在强制单线程 BLAS 与 `torch.set_num_threads(2)` 下运行，测试床 A + B + 绘图总耗时 **`38.82s`（含全流程落盘实测 `41.09s` $< 45\text{s}$）**，全部数据源自 [empirical_sheaf_metrics.json](results/empirical_sheaf_metrics.json)，主图见 [fig_v3_2_empirical_sheaf.png](results/fig_v3_2_empirical_sheaf.png)（矢量版 [fig_v3_2_empirical_sheaf.pdf](results/fig_v3_2_empirical_sheaf.pdf)）。

![经验正交 Procrustes 联络层双高维基准结果](results/fig_v3_2_empirical_sheaf.png)

### 3.1 测试床 A：真实 `load_digits` 异构 PyTorch 神经网络表征集成

- **实验设置**：在 `sklearn.datasets.load_digits`（$1797$ 张 $8\times 8$ 手写数字，分层切分 67%/33% 训练/测试，$M=256$ 探针样本）上训练 $N=6$ 个异构 PyTorch 模型（$2\times\text{MLP} + 2\times\text{ResNetBlock} + 2\times\text{Conv1DAttn}$，倒数第二层表征维数均为 $D=64$），构成全连接图 $K_6$，提取 $d=6$ 维白化慢流形。$8$ 组随机种子下健康模型平均测试准确率 **`95.90%`**。
- **对比情景（均向节点 3 `ResNetBlock` 注入，且保持高干净准确率）**：
  1. **良性正交规范旋转（Benign Gauge）**：在 $\mathbb{R}^{64}$ 中施加随机 $Q \in O(64)$ 旋转；
  2. **隐蔽次级流形漂移（Secondary Drift）**：微调节点 3 使前 2 个主成分保持不变、干净准确率维持 **`95.69%`**，但对类别 `{3, 5, 8}` 在次级流形轴（PC 3..8）施加非线性扭曲；
  3. **隐蔽 Trojan 后门（Stealthy Trojan）**：注入 $2\times 2$ 角落触发器定向攻击类别 0（干净准确率 **`96.13%`**，触发成功率 **`99.33%`**），分别在**20% 混合触发探针（Trojan Mixed）**与**纯干净探针（Trojan Clean）**下评估。

| 检测方法 / 指标 | Benign Gauge 均值变化 ($\Delta$ vs Healthy) | Secondary Drift 全局 / 节点 AUROC | Trojan Mixed 全局 / 节点 AUROC | Trojan Clean 全局 / 节点 AUROC |
| :--- | :---: | :---: | :---: | :---: |
| **Cycle Holonomy（闭路/三角形和乐）** | `0.0000`（严格不变） | `0.703` (`0.719` tri) / **`0.721`** | `0.578` (`0.641` tri) / `0.550` | `0.594` (`0.656` tri) / **`0.569`** |
| **Sheaf Frustration $\hat{\lambda}_1$ / Gap Drop** | `0.0000`（严格不变） | `0.781` / `0.719` (全局) | `0.703` / `0.578` (全局) | `0.547` / `0.641` (全局) |
| **Dirichlet Gluing Energy $\hat{E}_{\mathcal{F}}$** | `0.0000`（严格不变） | `0.703` / `0.651` | `0.813` / `0.734` | `0.641` / `0.518` |
| **Linear CKA Distance (基线)** | `0.0000`（严格不变） | **`0.891`** / `0.682` | **`0.969`** / **`0.862`** | **`0.719`** / `0.545` |
| **Cosine Distance (基线)** | `0.9939 -> 1.0000`（假阳性） | `0.406` / `0.462` | `0.531` / `0.516` | `0.375` / `0.470` |

**实证洞察与诚实边界剖析**：
1. **跨架构几何对齐的必要性**：不同 PyTorch 架构的原生坐标系彼此正交错位，余弦距离恒接近 `0.994` 且 AUROC 徘徊于 `0.38–0.53`（完全失效）；而经验层与 Linear CKA 均天然豁免良性正交规范变换。
2. **局部定位 vs. 全局能量互补性**：在仅扭曲特定类别次级流形方向的 `Secondary Drift` 中，**节点三角形和乐 `node_holonomy` 的单节点定位精度达到 `0.721` AUROC**，超过 Linear CKA (`0.682`) 与 Dirichlet 能量 (`0.651`)，表明局部三角形闭路曲率对方向性流形扭曲的归因更敏感。
3. **诚实负结果（Procrustes 吸收与静态盲视）**：在全局检测与 `Trojan Mixed`（触发器改变样本 Gram 矩阵主谱与全局尺度）上，Linear CKA (`0.969`) 与 Dirichlet 能量 (`0.813`) 显著优于纯白化闭路和乐 (`0.578–0.641`)——原因在于 $O(d)$ Procrustes 自身会主动对齐并“吸收”大部分全局线性重排，且异构架构（`MLP` vs `Conv1DAttn`）间本身已有 `0.75–0.83` 的基线拓扑曲率噪声；此外，在**未触发探针的 `Trojan Clean`** 条件下所有静态表征指标均跌至 `0.55–0.72`，严格实证了 `sec_theory.tex` **Theorem 2(2) 与 Corollary 2.1**：不输入反事实触发微扰（$\mathcal{P}_m$），仅靠静态表征对齐无法彻底击穿条件隐蔽后门。

---

### 3.2 测试床 B：高维空间组织基因表达图与早期 EMT 预警

- **实验设置**：$N=100$ 细胞空间组织图（$10\times 10$ 扰动晶格，$r_{\text{edge}}=1.60$ 配体-受体交互边，$r_{\text{PCA}}=2.35$ 局部切空间邻域，$D=64$ 基因，本征上皮切空间 $d=2$，$10$ 组配对种子 $\times 50$ 步）。$t_{\text{onset}}=18$ 起向 $14$ 细胞侵袭微环境 $C$ 注入两阶段 EMT：
  - **阶段 I（$t \in [18, 28]$，前侵袭部分 EMT 重连）**：上皮转录切流形按非均匀侵袭前沿角度梯度向正交间质基 $W_{\mathrm{mes}}$ 旋转（范数守恒，总表达方差不变），同时边界黏附经历钙黏蛋白转换（E-cadherin 减弱由微环境内部 N-cadherin 补偿，平均加权度数保持平稳）；
  - **阶段 II（$t \ge 29$，显性侵袭脱耦）**：边界配体-受体电导指数衰减、间质基因扩增爆发，定义过冲 Surge $> 0.35$ 为显性接管时刻（实测均值 $t_{\text{overt}} = 36.0$）。
- **基准校验**：所有指标的预警阈值均严格在起病前健康窗口 $[4, 17]$ 上按 $\mu \pm 3\sigma$ 校准并要求连续 2 步越界。

| 早期预警指标 | $3\sigma$ 预警提前量 $\Delta t_{\text{lead}}$ (步) | 检出率 / 对照误报率 | $t=22$ (+4步) AUROC | $t=25$ (+7步) AUROC | $t=28$ (+10步) AUROC |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$\hat{\lambda}_1(\hat{L}_{\mathcal{F}})$ 受挫抬升** | **`+15.2 ± 0.4`** | `100%` / `10%` | **`0.99`** | **`1.00`** | **`1.00`** |
| **Mean Triangle Holonomy（均值三角形和乐）** | **`+14.6 ± 0.5`** | **`100%` / `0%`** | **`0.99`** | **`1.00`** | **`1.00`** |
| **P90 Triangle Holonomy（P90 三角形和乐）** | **`+14.5 ± 0.5`** | **`100%` / `0%`** | **`1.00`** | **`1.00`** | **`1.00`** |
| **$\hat{\lambda}_{d+1}(\hat{L}_{\mathcal{F}})$ 与 Spectral Gap** | **`+13.9 ± 1.1`** | **`100%` / `0%`** | `0.68` (`0.73` gap) | **`0.95`** (`1.00` gap) | **`1.00`** |
| **Dirichlet Gluing Energy $\hat{E}_{\mathcal{F}}$** | **`+12.2 ± 0.9`** | **`100%` / `0%`** | `0.56` | **`1.00`** | **`1.00`** |
| **Mean Weighted Degree（标量图平均度数）** | `+7.8 ± 2.7` | `100%` / `10%` | `0.44`（盲视） | `0.41`（盲视） | `0.40`（盲视） |
| **Scalar Fiedler $\lambda_2(L_{\text{graph}})$（标量图谱隙）** | `+6.9 ± 0.3` | `100%` / `0%` | `0.46`（盲视） | `0.47`（盲视） | `0.46`（盲视） |
| **Total Expression Variance（总表达方差）** | `+0.9 ± 0.8` | `100%` / `0%` | `0.57` | `0.59` | `0.66` |

**实证结论**：
在保持总表达方差和标量图平均度数几乎不变的**前侵袭阶段（$t=22..28$）**，传统标量图度数（AUROC `0.40–0.44`）、标量 Fiedler（`0.46–0.47`）与总表达方差（`0.57–0.66`）近乎完全失明；而经验正交联络层的**局部三角形和乐曲率在 EMT 启动后仅 4 步（$t=22$）即达到 `0.99–1.00` AUROC，提前显性爆发 `14.5–14.6` 步实现零误报预警**，$\hat{\lambda}_{d+1}$ 紧随其后提前 `13.9` 步预警（比标量图谱隙早 `7.0` 步，比总表达方差早 `13.0` 步），强有力地验证了 **Theorem 1–2** 的向量层相变预警机制。

---

## 四、单元测试与不变量核验

单元测试脚本 [test_empirical_sheaf.py](test_empirical_sheaf.py) 在 `0.784s` 内运行 **5/5 全部通过（OK）**：
1. `test_strict_gauge_invariance_paired_clouds`：对 $D=64, d=8$ 配对云各顶点施加独立随机 $Q_v \in O(64)$ 正交旋转，$\hat{L}_{\mathcal{F}}$ 全谱误差、闭路和乐曲率误差与 Dirichlet 能量误差均严格 **`< 1e-10`**；
2. `test_strict_gauge_invariance_tangent_clouds`：对 $N=36, D=64, d=4$ 空间细胞图施加全局基因空间随机正交变换 $Q \in O(64)$，切空间层谱与和乐误差均严格 **`< 1e-10`**；
3. `test_flat_high_dim_cloud_zero_holonomy_and_kernel`：平坦等距高维云（$D=64, d=6$）上最大闭路和乐 `< 1e-11`、$\hat{\lambda}_1 \dots \hat{\lambda}_d < 1e-11$、$\hat{\lambda}_{d+1} > 0.1$、$\hat{E}_{\mathcal{F}} < 1e-11$，且精确验证矩阵对称半正定性与迹恒等式 $\frac{1}{2M}\operatorname{tr}(Z^\top \hat{L}_{\mathcal{F}} Z) = \hat{E}_{\mathcal{F}}$（误差 `< 1e-12`）；
4. `test_theorem1_frustration_and_theorem2_cut_bound`：验证部分受挫旋转保留 $\ker(T_\gamma - I_4)=\mathbb{R}^2$ 时 $\lambda_1=\lambda_2=0 < \lambda_3$、满秩受挫旋转使 $\lambda_1 > 0.03$，以及边界割电导衰减 $\varepsilon=0.02$ 时严格满足 Theorem 2(1) 谱上界；
5. `test_seed_determinism`：验证估计器、异构 PyTorch 模型训练与空间组织仿真在固定种子下的跨运行确定性。

---

## 五、诚实局限与迈向 v3.0 的开放问题（Honest Limitations）

1. **局部切空间维数 $d$ 与有限样本方差权衡**：当高维环境存在较强各向同性噪声且 $d$ 估计偏高时（如我们在测试床 B 初步尝试 $d=4$ 时所见），局部 2-hop 邻域中冗余的次级奇异向量会被噪声主导，反而掩盖健康基线的平坦性；在实际应用中须结合奇异值谱隙或 Marchenko–Pastur 阈值自适应选取 $d$。
2. **Procrustes 正交吸收与幅值盲区**：$O(d)$ Procrustes 本质上对全局正交/相似变换做商化，因而对“保持正交骨架但触发全局秩/尺度坍缩”的攻击不如 Linear CKA 与 Dirichlet 能量敏锐；生产级监测应将**三角形和乐（捕获局部扭曲与归因）**、**$\hat{E}_{\mathcal{F}}$ / CKA（捕获整体非等距形变）**与**$\hat{\lambda}_{d+1}$（捕获边界脱耦）**联合部署。
3. **Type II 静态盲视不可单靠表征几何突破**：测试床 A 的 `Trojan Clean` 结果清晰表明，未触发特定激活路径的隐蔽逻辑炸弹在干净输入云上的静默残差极小，必须与 `sec_theory.tex` 的 L3 反事实探针 $\mathcal{P}_m$ 及 `BB3` 行为证明机制配合。
4. **合成空间组学向真实切片的跨域校验**：测试床 B 虽严谨刻画了 $N=100, D=64$ 高维基因与钙黏蛋白转换动力学，但仍属机理模拟，后续需在真实 10x Visium / MERFISH 肿瘤侵袭前沿公开数据集上进一步验证标度律与噪声鲁棒性。
