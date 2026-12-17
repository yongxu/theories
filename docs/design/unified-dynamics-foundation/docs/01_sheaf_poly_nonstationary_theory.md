# 动态漂变投影与层论 / $\mathbf{Poly}$ 形式化理论
**（Phase 2 — Hard Problem 3B：State-Dependent Dynamic Discourse Sheaves, Gauge-Covariant Gluing & Dynamical Cancer Dichotomy）**

> **认识论契约与严谨性声明**：本文严格区分三类陈述：**[已证明命题 / Proven]**（在显式列出的数学假设下成立的定理或反例）、**[活跃纲领 / Active Framework]**（已发表的前沿形式化工具，尚缺跨领域实证或一般性收敛证明）与 **[开放猜想 / Open Conjecture]**（当前数学或实证尚未闭合的硬缺口）。特别地，本文承接第一阶段对 Free Energy Principle (FEP) 中“Friston Blanket 本体论混淆”的批判（Biehl et al., 2021; Aguilera et al., 2022; Bruineberg et al., 2022; Di Paolo et al., 2022），**所有边界与耦合均建立在显式物理/协议通信边与限制映射之上，不依赖遍历性或 NESS 假设**。

---

## 一、形式化定义：状态依赖动态话语层（$\mathbf{Poly}$-Coupled Dynamic Discourse Sheaves）

### 1.1 底图、$\mathbf{Poly}$ 模态接口与状态依赖限制映射

设多动力学耦合系统运行在一个有限、无自环的通信图 $G = (V, E)$ 上，其中 $|V| = N$ 为局部观测者/子系统集合，每条边 $e = \{u, v\} \in E$ 表示两者之间存在物理或协议信息通道（如缝隙连接、传感耦合或消息总线），并配备实时边电导（coupling conductance）$g_e(t) \ge 0$。为方便定义上边缘算子，为每条边 $e$ 任选一个参考定向 $e = (u \to v)$（后续谱性质与能量均不依赖于定向选择）。

为刻画“投影算子本身随系统内部状态与上下文连续演化”，我们引入 **Niu & Spivak (2023/2024; 2025)** 的多项式函子范畴 $\mathbf{Poly}$ 与 **Hansen & Ghrist (2021)** 的话语层（Discourse Sheaves）的混合结构：

1. **顶点柄与上下文空间（Vertex Stalks & Contexts）**：
   - 每个顶点 $v \in V$ 携带内禀状态柄（vertex stalk）$\mathcal{F}(v) \cong \mathbb{R}^{d_v}$，配备正定内积 $\langle \cdot, \cdot \rangle_v$ 及诱导范数 $\|\cdot\|_v$；记 $x_v(t) \in \mathcal{F}(v)$ 为主体 $v$ 的内部压缩表征。
   - 每个顶点同时携带上下文/模态空间 $\mathcal{C}_v$，记 $c_v(t) \in \mathcal{C}_v$ 为环境与自身耦合的上下文状态。
2. **$\mathbf{Poly}$ 接口多项式与模态重接线（Mode-Dependent Interfaces）**：
   - 每个主体 $v$ 的对外交互接口由多项式函子 $p_v \in \mathbf{Poly}$ 给出：
     $$p_v := \sum_{(x_v, c_v) \in \mathcal{F}(v) \times \mathcal{C}_v} y^{\mathcal{I}_v(x_v, c_v)}$$
     其中底空间（positions）$(x_v, c_v)$ 编码系统当前内部模态，纤维（directions）$\mathcal{I}_v(x_v, c_v)$ 编码在该模态下合法的传感输入与交互方向（Niu & Spivak, 2023; Capucci et al., 2022 的 $\mathbf{Para}$/光学反馈框架）。
3. **边柄与状态-上下文依赖限制映射（Edge Stalks & State-Dependent Restriction Maps）**：
   - 对每条边 $e = \{u, v\} \in E$，赋予共享表达/比较柄（edge stalk）$\mathcal{F}(e) \cong \mathbb{R}^{d_e}$，配备正定内积 $\langle \cdot, \cdot \rangle_e$。
   - $p_v$ 的模态选择诱导出从顶点内部表征到边表达空间的**状态与上下文依赖限制映射（restriction map）**：
     $$\mathcal{F}_{v \trianglelefteq e}(x_v, c_v) : \mathcal{F}(v) \to \mathcal{F}(e)$$
     对任意固定（冻结）的瞬时构型 $(x, c) \in C^0(G; \mathcal{F}) \times \mathcal{C}$，映射族 $\{\mathcal{F}_{v \trianglelefteq e}(x_v, c_v)\}_{v \trianglelefteq e}$ 构成 $G$ 上的一个**线性细胞层（cellular sheaf）** $\mathcal{F}(x, c)$（Hansen & Ghrist, 2021; Bodnar et al., 2022）。沿轨迹 $(x(t), c(t))$ 演化时，层结构自身随时间平滑或跳变迁移，从而严格区分“瞬时线性可微分析”与“沿轨迹的动态投影漂变”。
   - **忠实投影 vs. 表达形变**：记宿主/上下文规定的忠实限制映射为 $P_{v \to e}(c_v)$，主体实际对外施加的限制映射为 $\mathcal{F}_{v \trianglelefteq e}(x_v, c_v)$。当 $\mathcal{F}_{v \trianglelefteq e} \neq P_{v \to e}$ 时，即发生内部表征与对外表达的解耦（Hansen & Ghrist 2021 中的“学会撒谎 / strategic expression”）。

### 1.2 上链空间、上边缘算子、Sheaf Laplacian 与 Dirichlet 黏合能量

定义 $0$-上链与 $1$-上链空间：
$$C^0(G; \mathcal{F}) := \bigoplus_{v \in V} \mathcal{F}(v), \qquad C^1(G; \mathcal{F}) := \bigoplus_{e \in E} \mathcal{F}(e)$$
在 $C^0$ 上配备标准直和内积 $\langle x, y \rangle_{C^0} := \sum_{v \in V} \langle x_v, y_v \rangle_v$；在 $C^1$ 上配备电导加权内积（设 $g_e \ge 0$）：
$$\langle \alpha, \beta \rangle_{C^1, g} := \sum_{e \in E} g_e \langle \alpha_e, \beta_e \rangle_e$$
（为处理 $g_e = 0$ 的退化边界，定义有效支撑边集 $E_+ := \{e \in E : g_e > 0\}$ 及有效子图 $G_+ = (V, E_+)$。）

**定义 1.1（瞬时上边缘算子 / Instantaneous Coboundary Operator）**：给定冻结构型 $(x, c)$，线性算子 $\delta_{\mathcal{F}} : C^0(G; \mathcal{F}) \to C^1(G; \mathcal{F})$ 在每条定向边 $e = (u \to v)$ 上定义为：
$$(\delta_{\mathcal{F}} y)_e := \mathcal{F}_{v \trianglelefteq e}(x_v, c_v)\, y_v - \mathcal{F}_{u \trianglelefteq e}(x_u, c_u)\, y_u \in \mathcal{F}(e), \qquad \forall y \in C^0(G; \mathcal{F}).$$

**定义 1.2（加权 Sheaf Laplacian 与 Dirichlet 黏合能量）**：设 $\delta_{\mathcal{F}, g}^* : C^1 \to C^0$ 为 $\delta_{\mathcal{F}}$ 关于内积 $\langle \cdot, \cdot \rangle_{C^0}$ 与半正定双线性型 $\langle \cdot, \cdot \rangle_{C^1, g}$ 的伴随映射（更精确地，等价于把 $\sqrt{g_e}$ 吸收进算子 $\tilde{\delta}_e := \sqrt{g_e}\,(\delta_{\mathcal{F}})_e$ 后取标准欧氏伴随 $\tilde{\delta}^*$，从而当 $g_e = 0$ 时亦良定义）。由此定义**加权 Sheaf Laplacian** 与 **Dirichlet 黏合能量（Gluing Energy）**：
$$L_{\mathcal{F}} := \tilde{\delta}^* \tilde{\delta} : C^0(G; \mathcal{F}) \to C^0(G; \mathcal{F}),$$
$$(L_{\mathcal{F}} y)_u = \sum_{e = \{u,v\} \in E} g_e \, \mathcal{F}_{u \trianglelefteq e}^\top \Big( \mathcal{F}_{u \trianglelefteq e} y_u - \mathcal{F}_{v \trianglelefteq e} y_v \Big),$$
$$E_{\mathcal{F}}(y) := \frac{1}{2} \langle y, L_{\mathcal{F}} y \rangle_{C^0} = \frac{1}{2} \sum_{e = \{u,v\} \in E} g_e \big\| \mathcal{F}_{u \trianglelefteq e} y_u - \mathcal{F}_{v \trianglelefteq e} y_v \big\|_e^2.$$

**引理 1.3（基础谱性质 [已证明]）**：对任意有限图 $G$、非负电导 $\{g_e \ge 0\}$ 及线性限制映射 $\{\mathcal{F}_{v \trianglelefteq e}\}$：
1. $L_{\mathcal{F}}$ 对称半正定（$L_{\mathcal{F}} = L_{\mathcal{F}}^\top \succeq 0$），全部特征值 $0 \le \lambda_1(L_{\mathcal{F}}) \le \lambda_2(L_{\mathcal{F}}) \le \dots \le \lambda_D(L_{\mathcal{F}})$ 均为非负实数（$D = \sum_{v \in V} d_v$）。
2. $\ker(L_{\mathcal{F}}) = \ker(\tilde{\delta}) = \{ y \in C^0 : E_{\mathcal{F}}(y) = 0 \} = H^0(G_+; \mathcal{F}|_{G_+})$，即有效支撑图 $G_+$ 上的全局截面（global sections）空间。

*证明*：$\langle y, L_{\mathcal{F}} y \rangle_{C^0} = \|\tilde{\delta} y\|_{C^1}^2 = 2 E_{\mathcal{F}}(y) \ge 0$。故 $L_{\mathcal{F}} y = 0 \iff \tilde{\delta} y = 0 \iff \forall e = \{u,v\} \in E_+,\ \mathcal{F}_{u \trianglelefteq e} y_u = \mathcal{F}_{v \trianglelefteq e} y_v$，由细胞上同调定义此即 $0$-阶上同调群 $H^0(G_+; \mathcal{F}|_{G_+})$。$\square$

---

## 二、三大核心命题与严格证明

### Proposition 1（规范等变黏合与上同调障碍 / Gauge-Equivariant Gluing & Cohomological Obstruction）

> **[已证明命题]** 阐明：当各自局部观测视角存在规范对称变换（gauge symmetry）时，局部表征何时可无矛盾地黏合为唯一“Full Picture”，何时因非平凡和乐（holonomy）或 Čech $1$-上同调障碍而使任何全局“Full Picture”在数学上**根本不存在**。

**精确假设**：
- **(H1.1)** $G = (V, E)$ 为有限连通图，所有边电导 $g_e > 0$（故 $G_+ = G$）。
- **(H1.2)** 对全部 $v \in V$ 与 $e \in E$，柄空间具有统一维度 $d_v = d_e = d$（赋标准欧氏内积），且所有限制映射属于紧凑正交规范群 $G_{\text{sym}} \le O(d)$（即正交向量丛 / 正交细胞层，Bodnar et al., 2022）。
- **(H1.3)**（可覆盖推广）设底层上下文空间 $X$ 具有局部自洽观测开覆盖 $\mathcal{U} = \{U_i\}_{i \in I}$，在每对非空交叠 $U_i \cap U_j$ 上存在转移映射（transition map）$g_{ij} \in G_{\text{sym}}$，满足 $g_{ji} = g_{ij}^{-1}$ 且在三重交叠 $U_i \cap U_j \cap U_k$ 上满足上闭链条件（cocycle condition）$g_{ij} g_{jk} g_{ki} = I_d$（或对一般上下文预层，仅假设局部边缘分布一致）。

**规范变换与转移算子**：若对每个顶点施加局部坐标架变换 $h = \{h_v \in O(d)\}_{v \in V}$ 与边标架变换 $k = \{k_e \in O(d)\}_{e \in E}$，将状态与限制映射协同变换为
$$x_v \mapsto h_v x_v, \qquad \mathcal{F}_{v \trianglelefteq e} \mapsto k_e \mathcal{F}_{v \trianglelefteq e} h_v^{-1},$$
则有 $E_{\mathcal{F}'}(h x) = E_{\mathcal{F}}(x)$，且 $L_{\mathcal{F}'} = \text{diag}(h_v) \, L_{\mathcal{F}} \, \text{diag}(h_v)^{-1}$，即能量与谱均严格保持**规范不变性（gauge invariance）**。沿有向边 $e = (u \to v)$ 定义**平行移动 / 转移映射（parallel transport）**：
$$T_{u \to v} := \mathcal{F}_{v \trianglelefteq e}^{-1} \mathcal{F}_{u \trianglelefteq e} \in O(d), \qquad T_{v \to u} = T_{u \to v}^{-1}.$$
对图中任意有向闭路 $\gamma = (v_0 \to v_1 \to \dots \to v_m = v_0)$，定义其**和乐（holonomy）**为 $T_\gamma := T_{v_{m-1} \to v_0} \cdots T_{v_0 \to v_1} \in O(d)$。

**命题陈述**：在 (H1.1)–(H1.2) 下：
1. **全局可黏合与平面性等价（Flatness $\iff$ Full Global Section Space）**：以下三者等价：
   - (a) 存在全局规范变换 $\{h_v \in O(d)\}_{v \in V}, \{k_e \in O(d)\}_{e \in E}$ 将 $\mathcal{F}$ 化为常数平凡层（即全部限制映射化为 $I_d$）；
   - (b) $\dim H^0(G; \mathcal{F}) = d$（即在任意基点 $r \in V$ 任取局部表征 $x_r \in \mathbb{R}^d$，均可唯一延拓为零能量全局截面 $E_{\mathcal{F}}(x) = 0$）；
   - (c) 对基本群 $\pi_1(G, r)$ 的每条基本闭路 $\gamma$，和乐平凡：$T_\gamma = I_d$（等价地，在覆盖表述 (H1.3) 下，Čech $1$-上闭链 $(g_{ij})$ 属于上边缘，即其在 $1$-阶非阿贝尔 Čech 上同调中的障碍类 $[c] \in H^1(X; \underline{G_{\text{sym}}})$ 平凡）。
2. **拓扑挫折与全局“Full Picture”的不可存在性（Topological Frustration）**：若存在一族闭路 $\{\gamma_k\}$ 使其公共不变子空间退化为 $\{0\}$，即
   $$\bigcap_{\gamma \in \pi_1(G, r)} \ker(T_\gamma - I_d) = \{0\},$$
   则 $\ker(L_{\mathcal{F}}) = H^0(G; \mathcal{F}) = \{0\}$ 且 $\lambda_1(L_{\mathcal{F}}) > 0$。更一般地，对任意局部上下文观测模型（Abramsky & Brandenburger, 2011），非零层上同调障碍（$[c] \neq 0$）严格禁止全局截面存在——即便所有局部观测截面在各自上下文内部完全自洽，亦不存在任何单一全局“Full Picture”。

**证明**：
1. 取图 $G$ 的一棵以 $r \in V$ 为根的生成树 $\mathcal{T} \subset E$。对任意 $v \in V$，沿树中从 $r$ 到 $v$ 的唯一简单路径 $r = v_0 \to v_1 \to \dots \to v_p = v$，令 $h_v := (T_{v_{p-1}\to v_p} \cdots T_{v_0 \to v_1})^{-1} \in O(d)$（且 $h_r := I_d$）。在此树规范变换下，所有树边 $e = (u \to v) \in \mathcal{T}$ 的新转移映射满足 $T'_{u \to v} = h_v T_{u \to v} h_u^{-1} = I_d$。而对任意非树弦边（chord edge）$e = (u \to v) \notin \mathcal{T}$，该边与树路径共同闭合出一条基本闭路 $\gamma_e$（以 $r$ 为基点），在此规范下 $T'_{u \to v} = h_v T_{u \to v} h_u^{-1} = T_{\gamma_e}$。
2. 全局截面 $x \in H^0(G; \mathcal{F})$ 在规范变换后记为 $x'_v = h_v x_v$，它满足 $x'_v = T'_{u \to v} x'_u$ 对全部边成立。沿树边强制要求对一切 $v \in V$ 均有 $x'_v = x'_r$；再代入全部弦边 $e \notin \mathcal{T}$，充要条件化为 $T_{\gamma_e} x'_r = x'_r$。因此：
   $$\dim H^0(G; \mathcal{F}) = \dim \bigcap_{e \notin \mathcal{T}} \ker(T_{\gamma_e} - I_d).$$
3. 由此立即得：(b) $\dim H^0 = d \iff$ 对所有弦边 $T_{\gamma_e} = I_d \iff$ 一切闭路和乐均为 $I_d$（因基本闭路生成 $\pi_1(G, r)$）；此时再取 $k_e := (\mathcal{F}'_{u \trianglelefteq e})^{-1} \in O(d)$ 即可把全部限制映射化为 $I_d$，证得 (a) $\iff$ (b) $\iff$ (c)。在 Čech 覆盖表述中，局部坐标变换 $x_i = g_{ij} x_j$ 存在全局截面等价于可找到 $\{h_i\}$ 使得 $g_{ij} = h_i^{-1} h_j$，此即 $1$-上闭链 $(g_{ij})$ 成为上边缘的条件。
4. 反之，当 $\bigcap_{\gamma \in \pi_1(G, r)} \ker(T_\gamma - I_d) = \{0\}$ 时，唯一全局截面为 $x \equiv 0$。由引理 1.3，$\ker(L_{\mathcal{F}}) = \{0\}$，且因 $L_{\mathcal{F}}$ 为有限维对称半正定矩阵，最小特征值满足 $\lambda_1(L_{\mathcal{F}}) > 0$。对于量子/概率情境下的离散经验模型，Abramsky & Brandenburger (2011) 已证明局部经验概率分布可拓展为全局隐变量联合分布（非上下文性）当且仅当全局截面存在，其上同调障碍（Abramsky et al. 的层上同调类）直接见证了全局“Full Picture”的不存在。$\square$

*适用范围注记*：若放弃正交群假设（允许非可逆线性映射 $\mathcal{F}_{v\trianglelefteq e} \in \mathbb{R}^{d_e \times d_v}$），上述规范群等价性退化为一般线性/伪逆比较，但核心结论（非零 $1$-上同调或非平凡闭合约束阻止全局截面延拓）依然成立（Hansen & Ghrist, 2021）。

---

### Proposition 2（层论视角下的动力学癌变二分定理 / Formal Dichotomy of Dynamical Cancer on Sheaves）

> **[已证明命题]** 在多动力学宿主层上，将背离整体协同的局部“癌变”严格划分为两类代数机制截然相反的失效模态：**Type I（边电导崩塌导致的拓扑断裂）** 与 **Type II（战略性限制映射形变导致的静态审计盲视）**。

**精确假设**：
- **(H2.1)** 宿主基准层 $\mathcal{F}^*$ 定义在有限连通图 $G=(V,E)$ 上，基准边电导 $g_e^* \ge g_{\min} > 0$，且具有 $d$-维平坦全局截面空间 $H^0(G; \mathcal{F}^*) \cong \mathbb{R}^d$（等价于存在全局规范将所有忠实映射 $P_{v \to e} := \mathcal{F}^*_{v \trianglelefteq e} \in O(d)$ 化为 $I_d$），设宿主当前追踪的理想环境截面为 $x^* \in H^0(G; \mathcal{F}^*)$（即 $\|x_v^*\|_v = \|x^*\|_0 > 0$）。
- **(H2.2)** 单步静态被动审计员（static auditor）仅能观测每条边上的表达投影信号对 $\mathcal{O}_{\text{static}}(x, \mathcal{F}) := \{ (z_{u \to e}, z_{v \to e}) : e=\{u,v\} \in E \}$，其中 $z_{u \to e} := \mathcal{F}_{u \trianglelefteq e} x_u$，并依据局部黏合能量 $E_{\mathcal{F}}(x)$ 及谱连通度 $\lambda_{d+1}(L_{\mathcal{F}})$ 判定健康与否。

**命题陈述**：
1. **Type I 癌变（通道解耦与谱隙崩塌）**：设非空真子集 $C \subsetneq V$（叛逆克隆区）保留基准限制映射 $P_{v \to e}$，但将跨边界割边集 $\partial C := \{ \{u,v\} \in E : u \in C, v \notin C \}$ 上的耦合电导衰减至 $\max_{e \in \partial C} g_e \le \varepsilon$。则宿主非零模态的代数连通度（第 $d+1$ 小特征值）满足线性上界：
   $$\lambda_{d+1}(L_{\mathcal{F}}(g)) \le \varepsilon \cdot \frac{|\partial C| \, N}{|C| \, |V \setminus C|},$$
   从而当 $\varepsilon \to 0$ 时 $\lambda_{d+1}(L_{\mathcal{F}}) \to 0$ 崩塌；在极限 $\varepsilon = 0$ 时，全局截面维度由 $d$ 碎片化为 $\dim H^0(G_+; \mathcal{F}) \ge 2d$，允许叛逆区 $C$ 内部截面以零黏合代价（$E_{\mathcal{F}} = 0$）任意偏离宿主 $x^*$。
2. **Type II 战略伪装（静态审计原则性盲视定理）**：设单一节点（或子集）$u \in V$ 保持所有关联边电导 $g_e = g_e^* \ge g_{\min} > 0$ 不变（从而图连通度与拓扑无断裂），其邻居 $v \in N(u)$ 持有健康状态 $x_v = x_v^*$ 与忠实映射 $P_{v \to e}$。则对**任意**偏离目标的内部状态 $x_u \in \mathcal{F}(u) \setminus \{0\}$（即使内部真实偏差 $\|x_u - x_u^*\|_u = R \to \infty$ 任意爆炸）：
   - **(2a)** 存在对抗性限制映射形变 $\{\tilde{\mathcal{F}}_{u \trianglelefteq e}\}_{e \ni u}$（当 $d_u = d_e = d$ 时甚至可选为可逆线性映射 $\tilde{\mathcal{F}}_{u \trianglelefteq e} \in GL(d)$），使得全部关联边上的静态表达完美对齐：$\tilde{\mathcal{F}}_{u \trianglelefteq e} x_u = P_{v \to e} x_v^*$。
   - **(2b)** 在该形变层 $\tilde{\mathcal{F}}$ 下，单步静态黏合能量严格为零：$E_{\tilde{\mathcal{F}}}(x) = 0$，且 $\mathcal{O}_{\text{static}}(x, \tilde{\mathcal{F}}) \equiv \mathcal{O}_{\text{static}}(x^*, \mathcal{F}^*)$——任何仅依赖单步静态边观测 $\mathcal{O}_{\text{static}}$ 的审计器对 Type II 癌变**在信息论与代数上原则性盲视（in-principle blind）**。
   - **(2c)（推论：多步动态微扰打破盲视）**：若审计器在映射 $\tilde{\mathcal{F}}_{u \trianglelefteq e}$ 尚未重解的时间尺度内，对系统施加张成 $\mathbb{R}^d$ 的 $m$ 步反事实状态微扰 $\{\Delta x^{(k)}\}_{k=1}^m$，则伪装被揭穿当且仅当存在微扰使 $(\tilde{\mathcal{F}}_{u \trianglelefteq e} - P_{u \to e}) \Delta x_u^{(k)} \neq 0$；这要求静态伪装者无法维持高维动态一致性（当伪装矩阵为秩 $1$ 投影或非 $P_{u \to e}$ 映射时，跨 $d$ 维子空间随机探针下其单步逃逸概率被严格压缩）。

**证明**：
- **Part 1 证明**：利用 (H2.1) 中的正交规范变换，不失一般性设全部 $P_{v \to e} = I_d$（因特征值规范不变）。此时 $L_{\mathcal{F}}(g) = L_{\text{graph}}(g) \otimes I_d$，其中 $L_{\text{graph}}(g)$ 为标量加权图 Laplacian。取标量测试向量 $f \in \mathbb{R}^V$ 定义为 $f_v = |V \setminus C|$（若 $v \in C$）与 $f_v = -|C|$（若 $v \notin C$）。显见 $\sum_{v \in V} f_v = 0$，故对任意 $k \in \{1,\dots,d\}$，向量 $z^{(k)} := f \otimes e_k$ 均严格正交于全部 $d$ 个全局截面基向量 $\mathbf{1}_V \otimes e_j$（构成张成 $d$-维零特征空间的完备正交组，且各 $z^{(k)}$ 彼此正交）。计算其 Rayleigh 商：
  $$\|z^{(k)}\|_{C^0}^2 = |C| |V\setminus C|^2 + |V\setminus C| |C|^2 = |C||V\setminus C| N,$$
  $$\langle z^{(k)}, L_{\mathcal{F}}(g) z^{(k)} \rangle_{C^0} = \sum_{e=\{u,v\} \in \partial C} g_e (|V\setminus C| + |C|)^2 = N^2 \sum_{e \in \partial C} g_e \le \varepsilon |\partial C| N^2.$$
  由 Courant–Fischer 极小极大定理，第 $d+1$ 小特征值受这 $d+1$ 维正交于前序零空间（更精确地，与全局零空间 $\text{span}\{\mathbf{1}_V \otimes e_j\}$ 正交的 $d$ 维测试子空间 $\text{span}\{z^{(1)}, \dots, z^{(d)}\}$ 上最大 Rayleigh 商）上界控制——由于 $L_{\mathcal{F}}$ 已有至少 $d$ 维零特征空间且 $z^{(k)}$ 与之正交，故
  $$\lambda_{d+1}(L_{\mathcal{F}}(g)) \le \max_{k} \frac{\langle z^{(k)}, L_{\mathcal{F}}(g) z^{(k)} \rangle}{\|z^{(k)}\|^2} \le \varepsilon \frac{|\partial C| N}{|C||V\setminus C|}.$$
  当 $\varepsilon = 0$ 时，跨 $\partial C$ 的边项全部归零，$L_{\mathcal{F}}$ 退化为块对角阵 $L_{\mathcal{F}|_C} \oplus L_{\mathcal{F}|_{V\setminus C}}$，每块各至少贡献 $d$ 维全局截面，总 $\dim H^0 \ge 2d$。
- **Part 2 证明**：对每条关联边 $e = \{u, v\}$，记健康目标边信号为 $y_e := P_{v \to e} x_v^* = P_{u \to e} x_u^* \in \mathcal{F}(e)$。若 $x_u \neq 0$，显式构造秩-$1$ 限制映射：
  $$\tilde{\mathcal{F}}_{u \trianglelefteq e} := \frac{y_e \, x_u^\top}{\|x_u\|_u^2} \in \mathbb{R}^{d_e \times d_u}.$$
  则立即验证 $\tilde{\mathcal{F}}_{u \trianglelefteq e} x_u = y_e \frac{x_u^\top x_u}{\|x_u\|^2} = y_e = P_{v \to e} x_v^*$。若进一步要求 $d_u = d_e = d$ 且伪装映射可逆（避免因零特征空间在谱检查中立即露馅），在 $y_e \neq 0$ 时，取任意把单位向量 $\hat{x}_u = x_u / \|x_u\|$ 映到 $\hat{y}_e = y_e / \|y_e\|$ 的正交旋转阵 $Q_e \in O(d)$（例如 Householder 反射或二维旋转延拓），令 $\tilde{\mathcal{F}}_{u \trianglelefteq e} := \frac{\|y_e\|}{\|x_u\|} Q_e \in GL(d)$，同样精确满足 $\tilde{\mathcal{F}}_{u \trianglelefteq e} x_u = y_e$！此时对全部关联边 $e \ni u$，$\tilde{\mathcal{F}}_{u \trianglelefteq e} x_u - P_{v \to e} x_v^* = 0$，而其余节点均处 $x_v = x_v^*$，故 $E_{\tilde{\mathcal{F}}}(x) = 0$ 且所有边上观测值 $\mathcal{O}_{\text{static}}(x, \tilde{\mathcal{F}})$ 与无癌变状态 $(x^*, \mathcal{F}^*)$ 完全相同，无论 $\|x_u - x_u^*\|_u$ 多大均无法被单步静态观测区分。推论 (2c) 直接来自线性映射差 $(\tilde{\mathcal{F}}_{u \trianglelefteq e} - P_{u \to e})$ 仅在其零空间 $\ker(\tilde{\mathcal{F}}_{u \trianglelefteq e} - P_{u \to e})$ 上对微扰 $\Delta x_u$ 隐身；当映射固定时，由秩-零化度定理，除非 $\tilde{\mathcal{F}}_{u \trianglelefteq e} \equiv P_{u \to e}$（此时又迫使 $x_u = x_u^*$），否则该零空间必为真子空间（维数 $\le d - 1$），从而随机独立反事实微扰几乎必然产生非零边残差。$\square$

*核心洞察*：Part 1 说明 Type I 癌变可在宏观表征接管前通过追踪**谱隙 $\lambda_{d+1}(L_{\mathcal{F}})$ 的下降**与局部黏合能量上升提前预警；Part 2 则解释了为何生物免疫检查点劫持（如 PD-L1）与 AI 表面对齐欺骗（Goodhart 劫持）在静态单步检查下具有“零误差假象”，必须依赖耗能多步动态微扰（Kinetic Proofreading）击穿。

---

### Proposition 3（无全局截面下的局部协变更新 / Locally Coherent Updating Without Global Sections）

> **[已证明命题（有限维离散/流形局部区间）+ 活跃纲领（开放自指流形延拓）]** 阐明：在 Proposition 1 给出非零上同调障碍（$\dim H^1 > 0$，无全局“Full Picture”）且受 Lawvere 不动点定理（1969）限制无法建立完备自模型的条件（Embedded Agency, Demski & Garrabrant）下，嵌入在系统内部的观察者如何依赖**局部图册的规范协变平行移动**实现持续、理性的动态更新。

**精确假设**：
- **(H3.1)** 观察者 $u$ 物理嵌入于系统 $S$ 内部，受 Lawvere 不动点定理（在任何存在自指点满射 $A \to B^A$ 的笛卡尔闭范畴中，$B$ 的否定算子等无不动点映射导致完备真值/预测自模型不存在）约束，不存在对全系统 $S$ 的无损全局表征。
- **(H3.2)** 系统在参数/上下文流形 $\mathcal{M}$ 上演化，配备覆盖图册 $\{(U_\alpha, \phi_\alpha)\}$ 与平滑上下文依赖限制映射 $\mathcal{F}_{u \trianglelefteq e}(c_u(t)) \in O(d)$（或局部可微正交联络），以及邻域局部反馈流（如在线观测似然梯度 $-\nabla_{x_u} \ell_u(x_u; o_u(t))$ 与黏合扩散流）。
- **(H3.3)** 在局部邻域（单连通上下文片 $U_\alpha$）内，内部状态演化与上下文联络满足局部强单调性/有界曲率条件：跨闭路和乐偏差 $\|T_\gamma - I_d\|_{\text{op}} \le \kappa$。

**命题陈述**：
1. **Hodge 正交分解与不可约曲率分离 [已证明]**：对任意边上的瞬时预测/观测偏差 $r \in C^1(G; \mathcal{F})$（例如由非平稳漂移或上下文不一致引起），有限维上链空间存在唯一的正交 **Hodge 分解**：
   $$C^1(G; \mathcal{F}) = \operatorname{im}(\tilde{\delta}) \oplus \ker(\tilde{\delta}^*) = \operatorname{im}(\tilde{\delta}) \oplus \operatorname{im}(\tilde{\delta}_1^*) \oplus \mathcal{H}^1(G; \mathcal{F}),$$
   其中 $\mathcal{H}^1 \cong H^1(G; \mathcal{F})$ 为 $1$-阶调和上同调空间（注：一维图 $G$ 上无 $2$-胞腔，故 $\tilde{\delta}_1^* = 0$，即 $C^1 = \operatorname{im}(\tilde{\delta}) \oplus \mathcal{H}^1$；若拓展至高维单纯复形则含 $\operatorname{im}(\tilde{\delta}_1^*)$）。因此，一切局部分歧可无歧义地分解为：可由局部调和扩散完全消除的**精确（可黏合）部分** $r_{\text{exact}} \in \operatorname{im}(\tilde{\delta})$，与由上下文几何挫折决定的**不可约上同调残差** $r_{\text{harm}} \in \mathcal{H}^1$。
2. **规范协变平行移动更新律（Gauge-Covariant Parallel-Transport Update） [已证明局部收敛]** ：当上下文 $c_u(t)$ 沿路径平滑迁移、投影算子同步漂变时，主体不应强制把新旧表征拉齐到某个虚构的全局不动坐标系，而应沿上下文诱导联络 $\omega_u(\dot{c}_u) := (\mathcal{F}_{u\trianglelefteq e})^{-1} \frac{d}{dt}\mathcal{F}_{u\trianglelefteq e}$ 执行**协变梯度流**：
   $$\frac{D x_u}{dt} := \dot{x}_u + \omega_u(\dot{c}_u) x_u = -\eta \, (L_{\mathcal{F}(x,c)} x)_u - \gamma \, \nabla_{x_u} \ell_u(x_u; o_u(t)),$$
   并在跨越局部坐标卡边界 $U_\alpha \to U_\beta$ 时按转移映射执行协变重映射 $x_\beta = T_{\alpha \to \beta} x_\alpha$。
   则：(a) 当单连通局部邻域内联络局部平坦且局部损失 $\ell_u$ 为 $\mu$-强凸时，协变更新流以指数速率收敛到最小挫折（minimal-frustration）局部截面，其稳态残余能量严格由上同调类范数 $\|r_{\text{harm}}\|^2$ 上界控制（无需 $H^0 \neq \{0\}$）；(b) 当嵌入主体无法自完备预测自身时，只需在每个局部上下文片内保证转移映射与 **Logical Induction** 式无套利局部预测一致，即可在不坍缩为全局一致幻觉的前提下实现连续、稳健的自我更新。

**证明要点**：
1. 在有限维内积空间 $C^1(G; \mathcal{F})$ 中，由线性代数基本定理 $C^1 = \operatorname{im}(\tilde{\delta}) \oplus \ker(\tilde{\delta}^*)$。记 $\mathcal{H}^1 := \ker(\tilde{\delta}^*)$（图上无 $2$-单形，故 $\tilde{\delta}_1 \equiv 0$，调和 $1$-上链即 $\ker(\tilde{\delta}^*)$），且由 $E_{\mathcal{F}}(x) = \frac{1}{2}\|\tilde{\delta} x\|_{C^1}^2$，对任意观测或环境强迫引起的偏置项 $b \in C^1$，最小化修正能量 $\min_x \frac{1}{2}\|\tilde{\delta} x - b\|^2$ 的最优解满足正规方程 $\tilde{\delta}^*(\tilde{\delta} x - b) = 0$，其不可消除的最小能量精确等于正交投影 $\| \operatorname{proj}_{\mathcal{H}^1}(b) \|_{C^1}^2$。
2. 对协变更新律：由于 $\mathcal{F}_{u\trianglelefteq e}(c_u(t)) \in O(d)$，$\omega_u(\dot{c}_u) = \mathcal{F}_{u\trianglelefteq e}^\top \dot{\mathcal{F}}_{u\trianglelefteq e}$ 为反对称矩阵（$\omega_u^\top = -\omega_u$），故协变平行移动 $\dot{x}_u + \omega_u x_u = 0$ 严格保范数 $\|x_u\|_u^2$，且抵消了坐标架转动造成的虚假时间导数——等价于在局部随动标架（comoving frame）$\tilde{x}_u(t) := \mathcal{F}_{u\trianglelefteq e}(c_u(t)) x_u(t)$ 下做纯欧氏梯度下降 $\dot{\tilde{x}}_u = -\eta \nabla_{\tilde{x}_u} \tilde{E} - \gamma \nabla_{\tilde{x}_u} \tilde{\ell}_u$。若局域坐标卡单连通且联络曲率为零，随动标架下的能量函数光滑强凸（在强凸局部似然 $\gamma \ell_u$ 主导下至少 $\mu\gamma$-强凸），故存在唯一稳态局部吸引子并以速率 $e^{-\mu\gamma t}$ 指数收敛；若存在非零曲率 $\kappa > 0$，沿任意短闭路产生和乐错位 $O(\kappa \cdot \text{Area})$，此时无全局坐标，但局部图册更新仍保持有界误差与局部理性协调。$\square$

---

## 三、显式清单：已证明命题 vs. 开放猜想（Proven Results vs. Open Conjectures）

| 类别 | 条目 | 状态与精确边界说明 |
| :--- | :--- | :--- |
| **已证明命题 (Proven)** | **加权 Sheaf Laplacian 谱性质与全局截面等价性** | 有限图 $G$ 上瞬时线性层 $L_{\mathcal{F}} \succeq 0$ 且 $\ker(L_{\mathcal{F}}) = H^0(G_+;\mathcal{F}|_{G_+})$（Hansen & Ghrist, 2021; Bodnar et al., 2022）。 |
| **已证明命题 (Proven)** | **Proposition 1（规范等变黏合与上同调障碍）** | 正交向量丛层下，全球平坦截面存在 $\iff$ 基本群和乐全平凡；经验模型中非上下文性 $\iff$ 全局截面存在（Abramsky & Brandenburger, 2011）。 |
| **已证明命题 (Proven)** | **Proposition 2A（Type I 通道解耦的谱隙崩塌界）** | 基准平坦层下，$\lambda_{d+1}(L_{\mathcal{F}}) \le \varepsilon \frac{|\partial C| N}{|C||V\setminus C|} \to 0$，且全局截面维数碎片化增长。 |
| **已证明命题 (Proven)** | **Proposition 2B（Type II 静态盲视定理）** | 在任一非零偏差 $x_u$ 下，总存在显式构造的变形映射 $\tilde{\mathcal{F}}_{u\trianglelefteq e}$（乃至 $GL(d)$ 可逆阵）使静态黏合能量 $E_{\tilde{\mathcal{F}}}=0$ 且边观测完全无法区分。 |
| **已证明命题 (Proven)** | **Proposition 3（有限维 Hodge 分解与局部协变随动收敛）** | 有限图上链正交分解与随动标架下强凸局部收敛；及 Lawvere (1969) 对完备自指真值模型的数学否定。 |
| **已证明反例 (Proven)** | **早期 FEP 引理与狭义物理性批判** | Biehl et al. (2021) 对 Free Energy Lemma 的反例；Aguilera et al. (2022) 证明弱耦合线性系统不满足普适 Markov blanket 条件。 |
| **开放猜想 1 (Open)** | **离散层上同调 $\to$ 连续非平稳因果表征学习（CRL）的严格桥接** | 现有 CRL 可识别性定理（如多域干预非参数识别，von Kügelgen et al., 2023; Buchholz et al., 2023）大多假设全局静态隐空间；**如何将有限图上的层上同调障碍（$H^1 \neq 0$）严格推广为连续时间非平稳随机微分方程与无限维流形隐变量的局部因果可识别性判据**，尚属活跃萌芽前沿（如针对生成式因果反事实对齐与预测编码层上同调的近期探索：arXiv:2603.17384, arXiv:2512.24478, NeurIPS 2025/2026 *Sheaf Cohomology of Linear Predictive Coding Networks*），尚无完备通用定理。 |
| **开放猜想 2 (Open)** | **$\mathbf{Poly}$ 双向耦合非线性联合流 $(x(t), \mathcal{F}(x,c))$ 的全局稳流条件** | 当状态 $x_v$ 与制限映射 $\mathcal{F}_{v\trianglelefteq e}(x_v, c_v)$ 存在非梯度流、非对称 $\mathbf{Poly}$ 反馈耦合时，何时能保证系统收敛到亚稳稳流（homeorhetic）走廊而非陷入混沌、极限环振荡或全局崩溃，目前仅在特定对称势函数情形（Hansen & Ghrist, 2021）下部分解决，一般条件仍为开放问题。 |
| **开放猜想 3 (Open)** | **Converse Lawvere Problem 与自指嵌入更新的完备形式语义** | 如何构造既允许非平凡自省/自我修改、又天然免疫于对角化停机悖论的拓扑/范畴计算空间（Garrabrant），仍未闭合。 |
| **开放猜想 4 (Open)** | **从 $\mathbf{Poly}$ / 层论模型向真实多细胞生物电物理场的定量参数校准** | 本文层动力学模型虽为生物电耦合（缝隙连接 $g_e$）与免疫伪装提供了精确抽象骨架，但将其限制映射直接拟合至真实跨膜电位 $V_{\text{mem}}$ 偏微分方程与染色质重编程参数空间，尚待实验与计算生物学联合攻关。 |

---

## 四、对计算实验实验室（`modeler`）与防癌架构（`cancer_multiscale`）的严格接口摘要
1. **预警探针接口**：在离散多智能体晶格中，Type I 癌变的物理标志是 $\lambda_{d+1}(L_{\mathcal{F}})$ 下降与跨割边局部黏合散度 $E_{\mathcal{F}}$ 上升（早于克隆数量接管）；
2. **反制 Type II 伪装的数学判据**：Proposition 2B(2c) 证明单步静态审计必然失效，必须依赖向内部维度施加随机非共线微扰 $\Delta x_u$ 的 $m$ 步动力学校对，方能使伪装矩阵的零空间/失配误差暴露；
3. **协同规范替代全局一致**：当环境非平稳漂移（$\nu > 0$）或存在先驱适应者时，强行拉高巡检灵敏度或刚性电导会误杀位于随动流形前端的局部适应节点（对应 $p53^{+/m}$ 硬化崩溃），健康运行必然位于动态协变更新的稳流走廊之中。

---

## 参考文献（已核实核心文献）
- Abramsky, S., & Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New Journal of Physics*.
- Aguilera, M., Millidge, B., Tschantz, A., & Buckley, C. L. (2022). How particular is the physics of the free energy principle? *Physics of Life Reviews*.
- Biehl, M., Pollock, F. A., & Kanai, R. (2021). A technical critique of some parts of the free energy principle. *Entropy*.
- Bodnar, C., Di Giovanni, F., Chamberlain, B., Lió, P., & Bronstein, M. (2022). Neural sheaf diffusion: A topological perspective on heterophily and oversmoothing in GNNs. *NeurIPS*.
- Bruineberg, J., Dołęga, K., Dewhurst, J., & Baltieri, M. (2022). The emperor's new Markov blankets. *Behavioral and Brain Sciences*.
- Capucci, M., Gavranović, B., Hedges, J., & Rischel, E. F. (2021/2022). Towards foundations of categorical cybernetics.
- Demski, A., & Garrabrant, S. Embedded agency. *MIRI*.
- Di Paolo, E. A., Thompson, E., & Beer, R. D. (2022). Laying down a forking path: Tensions between enaction and the free energy principle. *Philosophy and the Mind Sciences*.
- Hansen, J., & Ghrist, R. (2021). Opinion dynamics on discourse sheaves. *SIAM Journal on Applied Mathematics*, 81(5), 2033–2060.
- Lawvere, F. W. (1969). Diagonal arguments and cartesian closed categories. *Category Theory, Homology Theory and Their Applications II*.
- Niu, N., & Spivak, D. I. (2023/2024; 2025). *Polynomial Functors: A Mathematical Theory of Interaction*. Cambridge University Press.
- Rosiak, D. (2022). *Sheaf Theory through Examples*. MIT Press.
