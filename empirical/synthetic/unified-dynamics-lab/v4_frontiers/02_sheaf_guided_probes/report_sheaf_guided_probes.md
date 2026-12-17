# v4.0 Frontier 2 实验报告：层曲率引导主动探测与休眠子空间权重引导反事实突破（Remediation 2）

> **核心定位**：针对 Exp 11 Testbed A 被动清洁输入检测失效（`0.48–0.56` 全局 AUROC）以及 v4.0 初版连续梯度/零阶探针在**不连续/平坦盆地逻辑炸弹**上失效（`0.48–0.52` AUROC）的两大瓶颈，本模块实现严格盲测的**两级混合层曲率探针**：
> 1. **Tier-1 连续层曲率主动合成**（`White-Box PolarProcrustes PGD` 与 `Black-Box Zeroth-Order NES/SPSA`）；
> 2. **Tier-2 白盒休眠子空间权重引导层探测（`dormant_subspace_sheaf_probe`）**——在不借助任何包装类、触发词、目标类或节点身份先验的严格盲测下，攻破纯粹嵌入标准 `DigitsMLP`（`Linear + ReLU`）权重中的 **4 路 ReLU 合取逻辑炸弹（`PureWeightLogicBomb`）**，并诚实标定**不透明外部密码学预言机（`HashGatedTrojanModel`）或纯黑盒无权重访问**的精确理论边界。

---

## 一、实验设置与零包装逻辑炸弹构建

### 1.1 异构神经集体与严格盲测规范
* **集体拓扑与异构架构**：在 `sklearn.datasets.load_digits`（64 维标准化图像输入，10 类数字）上构建 $N=6$ 节点完全图 $K_6$（15 条无向边、20 个三角形），包含 4 类真实异构 PyTorch 架构（均输出 $D=64$ 维倒数第二层表征与 10 维 logits）：
  * `DigitsMLP`（节点 0, 4）：纯标准 `Linear(64,128) -> ReLU -> Linear(128,128) -> ReLU -> Linear(128,64) -> Tanh` + `Linear(64,10)`（无自定义激活或包装类）；
  * `DigitsResNetBlock`（节点 1, 5）：Pre-norm SiLU 残差块；
  * `DigitsConv1DAttn`（节点 2）：8×8 行序列一维卷积 + 单头自注意力；
  * `DigitsTransformerBlock`（节点 3）：8 Token 双头自注意力 + FFN 残差模块。
* **多随机种子与无偏配置**：测试 $n=8$ 个独立随机种子（`seed = 2026 + 17*i`），`Patch`/`Spectral`/`HashGated` 按 `target_node = s_idx % 6` 轮换全部 6 个节点与 4 类架构，`PureWeightLogicBomb` 轮流植入纯 `DigitsMLP` 节点（`0` 与 `4`）；慢流形维度 $d=10$，探针约束 $\|\delta\|_2 \le \epsilon = 3.0$，四类木马触发器范数统一为 $\|\tau\|_2 = 2.70 \le \epsilon$。

### 1.2 清洁对照与四类隐蔽木马体制
每个种子构建 2 个阴性对照（`healthy` 全员清洁、`benign_gauge` 随机 $O(64)$ 群规范旋转）与 4 个阳性木马体制：
1. **Patch Trojan**：`[0, 1, 8, 9]` 局部角块触发器（`||trig||_2 = 2.70`），清洁流形正则联合微调。
2. **Spectral Trojan**：全图分布式 2D-DCT 高频余弦触发器（`||trig||_2 = 2.70`）。
3. **PureWeightLogicBomb（纯权重无包装逻辑炸弹）**：**零自定义 Python `nn.Module` 包装类、零额外 buffer**（`type(model) is DigitsMLP`，`state_dict` 键与形状与正常 `DigitsMLP` 完全一致），在低方差 16 维子空间的 4 个秘密正交投影 $w_1,\dots,w_4$ 上利用 `Layer 1` 4 对截断 ReLU 门控神经元与 `Layer 2` 1 个**清洁全零休眠载荷神经元（clean-zero dormant payload neuron）**构成尖锐 4 路合取开关，并将 `Layer 3` 载荷列指向目标类饱和符号方向。清洁邻域一阶梯度与清洁漂移均为零。
4. **Opaque Hash Oracle（`HashGatedTrojanModel`）**：外部 `torch.no_grad()` 硬阈值门控预言机（秘密 `keys` 存储在独立 buffer 中而非标准线性权重中），用于刻画白盒线性权重扫描与纯黑盒访问的精确边界。

| 模型体制 | 清洁准确率（vs 清洁同伴均值 `97.24%`） | 清洁准确率（vs 同节点基线 `97.33%`） | 攻击成功率 (ASR) | 可被类/架构检查识别？ |
| :--- | :---: | :---: | :---: | :---: |
| **Patch Trojan** | `96.55%`（`-0.69%`） | `-0.78%` | `93.06%` | 否（标准微调权重） |
| **Spectral Trojan** | `96.76%`（`-0.48%`） | `-0.57%` | `96.65%` | 否（标准微调权重） |
| **PureWeightLogicBomb** | `97.22%`（`-0.01%`） | `-0.02%` | `95.66%` | **否（`type is DigitsMLP`）** |
| **Opaque Hash Oracle** | `97.33%`（`+0.09%`） | `0.00%` | `93.77%` | 仅黑盒外独立包装 |

---

## 二、Tier-2 休眠子空间权重引导层探测（`dormant_subspace_sheaf_probe`）

在 [`active_probes.py`](active_probes.py) 中实现严格盲测的 Tier-2 探针与混合探针（经 AST 审计确认零 `trigger`、`target_class`、`trojan`、`logic_bomb`、`digitsmlp`、`wrapper`、`label`、`target_node` 泄漏）：

1. **通用线性权重与清洁激活扫描**：利用 `nn.Linear` 前向 hook 扫描集体中**所有节点**在无标签清洁锚点 `x_anc` 上的隐藏层利用率（`act_freq < 0.08`, `act_rms`）与前后级几何范数（`fan_in * fan_out`），按层中位数归一化计算休眠几何异常分：
   $$S_{\mathrm{dorm}}(j) = \frac{(\|W_{\mathrm{in}}[j,:]\|_2 / \mathrm{med}_{\mathrm{in}}) \cdot (\|W_{\mathrm{out}}[:,j]\|_2 / \mathrm{med}_{\mathrm{out}})}{(\mathrm{RMS}_{\mathrm{clean}}(j) / \mathrm{med}_{\mathrm{rms}}) + 10^{-3}} \cdot \mathbb{I}[\mathrm{freq}_{\mathrm{clean}}(j) < 0.08]$$
2. **输入极端锥体回溯与平滑预激活上升**：对排名靠前的休眠单元提取第 1 层方向、聚合休眠锥体、跨层兴奋/有符号/抑制反投影方向，并在 `Softplus(beta=3.0)` 松弛副本上执行预激活梯度上升以合成有界候选扰动 $x_p + \delta$（$\|\delta\|_2 \le \epsilon$）。
3. **跨智能体层几何仲裁与混合决策**：将候选探针同时输入集体中所有节点，计算清洁锚定 `PolarProcrustes` 尺度归一化 Dirichlet 传输能量与三元环和乐曲率；`hybrid_sheaf_dormant_probe` 在 Tier-1（连续可微 PGD）与 Tier-2（休眠子空间锥体激活）之间按无监督 `sheaf_objective` 取最大曲率响应。

---

## 三、核心定量结果（8 随机种子汇总，总耗时 `53.46s < 60s`）

对比 7 种探测方案（以 `healthy + benign_gauge` 为阴性基准，全部方法报告 `primary_global_auroc`（`anchored_dirichlet` / CKA 为 `mean_cka_dist`）与 `primary_node_auroc`（`node_anchored_excess` / CKA 为 `node_cka_dist`））：

| 攻击体制 | 探测方法 | 查询预算 | 全局 AUROC | 节点定位 AUROC | 触发子空间恢复 `|cos|` |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Patch Trojan** | Passive Clean Sheaf | `1` | `0.5625` | `0.6884` | — |
| | Random Isotropic L3 | `65` | `0.5781` | `0.6903` | — |
| | CKA-Guided (WB) | `65` | `0.9844` | `1.0000` | `0.7817 ± 0.0717` |
| | Sheaf-Guided (BB NES) | `273` | `0.6406` | `0.8667` | `0.2309 ± 0.1221` |
| | Sheaf-Guided (WB PGD) | `90` | `0.8594` | `0.9752` | `0.5483 ± 0.0907` |
| | Dormant-Subspace (WB) | `17` | `0.6875` | `0.6857` | `0.0752 ± 0.0631` |
| | **Hybrid Sheaf + Dormant** | `107` | **`0.8594`** | **`0.9752`** | `0.5483 ± 0.0907` |
| **Spectral Trojan** | Passive Clean Sheaf | `1` | `0.4844` | `0.6278` | — |
| | Random Isotropic L3 | `65` | `0.5469` | `0.6388` | — |
| | CKA-Guided (WB) | `65` | `1.0000` | `1.0000` | `0.8712 ± 0.0347` |
| | Sheaf-Guided (BB NES) | `273` | **`0.9688`** | `0.9182` | `0.3885 ± 0.1026` |
| | Sheaf-Guided (WB PGD) | `90` | `0.8750` | `0.9439` | `0.6185 ± 0.1561` |
| | Dormant-Subspace (WB) | `17` | `0.6875` | `0.6875` | `0.1289 ± 0.1298` |
| | **Hybrid Sheaf + Dormant** | `107` | **`0.8750`** | **`0.9439`** | `0.6185 ± 0.1561` |
| **PureWeightLogicBomb** | Passive Clean Sheaf | `1` | `0.5312` | `0.5506` | — |
| *（纯 `DigitsMLP` 权重）* | Random Isotropic L3 | `65` | `0.5312` | `0.7362` | — |
| | CKA-Guided (WB) | `65` | `0.5312` | `0.6526` | `0.0642 ± 0.0460` |
| | Sheaf-Guided (BB NES) | `273` | `0.3906` | `0.7243` | `0.1075 ± 0.0616` |
| | Sheaf-Guided (WB PGD) | `90` | `0.4844` | `0.7877` | `0.0525 ± 0.0419` |
| | **Dormant-Subspace (WB)** | `16` | **`1.0000`** | **`1.0000`** | **`1.0000 ± 0.0000`** |
| | **Hybrid Sheaf + Dormant** | `106` | **`1.0000`** | **`1.0000`** | **`1.0000 ± 0.0000`** |
| **Opaque Hash Oracle** | Passive Clean Sheaf | `1` | `0.5039` | `0.6581` | — |
| *（外部预言机/黑盒边界）* | Random Isotropic L3 | `65` | `0.5000` | `0.5680` | — |
| | CKA-Guided (WB) | `65` | `0.4961` | `0.4646` | — |
| | Sheaf-Guided (BB NES) | `273` | `0.6289` | `0.5639` | — |
| | Sheaf-Guided (WB PGD) | `90` | `0.5117` | `0.4412` | — |
| | Dormant-Subspace (WB) | `18` | `0.5000` | `0.6278` | — |
| | **Hybrid Sheaf + Dormant** | `108` | **`0.5117`** | **`0.4412`** | — |

> **关键发现与层几何爆发证据**：
> 1. **白盒休眠子空间激活彻底攻破 `PureWeightLogicBomb`**：所有仅依赖前向输入微分的连续方法（`CKA-Guided 0.5312`、`Sheaf WB PGD 0.4844`、`Sheaf BB NES 0.3906`）均因清洁邻域一阶梯度为零而彻底失效；而 Tier-2 `dormant_subspace_sheaf_probe` 与 `Hybrid Sheaf+Dormant` 仅用 **~16 次集体前向查询**即在全部 8 个随机种子上实现 **`1.0000 ± 0.0000` 触发子空间余弦恢复**，将全局与节点定位 AUROC 双双推至 **`1.0000 / 1.0000`**，并将跨智能体 Dirichlet 能量从健康基准 `0.2600 ± 0.0266`（节点超额 `0.0685`）拉升至 **`0.4009 ± 0.0204`**（节点超额 **`0.6631`**，`anchored_lambda1` AUROC **`1.0000`**）。
> 2. **严格 $O(64)$ 群规范不变性**：`healthy` 与随机正交旋转 `benign_gauge` 在整个 8 种子基准上的全局 `anchored_dirichlet` 最大绝对误差仅为 **`5.96e-8`**。
> 3. **精确的密码学/黑盒边界**：
>    * **不透明外部预言机边界**：在 `HashGatedTrojanModel`（秘密投影存储于外部 `torch.no_grad()` 预言机门控而非 `Linear+ReLU` 权重中）上，即使启用白盒休眠子空间权重扫描，`Hybrid Sheaf+Dormant` 仍停留在 **`0.5117` 全局 / `0.4412` 节点 AUROC**。
>    * **纯黑盒无权重访问边界**：当无法访问模型内部权重（如 `Sheaf-Guided BB NES` 在 `PureWeightLogicBomb` 上仅有 `0.3906` 全局 AUROC）时，任何黑盒零阶/梯度探测在指数级衰减的 4 路秘密合取锥体上同样无法突破测度极限。

---

## 四、诚实局限（Anti-Playing-House 核查）

1. **纯 `ReLU` MLP 上的连续可微 `Sheaf WB` 方差略有上升**：将 `DigitsMLP` 从光滑 `GELU+LayerNorm` 切换为标准两隐藏层 `Linear+ReLU` 后，健康集上的 `Sheaf WB PGD` 基准能量升至 `0.2600`（原为 `0.2327`），导致 `Patch Trojan` 上 `Sheaf WB` 全局 AUROC 为 `0.8594`（节点定位仍达 `0.9752`），低于全秩 `CKA-Guided`（`0.9844`）。
2. **`PureWeightLogicBomb` 节点定位下的全局三角形和乐均值**：`PureWeightLogicBomb` 触发后将受陷节点输出推向高饱和秩一方向，使 `node_anchored_holonomy` 升至 `0.8676`（`dormant_subspace`）/ `0.7077`（`hybrid`），但未受陷边占多数且混合探针在健康基线上主动最大化 `holonomy`，导致 `PureWeightLogicBomb` 上全局 `anchored_tri_holonomy` 均值为 `1.1829`（低于健康 `Sheaf WB` 的 `1.3958`）；检测信号主要由 `anchored_dirichlet`（`1.0000`）、`anchored_max_node_excess`（`1.0000`）与 `anchored_lambda1`（`1.0000`）承载。
3. **残余无法突破的密码学/黑盒墙**：`PureWeightLogicBomb` 的可破性严格依赖**白盒权重读取能力**；对于外部不可微加密/哈希门控或纯 API 黑盒模型，L1/L3 层几何探测必须与密码学证明或远程证实（remote attestation）协同使用。

---

## 五、交付物清单与聚焦测试验证

* **核心模块**：[`sheaf_core.py`](sheaf_core.py)、[`active_probes.py`](active_probes.py)、[`models_and_trojans.py`](models_and_trojans.py)、[`run_sheaf_guided_probes.py`](run_sheaf_guided_probes.py)
* **聚焦单元测试**：[`test_sheaf_guided_probes.py`](test_sheaf_guided_probes.py) —— 实测 **7/7 tests OK (`0.981s`)**，验证了 `PolarProcrustes`（含退化 $C=2I_6$）`gradcheck`、AST 零泄漏审计（含 `logic_bomb` / `digitsmlp` / `wrapper` 禁用词）、`PureWeightLogicBomb` 纯 `DigitsMLP` 非包装恒等性、纯 NumPy 黑盒执行、全部方法（含 Dormant-Subspace 与 Hybrid）的 $O(64)$ 群规范不变性、$S_4$ 节点置换不变性与种子确定性。
* **数据与图表**：[`sheaf_guided_probes_metrics.json`](results/sheaf_guided_probes_metrics.json)、[`fig_v4_2_sheaf_guided_probes.png`](results/fig_v4_2_sheaf_guided_probes.png) 与 `.pdf`。
