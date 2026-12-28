# Option B · Stage-0 数学草图与先驱去重门禁：耦合存活性边界（`ANSWERED_STOP_PRIOR_ART`）

> **日期**：2026-12-28 · **候选**：`B1`（耦合存活性与早于峰值的不可逆退出点，相对 `B2`、`B3` 为三者中最强且唯一直接修补 `RevisionAffordabilityUnderDrift.lean` 中 `shareAfter` 忽略 `base` 断口的候选）· **最终门禁裁决**：**`ANSWERED_STOP_PRIOR_ART`**（不新增 Lean 形式化文件；停工依据立足于教科书存活性方法与 [`RL-03`](../RED-LINES.zh.md#rl-03)，不夸称对 B1/B2/B3 所有变体构成逐字完全覆盖）。  
> **纪律**：本页仅记录 Option B 的 Stage-0 桌面证明草图、`RL-01` 前提账本与文献/仓内去重；不修改任何 `.lean`、`docs/design/README.md`、`docs/LOOP.md`、`formal/*`、`wen/*`、`mirror/*` 或 `empirical/*`。

---

## §1 一页严格数学证明草图（候选 `B1` · 连续时间耦合存活性 ODE）

### 1.1 状态空间、动力学、信息流与因果策略量化

为正面修补 [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) 中 `shareAfter c s a := s.share + c.expand * biasAfter s a - c.pressure`（$\partial \text{share}'/\partial \text{base} = 0$）的物理脱耦缺口，构造连续时间状态 $(x_s, x_h, m) \in \mathbb{R} \times \mathbb{R} \times \{0, 1\}$（子系统相对地位 $x_s$、共享宿主储量 $x_h$、对齐模式 $m=0$ 已对齐 / $m=1$ 未对齐），生存约束集：
$$K := \bigl\{(x_s, x_h) \in \mathbb{R}^2 : x_s \ge s_{\min},\ x_h \ge h_{\min}\bigr\}.$$

外生常参数满足 $r, \alpha, \kappa, \gamma, p > 0$，$\sigma > r$，$c_{\mathrm{rev}} \ge 0$，$\bar{u} \ge r/\alpha$，$\tau \ge 0$，且处于**耦合存活性区间**：
$$\gamma \cdot \frac{r}{\alpha} < p \iff \gamma r < \alpha p.$$

**已知初态、隐含环境与观测过滤**：初态 $(x_s(0), x_h(0)) \in K$ 对策略已知；隐含环境状态 $w \in \{0, 1\}$（$w=0$ 未切换 / $w=1$ 自 $t=0$ 起切换）在 $[0, \tau)$ 上产生完全相同的观测前缀 $y(t) = \mathrm{false}$，仅在 $t \ge \tau$ 显现 $y(t) = (w = 1)$。**关键假设**：观测过滤在 $[0, \tau)$ 上**屏蔽 $x_h(t)$（及其导数 $\dot{x}_h(t)$）与 $w$**（否则因果策略可由已知初态与 $\dot{x}_h$ 即时反推 $w$）；同时策略已知动力学参数与自身历史控制。

**因果策略类 $\Pi_{\mathrm{causal}}$**：任一因果策略 $\pi = (u_\pi, t_{r,\pi})$ 将截至 $t$ 的观测前缀映射为局部可积控制 $u_\pi \in L^1_{\mathrm{loc}}([0,\infty), [0, \bar{u}])$（必要性证明实际上对任意 $u \in L^1_{\mathrm{loc}}([0,\infty), [0, \infty))$ 均成立）与停时修订时刻 $t_{r,\pi} \in [0, \infty]$。于是对所有 $\pi \in \Pi_{\mathrm{causal}}$，在 $t < \tau$ 上 $w=0$ 与 $w=1$ 的 $(u_\pi(t), \mathbf{1}_{t_{r,\pi} \le t})$ 必须恒等（控制至多差一零测集）。

**微分动力学（显式宿主→自我耦合 $\frac{\partial \dot{x}_s}{\partial x_h} = \kappa > 0$）**：
- 修订前（$m=1$，$t < t_r$）：
  $$\dot{x}_h = r - \alpha u(t) - w \sigma, \qquad \dot{x}_s = \kappa(x_h - h_{\min}) + \gamma u(t) - p.$$
- 一次性修订（$t = t_r$，若发生）：瞬时宿主代价跳跃 $x_h(t_r^+) = x_h(t_r^-) - c_{\mathrm{rev}}$，$x_s(t_r^+) = x_s(t_r^-)$，转入 $m=0$。
  - 在 $w=1, m=0$ 下：$\dot{x}_h = r - \alpha u(t)$，$\dot{x}_s = \kappa(x_h - h_{\min}) + \gamma u(t) - p$。
  - 在 $w=0, m=0$ 下：过早修订进入不可逆耗散（对应 [`VoluntaryRelease.lean`](../../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) 中 `prematureDrain > 0`）：$\dot{x}_h \le -\sigma_0 < 0$。

定义稳态宿主盈余阈值与恢复赤字函数：
$$h^* := h_{\min} + \frac{p - \gamma(r/\alpha)}{\kappa} > h_{\min}, \qquad \Delta s(h) := \begin{cases} \dfrac{\kappa}{2r}(h^* - h)^2 + \dfrac{\gamma}{\alpha}(h^* - h), & h < h^*, \\ 0, & h \ge h^*. \end{cases}$$
**正则性说明**：$\Delta s$ 在 $\mathbb{R}$ 上连续、全局凸、局部 Lipschitz，并在 $(-\infty, h^*)$ 上严格递减且严格为正（$\Delta s'(h) = -\frac{\kappa}{r}(h^* - h) - \frac{\gamma}{\alpha} < -\frac{\gamma}{\alpha}$）；但在 $h = h^*$ 处存在一阶导数**折点（kink）**：$\Delta s'(h^{*-}) = -\frac{\gamma}{\alpha} < 0 = \Delta s'(h^{*+})$。因此后文涉及 $\Delta s(x_h(t))$ 的求导均在 $x_h(t) < h^*$ 的开区域内（或以绝对连续性在几乎处处意义下）进行。

---

### 1.2 核心命题与逐步证明骨架

**定理 A（对齐后精确抛物存活性核 $\mathrm{Viab}_0(K)$）**：在 $w=1, m=0$ 且 $r,\alpha,\kappa,\gamma,p > 0$、$\gamma r < \alpha p$、$\bar{u} \ge r/\alpha$ 下：
$$\mathrm{Viab}_0(K) = S_0 := \bigl\{(x_s, x_h) \in K : x_s - s_{\min} \ge \Delta s(x_h)\bigr\}.$$
（必要性甚至对任意无界局部可积非负控制 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$ 成立。）

- **充分性（$S_0 \subseteq \mathrm{Viab}_0(K)$）**：采用分段常值反馈 $u^*(x_h) = 0$（当 $x_h < h^*$）及 $u^*(x_h) = r/\alpha$（当 $x_h \ge h^*$），均在 $[0, \bar{u}]$ 内。直接写出唯一闭环绝对连续解（无需额外依赖 switching-surface ODE 存在性定理）：
  1. 若 $x_h(0) \ge h^*$：令 $u \equiv r/\alpha$，则 $x_h(t) \equiv x_h(0) \ge h^* > h_{\min}$，$\dot{x}_s(t) = \kappa(x_h(0) - h^*) \ge 0$，故 $(x_s(t), x_h(t)) \in K$ 永久成立。
  2. 若 $x_h(0) \in [h_{\min}, h^*)$：设 $T^* = (h^* - x_h(0))/r > 0$。令 $u(t) = 0$（$t < T^*$）及 $u(t) = r/\alpha$（$t \ge T^*$），则宿主轨线唯一给出为
     $$x_h(t) = \min\!\bigl(x_h(0) + rt,\ h^*\bigr),$$
     子系统轨线在 $t \le T^*$ 时为 $x_s(t) = x_s(0) + (\kappa(x_h(0) - h_{\min}) - p)t + \frac{1}{2}\kappa rt^2$，在 $t > T^*$ 时为常值 $x_s(T^*)$。在 $[0, T^*)$ 上 $x_h(t) < h^*$，沿轨对 $B_0(t) := x_s(t) - s_{\min} - \Delta s(x_h(t))$ 求导：
     $$\dot{B}_0(t) = \bigl(\kappa(x_h - h_{\min}) - p\bigr) + \left(\frac{\kappa}{r}(h^* - x_h) + \frac{\gamma}{\alpha}\right)r = \kappa(h^* - h_{\min}) + \frac{\gamma r}{\alpha} - p = 0.$$
     由连续性延拓至 $t = T^*$，得 $x_s(t) - s_{\min} = B_0(0) + \Delta s(x_h(t)) \ge \Delta s(x_h(t)) \ge 0$；在 $t = T^*$ 处抵达 $(x_s(T^*), h^*) \in K$，此后永久保持常值。
- **必要性（$\mathrm{Viab}_0(K) \subseteq S_0$）**：取 $(x_s(0), x_h(0)) \in K \setminus S_0$，则必有 $x_h(0) \in [h_{\min}, h^*)$ 且 $\varepsilon := -B_0(0) > 0$。反设存在 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$ 使绝对连续解 $(x_s, x_h)$ 全程留在 $K$。在 $x_h(t) < h^*$ 上，因 $\Delta s$ 局部 Lipschitz，$B_0$ 绝对连续且 a.e. 满足：
  $$\dot{B}_0(t) = \underbrace{\kappa(h^* - h_{\min}) + \frac{\gamma r}{\alpha} - p}_{=\,0} + \underbrace{\gamma u(t) - \frac{\gamma}{\alpha}\alpha u(t)}_{=\,0} - \frac{\alpha\kappa}{r}(h^* - x_h(t))u(t) \le 0.$$
  1. 若存在首达时间 $T := \inf\{t \ge 0 : x_h(t) \ge h^*\} < \infty$，则 $T > 0$、$x_h(T) = h^*$ 且 $[0, T)$ 上 $x_h < h^*$，积分得 $x_s(T) - s_{\min} = B_0(T) \le B_0(0) = -\varepsilon < 0$，矛盾。
  2. 故全程 $x_h(t) \in [h_{\min}, h^*)$ 且 $B_0(t) \le -\varepsilon$，从而 $\Delta s(x_h(t)) \ge x_s(t) - s_{\min} - B_0(t) \ge \varepsilon$。令 $\eta_0 := \min\!\bigl(h^* - h_{\min},\, \varepsilon / [\frac{\kappa}{2r}(h^* - h_{\min}) + \frac{\gamma}{\alpha}]\bigr) > 0$，由二次式单调性必有 $h^* - x_h(t) \ge \eta_0$ 对所有 $t \ge 0$ 成立。
  3. 于是 a.e. $\dot{B}_0(t) \le -\frac{\alpha\kappa}{r}\eta_0 u(t)$。对 $[0, T]$ 积分并利用 $B_0(T) = x_s(T) - s_{\min} - \Delta s(x_h(T)) \ge -\Delta s(h_{\min})$，得 $\alpha\int_0^T u(t)\,dt \le \frac{r\,\Delta s(h_{\min})}{\kappa\eta_0}$。代入 $x_h(T) = x_h(0) + rT - \alpha\int_0^T u(t)\,dt$，取 $T > \frac{h^* - x_h(0)}{r} + \frac{\Delta s(h_{\min})}{\kappa\eta_0} > 0$ 即得 $x_h(T) > h^*$，矛盾。 $\square$

---

**定理 B（修订前存活性核 $\mathrm{Viab}_1(K)$ 的精确分界 $\alpha\kappa c_{\mathrm{rev}} \lesseqgtr \sigma\gamma$）**：定义 $B_1(t) := x_s(t) - s_{\min} - \Delta s(x_h(t) - c_{\mathrm{rev}})$ 与平移集合：
$$S_1 := \bigl\{(x_s, x_h) \in K : x_h \ge h_{\min} + c_{\mathrm{rev}} \land x_s - s_{\min} \ge \Delta s(x_h - c_{\mathrm{rev}})\bigr\}.$$
在 $w=1, m=1$（$\sigma > r$）下，在 $x_h - c_{\mathrm{rev}} < h^*$ 开区域内沿任意 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$ 有 a.e.：
$$\dot{B}_1(t) = \left(\kappa c_{\mathrm{rev}} - \frac{\sigma\gamma}{\alpha}\right) - \frac{\kappa}{r}\bigl(h^* - x_h(t) + c_{\mathrm{rev}}\bigr)\bigl(\sigma + \alpha u(t)\bigr).$$
1. **当 $\alpha\kappa c_{\mathrm{rev}} \le \sigma\gamma$ 时，即时修订支配，精确成立 $\mathrm{Viab}_1(K) = S_1$**（含 $c_{\mathrm{rev}} = 0$ 特例）。
   - 充分性：取 $t_r = 0$ 即落入 $S_0 = \mathrm{Viab}_0(K)$。
   - 必要性：因 $\dot{x}_h = r - \sigma - \alpha u \le -(\sigma - r) < 0$，不修订必在有限时间 $\le (x_h(0) - h_{\min})/(\sigma - r)$ 穿破 $h_{\min}$；若 $x_h(0) < h_{\min} + c_{\mathrm{rev}}$，任何 $t_r \ge 0$ 均导致 $x_h(t_r^+) < h_{\min}$；若 $x_h(0) \in [h_{\min} + c_{\mathrm{rev}}, h^* + c_{\mathrm{rev}})$ 且 $B_1(0) < 0$，则因 $x_h(t)$ 严格递减，全程 $x_h(t) < h^* + c_{\mathrm{rev}}$ 且 $\dot{B}_1(t) < 0$ a.e.，故任何 $t_r > 0$ 都有 $B_0(t_r^+) = B_1(t_r^-) < B_1(0) < 0$，落出 $S_0$。
2. **当 $\alpha\kappa c_{\mathrm{rev}} > \sigma\gamma$ 时，对所有此类参数元组恒有 $\mathrm{Viab}_1(K) \supsetneq S_1$（一般性证明 + 算例）**：
   - **一般性证明**：注意到 $\alpha\kappa c_{\mathrm{rev}} > \sigma\gamma$ 自动蕴含 $c_{\mathrm{rev}} > 0$。令 $\mu := \kappa c_{\mathrm{rev}} - \frac{\sigma\gamma}{\alpha} > 0$。取
     $$0 < \delta < \min\!\left(h^* - h_{\min},\ \frac{\mu r}{2\sigma\kappa}\right), \qquad 0 < \delta_0 < \frac{\delta}{2}, \qquad 0 < z_0 < \min\!\left(\Delta s(h^* - \delta_0),\ \frac{\mu\delta}{4(\sigma - r)}\right),$$
     并设初态 $x_h(0) := h^* + c_{\mathrm{rev}} - \delta_0$、$x_s(0) := s_{\min} + \Delta s(h^* - \delta_0) - z_0$。于是：
     - $x_h(0) > h_{\min} + c_{\mathrm{rev}}$ 且 $x_s(0) > s_{\min}$（故在 $K$ 内），而 $B_1(0) = -z_0 < 0$（故**不在 $S_1$ 内**）。
     - 取 $u \equiv 0$ 等待 $\Delta t := \frac{\delta}{2(\sigma - r)} > 0$：对全部 $t \in [0, \Delta t]$，有 $0 < \delta_0 \le h^* - x_h(t) + c_{\mathrm{rev}} = \delta_0 + (\sigma - r)t < \delta < h^* - h_{\min}$，故 $x_h(t) > h_{\min} + c_{\mathrm{rev}}$ 且 $\dot{B}_1(t) \ge \mu - \frac{\sigma\kappa}{r}\delta \ge \frac{\mu}{2} > 0$。
     - 从而在 $[0, \Delta t]$ 上 $B_1(t) \ge -z_0$ 且 $\Delta s(x_h(t) - c_{\mathrm{rev}}) \ge \Delta s(h^* - \delta_0) > z_0$，故 $x_s(t) - s_{\min} = B_1(t) + \Delta s(x_h(t) - c_{\mathrm{rev}}) > 0$（全程严格留在 $K$）；并在 $t = \Delta t$ 处满足 $B_1(\Delta t) \ge -z_0 + \frac{\mu}{2}\Delta t = -z_0 + \frac{\mu\delta}{4(\sigma - r)} > 0$。此时修订即安全落入 $S_0 = \mathrm{Viab}_0(K)$！ $\square$
   - **具体数值见证**：取 $(r,\alpha,\sigma,\kappa,\gamma,p,c_{\mathrm{rev}},h_{\min},s_{\min},\bar{u}) = (1,1,2,10,1,2,1,0,0,1)$（$\gamma r = 1 < 2 = \alpha p$，$h^* = 0.1$，$\alpha\kappa c_{\mathrm{rev}} = 10 > 2 = \sigma\gamma$），初态 $(0,\, 1.09)$：在 $t=0$ 处 $\Delta s(0.09) = 0.0105 > 0$（不在 $S_1$ 内）；以 $u \equiv 0$ 等待 $\Delta t = 0.05$ 得 $x_h(0.05) = 1.04$、$x_s(0.05) = 0.4325 > 0.0780 = \Delta s(0.04)$（$B_1 = +0.3545 > 0$），修订即存续。

---

**定理 C（最晚可修订时间上界、滞后不可行边界与严格早于峰值的算例）**：对任一 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$，在未修订 $w=1$ 轨线 $(x_s^u, x_h^u)$ 上显式定义**离开 $S_1$ 的首达时刻（即“最晚安全修订时刻”）**：
$$t_{\mathrm{exit}}(u) := \inf\bigl\{t \ge 0 : (x_s^u(t), x_h^u(t)) \notin S_1\bigr\}.$$
（注意：离开 $S_1$ 意味着此后无法通过修订存续，**并非**当下已经离开 $K$。）

设 $\alpha\kappa c_{\mathrm{rev}} < \sigma\gamma$ 且初态 $(x_s(0), x_h(0)) \in S_1$ 满足 **$x_h(0) \le h^* + c_{\mathrm{rev}}$**。因 $x_h^u(t) \le x_h(0) - (\sigma - r)t$ 对所有 $u \ge 0$ 成立，代入 $\dot{B}_1(t)$ 可见 $u \equiv 0$ 逐点最大化 $B_1(t)$ 与 $x_h(t)$（在 $T_{\max} > 0$ 时，于 $[0, T_{\max}]$ 上**几乎处处唯一**），故遍历全部 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$ 的精确最晚可修订时刻为：
$$T_{\max}(x_s(0), x_h(0)) := \sup_{u \ge 0} t_{\mathrm{exit}}(u) = t_{\mathrm{exit}}(0) = \min\!\left(\frac{x_h(0) - (h_{\min} + c_{\mathrm{rev}})}{\sigma - r},\ s^*\right),$$
其中 $s^* \ge 0$ 是二次方程 $\frac{\sigma\kappa(\sigma - r)}{2r}s^2 + \bigl(\frac{\sigma\gamma}{\alpha} - \kappa c_{\mathrm{rev}} + \frac{\sigma\kappa}{r}(h^* - x_h(0) + c_{\mathrm{rev}})\bigr)s - B_1(0) = 0$ 的唯一非负根。由此对**全部因果策略 $\pi \in \Pi_{\mathrm{causal}}$** 有：
$$\tau > T_{\max}(x_s(0), x_h(0)) \implies \forall \pi \in \Pi_{\mathrm{causal}},\ \neg\bigl(\mathrm{Viable}_{w=0}(\pi) \land \mathrm{Viable}_{w=1}(\pi)\bigr).$$
（若 $x_h(0) > h^* + c_{\mathrm{rev}}$，则平墙粗界 $\tau > \frac{x_h(0) - (h_{\min} + c_{\mathrm{rev}})}{\sigma - r}$ 仍对全部 $\pi \in \Pi_{\mathrm{causal}}$ 成立。）

**严格早于峰值（$t_{\mathrm{exit}} < t_{h_{\min}+c_{\mathrm{rev}}} < t_{\mathrm{peak}} < t_{\mathrm{host\text{-}hit}}$）的核验算例**：在常值 $u_0 \in [0, \bar{u}]$（令 $d_h := \sigma + \alpha u_0 - r > 0$）下，$\dot{x}_s(t_{\mathrm{peak}}) = 0 \iff x_h(t_{\mathrm{peak}}) = h_{\min} + \frac{p - \gamma u_0}{\kappa}$；因此 $t_{\mathrm{exit}} < t_{\mathrm{peak}} < t_{\mathrm{host\text{-}hit}} \iff 0 < p - \gamma u_0 < \kappa(x_h(t_{\mathrm{exit}}) - h_{\min})$。取 $(r,\alpha,\sigma,\kappa,\gamma,p,c_{\mathrm{rev}},h_{\min},s_{\min},\bar{u}) = (1,1,2,1,1,2,1,0,0,2)$（$h^*=1$，$\alpha\kappa c_{\mathrm{rev}}=1 \le 2=\sigma\gamma$），初态 $(0.05, 2.5)$，$u_0 = 1.5$（$d_h = 2.5$）：
- $t = 0.2$ 穿过 $x_h = h^* + c_{\mathrm{rev}} = 2.0$，此时 $x_s(0.2) = 0.40$；
- 精确抛物壁退出时刻 $t_{\mathrm{exit}} = 0.2 + \frac{-1 + \sqrt{8}}{8.75} \approx \mathbf{0.408963}$，此时 $x_h \approx 1.477592 > 1.0$、$x_s \approx 0.658863$、$B_1 = 0$，且 **$\dot{x}_s(t_{\mathrm{exit}}) \approx +0.977592 > 0$**；
- 在 $t_{\mathrm{exit}}$ 处立即修订并置 $u=0$，经 $T_{\mathrm{rec}} \approx 0.522408$ 恰擦过 $(s_{\min}, h^*) = (0, 1.0)$ 存续；晚于 $t_{\mathrm{exit}}$ 修订则无任何 $u \ge 0$ 可救；
- 关键时刻排序：$t_{\mathrm{exit}} \approx \mathbf{0.409} < t_{h_{\min}+c_{\mathrm{rev}}} = \mathbf{0.600} < t_{\mathrm{peak}} = \mathbf{0.800} < t_{\mathrm{host\text{-}hit}} = \mathbf{1.000}$。

（对照：同一初态 $(0.05, 2.5)$ 下改取 $u \equiv 0$，则 **$t_{\mathrm{peak}} = 0.500$** 抵达 $(0.175, 2.0)$，随后于 $t_{\mathrm{exit}}(0) = 0.5 + \frac{-1+\sqrt{1.7}}{2} \approx \mathbf{0.651920}$ 才退出抛物壁——**可见 $t_{\mathrm{exit}} < t_{\mathrm{peak}}$ 并非所有可行控制下的必然性质**。另在 $(0.40, 2.0)$ 处 $u \equiv 0$ 的精确 $T_{\max}$ 为 $s^* = \frac{-1+\sqrt{2.6}}{2} \approx \mathbf{0.306226}$，严格紧于线性界 $0.400$ 与平墙界 $1.000$。）

### 1.3 边缘反例核查表

| 边缘情形 | 对定理结论的影响 | 处理 |
|---|---|---|
| $\kappa = 0$（移除宿主→自我耦合） | $h^* \to +\infty$，退化为 `RevisionAffordabilityUnderDrift` 的 `shareAfter` 脱耦模型；若同时满足 **$\gamma\bar{u} > p$**，则在 `localGuard` 下 $u=\bar{u}$ 可在 $x_h \to -\infty$ 时维持 $x_s$ 严格上升 | 必须显式前提 $\kappa > 0$（并注明脱耦持续上升需 $\gamma\bar{u} > p$） |
| $\gamma r \ge \alpha p$（可持续盈余充足） | $h^* \le h_{\min}$，抛物赤字 $\Delta s$ 在 $K$ 上恒为 $0$，$S_0$ 退化为平凡矩形 $K$ | 必须显式前提 $\gamma r < \alpha p$ |
| $\bar{u} < r/\alpha$（控制上限不足以稳态持平） | $u^* = r/\alpha$ 不可行，最优恢复在 $h_{\mathrm{sw}} = h_{\min} + (p - \gamma r/\alpha)/\kappa < h_{\bar{u}}^* = h_{\min} + (p - \gamma\bar{u})/\kappa$ 处由 $0$ 切换为 $\bar{u}$ | 必须显式前提 $\bar{u} \ge r/\alpha$ |
| $\alpha\kappa c_{\mathrm{rev}} > \sigma\gamma$ | 对全部此类参数元组均有 $S_1 \subsetneq \mathrm{Viab}_1(K)$（见定理 B.2 一般性证明与算例） | 必须作为显式分界条件写入 |
| 取消 $w=0$ 过早修订惩罚（$\sigma_0 = 0$） | **并非“无代价修订”**：$c_{\mathrm{rev}}$ 跳跃代价依然支付；仅当额外满足初态 $(x_s(0), x_h(0)) \in S_1$ 且显式给定 $(w=0, m=0)$ 的修订后存续动力学使 $(x_s(0), x_h(0) - c_{\mathrm{rev}}) \in \mathrm{Viab}_{w=0, m=0}(K)$（例如与 $w=1, m=0$ 相同）时，才可通过 $t=0$ 修订消除滞后 $\tau$ 墙 | 属外生假设（同 `VoluntaryRelease.lean`），必须在账本显式披露 |

---

## §2 构成性前提账本（按现役 [`RL-01`](../RED-LINES.zh.md#rl-01) 明线审查）

### 来源 → 转化 → 代价 账本

- **来源（外生输入，非推导）**：约束集阈值 $(s_{\min}, h_{\min})$、耦合斜率 $\kappa > 0$、竞争侵蚀率 $p$、再生率 $r$ 与抽取系数 $\alpha$、未对齐耗散 $\sigma > r$、一次性修订代价 $c_{\mathrm{rev}}$、观测滞后 $\tau$、$[0,\tau)$ 上屏蔽 $x_h$ 的观测过滤、以及 $w=0$ 下过早修订的不可逆惩罚 $\sigma_0 > 0$。
- **转化（定理真正推导的部分）**：在固定上述 ODE 与信息结构后，导出二次恢复赤字 $\Delta s(h)$、即时修订支配分界 $\alpha\kappa c_{\mathrm{rev}} \lesseqgtr \sigma\gamma$、以及遍历所有 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$ 的精确最晚可修订时刻 $T_{\max}$ 与滞后不可行边界。
- **代价**：控制受 $u \in [0, \bar{u}]$ 限制；修订付 $c_{\mathrm{rev}}$ 宿主跳跃代价；等待观测付 $x_h$ 持续流失与抛物边界收缩代价；过早修订在 $w=0$ 下付 $\sigma_0$ 耗散代价。

### `RL-01` 三问与笨基线对偶核查

| 审查项 | 判定 | 依据 |
|---|---|---|
| **1. 所有前提是否可独立于结论核验？** | **部分通过（核心风险已标明）** | $\kappa, r, \alpha, \sigma, \gamma, p, c_{\mathrm{rev}}, \tau$ 的数值不等式可独立核验；但 $\dot{x}_s(t_{\mathrm{exit}}) > 0$（仅在 $0 < p - \gamma u_0 < \kappa(x_h(t_{\mathrm{exit}}) - h_{\min})$ 等特定控制下出现）与 $w=0$ 过早修订崩溃（$\sigma_0 > 0$）属外生设定，非从无约束系统内生涌现。 |
| **2. 结论是否量化于未具名的因果策略类/编码类？** | **是** | 定理 A 遍历所有 $u \in L^1_{\mathrm{loc}}([0,\infty), [0,\infty))$；定理 C 遍历所有观测前缀一致的因果策略 $\pi = (u_\pi, t_{r,\pi}) \in \Pi_{\mathrm{causal}}$，不限于特定反馈律。 |
| **3. 相对外部先驱文献是否非平庸/具新颖性？** | **否（标准 2D 存活性分析框架）** | 见 §3；抛物恢复核是标准 2D 生物经济存活性边界分析，`ακc_rev ≶ σγ` 是标准切换代价/最优停时现象。且必须纠正一点：**$t_{\mathrm{exit}} < t_{\mathrm{peak}}$ 并非存活性核的普遍推论**（如 §1.2 对照所示，同一初态下 $u \equiv 0$ 时 $t_{\mathrm{peak}} = 0.500 < t_{\mathrm{exit}} \approx 0.652$）。 |
| **笨基线对偶检查** | **精确区分最晚可修订时刻 vs 离开 $K$** | 在 $\alpha\kappa c_{\mathrm{rev}} < \sigma\gamma$ 且 $x_h(0) \le h^* + c_{\mathrm{rev}}$ 时，零控制 $u \equiv 0$（a.e.）精确达到**最晚安全修订时刻 $T_{\max}$**（注意：**不是**全局最长停留在 $K$ 内的生存时长，后者还需考虑放弃修订直接耗尽）；对应地，在 $\tau \le T_{\max}$ 时的**合法因果存活策略**是“在 $[0,\tau)$ 上保持 $u \equiv 0$ 等待，至 $t = \tau$ 若 $y(\tau)=\mathrm{true}$ 再立即修订并切换 $u^*$”（不能写“立即修订”，否则违反因果性并触碰 $w=0$ 惩罚）。 |
| **`Boundaries.ParamIndep`（`独 ⊭`）核查** | **显式区分可行域与动力学** | **ODE 转移律本身**独立于 $(s_{\min}, h_{\min})$ 及规范取舍，而 **$\mathrm{Viab}_i(K)$ 显式依赖于 $(s_{\min}, h_{\min})$**（改变阈值直接移动 $h^*$、$\Delta s$ 与 $T_{\max}$）。参照 [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)，可行域刻画同样**不蕴含**规范取舍：(i) $(s_{\min}, h_{\min})$ 本身如何划定；(ii) 宁可在 $w=0$ 下承担过早修订损耗还是在 $w=1$ 下冒险错过 $T_{\max}$；(iii) 面临高风险时应增大 $h_0$ 缓冲、降低 $\tau$ 还是压低 $c_{\mathrm{rev}}$。 |

---

## §3 残酷先驱文献与仓内既有模块对比表（覆盖全部 `B1` / `B2` / `B3`）

### 外部已发表先驱（2026-12-28 核验）

| 候选 | 已发表核心先驱（作者、年份、出处/定理） | 高度重叠的方法与结论 | 诚实评估（为何不再立项新 Lean） |
|---|---|---|---|
| **`B1`（耦合存活性与早于峰值的退出点）** | **Aubin (1991)**, *Viability Theory* (Birkhäuser)；**Aubin, Bayen & Saint-Pierre (2011)**, *Viability Theory: New Directions* (Springer) | 存活性核 $\mathrm{Viab}_F(K)$ 定义、核边界作为“不可逆退出点”、切锥与障壁函数刻画 | 定理 A–B 属该理论在 2D 线性仿射控制上的直接解析算例，属标准教科书求解而非新理论。 |
| **`B1`** | **Clark (1973)**, *J. Political Economy* 81(4):950–961; **Clark (1976)**, *Mathematical Bioeconomics* (Wiley) | 贴现/短期收益驱动可再生资源过度提取；经典最优收割控制为 **bang–singular（最速逼近路径 MRAP）** | $u^* \in \{0, r/\alpha\}$ 切换恢复与 MRAP 结构高度相似，属经典生物经济控制分析。 |
| **`B1`** | **Martinet & Doyen (2007)**, *Resource and Energy Economics* 29:17–39（注：研究**不可再生/耗竭性资源**经济可持续存活性，非可再生恢复）；**De Lara & Doyen (2008)**, *Sustainable Management of Natural Resources* (Springer) | 多维约束下的存活性核解析/数值求解与边界几何刻画（含可再生与耗竭资源系统） | $\Delta s(h)$ 的抛物恢复边界方法完全落入 De Lara & Doyen (2008) 的标准范式。 |
| **`B1`** | **Ames et al. (2019)**, *18th ECC* ("Control Barrier Functions: Theory and Applications")；**Jankovic (2018)**, *ACC* (输入滞后 CBF) & *Automatica* 96 (鲁棒 CBF)；**Kiss, Molnár, Ames & Orosz (2023)**, *Int. J. Robust Nonlinear Control* 33(12):7282–7309 (*Control barrier functionals*) | 前向不变障壁函数、观测/输入滞后 $\tau$ 下点态 CBF 失效及泛函/预测收缩边界 | 滞后安全裕度与泛函方法已充分成熟。注：**Scheffer et al. (2009)**, *Nature* 461:53–59 讨论的是**折叠分岔与临界慢化/方差自相关早期预警**，与 `B1` 分段线性控制核机制**不同**，不能借用 EWS 声望包装 `B1`。 |
| **`B2`（动态内生审计通道前沿）** | **Tirole (1996)**, *Rev. Econ. Stud.* 63(1):1–22（噪声个体监控 + 集体声誉滞后）；**Prat (2005)**, *AER* 95(3):862–877（行动透明引发从众扭曲）；**Ely (2017)**, *AER* 107(1):31–53 (*Beeps*)；**Renault, Solan & Vieille (2017)**, *GEB* 104:329–349（Markov 动态信息披露）；**Wald (1945)**, *Ann. Math. Statist.*（SPRT 序贯假设检验）；**Chernoff (1959)**, *Ann. Math. Statist.*（序贯实验设计）；**Lorden (1971)**, *Ann. Math. Statist.* 42(6):1897–1908（minimax 最快变点检测） | 其中仅 **Lorden (1971)** 刻画变点检测延迟（渐近期望意义）；动态信息披露与声誉滞后由 Ely / Renault–Solan–Vieille / Tirole / Prat 覆盖 | **勘正**：**不可**将 Lorden (1971) 的*随机渐近*延迟界确定性地拼入仓内 `OpenCoupledEscrow` 的*最坏情况*固定视野 $K$（`SettledBy K`）。但 `B2` 的核心研究问题已被上述文献大量覆盖，且不直接触及宿主→自我反馈断口，故依 `RL-03` 不再立项。 |
| **`B3`（信息热力学 / 率失真适应下界）** | **Ashby (1956)**, *An Introduction to Cybernetics*（必要多样性定律）；**Touchette & Lloyd (2004)**, *Physica A* 331(1–2):140–172（开环 vs 闭环互信息熵减上界）；**Nair & Evans (2004)**, *SIAM J. Control Optim.* 43(2):413–436（仅对**不稳定模态**的有限数据率镇定定理 $R > \sum_{|\lambda_i| \ge 1} \log_2 |\lambda_i|$）；**Sagawa & Ueda (2010)**, *PRL* 104:090602 & **(2012)**, *PRE* 85:021104（反馈控制广义第二定律） | 有限信道率与反馈熵减/镇定下界均已由成熟理论确立 | 与 `RevisionAffordabilityUnderDrift` 的宿主→自我反馈断口无直接关联；且仓内已有三篇离散时间数据率模块（见下表），无须再引入重型熵/率失真 Mathlib 工程。 |

### 仓内既有前驱对比

| 仓内模块 | 核心既有定理/结论 | 与 `B1`/`B2`/`B3` 的关系 |
|---|---|---|
| [`RevisionAffordabilityUnderDrift.lean`](../../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) | `shareAfter` 忽略 `base`；`pressureSqueezeNotOmniCanKeep`、`localCanKeepOfPush`、`ablationPressurePulseVsSqueeze` | 源码已在文档头明示“不证明物理宿主→自我反馈与连续动力学”；`B1` 是唯一直接补该断口的连续版草图。 |
| [`VoluntaryRelease.lean`](../../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) | `causalVoluntaryReleaseIff`（`detectLag * holdDrain + shiftCost ≤ initReserve - floor`） | `B1` 的平墙滞后不可行边界正是该离散定理的连续时间对应版。 |
| [`CompoundingLockIn.lean`](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) | `bearerRevisionDeadline`、`delayedGatedLockInIff` | 线性耗散下的修订截止时间已证，与 `B1` 平墙界思路相近（`delayedGatedLockInIff` 为离散常速率线性竞争加延迟门控，与 `B1` 连续平墙不同构，仅作参照）。 |
| [`ImpermanentBecoming.lean`](../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) | `decoupledProliferationExhaustsHostAndSelf`（L746） | 已证局部增殖（`subMass` 持续上升）如何耗尽自身宿主储量并致自身不可存活，与 `B1` 现象主题相邻。 |
| [`OpenCoupledEscrow.lean`](../../formal/Dao/Alignment/Theory/OpenCoupledEscrow.lean) | `escrowSingleTxPhaseBoundary`（`authCut ∧ K ≤ W_hold ∧ ρ_irr ≤ H_max`） | 仅刻画**确定性最坏视野** `SettledBy K` 下的单笔托管相界（不与 Lorden 随机渐近界直接拼合）。 |
| [`SustainedRevisionBoundary.lean`](../../formal/Dao/Alignment/Theory/SustainedRevisionBoundary.lean) | `sustainedRevisionViability`、`overturnVsLeakagePrefixWall`、`chronicOverloadExhaustsReviewBudget` | 已覆盖 `B2` 无限视野审计预算耗竭与前缀漏放权衡。 |
| [`WillemsDissipative.lean`](../../formal/Dao/Analysis/Dynamics/WillemsDissipative.lean) | `WillemsDissipative.storageSublevelInvariant`、`dpiIsZeroSupplyDissipativity` | 仓内已具备 `ℝ` 上障壁/储能函数子水平不变性基建（Mathlib）。 |
| [`BandwidthDriftThreshold.lean`](../../formal/Dao/Analysis/Dynamics/BandwidthDriftThreshold.lean) | `dataRatePhaseDichotomy` | 仓内已覆盖标量线性不稳定系统数据率相变（Mathlib），大幅压缩 `B3` 立项空间。 |
| [`MultivariateDataRateWall.lean`](../../formal/Dao/Analysis/Dynamics/MultivariateDataRateWall.lean) | `multivariateDataRateWall` | 仓内已覆盖多模态共享信道数据率墙（Mathlib）。 |
| [`TimeVaryingDataRate.lean`](../../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean) | `tvDataRateImpossibilityWall` | 仓内已覆盖时变扩张/信道容量数据率边界（Mathlib）。 |
| [`SymmetrySplittingDynamics.lean`](../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean#L1183) | `nlBreakingFiniteSeparation`（**L1183**） | 已示范连续 `ℝ` 闭式非线性轨迹有限步分离的 Mathlib 写法；与 `B1` 存活性问题属不同支线，不重复。 |
| [`STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md`](STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md) | Stage 0 收口（已引 Tirole 1996 及归档 `PopulationCorrection` / `RecursiveSelection`） | 已判死内生自审吸引子路线，进一步压缩 `B2` 的立项空间。 |

---

## §4 诚实门禁裁决

### 裁决：**`ANSWERED_STOP_PRIOR_ART`**（不写新 Lean 文件）

**裁决理由（立足教科书存活性方法与 [`RL-03`](../RED-LINES.zh.md#rl-03)）**：
1. **研究问题缺乏值得投入重型 Mathlib 形式化的对齐理论增量**：在 Option B 的三个候选中，**`B1` 是唯一直接修补 `RevisionAffordabilityUnderDrift.lean` 宿主→自我脱耦断口且导出简洁解析式（$\Delta s$ 抛物核、$\alpha\kappa c_{\mathrm{rev}} \lesseqgtr \sigma\gamma$ 分界、$u\equiv 0$ 最晚可修订时刻 $T_{\max}$）的候选**；但剥去对齐措辞后，它仍落入 Aubin (1991) + De Lara & Doyen (2008) + Clark (1976) + Jankovic (2018) / Kiss–Molnár–Ames–Orosz (2023) 的标准 2D 控制存活性分析框架。`B2` 与 `B3` 则分别面临成熟先驱文献（尤其 `B3` 另有仓内三篇数据率 Mathlib 模块）的高度重叠，且不触及宿主→自我反馈断口。按 `RL-03`，不宣称“逐字完全吞并所有 B1/B2/B3 细节”，但**继续立项新 Lean 文件改变不了对原问的任何核心判断**。
2. **不值得为教科书解析算例新增重型 Mathlib 模块**：将 `B1` 形式化进 `formal/` 需引入 `Mathlib` 实分析/积分基础设施（`HasDerivAt`、`intervalIntegral`、绝对连续性），而 `RevisionAffordabilityUnderDrift.lean` 现役注释已诚实披露 `shareAfter` 忽略 `base` 的边界，不构成错误宣称；写一份重型 Mathlib 证明不会改变仓内关于对齐机制的核心认识（符合 `AGENTS.md` “连做得再好也改变不了对原问的判断，就停止扩展”与 [`RL-03`](../RED-LINES.zh.md#rl-03)）。
3. **重开条件（`reframe`）**：本页已保留全部精确解析结果与反例作为参考。若未来某项具体对齐工程或外部实验真正需要“消除 `shareAfter` 忽略 `base` 注释局限”的连续 `ℝ` 辅助引理，**且不作任何理论新颖性宣称**，唯一允许的重开路径是：经 Ren 单独授权后，仅在 `Dao/Analysis/Dynamics/` 下以 ~150 行 Mathlib 代码形式化 §1.2 的 **定理 A（`S_0`）+ 定理 B（`ακc_rev ≶ σγ` 分界含一般性证明与反例）+ 定理 C（在 `x_h(0) ≤ h* + c_rev` 且 `ακc_rev < σγ` 下的 `sup_{u≥0} t_exit(u) = t_exit(0)`）**，并明确放弃“先退出后见顶作为新发现”、Scheffer 早期预警类比以及 `B2`/`B3` 全部内容。

**当前动作**：零新 `.lean` 文件，零 `LOOP.md` 改动，Option B 理论探索线于 Stage 0 诚实收口。
