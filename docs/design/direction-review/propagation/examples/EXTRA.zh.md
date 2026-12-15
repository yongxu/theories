# 同一束光、同一片实验区，额外两维藏在哪里？

2026-12-15 · [原问](../README.zh.md) · [原来的膨胀解](EXPANSION.zh.md#classification) · [一位观测者能检验的等式](OBSERVER.zh.md)

原来的解里，有一处亮过，又给定 $\Lambda\ne0$，场方程就迫使时空总维数为四。回看这条证明，额外方向有两个预先的特点。它们平直。电磁场在那些方向上没有分量。

如果只撤掉平直条件，仍要求场是纯辐射，会怎样？如果保留同一个宇宙项，允许额外方向有自己的磁场，又会怎样？

<a id="two"></a>
## 先把两种解释推到读数上

从[两次闪光](SheetLocalTrace.lean)的四维解出发。沿用 $+,-,\ldots,-$ 和
$\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda g=\kappa T$。特意选取这套号差下宇宙项为正的解，固定 $\kappa=2,\Lambda=1$。只在给出的开区域内讨论。取一名观测者，记他在四维解中测得的能量密度为 $E$。他也可以处在两次闪光之间。

| 观测或条件 | 原四维解 | 六维，额外方向不加场 | 六维，额外方向加磁场 |
|---|---|---|---|
| 宇宙项 | $1$ | $2$ | $1$ |
| 场的种类 | 纯辐射，可熄灭 | 纯辐射，可熄灭 | 辐射和磁场 |
| 同一观测者的电场强度平方 | $E$ | $E$ | $E$ |
| 同一方向的 $\mathrm{Ric}(u,u)$ | $1+2E$ | $1+2E$ | $1+2E$ |
| **总电磁能量密度** | $E$ | $E$ | $E+1/2$ |
| 能用全部方向时，[早晚查收](../charts/RANK.zh.md)的上限 | $4$ | $6$ | $6$ |

三列中，**共同端点的全部送达答案相同**。任一条留在共同区域里的钟，固有时相同。电磁算子作用在共同方向上得到同样的向量。联络、潮汐算子和 Ricci 在共同方向上一致。沿任一共同光向测得的应力也相同。这些一致允许消息绕出共同区域再回来。

第一、二列给出一个容易误判的情形。只知道宇宙项非零，即使还知道是纯辐射，额外两维也可以存在。若知道宇宙项的**数值相同**，就排除了第二列。第三列保住了这个数值，但解的总场性质变了。它没有推翻关于纯辐射的定理。

<a id="magnet"></a>
## 为什么沿光看不见，沿钟却能看见

把四维度量和一块二维空间的负定度量做直积。后者取坐标 $(X,Y)$，令
$$
 w=1-\frac{\mu}{4}(X^2+Y^2),\qquad
 h=-\,\frac{dX^2+dY^2}{w^2}.
$$
只用 $w>0$ 中包含原点的连通分支。在正交标架下，记 $J(a,b)=(-b,a)$，在额外方向加入场算子 $BJ$。以下 $\mu$ 是升指标后的 Ricci 系数，正定空间度量 $-h$ 的高斯曲率为 $-\mu$。这里没有把整张闭球面交给一张坐标图。

[RoundCap](RoundCap.lean) 和 [CapConnection](CapConnection.lean) 从两根标架向量 $w\partial_X,w\partial_Y$ 开始计算。曲率约定为 $R(u,v)=[\nabla_u,\nabla_v]-\nabla_{[u,v]}$。该二维部分的联络和曲率分别为
$$
 \Omega_x(u)v=\frac{\mu}{2}\det(x,u)Jv,\qquad
 R(u,v)z=\mu\det(u,v)Jz,\qquad
 \mathrm{Ric}=\mu h.
$$

[SplitFrame](SplitFrame.lean) 和 [ExtraGeometry](ExtraGeometry.lean) 把它与原几何合起来，检查无挠、度量相容、实际的标架导数和完整曲率迹。联络总是 $J$ 的倍数，故 $BJ$ 的协变导数为零。原场的导数也可以逐项带过去。[ExtraField](ExtraField.lean) 检查了合起来的同一个二形式既闭合又没有电流。相关物理背景可对照 [Krtouš 等关于直积横截面和磁场的讨论](https://arxiv.org/pdf/1201.2813#page=12)。该文研究 Kundt 几何，这里采用的基底是膨胀解，方程和符号依本页推导。

新增磁场使 $\operatorname{tr} A^2$ 减少 $2B^2$。对共同速度 $u,v$，应力的变化为
$$
 \Delta T(u,v)=\tfrac12 B^2 g(u,v).
$$
代入光向 $k$，$g(k,k)=0$。代入单位类时方向 $u$，$g(u,u)=1$。这就是表中两种读数分开的原因。即使让同一位观测者换遍原有的运动方向，局部电场读数仍相同。要读出差别，须有能对**总能量**作独立响应的手段。如果仪器只用原有方向的场分量计算能量，表中最后一列仍会被它读作第一列。若用实际带电粒子代替能量表，见[一只钟的回声](PROBES.zh.md#cost)。

<a id="force"></a>
## 两个参数由哪两式决定

先让磁场强度 $B$、曲率参数 $\mu$ 和新宇宙项 $\Gamma$ 独立。对任一满足原方程的基底，写
$$
 c=\frac{\mathrm{Scal}}2-\frac{\kappa}{4}\operatorname{tr} A^2-\Lambda.
$$
它正是[观测者关系](OBSERVER.zh.md)里的 $\rho-\kappa Q$。代入直积后的完整 Einstein 方程，共同方向和额外方向各剩一个标量系数。取一根共同单位时间轴和一根额外单位空间轴，系数必须各为零。反过来，两式也就够了。[SurfaceStress](SurfaceStress.lean) 的 `extension_iff` 给出
$$
 \Gamma=\Lambda+c-\tfrac12\kappa B^2,\qquad
 \mu=c-\kappa B^2 .
$$
这是所选直积、固定 $B,\mu$ 下的充要条件。要在整片区域沿用它们，要求 $c$ 在基底上恒定。原四维双闪光里 $c=1$。取 $B=0$，就须 $\Gamma=2,\mu=1$。取 $B=1$，就须 $\Gamma=1,\mu=-1$。代回新解，$c$ 仍为 $1$。若从 $c=\Lambda<0$ 的纯辐射解开始，想保住同一个宇宙项，就要 $\kappa B^2/2=\Lambda<0$。此法用实磁场做不到。若 $\Lambda=0$，取 $B=\mu=0$ 就可同时保住纯辐射和相同宇宙项，见[平直的额外方向](EXPANSION.zh.md#lift)。

<a id="paths"></a>
## 会不会漏掉一条绕路

[ExtraDirections](ExtraDirections.lean) 把增加空间方向的过程放回同一类 Lorentz 标架中。沿直积里的任何路径，丢掉额外方向会去掉一个非正的平方项，并保留时间分量。每一段未来因果路径都投成一段未来因果路径。反过来，额外坐标固定时，原路径就能直接走。见 [ExtraPaths](ExtraPaths.lean) 的 `routes`。同一证明还把原来的时间函数带到大区域，从而在大区域也能用收发检验。这里没有把结论推广到有交叉项的任意度量。

[CommonSlice](CommonSlice.lean) 用同一个嵌入把度量、场和路径上的比较接起来。[RepeatedPairs](RepeatedPairs.lean) 和 [HiddenPairs](HiddenPairs.lean) 再从一个确实亮过的解出发，对任意自然数 $p$ 增加 $p$ 对方向，时空维数变为 $4+2p$。

* 每次都取 $B=0$，总场维持纯辐射，宇宙项是 $1+p$，共同观测者的总能量仍是 $E$。
* 每次都取 $B=1$，宇宙项始终是 $1$，共同观测者的总能量是 $E+p/2$。

更一般地，只要求另一套解与这个四维解有相同的 $\rho,Q$ 以及耦合 $2$。[CompareObservers](CompareObservers.lean) 的 `Pulse.required` 从[两位观测者的比较式](OBSERVER.zh.md#compare)得到 $m-4=2(\Gamma-1)+4(H-E)$。这里 $m$ 是另一套解的实际总维数，$H$ 是其观测者的总能量密度。两支的差额都由此给定。若另一侧也只有纯辐射且 $\Gamma=1$，`Pulse.pure_rival` 迫使 $m=4$，无需预设另一套解长成直积。这个排除靠的是非零宇宙项与匹配的读数，暗处同样有效。亮过说明确实有光参与，亮度本身未承担这一步排除。两支中，若能在所有方向上布点，检验都能数到 $4+2p$。这些构造没有穷尽所有高维解，也没有说明现实具备哪些未被探测的方向。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
