# 只换了坐标，还是钟的走法变了？

2026-12-15 · [原问](../README.zh.md) · [曲率](../curvature/README.zh.md) · [相同因果的两种真空](../examples/README.zh.md) · [装置实际读什么](../echoes/README.zh.md)

两个人把事情记在不同的图上。只给他们彼此能影响谁的判断，哪一步能校准钟？先看[只给消息的起点和终点，能否读回当地光锥](ORDER.zh.md)。要从光锥走到钟尺，可以对照三件事。

1. 每个事件处，哪个切方向可以向将来走。两边经过变换后都能判对。
2. 每个事件处，能找到两条不共线、朝向未来的类时自由落体。每条在两边都经过相同的邻近事件。允许参数改变，重标的正则性见下文。
3. 在区域内选定**一处**，两边认得同一单位钟长。

[OneClock](OneClock.lean) 的 `one_clock` 证明，在下述光滑、连通的情形，三件事合起来等价于两边处处给出同一度量并且认同未来方向。第二件事只要求逐点存在两条。它们可以随地点变化。这个判断与用光线和自由落体辨认几何的经典问题相关，可对读 [Matveev 与 Trautman 对共形结构和射影结构的相容性研究](https://link.springer.com/article/10.1007/s00220-013-1850-7)。

## 光线留下一个正函数

[Overlap](Overlap.lean) 给定两个[光滑标架](../curvature/Derivations.lean) $E,H$ 和把第一片区域映入第二片的光滑映射 $\phi$。没有预先给逆映射。写

$$
L_x=H_{\phi(x)}^{-1}d\phi_x E_x,\quad o=(1,0),\qquad
\sigma(x)=G(L_xo,L_xo).
$$

[Conformal](Conformal.lean) 从第一件事推出 $L_x$ 可逆，$\sigma$ 光滑且处处为正，以及

$$G(L_xu,L_xv)=\sigma(x)G(u,v).$$

所以一份固有时在另一边量成原来的 $\sqrt{\sigma(x)}$ 倍。[LightTracks](LightTracks.lean) 还说明，即使把每个初始光方向实际走过的局部轨迹也拿来核对，仍看不见这份自由。沿原来的仿射参数 $s$，改用 $dt/ds=\sigma(x(s))$，在零点附近取逆，就得到另一边的仿射测地线。这个论证不要求两边测得的频率相同。

## 为什么两条类时自由落体够用

[ConnectionChange](ConnectionChange.lean) 在两个标架里计算同一条路的加速度差 $\Delta$。写 $D_u$ 表示沿 $E_xu$ 求导，则

$$
2G(\Delta(u,u),L_xw)=
2D_u\sigma\,G(u,w)-D_w\sigma\,G(u,u).
$$

[MatchedTracks](MatchedTracks.lean) 的 `SamePath` 比较两条实际的测地线。它们在起点附近逐点对应，时间重标在起点有正的一阶导数和二阶导数。把位置等式求两次导，$\Delta(u,u)$ 必平行于 $L_xu$。

当 $G(u,u)>0$，上式迫使 $d\sigma$ 在标架里的各分量正比于 $G(u,\cdot)$。对另一条不共线的类时方向也成立，只有 $d\sigma=0$。[TwoCourses](TwoCourses.lean) 用连通性得到共同常数。一处钟长再把常数定为一。反过来，若度量和时间定向已对齐，任何初始速度的当地自由落体都能对应。

**只给一条会怎样？** [OneIsShort](../examples/OneIsShort.lean) 取 $t>-1$ 上的 $G$ 与 $G/(1+t)^2$。它们在整个 $t=0$ 切片校准，且每点都有一条共同的类时自由落体轨迹，空间坐标保持不动。从 $t_0$ 出发，一只钟走 $s$，坐标时刻变成 $t_0+s$。另一只走 $s$，时刻变成 $(1+t_0)e^s-1$。[OneFamily](../examples/OneFamily.lean) 验证了两只钟各自的运动方程。两套真空解分别有 $\Lambda=0,-3$。把“每点两条”普遍改成“每点一条”会失去结论。

## 什么会跟着校准一同保留

校准成立后，[FieldChange](FieldChange.lean) 和 [CurvatureChange](CurvatureChange.lean) 逐项核对协变导数、曲率和 Ricci 张量的对应。[InvariantLaw](InvariantLaw.lean) 进一步说明，若源也按同一映射拉回，耦合常数相同，场方程逐点对应。非空重叠处，两边采用的 $\Lambda$ 必相同。

[ChartEnergy](ChartEnergy.lean) 把同一只钟和同一个电磁二形式一起变换，推出能量逐次同读。在一类含辐射的几何中，[两次能量读数相同就能反过来构造局部变换](../examples/RADIATION.zh.md#scope)。

这只处理给定的光滑比较。切向量的判据没有把任意抽象偏序变成流形，处处可逆的微分也不能排除跨出这片区域的捷径。[平直圆柱](../winding/README.zh.md)说明一次全程计时会怎样遇上这个问题。

[核验入口](../README.zh.md#check) · [声明检查](AuditCharts.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
