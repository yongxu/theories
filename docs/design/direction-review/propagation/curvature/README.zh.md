# 从同一个光滑标架算出曲率、聚焦和散度

2026-12-15 · [原问](../README.zh.md) · [钟与九条光线](../gravity/README.zh.md) · [坐标与校钟](../charts/README.zh.md) · [由初值发出光束](../optics/README.zh.md)

假如每个地方都能单独做往返实验，相邻的两地各自量出同样形状的光锥。比较方向和钟速时，仍然要说明当地标架怎样装到共同的事件坐标上。这里从这步接手。我们会用同一份标架算光束的变化和引力方程里的曲率，并且核对使用的守恒关系。

## 跨地点先借了什么

[Derivations](Derivations.lean) 的 `LocalFrame` 规定实赋范坐标空间 $U$ 中的一个开且预连通区域，每点给出连续线性同构 $E_x:\mathbb R\times V\to U$。它和逆标架随点光滑。有些命题只需要开集，涉及唯一常数时还要求区域非空。$G((t,v),(s,w))=ts-\langle v,w\rangle$ 是[从当地读数得到的型](../gravity/README.zh.md)。在共同坐标里度量为

$$
g_x(u,v)=G(E_x^{-1}u,E_x^{-1}v).
$$

[Signals](Signals.lean) 的 `signal_iff` 和 `paths` 逐点使用[长期传送的判据](../geometry/EveryScale.lean)。假设各地的可交换位移、可靠端口、往返互易和可加位置满足前面的比较条件，且位置张成同一个 $V$，量到同一个范数。以逆标架读切向量，协议的大尺度可达恰给出未来类时或类光方向，含零。每一点都检验切向量，再允许有限段可微路径串接，得到的可达关系与在同一类路径上检验度量相同。

这里有实质性的接续条件。我们给出了不同地方的标架与坐标的光滑对应，允许沿路径逐点作检验。局部各自能放大一段协议，不能自动保证在一个变化的介质中有统一可用的放大尺度、跨越接缝的编码转换和端到端的实际协议。也没有从局部正号只有一个推出全局无闭合因果曲线或全局双曲性。

## 联络为什么只有一份

对常标架分量 $u$，写 $D_u f=df_x(E_x u)$。若读数随位置转动，先按 $u$ 后按 $v$ 微分与相反次序一般有差。差的方向为

$$
[u,v]_x=E_x^{-1}\bigl((D_u E)v-(D_v E)u\bigr).
$$

[Derivations](Derivations.lean) 用真实二阶导数的对称性证明交换子公式。[FrameBracket](FrameBracket.lean) 得到标架括号的雅可比恒等式。再要求比较方向时保度量且无挠，三次调换位置便得

$$
2G(\Omega_u v,w)=G([u,v],w)-G([v,w],u)+G([w,u],v).
$$

[有限方向分解](#resolution)使右侧可以还原为向量。[Koszul](Koszul.lean) 构造联络，证明两个要求都满足，且任何满足它们的联络与之相同。[SmoothConnection](SmoothConnection.lean) 证明光滑性。[VectorFields](VectorFields.lean) 对可变的分量给出 $\nabla_XY=D_XY+\Omega_XY$。选用无挠且与度量相容的联络仍有物理内容。

<a id="resolution"></a>
## 这一步用了几个方向？

把基底换成一份有限的向量和实权重，只要求对每个 $z$ 有
$$
  \sum_i w_i G(e_i,z)\,e_i=z .
$$
[MetricResolution](MetricResolution.lean) 的 `Resolution` 记录的就是这个恒等式和有限维条件。一个时间方向配上任意有限维的空间正交基，权重依次取 $1,-1,\ldots,-1$，总能做到，见 [MeasureAxes](../examples/MeasureAxes.lean)。旧的三根空间轴给出了其中一例。允许方向有冗余，所以分解用了几项本身不代表维数。

这条恒等式同时保证了升指标与取迹。用右边的型还原线性泛函 $f$ 时，升起的向量为 $\sum_i w_i f(e_i)e_i$。任一算子 $B$ 都有 $\sum_i w_i G(Be_i,e_i)=\operatorname{tr}B$。[ResolutionSmooth](ResolutionSmooth.lean) 和 [ResolutionRates](ResolutionRates.lean) 证明了这些有限和的光滑性及导数公式。在各点求和时，方向固定在读数标架内，移动标架的转动仍要计入协变导数。

## 散度从哪里来

曲率号差固定为 $R(X,Y)Z=[\nabla_X,\nabla_Y]Z-\nabla_{[X,Y]}Z$。展开时含有 $-\Omega_{[u,v]}w$。省掉它，即使平直空间换一套标架也可能算错。

| 要核对的环节 | Lean 入口 |
|---|---|
| 从联络算曲率和第一 Bianchi 恒等式，证明最后两个位置反对称 | [FrameCurvature](FrameCurvature.lean) · [CurvatureSymmetry](CurvatureSymmetry.lean) |
| 对曲率求协变导数，保留输入向量的变化，再作循环和 | [CurvatureDerivative](CurvatureDerivative.lean) · [SecondBianchi](SecondBianchi.lean) |
| $\mathrm{Ric}(v,w)=\mathrm{tr}(u\mapsto R(u,v)w)$，迹与加权求和的对应及 Ricci 对称性 | [TraceBasis](TraceBasis.lean) · [Ricci](Ricci.lean) |
| 求导与收缩的相容性，第二 Bianchi 恒等式的两次收缩 | [Contract](Contract.lean) · [DerivativeSymmetry](DerivativeSymmetry.lean) · [ContractedBianchi](ContractedBianchi.lean) |
| 更换方向分解，联络、曲率与 Ricci 不变。四维时另核对九个光向的方程 | [BasisIndependence](BasisIndependence.lean) |

于是任意有限维都有 $\nabla\!\cdot\mathrm{Ric}=\tfrac12 d\,\mathrm{tr}_g\mathrm{Ric}$。`contracted` 给出通式，`contracted_bianchi` 取其四维情形。只在这后一步选定三个空间方向。[保留任意维数](../examples/GRAVITY.zh.md)，可用所有光方向的曲率响应和无源电磁方程恢复同一区域的场方程。

回到四维，配上[九条光线](../gravity/README.zh.md#nine)与物质守恒，[HorizonLaw](HorizonLaw.lean) 的 `from_nine_iff` 得到区域共用且唯一的 $\Lambda$。这里唯一性针对同一张完整的物质张量和同一度量。

## 光束看见的是哪一部分

令 $k=(1,n)$，$\|n\|=1$。在与 $n$ 垂直的平面上取任意正交单位向量 $l,m$。记 $L=(0,l)$ 和 $M=(0,m)$。[ScreenTrace](ScreenTrace.lean) 把沿光线的 Ricci 收缩化成

$$
\mathrm{Ric}(k,k)=-G(R(L,k)k,L)-G(R(M,k)k,M).
$$

因为 $R(k,k)k=0$ 且 $G(R(Y,k)k,k)=0$，时间与纵向的贡献恰好抵消。这个平面有两个方向，用到了先前的维数结论。

给定仿射测地线场 $K$，用一根与它对易的连接向量场 $Y$ 比较邻近光线。[Deviation](Deviation.lean) 从无挠、$\nabla_K K=0$ 和曲率定义推出

$$
\nabla_K\nabla_K Y=-R(Y,K)K.
$$

[OpticalArea](OpticalArea.lean) 取两根初始为 $L,M$、起初相对速度为零的向量场。把它们沿中心线平行运回，在起点的横向平面上读行列式，算得二阶变化 $-\mathrm{Ric}(k,k) A(0)$。这个投影版本有给定场和给定平行运送的前提。`horizon_law` 还要求每点每个实验都有一份符合指定规律的观测记录。若要检查这些对象从哪里来，见[初值版本](../optics/README.zh.md)如何构造局部解，用当地 Gram 行列式直接量面积，再积分求热量。

[核验入口](../README.zh.md#check) · [声明检查](AuditCurvature.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
