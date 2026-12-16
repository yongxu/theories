# 从发出的光线到可检验的热量差

2026-12-15 · [原问](../README.zh.md) · [曲率](../curvature/README.zh.md) · [九个方向](../gravity/README.zh.md#nine) · [两种真空](../examples/README.zh.md) · [实际电磁场](FIELD.zh.md) · [两站亮灭](RADIAL.zh.md)

怎样知道一条光线旁边有合用的面积读数？若把面积的二阶变化写进记录，再从记录推出聚焦，结论会随前提一同进入。这里给出起点和初始速度，先解运动方程。在同一条解上量面积、积分，再看两者差多少。

## 先让实验在每一点都做得成

沿用[光滑标架](../curvature/Derivations.lean) $E$ 和由它算出的联络、曲率。在区域中任取 $x$ 和未来光方向 $k=(1,n)$。在垂直于 $n$ 的空间里选正交单位向量 $l,m$。

[InitialBundle](InitialBundle.lean) 把位置、速度、两根分离向量和它们的协变变化率都纳入同一个一阶常微分方程。用局部存在定理求解。[FreeFall](FreeFall.lean) 的 `bundle` 给出下列初值问题的局部解

$$
\begin{aligned}
\dot x&=E_x K, &\nabla_KK&=0, & K(0)&=k,\\
\nabla_K^2Y&=-R(Y,K)K, &Y(0)&=(0,l), &\nabla_KY(0)&=0.
\end{aligned}
$$

第二根 $Z$ 取 $m$，其余相同。[AlongRay](AlongRay.lean) 从微分方程证明，在零点附近 $K$ 仍指向未来且为零范数，两根向量都与 $K$ 正交。初始相对速度为零是这一套实验的准备条件。一般的入射束会带来其他项。

[Gram](Gram.lean) 直接用当处的读数量面积，取 $Y_1=Y,Y_2=Z$，

$$
B_{ij}(s)=-G(Y_i(s),Y_j(s)),\qquad A(s)=\sqrt{\det B(s)}.
$$

给任一根分离向量加上任意倍的 $K$，这张表不变。$B(0)=I$，行列式在附近为正。对表和平方根求导，用[横向迹](../curvature/README.zh.md)消去纵向分量，得到

$$
A(0)=1,\qquad A'(0)=0,\qquad A''(0)=-\mathrm{Ric}_x(k,k).
$$

这里测的是 Jacobi 方程描述的无穷小截面。证明没有把两根向量扩成一张有限宽的光状超曲面，也没有估计真实有限口径的测量误差。

## 哪一步还要问世界

给定逐分量可微的对称源 $T$，正的加速度参数 $\alpha$、温度比例 $\tau$ 和单位面积熵 $\eta$。沿同一条线定义

$$
H(s)=-\alpha\int_0^s t\,T_{x(t)}(K(t),K(t))A(t)\,dt.
$$

[Reading](Reading.lean) 的 `limit` 算得

$$
\lim_{s\uparrow0}
\frac{H(s)-H(0)-\tau\alpha\eta[A(s)-A(0)]}{s^2}
=\frac{\alpha}{2}\left[\tau\eta\,\mathrm{Ric}_x(k,k)-T_x(k,k)\right].
$$

把积分解释为热量、采用上述温度和面积熵的关系，以及要求左端为零，都有物理内容。这个方向源于 [Jacobson 的局部视界论证](https://arxiv.org/abs/gr-qc/9504004)。在这里，积分公式和运动方程只给出差额，差额也可以非零。不除以 $s^2$ 而只问差额是否趋零，两种情况都会通过。

[NineGaps](NineGaps.lean) 的 `nine_gaps_law` 在非空连通区域给出充要关系。固定 $\kappa=1/(\tau\eta)$，

$$
\begin{gathered}
\nabla\!\cdot T=0,\qquad
\text{每一点的九个方向上，二阶差额都趋零}\\
\Longleftrightarrow\\
\exists!\,\Lambda\in\mathbb R,\qquad
\mathrm{Ric}-\tfrac12 S G+\Lambda G=\kappa T.
\end{gathered}
$$

这里的 $S$ 是标量曲率。`exists_gap_iff` 说明每点每向找到一套合用的正参数、局部解和从过去趋零的取样序列就够。反过来，场方程使所有归一化光方向、所有这些选择都通过。九是逐点判定一般对称残差所需的方向数。点仍要遍及区域，每条读数仍牵涉极限。

**因果先后还没有提供这条热量律。** 哪怕把源固定为零、九向实验全做完，仍有[同因果次序、不同曲率](../examples/README.zh.md)的可能。

源换成同一非零电磁场时，见[一只钟的两次读数](../examples/RADIATION.zh.md)。关于这类场能否认出维数，见[无源光能做的检验](FIELD.zh.md)。

[核验入口](../README.zh.md#check) · [声明检查](AuditOptics.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
