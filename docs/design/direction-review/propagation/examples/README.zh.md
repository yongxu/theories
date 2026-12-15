# 连光线的轨迹都一样，还能是两种物理吗？

2026-12-15 · [原问](../README.zh.md) · [校钟](../charts/README.zh.md) · [光束的二阶变化](../optics/README.zh.md) · [读回声](../echoes/README.zh.md)

把同一片事件交给两个实验室。它们对每件事能否影响另一件事、光走过的路线、原点的一拍，甚至真空里所有光方向上的 Ricci 收缩都没有分歧。它们仍能给出不同的潮汐作用。

[在有膨胀和辐射的一族解里](MATCH.zh.md)，指定共同辐射方向并核对[能量收支](CONSERVATION.zh.md)后，一处亮点的能量比较可以定下整片的钟尺比例。撤回暗处的方向条件，[另一束光从正侧面来](INCOMING.zh.md#detector)，会让沿旧方向的能流读数完全漏掉它。

## 先找遍这一类可能

取一个非空、连通、开的 Minkowski 区域。按照前面从钟得到的 $G((t,x),(s,y))=ts-\langle x,y\rangle$，选光滑正函数 $f$，取正交标架 $E_x=f(x)I$。在原坐标里

$$g_x=G/f(x)^2.$$

[LightData](LightData.lean) 的 `paths` 和 `light` 分别比较所有分段因果路径给出的可达性，以及每个初始方向的局部光测地线。对任意这样的 $f$，前者完全一致，后者允许重标参数后也一致。

再限空间是三维。问没有物质源时，哪些 $f$ 通过[逐点九个方向的二阶检验](../optics/NineGaps.lean)？[VacuumClass](VacuumClass.lean) 的 `vacuum_test` 和 `vacuum_classification` 给出充要条件

$$
f(x)=r+G(u,x)+\tfrac c2 G(x,x),\qquad
\Lambda=3\left(2rc-G(u,u)\right).
$$

$r,c,u$ 都是常量，仍须 $f>0$。这里分类的是**在这一份平直坐标上用一个正函数改尺**的真空解。一般真空时空可以有其他曲率。共形相关的 Einstein 度量有很长的研究历史，参见 [Kühnel 与 Rademacher 的工作](https://arxiv.org/abs/1607.03332)。

证明的关键在于还没有解出 $f$ 时，就能算出哪些读数看得见它。以 $B$ 表示满足 $df(v)=G(B,v)$ 的向量场。[ScaleConnection](ScaleConnection.lean) 算出移动标架的联络。对标架中归一化的 $k=(1,n)$，[Lens](Lens.lean) 算出

$$
\mathrm{Ric}(k,k)=2 f(x)\,G(dB_x(k),k).
$$

[Hessian](Hessian.lean) 用二阶偏导的对称性和九向判据得到 $dB_x=c(x)I$。再对这个等式求导，[ScalarDerivative](ScalarDerivative.lean) 得到 $dc(v)w=dc(w)v$。选两个不共线方向，$dc=0$。[IntegrateRate](IntegrateRate.lean) 用连通性定出三项常量，逐次扣掉已知的原函数。反过来把它们代回，所有曲率分量和 $\Lambda$ 都可核对。

## 把两种解释放在同一批事件上

[MatchedVacua](MatchedVacua.lean) 用乘积范数的开球 $\max(|t|,\|x\|)<2$，分别取

$$
f_0(z)=1,\qquad f_1(z)=1+\tfrac14G(z,z).
$$

原点两边的度量相同，联络系数都为零。在**穿过原点的整个光锥**上，度量仍逐点相同。第一边的曲率为零。第二边在正交标架里有

$$
R(u,v)w=G(v,w)u-G(u,w)v.
$$

两边的 $\Lambda$ 分别是 0 和 3，采用 $(+,-,-,-)$ 和方程左侧 $+\Lambda G$ 的约定。若已经独立给定同一个 $\Lambda$，这两者就不能同时作为候选。一个坐标变换不能把恒零曲率变成上式。

在第二边，沿单位方向 $e$，让一列自由钟分别从标号 $r$ 的位置出发。置 $D=1+\cos t\cosh r$，事件为

$$
z(t,r)=\left(\frac{2\sin t}{D},\frac{2\cos t\sinh r}{D}\,e\right),\qquad |t|<\pi/2 .
$$

[RadialSheet](RadialSheet.lean) 与 [DroppingClocks](DroppingClocks.lean) 验证了位置、单位钟速、测地线方程和两方向正交。沿这张二维曲面，度量读成 $dt^2-\cos^2t\,dr^2$。起初相邻自由钟的距离一阶不变，二阶缩短。平直一边可取一列初始静止的惯性钟，距离恒定。

“相邻钟的同时距离”已经用到了对时与空间测量。要让一个人可以只在自己所在地核对，见[三次回声](../echoes/README.zh.md#single)。

如果坚持两边的宇宙项、耦合和电磁二形式都相同，还能否有物理差别？见[只带一只钟，怎么知道真的变了？](RADIATION.zh.md#pair)。

另一对候选把相等的钟长扩大到整个初始切片。它们还有一族共同的类时轨迹。[只看一族为何仍不够](../charts/README.zh.md)。

有实际的引力源时，可以在[同一事件读潮汐](TIDES.zh.md)，也可以在[两次闪光之间选定后续预测](STATIONS.zh.md)。[两种时空](EXPANSION.zh.md#lift)甚至能在不同维度上保持这些读数。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
