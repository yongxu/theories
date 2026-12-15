# 同一只钟，读到哪一拍才分得出来？

2026-12-15 · [原问](../README.zh.md) · [两个真空](../examples/README.zh.md) · [平直时也能绕回来](../winding/README.zh.md) · [把各次传递放在一起](../targets/README.zh.md)

一只钟 $C$ 发光，另一台装置 $R$ 在第一次能收到时立即发回，$C$ 记下第一次能收到回信的时刻。把 $C$ 上的两次读数相减，得到这次往返的用时。发三次，**若中间一次比前后两次都久**，即使不知道对面在哪里、朝哪个方向运动，也已排除一类平直解释。这里要独立知道两端都在自由落体，还要知道这次实验的传播能放进同一张平直惯性坐标图。

[FirstReturn](FirstReturn.lean) 的 `Clock` 要求沿未来类时轨道走固有时。另加 `Free` 才要求自由落体。`First` 要求信号真能沿容许的因果路径到达，而且表上更早的时刻都不可达。只知道最早时刻的下确界、接收器晚开、漏收、设备有转发时延，都不够。

<a id="single"></a>
## 只读发信人的钟

用[两个真空](../examples/README.zh.md)中有潮汐的那一个。取 $0<d<1$，时间按该例的曲率尺度计。两台自由钟取标号 $0$ 与 $\operatorname{arsinh}(\tan d)$。令

$$T=2\arctan(\sin d),\qquad d<T<2d.$$

[TwoEchoes](TwoEchoes.lean) 和 [SingleClock](SingleClock.lean) 算出实际的首达。中间一列转发时刻先盖住。

| $C$ 发出 | $R$ 收到即回 | $C$ 收到 | $C$ 计时 |
| ---: | ---: | ---: | ---: |
| $-T$ | $-d$ | $0$ | $T$ |
| $-d$ | $0$ | $d$ | $2d$ |
| $0$ | $d$ | $T$ | $T$ |

发射时刻可以事先排好。三次信号需能区分，前两次出发时尚无一封回信。[ExperimentRegion](ExperimentRegion.lean) 把整个实验的因果钻石限制在半径 $2d$ 的坐标球中。可把装置和时间窗一起缩小，读数差也随之变小。

现在让另一种解释自由选择平直环境中的两条惯性轨道。记三次发射为 $s,u,w$，收回为 $j<k<l$。只要 $s<w$，[EchoConvexity](EchoConvexity.lean) 的 `Echo.convex` 就给出

$$(w-s)(k-j)\le (u-s)(l-j),\qquad k-u\le\max(j-s,l-w).$$

理由是三个转发事件有序。中间一个在转发者惯性轨道上，把两端的权重定下来了。用同样的权重混合另外两次往返的去程与回程。光锥的凸性给出去程最迟出发的下界和回程最早收到的上界。两者相减便得到右式。上表最后一拍落在 $T<2d$，右式失败。

这里未要求整张图的定义域凸。端点差落在锥里，域中的直段未必走得通。[DeformSignal](DeformSignal.lean)、[PushSignal](PushSignal.lean) 与 [BoundaryRead](BoundaryRead.lean) 从已经走通的路出发，在开放域内略作变形。若端点差在锥内严格类时，终点附近也都能到达，接收者稍早的时刻就能收到。只要该钟先前已经在运行，这与首达矛盾。比较用到的锥边界由此得出。图外若另有捷径，见[回到自己](../winding/README.zh.md)。

**为什么三次？** 任删一行，留下的两次都可在同一平直球里用一对自由钟重现。[TwoFit](TwoFit.lean) 取静止的中心和一条穿过两个转发事件的直线。在标准坐标中，往返 $(s,j)$ 的转发点可放在 $((s+j)/2,(j-s)e/2)$。两次发射与收回都严格有序就能把这两个点类时连接。[FewestPulses](FewestPulses.lean) 的 `three_needed` 允许三种删法各自重选装置。这里的必要性限于这份单钟记录。

<a id="two"></a>
## 若再读转发者的一段固有时

只做后两次。现在可以容许转发者加速。发信者仍自由落体。对两次正用时的往返，记发出为 $s,u$，转发为 $r<v$，收回为 $j,k$。[NoFlatReply](NoFlatReply.lean) 证明

$$(v-r)^2\le (u-s)(k-j).$$

转发者经历的固有时至多是连接两次转发的类时直段长度。再用首达的光锥条件给这段长度一个上界。代入 $s=-d,u=0,j=d,k=t,v-r=m>0$，得到 $m^2\le d(t-d)$。[FlatFit](FlatFit.lean) 在本例范围 $0<d<1,t<2$ 还证明充分性，满足不等式就能构造一对惯性钟。若 $m=d$ 必有 $t\ge 2d$。若抹去这次读数，取 $m=\sqrt{d(T-d)}$ 就能仿出 $t=T$，见 [WhatToKeep](WhatToKeep.lean)。

## 换记法与换条件

[TimingErrors](TimingErrors.lean) 允许不同时钟各改原点。双钟式需同一时间单位，单钟式只用中心钟的单位。正的常数换算保留判别。若每次往返用时的绝对误差至多 $\varepsilon$，平直解释要求 $\varepsilon\ge(2d-T)/2$。时序、传播与运动前提仍须成立。[InertialChart](InertialChart.lean) 还允许能双向核对可达、保持标架量法至一个公共常数的光滑换图。

若只要求刻度单调，[DisplayDrift](DisplayDrift.lean) 用同一段非线性变换把两只静止钟的九次显示都改成上表。若坚持固有时，但撤去自由落体或共同惯性图，[下一页](../winding/README.zh.md)给出三种不同的物理解释。这也是为什么读到 $T$ 还不能给引力定因。

[核验入口](../README.zh.md#check) · [声明检查](AuditEchoes.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
