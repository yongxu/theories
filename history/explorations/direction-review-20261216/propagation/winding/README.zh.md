# 九个时刻全相同，光能不能自己回来？

2026-12-15 · [原问](../README.zh.md) · [三次回声](../echoes/README.zh.md#single) · [同一次运行](../targets/README.zh.md)

[三次回声](../echoes/README.zh.md#single)给出了一份在单张惯性图中两台自由钟做不出的记录。这里保留所有首达要求。先各松开一处，再看还可以追问什么。

## 究竟谁在自由落体

让中心钟在区间 $[-d,d]$ 内匀速，之前和之后改变运动，转发者始终惯性。两只钟都走固有时。[MovedObserver](MovedObserver.lean) 的 `fake_center` 在平直时空中重现全部九个时刻。构造用沿一条轴的两个光坐标 $u=t-x,v=t+x$，两者对固有时的导数互为倒数。[Coasting](Coasting.lean) 让其中一个的读数在 $T=2\arctan(\sin d)$ 达到 $2d$，不动中段。

反过来，若中心自由落体，只让转发器走双曲线，[MovedReflector](MovedReflector.lean) 的 `fake_reflector` 也能重现中心的全部记录。这里读对面的一段固有时就有用。[双钟不等式](../echoes/README.zh.md#two)允许转发者加速，仍然排除了九个读数全同的可能。

## 两端都自由，路能绕行

用同样两个光坐标，横向方向不动。在平直空间中把相差整数倍

$$
(2d,-2dB), \qquad B=\frac{d}{T-d}>1
$$

的事件认作同一个。周期向量是类空的。取两条直线

$$
C(s)=(s,s),\qquad R(r)=(-d+r/B,Bd+Br).
$$

两条线的光坐标速度乘积都是 1。$s,r$ 就是各自的固有时。若要从 $(u,v)$ 到 $(u',v')$，只需某个整数 $n$ 满足

$$u\le u'+2dn,\qquad v\le v'-2dBn.$$

这是[平直覆盖](FlatCover.lean)中[这条周期规则](SpacelikePeriod.lean)对轴上事件给出的实际可达条件。[EveryWinding](EveryWinding.lean) 对全部整数排除了更早到达的可能。于是 [NineStamps](NineStamps.lean) 的 `tuned` 同时重现三次发射、转发与收回，九个时刻一个也不差。这里随 $d$ 选周期。没有证明同一个固定圆柱在任意小的实验里都会出现这种现象。

<a id="control"></a>
## 让转发装置透明

从第一次发射 $-T$ 开始，另外追踪一条未经转发、不折返的光线。若可以让它一路穿过，圆柱上的它在中心钟读到

$$t_* = 2d-T,\qquad 0<t_*<d$$

时第一次自行回来。取 $n=-1$，一个光坐标相等，另一个严格增加。更早的正用时达不到任何非零周期。零周期下，同一类时钟的两点不能由平直光线直接连接。[OneExtraReading](OneExtraReading.lean) 的 `once_around`、`earliest` 和 `same_times_different_light` 给出了这次额外读数。

[原曲率例子](../examples/README.zh.md)里，这条回路不存在。[Unbent](Unbent.lean) 的 `Direct` 要求整段是一条非零的仿射参数光测地线。沿它有一个固定的光方向读数始终不变，沿固有时钟却严格增加。因此仅靠换转发时刻，做不出同一只钟上的这次自行返回。

这个排除法还能走多远？[NoShortcut](NoShortcut.lean) 处理凸的平直覆盖域、保持钟尺与时间方向的变换群、每个事件均不能到达自己的非平凡像，以及允许选任何像的可达关系。若相应的自由落体条件成立，双钟不等式或单钟峰值界一旦失败，从最初发射到最后一次收回之前或当时，便存在直接回到发射者的光路。理由是若无这样的回路，几次往返可在同一组钟的像上比较，[原来的界](../echoes/README.zh.md)便重新成立。这里没有分类所有局部平直时空。

**存在光路和探测到光还差一步。** 在这个圆柱例子里，光会经过转发器，第二次发射的直接返回还可能和已记的回信重合。控制实验须能让它穿过，辨认光源，且不改变背景。若这些条件没有独立保障，没见到光仍可有别的解释。

[核验入口](../README.zh.md#check) · [声明检查](AuditWinding.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
