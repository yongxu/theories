# 从因果先后到四维时空，中间还差什么？

2026-12-15 · [研究入口](../README.md) · [因果次序](../CAUSAL-UNFOLDING-2026-12-14.zh.md#ren) · [往返怎样形成新的作用](../formed-dependence/return/README.zh.md)

**为什么一件事能改变另一件事，就要受一个时间、三个空间方向上的光锥约束？这条约束又为什么要随物质改变？**

我们还推不出这种必然性。已经能让几种解释在同一份记录上相遇，再看哪些读数让它们不得不同答，哪些让它们分开。先看一个可以自己推算的例子。

<a id="look"></a>
## 保留因果先后，改了钟尺，什么时候读得出来？

取平直形式 $G$，取光坐标 $u=t-x$。在 $|u|<1$ 内分别用 $(1-u)^2G$ 和 $(1+u)^2G$。两边可达关系一样，光的路线一样，还有同一束无源电磁场。物质的应力、引力的耦合与宇宙项都已纳入方程。在 $u=0$，连钟尺和 Ricci 张量都相同。

现在让一个人在这里松手，自由下落。第一眼两边的能量密度都是 $1$。再过一小段正的固有时，一边升，一边降。在这个例子的单位中，两种预测是

$$E_+(\tau)=(1-3\tau)^{-2},\qquad E_-(\tau)=(1+3\tau)^{-2}.$$

**有用的是同一只钟前后两次读数的关系。** 改坐标时，把钟、初速和场一同带过去，读数每次都相同。固定的正单位换算也改变不了升降。第二次实验不靠我们替他指定同一个坐标终点。见[实际自由落体与读数](examples/RADIATION.zh.md#pair)、[换图](charts/README.zh.md)和[哪类解中两次足够](examples/RADIATION.zh.md#scope)。这个判据没有给出任意时空的重建。

拿走电磁场，只留下可以发信和回信的两台装置，见[三次回声](echoes/README.zh.md#single)。再拿走共同惯性图的条件，一种平直但可绕行的时空能把九次读数全部仿出来。它还预言了[一条不用转发便能回来的光路](winding/README.zh.md#control)。

<a id="response"></a>
## 如果光本身也改变了钟

**若四维已定，能否用光和引力校钟？** 在[这族膨胀解](examples/MATCH.zh.md)中，比较任意另一套光滑几何。两边逐点保留未来锥、辐射方向和暗区，各处九个光向的面积与热量检验都成立，耦合相同。此时只能剩下一个整片共用的倍率。任取一个亮点，比较一次当地能量密度就能定下它，前提是能量单位可以独立对照。[当地能量收支的检验](examples/CONSERVATION.zh.md)还能替代暗区相同的前提，但仍要求在暗处指定可能的辐射方向。若整片给定同一电磁二形式，连这一次比较也可省去。上面的平面波反例说明，这句话离开这里的几何条件就会失败。

**暗处没有光，谁能告诉我们方向？** 仍以这族至少有一处亮点的四维膨胀解为出发点，对另一套满足 Einstein–Maxwell 方程的解释，处处沿候选光向[比较能量密度与向外能流](examples/INCOMING.zh.md#iff)，等号处处成立恰好对应钟尺只差一个常数倍率。若只能看见后来，[另一束光](examples/INCOMING.zh.md#past)可以让全部因果先后和后来整片的钟尺、场都相同，在选定的早先暗点却测到正能量。沿旧光轴的净能流甚至可以仍为零。

[一次交会](examples/TIDES.zh.md#units)能检验另一件事。两位观察者在同一个事件各读三条臂的潮汐。两臂的读数之差，以第三条臂的读数作参照。任意平直度规的正光滑缩放都满足一个交叉相乘的等式。[自引力双闪光](examples/STATIONS.zh.md)却能在两次发光之间、当地场恰为零时违反这个等式。少读一条关键的臂，平直度规的缩放又能仿出原来四个潮汐数。预先选哪几项来读，会改变能够排除的解释。

**这些更强的读数也没有定下总维数。** 让同一束光承担引力的全部物质项，在[一族正交展开的几何](examples/EXPANSION.zh.md#classification)里，无源方程选出两个展开方向。若还存在其他平直方向，[任意高的有限维解](examples/EXPANSION.zh.md#lift)都能保留共同切片上的全部因果可达性、局部钟、光和潮汐。即使允许消息离开切片再回来也一样。要从两个方向走到四维，须有能力排查什么方向一直没有进入实验。

<a id="history"></a>
## 旧证明选出的四维

切仓前的 `FourDimAndSyntheticTCD.lean` 有一个明确的结论 `spacetime_4d_unique_viable_gravity_dimension`。已按 $D=d+1$ 数维，取给定的中心势、正的引力参数与半径，并在圆轨道平衡点比较。Weyl 分量计数为正，加上有效势的二阶导严格为正，合起来恰好选出 $d=3$。第一条看代数自由度，第二条看这个势在平衡点附近的形状。计数本身不保证真实的引力波，因果次序也没有要求任何一个轨道必须稳定。

可在仓库根目录读回原式。`archive/v1-final` 指向切仓前的 `51a1415c6735`，本次重读了源码与综合审阅，未重跑旧实验。

```sh
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/FourDimAndSyntheticTCD.lean | sed -n '885,1017p'
git show archive/v1-final:theories/becoming/topics/GRAVITY-EMERGENCE-SYNTHESIS-AND-AUDIT.zh.md
```

这里换一个能早些接上本仓库的问题。人在实际传递、保留和接续使用一条记录时，哪些能力本身就对维数有要求？这些能力是从前一段得来的，还是实验者另给的？

<a id="steps"></a>
## 一段一段查

1. **变化怎样传过去？** [往返轮次](PULSE.zh.md)里，极远处的一处许可变化能在很少几轮后留下可辨的本地差别。每轮重算已有响应，已经把上次形成的远距离通道拿来使用。把每个往返展开成实际传递，深度就变了。[传递一位](relay/README.zh.md)还要求同一操作在所有容许背景下都可靠。存在影响、能传话、有统一限速是三件事。
2. **什么时候出现光锥？** 在可平移、能串接的协议中，用长期送达时间量位移。三角往返互易能消去对时差。要让边界服从内积，须有足够多可以向两侧微调的读法。[传播与量法](geometry/README.zh.md)证明了一个充要条件。[钟与光线](gravity/README.zh.md)再从校准取出 Lorentz 型。这里已经用一列可比较的步数来计时。若已有光滑的事件区域，能否[只由送达的起点和终点读回当地锥](charts/ORDER.zh.md)？膨胀解里可以，容许消息任意绕回时会失败。
3. **同一个锥够不够安排一场实验？** [点名接收者](targets/README.zh.md)要比送到附近更强。即使逐对可靠传位的全部期限都一致，[同一场实验里的六次传递](targets/README.zh.md#joint)仍能失败。已给定的日历可用来检验能否按表运行，钟如何产生这份表还缺解释。
4. **什么能力会选出四维？** [交接一条方向](dimension/README.zh.md)时，两人只认得同一根有向轴，其他刻度丢失。关于转动的非平凡区别能否在任意后续操作下保留，恰能分出三个空间方向。另一路直接看[无源电磁场](optics/FIELD.zh.md)及[两次闪光](optics/RADIAL.zh.md)，再看[哪个分数上两台表会暂停](optics/CURVED.zh.md)。要核验真实开放的操作、场的种类与横向展开方式。[有限期限实验](network/README.zh.md)甚至可以在空间维数相异的两套可逆介质中完全同答。
5. **为什么引力服从 Einstein 方程？** 先给一片光滑区域与可微标架。[曲率](curvature/README.zh.md)从标架求出无挠度量联络、曲率与收缩 Bianchi 恒等式。[局部光束](optics/README.zh.md)从初值发出，面积的二阶变化读出光向 Ricci 收缩。四维下，逐点九个特定光方向的热量与面积平衡，连同对称源的守恒，恰对应带一个常数项的 Einstein 方程。**平衡律仍是另加的物理条件。** 全部光向读数看不见的部分，见[真空对照](examples/README.zh.md)。[光束和物质相互影响时的检验](examples/EXPANSION.zh.md)把这一步接回实际求出的解。

这几段有交汇，也有空隙。离散实验中手选一份光滑解作时间表，能核对它是否可实现，仍没有说明过程为什么会产生那套解。要推进因果到引力的原问，最要紧的是让同一批实际相互作用给出可校准的局部钟，说明这些钟怎样传递、受影响，又怎样决定下一次传播。

<a id="check"></a>
## 核验

这些是随研究保存的独立 Lean 文件。物理实验是数学模型的预测和反例，未采集现实数据。`check.py` 在临时目录逐个编译所选部分与本仓库依赖，使用 `formal/` 固定的 Lean 和 Mathlib。每组的 `Audit*.lean` 使用[声明检查](../ProofAudit.lean)核对声明及公理依赖。检查不会判定把前提用于现实是否合适。

在本目录可先查看依赖表，再选所关心的部分。`--only` 可以重复，省略才会检查本目录下全部部分。一次只启动一个 Lean 编译进程。

```sh
python3 -B check.py --plan --only targets
python3 -B check.py --only targets
```

其余入口为 `pulse`、`relay`、`geometry`、`network`、`dimension`、`gravity`、`curvature`、`charts`、`optics`、`examples`、`echoes`、`winding`。

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
