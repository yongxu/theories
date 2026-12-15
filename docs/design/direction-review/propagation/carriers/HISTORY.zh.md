# 复 Hilbert 空间曾经被证明是因果的必然条件吗？

2026-12-15 · [本次检验](README.zh.md) · [为什么四维](../README.zh.md) · [量子与系统](../../quantum-systems/README.md)

**把“所有可以发生因果影响的系统”改成“遵守这组制备、操作和合成规则的系统”，旧证明才有这样的选择力。** 旧论文开头已保留了这个限定。最容易在转述时丢掉的是，怎样才算同一个系统，两个系统合起来允许知道什么，以及两台源的独立性如何进入数学。

## 先退回一个载体

单个系统，取复矩阵 $A=X+iY$。用实矩阵

$$R(A)=\begin{pmatrix}X&-Y\\Y&X\end{pmatrix}$$

替代它。乘法仍是乘法，共轭转置变成转置。迹多了一倍，所以把输入密度矩阵换成 $R(\rho)/2$。制备、演化、再测量的概率完全保留。旧证 `single_system_real_reproduces_complex` 正是在算这个。实表示的维数和可用操作都受约束。它没有说一个**二**维实系统能重现任意复 qubit。单源 CHSH 达到常用的量子界也有实实现，见 `single_source_chsh_real_attains_tsirelson`。

如果只问“先做什么会改变后来哪项记录”，一个能干预、能复制、能传递经典比特的世界就足够。可以把它写进复矩阵的对角线上，整个实验也用不到相位。要求“能写成”与要求“其他实现都做不到”之间还隔着这一步。

## 双方各自读完，漏掉了什么？

把两个实二能级系统放在一起。各自的实对称矩阵有三个独立参数，相乘只有九个。联合实对称矩阵有十个。那一个多出来的参数真能改变结果吗？

取 Pauli 矩阵 $Y$。它本身有虚部，$Y\otimes Y$ 却是实对称矩阵。两个实态

$$\rho_\pm=(I\pm Y\otimes Y)/4$$

对任意两地实对称读出之积都给出相同答案。合在一起读 $Y\otimes Y$，期望却分别为 $+1$ 和 $-1$。这给了可以分辨的后果，见 `real_local_tomography_fails_sigmaY_witness`。标准有限维复量子理论里，所有局部效应的乘积读数足以确定联合态，见 `complex_local_tomography_holds_effects`。这里说的是双方各自读、再核对**联合分布**，只给两份边缘分布远远不够。

旧证 `local_tomography_selects_complex` 进一步比较了一个指定的参数族

$$K_r(d)=d+r\,d(d-1)/2.$$

规定子系统阶数 $d_1,d_2\ge2$，复合阶数相乘，$r$ 为正整数。则参数数目也正好相乘，当且仅当 $r=2$。这在该族里选出复矩阵的计数。若允许 $r=0$，经典对角族同样相乘。只核对参数数目还无法认出正锥、演化或态更新。

## 哪一步曾选出了三个方向？

`selfDual_ansatz_epr_candidate_forces_D_eq_three` 在一对球形系统上规定了局部乘积的配对方式，给出正交的方向关联，再要求这个联合候选拿自身作检验时配对为一。配对值可算成

$$\frac{1+D}{4}=1.$$

于是方向数 $D=3$。回看证明正文，最后一步只取了正交与自配对这两项。若把“自身作检验”撤掉，原推导就停在左边的数值。若让载体的内部方向和可送达的空间方向分开，$D$ 对应哪里也要另证。[这次的返回试验](README.zh.md#return)把自配对条件换成可以分别质疑的三个读数及对照条件。

## 从两台源还能推出什么？

旧 `RenouNetwork.lean` 检验另一项更强的条件。两台源各自给出一份密度矩阵，合在一起**按通常张量积取乘积态**，中间站可以联合测量。该有限维模型中，复实现有一个得分为 $6\sqrt2$ 的例子，每一个受限实模型都严格低于它。这个 Lean 结论本身没有给出统一正间隙。逐项严格小于一个数，仍可能无限逼近它。

要问哪一种独立性足以在实验中排除实实现，可对读 [Renou 等的网络方案](https://www.nature.com/articles/s41586-021-04160-4) 和[区分操作独立与乘积态独立的后续预印本](https://arxiv.org/abs/2603.19208)。把“分开做任何允许的检查都看不出关联”写成“给定某套表示后两源必为乘积态”，有可能恰好排掉了想要考察的解释。[改变合成规则或正性条件的实表示](https://arxiv.org/abs/2504.02808)也说明，讨论排除范围时要先写清允许的规则。

## 哪些问题在今天还接得上？

- [相位怎样留到以后](../../formed-dependence/README.zh.md)与[一次读取会给后人留下什么](../../quantum-systems/README.md#scope)检验了具体协议。一个时刻的平均态相同，连同另一个记录一起交出去，后果可以不同。正因如此，返回试验得保留旧伙伴。
- [从信息原则重构量子理论](https://arxiv.org/abs/1011.6451)还用了可分辨、压缩、局部辨识、纯条件化与纯化等条件。它所说的因果约束关乎后选的测量能否影响先前的概率。时空里哪两个事件可以互相传讯，还要给出另一套定义。
- [Müller 与 Masanes 的方向载体论证](https://arxiv.org/abs/1206.0630)把最少方向信息与连续可逆相互作用放在一起，对两个载体给出更强的结论。这里要查的是哪次送达、哪次返回或哪次合成真能辨出所借的条件。

## 回到旧证明亲自看

从仓库根目录读只读归档。在下列文件内搜索正文中的声明名。这里只复查历史源码及其前提，没有重跑旧仓全部构建。

```sh
L=experiments/integrated-correction/general-framework/generative-basis/lean
git show "archive/v1-final:$L/causal-space-projection/CausalSpaceProjection/ComplexNecessity.lean" | sed -n '210,228p;459,480p;560,576p;628,645p'
git show "archive/v1-final:$L/causal-space-projection/CausalSpaceProjection/RenouNetwork.lean" | sed -n '25,58p;377,392p;792,810p'
git show "archive/v1-final:$L/quantum-deep-foundations/QuantumDeepFoundations/HighDimQuantumReconstruction.lean" | sed -n '184,210p'
git show "archive/v1-final:$L/quantum-uniqueness/QuantumUniqueness/BlochBallUniqueness.lean" | sed -n '1474,1565p'
git show archive/v1-final:papers/causal-flux-and-quantum-uniqueness/paper-en.md | sed -n '12,24p'
```

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
