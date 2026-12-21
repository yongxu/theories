# 从亚字部首到双字成「子」与自证《文》：汉语符号系统的跨尺度动力学与形式反向体检

**From Sub-Character Radicals to Disyllabic *Zi* (`子`) and Self-Certifying *Wen*: Multiscale Dynamics of the Chinese Symbolic System and Formal Reverse Stress-Testing**

- **中文主稿：** [`paper-zh.md`](paper-zh.md)
- **English Companion:** [`paper-en.md`](paper-en.md)
- **机检引用与锚点清单：** [`citations.json`](citations.json)
- **独立核验脚本：** [`verify_citations.py`](verify_citations.py)

## 核心问题

本论文系统整合本仓库在“汉语与《文》的跨尺度动力学”上的全部研究（横跨 **Scale 0–3** 机器规范、[`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 零公理 Lean 4 形式核、与 `CCD1` 预注册实证语料审计），回答三个彼此咬合的问题：

1. **为什么现代汉语名词几乎全面走向双字化，而核心高频动词却仍能大量保留单字？**
   我们用零公理形式定理证明：离开外部句法槽（`移境`）的单通道编码必然在非平凡纤维上碰撞（`monadicShiftCollision`），而正交双通道仅需核交集退化至对角线（$\ker(p_1)\cap\ker(p_2)=\Delta$，`binaryKernelIntersectionSeparates`）即可在最小音步预算 $n = 2$ 下凝结为跨语境可移植单元（`子`）。`CCD1` 的精确有理组合模型（$S=1300, V=10000$）进一步给出精确界：单音节碰撞负载 $100/13 \approx 7.6923$，双音节降至 $1/169 \approx 0.005917 \le 1/100$。
2. **双字词内部丰富的连接机制反过来照出了我们现有动力学体系的哪些盲区或偏差？**
   汉语双字构词不仅不是简单的“偏正收窄”（在 `CCD1` 可组合核心中纯偏正仅占 `20/104 = 19.23%`），反而以五项反打体检逼出五组零公理 Lean 4 定理簇：
   - 最小双元便携闭包（`n=2` vs `n=1`）；
   - 有向头位复合的非交换性（`AB ≠ BA`，`S2` 非对称占 `24/30 = 80.00%`）；
   - “两极张成维度（`∨`）”与“共轭双相入 `Gfp`”同构造性否定 `非` 的本质分离；
   - “矛盾 / 危机”等互克张力词借由 `endogenousSigmaGenesis` 触发的跨界冲突升维；
   - 词化黑箱封壳致盲（`blackBoxSealBlindsInternalDrift`）与粗糙域框护伴的混叠消歧边界（`asymmetricCompanionPreservesRecovery`）。
3. **如何守住诚实边界？**
   预注册反偏误控制假说 `H6`（“95% 以上日常名词可线性拆解”）在 `CCD1` 上被如实 **`DEFEATED`**（`S1` 预注册反偏误配额中不可拆 `15/60 = 25.00%`，`S1–S4` 不可拆 `21/180 = 11.67%`），从经验与形式两面锁定 **只读透视铁壁**（`readonly_ui_lens_only = true`、`never_enters_kernel_or_solver = true`）与两条永恒防火墙 **`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`）和 **`独 ⊭`**（`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）。

## 一键核验

```bash
# 1. 严核本论文全部 Lean 锚点、行号、规格计数与 CCD1 实证指标
python3 -B -O docs/papers/multiscale-dynamics-of-wen-and-chinese-compounds/verify_citations.py --strict

# 2. 重跑 CCD1 预注册实证语料审计校验
python3 -B -O empirical/linguistic/chinese-compound-dynamics/run_audit.py --check

# 3. 校验零公理形式核与架构纯度
python3 -B -O formal/scripts/check_architecture.py
cd formal/core-isolated && lake build DaoCore
```
