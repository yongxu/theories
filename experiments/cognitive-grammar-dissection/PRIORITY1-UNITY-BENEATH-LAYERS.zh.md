# 第一优先级突破：必然长出来的结构与分层之下的本质统一（`CognitiveSubstrate`）

> **实编与零公理核验（`AGENTS.md` Rule 1）：** 已在独立 `Init`-only Lean 4（`v4.30.0-rc2`）包 [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean) 中完成全部形式化证明，并经 [`verify_cognitive_substrate.py`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py) 独立进程 `Lean.collectAxioms` 验真，收据存放在 [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)：**`status: PASS`**，**`240` 条声明**，**`82` 条定理**，**`28/28` 旗舰定理命中**，**`0` 公理（全包 `[]`，零 `propext`、零 `Classical.choice`、零 `Quot.sound`）**，**`3/3` 对抗篡改测试拒绝**。

---

## 一、核心突破：用单一极小生成律替代手写的 `𝒜₀..𝒜₄` 菜单

在 [`FULL-COGNITIVE-GRAMMAR-V2.zh.md`](FULL-COGNITIVE-GRAMMAR-V2.zh.md) 中，轴 2（$\mathcal{A}_0..\mathcal{A}_4$）还是一张从 61 条定理事后归纳出来的五层清单（关系逻辑、可加耗散、多主体乘积、非对易算子、最坏时钟）。

**第一优先级突破直接挖穿了这五层的共同地基：**

[`CognitiveSubstrate/ValueBase.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Substrate.lean) 只定义了 **一个 `8` 字段的极小零公理基底 `ValueBase V`**（`zero`、`combine`、`le` 及 `le_refl`/`le_trans`/`zero_combine`/`combine_zero`/`combine_mono`），仓里横跨各层的六种核心代数对象全都是这 **同一个** `ValueBase` 的实例：
1. `boolAndBase : ValueBase Bool`（$\mathcal{A}_0$ 关系逻辑与不可分辨性）
2. `natAddBase : ValueBase Nat`（$\mathcal{A}_1$ 可加资源耗散）
3. `natEqBase : ValueBase Nat`（$\mathcal{A}_1$ 精确守恒平衡）
4. `natMaxBase : ValueBase Nat`（$\mathcal{A}_4$ 最坏情况时钟 / 电路深度）
5. `mat2Base : ValueBase Mat2`（$\mathcal{A}_3$ 非对易 2×2 算子幺半群）
6. `prodBase` / `prodNatBase : ValueBase (Nat × Nat)`（$\mathcal{A}_2$ 多主体 / 多目标乘积纤维）

---

## 二、四条必然相变劈裂定理（为什么系统“不得不”分层？）

[`CognitiveSubstrate/PhaseSplits.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/PhaseSplits.lean) 从 `ValueBase V` 直接用 `0` 公理证明：**分层不是我们手写出来的，而是数学公理互相冲突时必然发生的四次结构劈裂**：

1. **相变劈裂 1 · 可复制（幂等 `Idempotent`）与可抵消资源（右可消 `RightCancellative`）不可兼得：**
   - **`idempotent_and_cancellative_collapses_preorder`**：任何同时满足幂等（$a \oplus a = a$）与右消去（$a \oplus c \le b \oplus c \to a \le b$）的 `ValueBase`，**必然坍塌为全平庸预序 `∀ a b, M.le a b`**（仅 4 行构造性证明！）。
   - 反例见证：`boolAndBase_not_rightCancellative`、`natMaxBase_not_rightCancellative`、`natAddBase_not_idempotent`。
   - *本质洞察*：布尔逻辑与最坏时钟/深度之所以能免费复制（`a ⊕ a = a`），正是因为它们丢失了资源抵消；资源账本之所以能做精确收支平衡，正是因为复制有代价（$1 + 1 \neq 1$）。
2. **相变劈裂 2 · 四项交换律（`Interchange`）与非对易算子（$\mathcal{A}_3$）必然分家：**
   - **`interchange_implies_comm`** 与 **`interchange_implies_assoc`**：四项交换律直接强迫结合律与交换律成立；
   - **`mat2Base_not_commutative`** 与 **`mat2Base_not_interchange`**（经由 `matA_mul_matB_ne_matB_mul_matA`）：一旦进入非对易算子，四项交换律必然失效，这就把量子/算子层从普通经典网络池化中**必然劈裂**出来。
3. **相变劈裂 3 · 交叉语境活性（`crossed_contexts_refute_total`）与多主体乘积（`prodNatBase_not_total`）必然脱离一维全序：**
   - 在多主体交叉偏好（`(0, 1)` vs `(1, 0)`）下，一维全序 `TotalOrder` 必然失效，系统必须长出向量/乘积纤维。
4. **相变劈裂 4 · 跨基底普遍不变的认知与防火墙边界：**
   - `v_closed_not_entails`、`v_quotient_blindness`、`v_firewall1_window`、`v_firewall2_not_entails`、`v_diagonal_unsaid` 在单一零公理核内对任意 `ValueBase` 一次证毕。

---

## 三、一套统一组合子代数同时管住所有层（`UniversalCombinators.lean`）

[`CognitiveSubstrate/UniversalCombinators.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/UniversalCombinators.lean) 在任意 `ValueBase V` 上**只写一遍**核心组合子：
- 度量与非扩张：`VQuasiDist`、`VDPI`（`vdpi_id`, `vdpi_comp`, `vdpi_iter`）
- 凝聚与不动点：`VClosed`、`VReach`、`VGfp`（`vclosed_along_reach`, `vgfp_greatest`, `vgfp_fixed`）
- 广义储耗守恒：`VStorage`（`vstorage_neutral_sublevel_closed`, `vstorage_neutral_gfp`, `vstoragePair`）
- 跨领域结构类比迁移：`VSim`（`vsim_transfers_closed` —— 跨载体搬运封闭不变量）

并通过 **四条统一等价定理** 证明：那条写了一遍的 `VDPI`，代入不同 `ValueBase` 实例后**字面等价于**：
- `boolAndBase_vdpi_iff_rel_preserve` → 关系与不可分辨性保持（$\mathcal{A}_0$）
- `natAddBase_vdpi_is_additive_contraction` → 可加耗散与全变差收缩（$\mathcal{A}_1$）
- `natMaxBase_vdpi_is_clock_nonexpansion` → 最坏时钟与电路深度非扩张（$\mathcal{A}_4$）
- `prodNatBase_vdpi_is_joint_contraction` → 多主体联合收缩（$\mathcal{A}_2$）

---

## 四、向后对接与下一步（目标 2–4）

- **对 `CGG1` / `CGG3` / `PRC1` / `daoli-wasm`**：原本手写的 5 项纤维枚举 `𝒜₀..𝒜₄` 可收拢为 **`ValueBase V` + 4 个相变开关谓词**（`Idempotent?`, `RightCancellative?`, `Interchange?`, `TotalOrder?`）。
- **对 `CB1–4` & `CFP4–6`**：电路深度/最坏时钟（`natMaxBase`）、资源消耗（`natAddBase`）与非对易矩阵（`mat2Base`）已接回同一 `0` 公理底座。
- **下一步自然衔接（第二目标“活认知”）**：在此 `CognitiveSubstrate` 之上引入意外驱动的语境改写规则（$\Gamma \xrightarrow{e} \Gamma'$），把概念诞生与可撤销破界（`OpenOntology`）接上 `VSim` 与 `VStorage`。
