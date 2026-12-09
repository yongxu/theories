# 连续随机成核、Volterra 开放载体与无坐标谱毯涌现（`Item12ScopePhaseBoundary`，看板行 `IT12G`）

[首页](../../../README.zh.md) · [English](CONTINUOUS-NUCLEATION-VOLTERRA-AND-SPECTRAL-EMERGENCE.md) · [Item 12 与 Crux 总汇](ITEM12-AND-CRUX-SYNTHESIS.zh.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [敞镜 Open Mirror](../../../tools/non_sovereign_mirror/README.md) · [试界场实验](../../../experiments/continuous-nucleation-volterra-emergence-lab/RESULTS.md)

*2026 年 12 月 9 日（`Row IT12G`，`order: 373`，`+0` 净新增 Lean 包——第一阶段骨架稿；待第二阶段 Lean 核验与实验结果合入后补齐精确数据）。*

*下文每条论断均严格标注认识论位置（`理 ⊢` Lean 4 机器已证、`用 ▷` 预注册试界场实测、`验 ⊭` 模型–世界边界、`独 ⊭` 律义边界、`向〔生〕 ∅_dyn` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且绝不标量化。*

---

## 1. 总览：三大连续随机支柱 + Crux 三步可操作化（`公 ⇄`）

`IT12G` 在现有 [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) 内完成零净新增包（`+0`）的三模块 `L2` Mathlib 扩展，配套纯标准库预注册证伪试界场（[`experiments/continuous-nucleation-volterra-emergence-lab/`](../../../experiments/continuous-nucleation-volterra-emergence-lab/PROTOCOL.md)），并落定 `07 §4.7` The Crux 的三步可操作化路径：

1. **支柱一 — 空间随机成核 vs. 平均场锁死（`ContinuousStochasticNucleation.lean`，`L2` Mathlib）：** *[待第二阶段核验]* 形式化二维局域邻域与半透膜屏蔽（`σ` 降耦合）如何在活噪声窗口 `ε_min < ε < ε_max` 内从 `k = 0` 自发成核，并与全互联平均场锁死、`ε = 0` 冻结锁死（`同`）、`ε > ε_max` 过噪熔毁（`乱`）及全局广播破坏局域屏蔽的失败墙形成对照。
2. **支柱二 — 非马尔可夫 Volterra 记忆与开放载体分裂稀释（`ContinuousVolterraOpenCarriers.lean`，`L2` Mathlib）：** *[待第二阶段核验]* 区分指数核在马尔可夫截断 `W ≥ W*` 下的安全性与重尾幂律记忆（`τ^-α`）导致的有限窗口通过却延迟崩塌（`Modal.FiberSplit` 墙），并形式化动态开放载体出生/分裂/合并的质量守恒与单载体质量跌破阈值的分裂稀释坍塌。
3. **支柱三 — 无坐标连续非凸自组装（`CoordinateFreeSpectralBlanket.lean`，`L2` Mathlib，`EMP1` `E2`）：** *[待第二阶段核验]* 形式化对称无标记连续耦合梯度/Langevin 动力学在分块耦合下自发破缺对称性，涌现模块化谱边界（`conductance` 下降）与 `VetoGuardedOrder`，并与均匀混合扩展图及高温热弥散失败墙对比。
4. **Crux 三步可操作化（`07 §4.7` → 工程与治理落点）：**
   - **第一步 — 通过共享基底与托管机制压缩“伪单向”外溢：** 凡存在真实物理或制度回流通道的“看似单向”外溢，通过共享基底或托管契约（escrow）显式闭环，将其拉入互惠内生视野（`reachesAlong` / `EndoRelevantAt`）。
   - **第二步 — 在[`敞镜 Open Mirror`](../../../tools/non_sovereign_mirror/README.md) 中暴露 `unvoiced_parties` 以对抗 `foreseen_scope_rewards_willful_blindness`：** 鉴于 `Item12ScopePhaseBoundary.CruxAndInvarianceDissection.foreseen_scope_rewards_willful_blindness` 已证“仅对已预见效应负责会奖励故意盲视”，[`敞镜`](../../../tools/non_sovereign_mirror/README.md)（`mirror_reflect` 的 `observations.unvoiced_parties`）在非主权前提下主动在 `缺` 通道呈明被排除发声的承受方。
   - **第三步 — 保持 [`THEWAY.md`](../../../THEWAY.md) 非标量化：** 将面对彻底单向/终代之外他者的立向（`向〔生〕 ∅_dyn`）严格留在动力学优化与标量代理目标之外（`独 ⊭`、`ParamIndep.cannot_entail`），防止 `VetoGuardedOrder` 或敞镜把规范敞开压扁为可优化指标。

---

## 2. 二维骨架中的落位

| 二维域 | `IT12G` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢`（形式化理论）** | 在 `Item12ScopePhaseBoundary` 内 `+0` 净新增包扩展 3 个 `L2` Mathlib 子模块（`ContinuousStochasticNucleation`、`ContinuousVolterraOpenCarriers`、`CoordinateFreeSpectralBlanket`；精确声明数与验凭 SHA-256 待第二阶段 Lean 核验后写入）。 | [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) |
| **`用 ▷`（试界场实测）** | 预注册纯标准库确定性证伪实验（`Track A` 空间随机成核、`Track B` Volterra 记忆与分裂稀释、`Track C` 无坐标谱毯涌现；精确冻结 SHA-256 与检验结果待第二阶段写入）。 | [`PROTOCOL.md`](../../../experiments/continuous-nucleation-volterra-emergence-lab/PROTOCOL.md)、[`RESULTS.md`](../../../experiments/continuous-nucleation-volterra-emergence-lab/RESULTS.md) |
| **`验 ⊭`（模型–世界边界）** | 有限观测前缀与有限窗口马尔可夫监控永不能替现实系统签发永恒安全证书（`NEVER_CERTIFIED_BY_FINITE_LOGS`、`FinitePrefixFirewall`）；经验落位仍属可错规则 2 辨认。 | [`check_item12_scope_phase_boundary.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/check_item12_scope_phase_boundary.py) |
| **`独 ⊭`（律义边界）** | 无论随机成核、Volterra 质量守恒还是谱边界自组装，均不逻辑蕴含对彻底单向他者的伦理立向（`EvaluativeIndependence.Independent` / `ParamIndep.cannot_entail`、`DYNAMICS_GUARDED_ORIENTATION_OPEN`）。 | [`ContinuousOneWayFirewall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousOneWayFirewall.lean) |
| **`向〔生〕 ∅_dyn`（开放立向）** | [`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且非标量化（Crux 三步可操作化之第三步）。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 贯通连续随机多主体涌现（`IT12G`）与 Crux 三步可操作化（敞镜 `unvoiced_parties`、共享基底/托管压缩、非标量化 `THEWAY.md`）。 | 第 3–6 节 |

---

## 3. 支柱一 — 空间随机成核 vs. 平均场锁死（`ContinuousStochasticNucleation.lean`）

*[待第二阶段 Lean 核验后补全精确分子与定理清单。]*

---

## 4. 支柱二 — 非马尔可夫 Volterra 记忆与动态开放载体（`ContinuousVolterraOpenCarriers.lean`）

*[待第二阶段 Lean 核验后补全精确分子与定理清单。]*

---

## 5. 支柱三 — 无坐标连续谱毯自组装（`CoordinateFreeSpectralBlanket.lean`）

*[待第二阶段 Lean 核验后补全精确分子与定理清单。]*

---

## 6. Crux 三步可操作化与预注册证伪试界场（`用 ▷`）

### 6.1 `07 §4.7` Crux 三步可操作化

1. **通过共享基底与托管机制压缩伪单向外溢：** *[待第二阶段同步精确 Lean 锚点与实验见证。]*
2. **在敞镜中暴露 `unvoiced_parties` 对抗 `foreseen_scope_rewards_willful_blindness`：** 基于 [`CruxAndInvarianceDissection.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/CruxAndInvarianceDissection.lean) 与 [`tools/non_sovereign_mirror/README.md`](../../../tools/non_sovereign_mirror/README.md)。
3. **保持 `THEWAY.md` 非标量化：** 基于 [`THEWAY.md`](../../../THEWAY.md) 与 `ParamIndep.cannot_entail`（`独 ⊭`）。

### 6.2 预注册证伪试界场（`experiments/continuous-nucleation-volterra-emergence-lab/`）

*[待第二阶段 `emp-lab` 运行与冻结 SHA-256 指标同步。]*
