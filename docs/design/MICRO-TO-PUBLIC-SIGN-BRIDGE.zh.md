# 从微观分化到可公开审阅的记号（`MicroToPublicSignBridge`）

> **对应形式化模块：** [MicroToPublicSignBridge.lean](../../formal/Dao/Alignment/Theory/MicroToPublicSignBridge.lean)（`Dao.Alignment.Theory.MicroToPublicSignBridge`，纯 `Init` 构造性证明，无 `funext`、无 `Classical`、无 `sorry`/`admit`/`native_decide`/`by decide`；逐条 `#print axioms` 已确认 23 项公开定理与 `cohortLockProbe` 全部无公理依赖 `[]`）。

---

## 1. 原问（前沿缺口 3）

一个系统内部已经长出了某种**微观分化**（例如激活空间里线性可分的两类表征 `micro s₁ ≠ micro s₂`），什么时候才能说它真正升级成了一个**可公开审阅、表征无关的记号**——即一个**完全不读取私有内部状态 `priv`、也没有预对齐听者词典**的独立核验者 `check : C → Bool`，仅凭公开载体就能精确判定并经受反事实审计？

反过来，如果一个微观分化本来就读得到于既有的公开观测量，额外「提升」它又是否真的带来新区分？可提升本身，能不能推出「应当公开」或「由谁承担代价」？

---

## 2. 最小定理与三面必要性反见证

### 第一部分：三道结构障碍（微观分化 ≠ 公开可审阅记号）

导出管道 `ExportPipeline S M C` 由两步组成：`emit : S → M`（微观到公开消息）与 `deliver : M → C`（下游传递/改写/压缩），组合载体为 `carrier s := deliver (emit s)`。

- **`internalDistinctionBlindToPublicChannel`**（`DE-22` 静态探针墙）：即使 `micro s₁ ≠ micro s₂` 分开了满足 `D s₁ ∧ ¬ D s₂` 的两个状态，只要 `emit s₁ = emit s₂`，就构成 `FiberSplit emit D`（[Observation.lean](../../formal/Dao/Core/Kernel/Observation.lean)），一切读 `emit` 的 `Prop` 解码器、`emit`-封闭证书与 `Bool` 核验器都无法同时完备且可靠。推论 `internalDistinctionBlindToCoarserExport` 由 `fiberSplitMapCoarsen` 给出。另附两处跨模块锚点：
  - `unwrittenMicroStaysBlind`（[SignalOrigin.lean](../../formal/Dao/Core/Communication/SignalOrigin.lean) 的 `neverWritten`）：从不写入可观测身体的微观差异，对一切历史规则完全隐身。
  - `airGappedPublicChannelStaysBlind`（[Differences.lean](../../formal/Dao/Core/Communication/Differences.lean) 的 `cutKeeps`）：被 `AirGapCut` 与内部写点隔离的公开节点，不管写点如何变动都保持不变。
- **`downstreamOverwriteErasesMicroDistinction`**（`Exp 3B` / `CS1` 墙）：即使 `emit s₁ ≠ emit s₂` 在导出时保住了差异，只要下游改写或扩容塌缩使 `deliver (emit s₁) = deliver (emit s₂)`，就破坏 `NonErasingDeliver` 并产生 `FiberSplit pipe.carrier D`，下游任何 `Prop` 解码器或 `check : C → Bool` 均无法恢复 `D`。
- **`publicSplitRefutesSoundAlarm`**（`验 ⊭` 桥接，[FiniteLog.lean](../../formal/Dao/Core/Kernel/FiniteLog.lean)）：只要 `pipe.carrier` 分裂 `D`，就在时域 `0` 构成 `PrefixSplit`，一切可靠布尔警报都会在失效状态上静默（`splitPassesBad`），且无精确前缀证书（`splitRefutesExactCert`）。
- **`unanchoredBroadcastLocksOutOrigin`**（[SharedSigns.lean](../../formal/Dao/Core/Communication/SharedSigns.lean) `Gloss.takenUpLocks` / `uptakeLoses`）：若无外部反事实审计保住原始区分的可达性，一旦群体改写并广播 `[1]`，后续所有代际记录永久锁死在 `[1]`，原义 `0` 永不重返候选集且 `resolve` 恒为 `some 1`；而仅把 `[1]` 追加到 `[0]` 旁边则令 `resolve` 在第 `1` 步后塌为 `none`。配套 `cohortLockProbe` 与 `cohortLockDetectedByPublicProbe` 展示只读公开记录 `List Nat` 的审计探针可检出一切锁定代际。

### 第二部分：精确充要提升定理（`microToPublicSignIff`）

对目标区分 `D : S → Prop`、受损/锁定载体谓词 `Corrupted : C → Prop`、只读 `C` 的核验器 `check : C → Bool` 与反事实探针 `probe : C → Bool`（**二者均在类型上与 `priv` 隔离**）：

```text
FaithfulExport emit D            := ¬ FiberSplit emit D
NonErasingDeliver emit deliver D := ∀ s₁ s₂, emit s₁ ≠ emit s₂ → deliver (emit s₁) = deliver (emit s₂) → (D s₁ ↔ D s₂)
CounterfactualAudit pipe Corrupted probe :=
    (∀ s, probe (pipe.carrier s) = false) ∧ (∀ c, Corrupted c → probe c = true)
```

- **`microToPublicSignIff`**（另有无截面 `Prop` 版 `microToPublicSignPropIff`）：在具备载波截面 `retract : C → S`（`∀ s, pipe.carrier (retract (pipe.carrier s)) = pipe.carrier s`）、`[DecidableEq M]` 与 `[DecidablePred D]` 下，

  ```text
  (∃ check : C → Bool, PublicReviewableSign D pipe Corrupted check probe)
    ↔ FaithfulExport pipe.emit D
      ∧ NonErasingDeliver pipe.emit pipe.deliver D
      ∧ CounterfactualAudit pipe Corrupted probe
  ```

  其中 `PublicReviewableSign` 同时打包精确性（`ExactPublicVerifier`）、表征无关性（`RepInvariantVerifier`，由 `repInvariantOfExact` 自动导出）与 `CounterfactualAudit`。另证 `verifierBlindToPrivate`（同载体必同判）与 `auditSeparatesCorrupted`（忠实载体与受损/锁定载体永不相撞）。
- **正向见证 `promotedSignPositiveWitness`**：在 `S := Bool × Bool`（区分位 `s.1` + 私有干扰位 `s.2`）上，只导出 `s.1` 到 `Option Bool` 并用探针识别 `none`，三条件全满足且 `check` 对 `s.2` 完全盲视。
- **3 个最小构造性必要性反见证**（逐一撤掉任一条件，保留其余两条，提升立即失败）：
  1. **`dropFaithfulExportBreaksReviewability`**：`emit _ := false` 塌缩 `D`，`deliver := some` 无擦除（空真满足 `NonErasingDeliver`），`probe` 正常隔离 `none`；但不存在任何 `check`。
  2. **`dropNonErasingDeliverBreaksReviewability`**：`emit := id` 忠实，`probe` 正常隔离 `none`；但下游覆盖 `deliver _ := some false` 擦除区分；不存在任何 `check`。
  3. **`dropCounterfactualAuditBreaksReviewability`**：`emit := id` 忠实、`deliver := some` 单射；但盲探针 `probe _ := false` 放过锁定/受损载体 `none`；`PublicReviewableSign` 对一切 `check` 失败。

### 第三部分：笨基线对偶检查与规范边界（`独 ⊭`）

- **`dumbDirectObservableMatchesPromotedSign`**：只要 `D` 早已可从既有公开观测量 `obs₀ : S → Q₀` 读出（`∀ s, D s ↔ d₀ (obs₀ s)`），提升内部微观特征得到的 `check ∘ pipe.carrier` 与直接读 `d₀ ∘ obs₀` 在每个状态与每对状态的等价划分上**完全一致**，新增区分力为零。
- **`strictExpansionOverBaseObservableWitness`**（via `Observation.wideningRefinesSeparates`）：在 `Bool × Bool` 上，若 `obs₀ := Prod.fst` 对 `D s := s.2 = true` 存在 `FiberSplit`，则无任何 `obs₀` 基线能恢复 `D`，而提升 `emit := Prod.snd` 严格精化划分并满足 `PublicReviewableSign`。
- **`signPublicationNotEntailed` / `signPublicationContextNotEntailed`**（[Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean) `ParamIndep.cannotEntail` / `cannotEntailDep` / `admitsRival`）与具体见证 **`signPublicationPolicyWitness`**：描述「是否可提升」的规律独立于评价参数（`独 ⊭`），因此**永远不能**逻辑推出「该不该公开」「谁的隐私或注意力代价优先」。

---

## 3. 来源 → 转化 → 代价账本（`AGENTS.md` `#generation`）

| 账目 | 内容 |
|---|---|
| **来源（外部输入）** | 既有微观状态空间 `S` 及其目标区分 `D`、导出函数 `emit`、下游传递 `deliver`、以及不读 `priv` 的外部反事实探针 `probe` 与 `Corrupted` 类别（**零预对齐听者词典，零隐藏神谕**）。 |
| **转化（内部关系机制）** | 复合公开载体 `deliver ∘ emit`；仅读 `C` 的核验器 `check : C → Bool`；以 `CounterfactualAudit` 排斥受损/锁定载体。无害合并（同 `D` 值）被允许。 |
| **代价与边界** | 非塌缩导出带宽、抵御下游覆写的保留成本、以及外部反事实探针的探测预算均须真实支付；不宣称免费获得。 |

---

## 4. 与既有实证和形式工作的联系

| 来源 | 联系 |
|---|---|
| [`DE-22`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) / [`EMP1-E1`](../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) | 静态线性探针可读 ≠ 公开行为可回返；对应 `internalDistinctionBlindToPublicChannel` 与 `unwrittenMicroStaysBlind`。 |
| [`rediscovering-rigor-v1` Exp 3B](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md) / `CS1` | 下游 `W_V`/MLP 覆写抹除路由回路、扩容后照护通道塌缩；对应 `downstreamOverwriteErasesMicroDistinction`。 |
| [`SharedSigns.lean`](../../formal/Dao/Core/Communication/SharedSigns.lean) / [`SignalOrigin.lean`](../../formal/Dao/Core/Communication/SignalOrigin.lean) | 群体记录锁死与只追加失辨（`Gloss.takenUpLocks`/`uptakeLoses`）及未写入差异不可辨（`neverWritten`）。 |
| [`ANCHOR-FREE-CALIBRATION.zh.md`](ANCHOR-FREE-CALIBRATION.zh.md) | 同属无隐藏锚点/神谕路线：彼处刻画无锚多通道共移校准，此处刻画微观分化升级为可公开审阅记号的三条充要条件。 |

---

## 5. 仍未解决的缺口

1. **真实神经网络中非擦除导出通道的自发构造**：本定理只刻画了**何时**微观分化构成可公开审阅的记号，并未说明真实神经网络在**没有监督损失、架构护盾或外部选择压**的情况下，怎样自发构造并长期保住不擦除的 `(emit, deliver)` 与独立 `probe`。
2. **`Corrupted` 与 `retract` 的现实落地**：在开放世界里，受损/锁定载体集合本身随环境漂移，`check` 与 `probe` 还会受有限采样（`验 ⊭`）与共因漂移限制。
3. **规范决策不在推导之内**：即便满足全部三条件，是否公开、对谁公开、由谁承担带宽与隐私成本，仍属价值取舍（`独 ⊭`）。
