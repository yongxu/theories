# 零副本立核与理／文／字三层共生：方向锚点与极简优雅设计

> **状态：`RETIRED`（2026-12-20 已退役归档至 `refs/salvage/wen-classical-discourse-2026-12-20`；原 `FROZEN` 决定保留）。**
> `wen/classical/discourse/`（15 文件 / 3,891 Py LOC）及仅测 `discourse/` 的 5 个单测已退役；现役古典皮肤工作位于 Rust `wen/crates/daoli-wen-skin/`。
>
> **实际体积 vs 预算 / 硬停机线（Step-1 实测）：**
> - [`formal/Dao/Core/Basis.lean`](../../history/pieces/formal-retired/2026-12/Basis.lean)：**`117` LOC**（原 `146`；已移除未使用 `Unit` 与重型 `MacroUnit` 导入，将 `atlasStep`/`macroAtlasGlue` 移入 `BasisPullbacks.lean`；`#[]` 零公理）≤ `150` LOC 预算。
> - [`formal/Dao/Alignment/BasisPullbacks.lean`](../../history/pieces/formal-retired/2026-12/BasisPullbacks.lean)：**`316` LOC**（原 `298`；`#[]` 零公理；`landedCatchPullback` 已改为直接 `fisheryDeadline` 归谬）。其中 **`snowCrabConcurrentPullback` 实测 `50` LOC**（第 `91–140` 行）— **超 `30` LOC 硬顶**。
> - `wen/classical/discourse/` 运行时（`11` 个 `.py` 文件）：**`3,891` LOC**（`__init__.py` 78 · `articulation.py` 638 · `blind_trial_m2.py` 314 · `codecs/__init__.py` 18 · `codecs/comp_zh_codec.py` 228 · `codecs/idiomatic_zh_codec.py` 443 · `codecs/protocol.py` 203 · `compositional.py` 641 · `idiomatic_parity.py` 259 · `m1_live_bridge.py` 505 · `semantics.py` 564）— **超 `1,500` LOC 预算与 `2,000` LOC 硬停机线**。
> - `wen/classical/tests/`（`5` 个 `.py` 文件）：**`1,772` LOC** — **超 `600` LOC 预算**。
>
> **M1 / M2 诚实边界纠偏（Step-1）：**
> - `discourse/articulation.py`（已退役）**当时仍被 `9` 个模块实际导入**（`6` 个运行时模块：`__init__.py`、`blind_trial_m2.py`、`codecs/protocol.py`、`compositional.py`、`idiomatic_parity.py`、`m1_live_bridge.py`；`3` 个测试模块：`test_discourse_compositional.py`、`test_discourse_m1.py`、`test_idiomatic_zh.py`），提供共享类型、错误与 M0 辅助函数，**显式冻结待干净迁移**。
> - `snow_crab_concurrent_breach` 检验的是合成 `WireNodeCert` 审计擦除/伪防检查，**并非** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`。
> - `constitutional_brake` 以动作记录编码仅触发 `W2_YUAN_CANNOT_BE_LI`（规范壁阻断），**并非** `BrakeReview.noQuorumAfterInvocation` 的法定人数/门槛/到期动力学。
> - M2 盲测卷（`M2_BLIND_TRIAL_SHEET.zh.md`）已诚实标定为 **`ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL`**（缩写查表与语法自检，非真实对齐判断盲测）。
>
> **历史落地记录（基于 `main` 的 `f180a85a51`；原蓝图起草于 `dd9d83bdb4`；以下 `discourse/` 文件已归档至 `refs/salvage/wen-classical-discourse-2026-12-20`）：**
> - `wen/classical/discourse/compositional.py`（12 算子 Kraft-1 组合内核，0 汉字，60 个随机 `|S|≥3, |A|≥3` 有限模型校验）
> - `wen/classical/discourse/codecs/comp_zh_codec.py` 与 `wen/classical/discourse/codecs/idiomatic_zh_codec.py`（默认/零重叠替换字表与参数化自然宏构式双射编解码器）
> - `wen/classical/discourse/m1_live_bridge.py`（零 `; @bridge` 旁路，直连三锁 WASM 并通过 6/6 双路径操作字/比特变异翻转校验；`rust_formal_refinement_proved = False`）
> - `wen/classical/discourse/M1_INTEGRATED_REPORT.zh.md` 与 `wen/classical/discourse/IDIOMATIC_COMPARISON.zh.md`（字节级确定性报告）
> - Step-1 旧栈（14 个文件）与被取代的 M0 句级枚举文件（7 个文件）已在 M2 退役；`rust_formal_refinement_proved = False`。

---

## 1. 已拍板的大方向（不可逆记忆锚点）

1. **理 / 文 / 字 三层解耦（汉字与语义彻底脱钩）**
   - **第 0 层 · 理**：`formal/Dao/` 的零公理语义与动力学本身，不绑任何字形、读音或语序。
   - **第 1 层 · 文**：符号无关、无括号、表层无变量的一维话语演算 $(\Gamma, F, E) \xrightarrow{\omega} (\Gamma', F', E')$；纯二进制前缀码与暂定文言在此平权。
   - **第 2 层 · 字**：可撤销、可替换、经机器一致性校核的编码表（`binary-prefix`、`classical-zh` 或任意实验字母表）。[`wen/atlas/`](../atlas/README.md) 降格为版本化的历史与关系假说库，不再充当语义完备性定义。
2. **零副本立极小生成基（`Basis`）＋「删一即塌」独立性门禁**
   - 不大拆 12.3 万行 `formal/Dao/`，不新造平行 Lean 内核（守 `DE-15`）。只从既有零公理 Core 小文件导出极小生成基；任何原语想进基并获得《文》的原子符号位，必须附带反模型证明——删掉它，至少一条核心定理崩塌。
3. **12.3 万行旧库反转为「反向收编（Pullback）考场」**
   - 不动旧锚点与论文 `citations.json`，逐个把代表性定理（AD1、`LandedCatch`、雪蟹、`BrakeReview`、`MacroUnit`）反收为生成基的短证明（目标 5–20 行），让机器直接检验生成基是否足够与压缩率是否真实。
4. **以核生文、以文逼核双向共生 ＋ 彻底消灭 `; @bridge` 旁路（`DE-27`）**
   - 可检验的语义必须从一维话语本身精化得出，严禁通过头部注释旁路塞入判定参数。
5. **核心试金石**
   > **若尽易其字，理犹存乎？若略其言，所辨犹全乎？**

---

## 2. 最优雅的具体构造（综合 3 路只读推演）

### 2.1 第 0 层极小生成基（6 个既有零副本原语，`crystal-basis`）

不新建任何重复 `struct`，拟以单个薄门面 `formal/Dao/Core/Basis.lean`（仅 `export` 与一行 `abbrev` 适配，≤ 150 行）汇聚以下 6 个既有原语：

| # | 既有 Lean 声明 | 角色 | 「删一即塌」独立性见证 |
|---|---|---|---|
| 1 | `Unfolding.Process`（[Unfolding.lean](../../formal/Dao/Core/Kernel/Unfolding.lean#L24)） | 带标迁移 `S → A → S → Prop` | 删之则 `Trace`/`Enabled`、`localExactIffTraceExact`、`productProcess`、`BrakeReview.releaseTraceRequiresTick` 塌缩 |
| 2 | `Observation.Closed`（[Observation.lean](../../formal/Dao/Core/Kernel/Observation.lean#L36)） | 模态不变性（经 `Box`） | 删之则 `agreeRefutesClosedCert`、`ParamIndep.notEntails`、`FiniteLog.splitPassesBad`、`AirGapCut` 塌缩 |
| 3 | `Persistence.Gfp`（[Persistence.lean](../../formal/Dao/Core/Kernel/Fixpoint.lean)） | 最大后不动点（`BestSound`/`ViabilityKernel`） | 删之则 `ViabilityKernel`、`JointKernel`、`Triple.body`、`Continuation.sameIffBestSound`、`ScaleTube.certifiesGfp` 塌缩 |
| 4 | `Persistence.Lfp`（[Persistence.lean](../../formal/Dao/Core/Kernel/Fixpoint.lean)） | 最小前不动点（`#[]` 构造性独立于 `Gfp`） | 删之则 `lfpBoxNonrecurrent`、`lfpBoxNotGfpDiamond`、`orderedScaleTimesLfp` 塌缩 |
| 5 | `Persistence.OrderedScale`（[Persistence.lean](../../formal/Dao/Core/Kernel/Fixpoint.lean)） | 有序可加幺半群（含 `Interchange`/`RightCancellative`） | 删之则 `DiscreteDissipative`、`QuasiDist`/`VSimulation`、`CommMonoid`（`le := Eq`）、`concurrentDrainBreachesFloor` 塌缩 |
| 6 | `ScaleUnit.HorizonAtlas`（[ScaleUnit.lean](../../formal/Dao/Core/Structure/CoupledWeb.lean)） | 多片覆盖与和乐/粘合 | 删之则 `GlobalSection`/`PairwiseOverlapAgree` 与 Möbius 三环阻障（`MacroUnit.lean:246`）塌缩 |

- **降级为派生组合子（不占基本符号位）**：`PrefixSplit`/`FiniteLog`（子类型 `{x // D x}` 上的 `Closed`）、`ParamIndep`（`paramIndepIffClosed`）、`JointKernel`/`KnowsAlways`/`Triple.body`/`Continuation.Same`（`BestSound` 的不同 `R`）、`Unread`（`unreadIffFiberLift`）、`WriteGraph`/`AirGapCut`（`Closed + EdgeReach`）、`CommMonoid`（`le := Eq` 特例）、`CutAt`/`NoReturnAt`、`OpenFuture`（`Reach`）、`PaidFromMargin`。
- **需靠一行 `abbrev` 消弭的既有签名摩擦**：`Process`（关系）vs `detProcess`/函数步；`Boundaries` 固定 `D := True` vs `FiniteLog` 子类型 `{x // D x}`；`localExactIffTraceExact` / `Unread` / `FiberLift` / `AsWhole` / `ExactHorizon` 多套纤维提升别名；四份重复传递闭包（`WriteReach`、`EdgeReach`、`relClosure`、`Reach`）；`CoupledZiWeb` 与 `HorizonAtlas` 解耦（以 `MacroUnit.FramedWeb` 粘合）。
- **5 条代表性反收目标（每条压至 5–20 行）**：`AD1`（`restrictedSplit`）、`LandedCatch`（`Closed`/`fiberRel` + `splitAt`）、雪蟹并发越界（`OrderedScale` + `RightCancellative` + `positiveFloor`）、`BrakeReview`（`Invariant` + `OpenFuture` + `repeated`）、`MacroUnit`（`splitAt` + `FiberLift` + `OrderedScale` + `HorizonAtlas`）。

### 2.2 第 1 层最小话语演算（12 算子，零旁路，`wen-calculus`）

- **话语状态三元组** $(\Gamma, F, E)$：
  - $\Gamma$：de Bruijn 绑定栈（对齐 [`xing.rs`](../crates/daoli-wen-li/src/xing.rs#L22) 的 `Xing::Var(u16)`）＋ 单元只读词表 $\Sigma$（携带声明墙与宇宙阶）；
  - $F$：前缀规约帧 `(open, vals)`，收尾要求 `open = [] ∧ len(vals) = 1`；
  - $E = (\text{wall}, \text{gaps})$：墙序 $S1(\text{理}) < S2(\text{验}) < S3(\text{愿})$，并取上确界与缺口并集。`emit_S1` 要求 `wall = S1 ∧ gaps = ∅`（守 `验 ⊭`、`独 ⊭`）；`emit_S2` 要求 `wall ≤ S2 ∧ gaps = ∅`；`emit_S3` 恒保留 `gaps` 且禁降入 `S1/S2`。
- **Kraft-1 完备前缀码（$4 \cdot 2^{-3} + 8 \cdot 2^{-4} = 1$）12 算子**：
  - `000` `REF(i)`（0 元，de Bruijn 回指：`近`/`次`）· `001` `SYM(id)`（0 元，词表符号）· `010` `APP`（2 元，`施`）· `011` `ALL`（2 元，`各`）
  - `1000` `EX`（2 元，`有`；缺阶即注 `Omit(MissingLevel)`）· `1001` `LVL(k)`（1 元，`零阶`/`一阶`…）· `1010` `CONJ`（2 元，`且`）· `1011` `NOT`（1 元，`非`）
  - `1100` `EQ`（2 元，`同`）· `1101` `STEP`（2 元，`续`，注 `S2 ⊔`）· `1110` `WALL(w:2b)`（1 元，`理`/`验`/`愿`/`未`）· `1111` `OMIT(r:ℕ)`（0 元，显式诚实缺口 `阙阶`/`阙证`/`阙指`）
- **零旁路精化链**：`一维字符/比特流 → Layer-2 可换双射 Codec → 规范算子流 ω → 确定性精化器 (∅, [], (S1, ∅)) → Xing::encode_canonical / Lean / 有限模型 / WASM`。判据键 `(encode_canonical(Term), E.wall, E.gaps)` 与表面字母表完全无关。
- **历史硬反例直通**：[`CLASSICAL-NOTATION.md`](../../history/wen-legacy-archive-20261226/crates/daoli-wen-skin-legacy/CLASSICAL-NOTATION.md#L24) 的 `有甲属试域使真`（句法唯一、两库分别需 `一阶之有` / `二阶之有`）在缺少显式 `LVL k` 时自动写入 `Omit(MissingLevel)`，在 `emit_S1/S2` 处 fail-closed 拒猜。
- **M0 四句「演算 / 二进制 / 无括号文言」精确对照**（字表：`0 境` / `1 策` / `2 全` / `3 见` / `4 害` / `5 辨` / `6 异` / `7 缓` / `8 今` / `9 行`，`ℕ` 为一元码 `1ⁿ0`）：
  1. `各境皆有策可全`（`E=(S1,∅)`，**43 bits**）：`ALL (SYM 0) (LVL 1 (EX (SYM 1) (APP (APP (SYM 2) (REF 1)) (REF 0))))` ｜ `011 0010 100110 1000 00110 010 010 001110 00010 0000` ｜ `各境一阶有策施施全次近`
  2. `有一策可全诸境`（`E=(S1,∅)`，**43 bits**）：`LVL 1 (EX (SYM 1) (ALL (SYM 0) (APP (APP (SYM 2) (REF 0)) (REF 1))))` ｜ `100110 1000 00110 011 0010 010 010 001110 0000 00010` ｜ `一阶有策各境施施全近次`
  3. `同见而异害`（`E=(S2,∅)`，禁升 `S1`，**110 bits**）：`WALL S2 (LVL 1 (EX (SYM 0) (LVL 1 (EX (SYM 0) (CONJ (EQ (APP (SYM 3) (REF 1)) (APP (SYM 3) (REF 0))) (NOT (EQ (APP (SYM 4) (REF 1)) (APP (SYM 4) (REF 0)))))))))` ｜ `111001 100110 1000 0010 100110 1000 0010 1010 1100 010 0011110 00010 010 0011110 0000 1011 1100 010 00111110 00010 010 00111110 0000` ｜ `验一阶有境一阶有境且同施见次施见近非同施害次施害近`
  4. `未辨其异，愿缓其行`（`E=(S3,{ExplicitUnresolved})`，禁降 `S1/S2`，**85 bits**）：`CONJ (WALL U (NOT (APP (SYM 5) (SYM 6)))) (WALL S3 (APP (SYM 7) (STEP (SYM 8) (SYM 9))))` ｜ `1010 111011 1011 010 001111110 0011111110 111010 010 00111111110 1101 001111111110 0011111111110` ｜ `且未非施辨异愿施缓续今行`

### 2.3 反 `Blueprint-v6` 硬锁与反平庸门禁（`elegance-redteam`）

> **当前落地进展（M1 已收口，M2 旧栈已退役）**：第 1 层 12 算子真组合内核（`compositional.py` + `comp_zh_codec.py` + `idiomatic_zh_codec.py`）与零旁路活核桥接器（`m1_live_bridge.py`）已消除 `; @bridge` 旁路与句级枚举。Step-1 机械皮文件（14 个）及被取代的 M0 句级枚举文件（7 个：`experiment_m0.py`、`M0_PROOF_OF_LIFE.zh.md`、`classical_zh_codec.py`、`binary_codec.py` 及 3 个旧单测）均已在 M2 退役；`semantics.py` / `articulation.py` / `codecs/protocol.py` 保留作共享语义与协议基座。

1. **五道结构硬锁**：
   - 零新根目录、零 `docs/design/` 影子 `.lean` 森林（仅 `formal/Dao/Core/Basis.lean` 单个零副本门面）；
   - 每次提交守**净行数棘轮（Net-LOC ratchet）**，禁止新增 `*_LEDGER.json` / `*_COVERAGE.md` 装饰看板；
   - CI 禁收任何带 `@bridge` 或预裁定结果的输入；
   - 禁止新增无真实证明体依赖的 `@[refines]` 标签（`SPINE-REVIEW.zh.md:49`）；
   - 停机线：单一里程碑连续 2 次「以文逼核」失败或单条 Pullback 胶水 > 150 行即停手汇报。
2. **三条反平庸门禁**：
   - **真 Pullback 检验**：证明体必须真实调用 ≥1 条非别名 `Basis` 引理，统计净减行数/消除前提数，禁止 `_h*` 死假设（`DE-07`/`DE-11`）和一般定律顶层 `decide`（`DE-09`）；
   - **真组合双编码检验**：**禁用句级枚举操作码**；所有算子须为通用组合原语，在 ≥50 个随机 `|S|≥3, |A|≥3` 有限模型与未见深度组合（如 3 层 `∀∃`/`∃∀` 反转、链式 `SPLIT+GUARD`）上校验双编码 AST/真值全同与单比特/单字变异敏感性；
   - **可测量「以文逼核」**：仅当第 1 层编码阻力真实催生了 `formal/Dao/Core/` 的提交（删重复原语、合并 ≥2 条证明签名或显著缩短 Pullback 胶水）才计为一次有效共生，纯文档/包装引理不计数。

---

## 3. M0 → M1 → M2 极简节拍、预算与退役清单

| 阶段 | 交付范围 | 体积上限 / 预算 | 硬证伪与停机线 |
|---|---|---|---|
| **M0（收口真组合演算）** | `formal/Dao/Core/Basis.lean` + 以 §2.2 的 12 算子组合内核取代句级枚举 + 6 条证伪线 | `Basis.lean` ≤ 150 LOC（实测 **`117`**）；`discourse/` 运行时 ≤ 1,500 LOC（实测 **`3,891` — 已超硬停机线**）；测试 ≤ 600 LOC（实测 **`1,772` — 已超预算**） | `discourse/` > 2,000 LOC → **已触发，现 `FROZEN`** |
| **M1（反向收编 ＋ 活核直连）** | 5 条真实 Pullback（`AD1`、`LandedCatch`、雪蟹、`BrakeReview`、`MacroUnit`），无 `; @bridge` 旁路直连活核；`wen/atlas/` 维持只读出处 | 每条 Pullback 5–20 LOC（硬顶 30 LOC）；`snowCrabConcurrentPullback` 实测 **`50` LOC — 已超硬顶** | 超 30 LOC 说明 `Basis` 未抽透 → **已触发，现 `FROZEN`** |
| **M2（清债退役 ＋ 缩写查表自检）** | 清理 Step-1 机械皮与 `; @bridge` 栈；10 题卷降格标注为 `ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL`（非真实对齐判断盲测） | **净删 ≥ 4,500 LOC**；停止 `wen/classical/discourse/` M3 扩展 | **已冻结**：下一次真实《文》试验迁至 `wen/crates/daoli-wen-skin/`（真实 `MIR-RRI-2` 定理对） |

*（已决议：Python `wen/classical/discourse/` **`FROZEN`**，不再扩展 M3；下一次真实《文》试验移至 Rust `wen/crates/daoli-wen-skin/` 的真实 `MIR-RRI-2` 定理对。）*
