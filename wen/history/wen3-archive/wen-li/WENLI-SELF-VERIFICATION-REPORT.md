# 《文理自证报告》—— `daoli-wasm/wen-li/` 双镜三角自验、向下收四柱与可执行 WASM 自举核验

[文理总纲文档](../../../../theories/becoming/daoli/WENLI-CORE.zh.md) · [双镜自证架构](../../../../history/wen-legacy-archive-20261226/docs/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) · [四律内核 `文理四律.wen`](文理四律.wen) · [七子推导 `文理七子.wen`](文理七子.wen) · [名树六案 `文理名树.wen`](文理名树.wen) · [合阻丛束 `文理合阻.wen`](文理合阻.wen) · [多纤槽位 `文理多纤.wen`](文理多纤.wen) · [收四柱总纲 `文理总纲.wen`](文理总纲.wen) · [可执行执核 `文理执核.wen`](文理执核.wen) · [自验脚本 `verify_wen_li_self.py`](verify_wen_li_self.py)

> **地位与硬界声明（`AGENTS.md` 规则 1、2）：**
> - **`[verified: dual-kernel WASM, EXACT_LEAN=0]`**：全部 6 份古典「文」3.0 证明模块（共 **`146` 条源码定理**、`157` 个定义、`49` 个类型/记录）均经 `daoli_elab_wasm.wasm`（独立 `goal_origin === "daoli-goal"`、`S1` 洁净）× 冻结 Rust `daoli_kernel_wasm.wasm`（`178,251 B`）× 自举 `wen-kernel.wasm`（`194,449 B`，`0` imports、`0` floats）双核 `op 1` + `op 2` 100% 字节一致校验，导出零公理 Lean 4（静态审计 0 `axiom` / 0 `sorry` / 0 `admit` / 0 `unsafe` / 0 `Mathlib` / 0 `propext` / 0 `Classical.choice`）；本报告在 `EXACT_LEAN=0`（`ZERO_OWN_LEAN_PROCS`）模式下生成，未调用宿主 `lean`/`lake` 进程。
> - **`[tested: self-hosted WASM]`**：可执行「文」模块 [`文理执核.wen`](文理执核.wen) 由自举编译器 `wen-stage2.wasm` 直接编译为 `7,818 B` 独立 WASM（`0` imports、`0` floats、`WebAssembly.validate === true`），实测通过全部 6 组认知夹逼态（`定/略/缺/⊥/退`）与全部 6 组悬崖案例（`古松/飞鸟/石雕鸟[coarse→缺, probed→定]/折翼鸟/企鹅/断铁索`），且 `wen-stage2.wasm == stage3` 字节级不动点一致。
> - **双不推硬界**：`NEVER_CERTIFIED_BY_FINITE_LOGS` · **`验 ⊭`**（有限机检永不签发永恒安全证书）· **`独 ⊭`**（纯动力学律永不推出规范立向）。
> - **诚实边界说明**：[`文理七子.wen`](文理七子.wen) 将 `Sort 0` 伴随三元组提升为 `Type` 级理解范畴 CwF 与 `Sort (u+1)` 分层自证，而完整的无类型 μCIC 类型检查器健全性仍由 `DaoliUCIC.CarneiroSoundness` 与冻结双微核共同承担，不作越界宣称。

---

## 一、自验内核与自举不动点指纹

| 构件 | 字节数 | SHA-256 | Imports / Floats | 状态 |
| :--- | ---: | :--- | :---: | :--- |
| 冻结 Rust 微核 `daoli_kernel_wasm.wasm` | `178,251` | `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` | `0` / — | 锁定不变，SHA-256 精确吻合 |
| 自举古典「文」微核 `wen-kernel.wasm` | `194,449` | `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4` | `0` / `0` | 由 `wen-stage2.wasm` 现场编出，与预置版 100% 字节一致 |
| 自举编译器 `wen-stage2.wasm == stage3` | `112,967` | `a2289b411366244a8ff0d0f0212dc55e3b22a5c5d1f6df93e9438bab155a6571` | `0` / `0` | `stage2 == stage3` 字节级不动点一致（`bit_exact = true`） |
| 可执行文理执核 `文理执核.wen → WASM` | `7,818` | `a8d992685179ce37e363abbfccd85f54e5082672173a56c0e7bb35ce69396eca` | `0` / `0` | `WebAssembly.validate === true`，6/6 夹逼态 + 7/7 悬崖用例全绿 |

---

## 二、六份古典「文」3.0 证明模块三角互验账本

| 模块 | 核心内容 | 源码 `律/定/型` | `goal_origin` / `stratum` | `root_id` / `steps` | `DCERT` / `goal` (B) | `frozen` / `wen` 堆占用 (B) | `op 2` 0-ax Lean 4 (B / 导出 `theorem`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| [`文理四律.wen`](文理四律.wen) | `境`（`View`/`pullback`/`StrictDescent`/`GluedView`/表里如一与不一）、`衡`（`Σ⊣p*⊣Π`/定略缺⊥/逆变探/Wall 1–2）、`迭`（耗散`器`储耗补+`Gfp`存+`退`）、`格`（`ModeBase`+`StrictQuote v<n`+Lawvere 破格） | `61 / 44 / 19` | `daoli-goal` / `S1` | `220` / `25,399` | `156,744` / `8,623` | `5,766,916` / `6,610,780` | `127,138` / `59`（双核 100% 一致） |
| [`文理七子.wen`](文理七子.wen) | 7 构造子 μCIC（`体/此/典/凡/函/施/令`）自四律推导（`TelExt`/`displayView`/`sectionMap`/`PiFam`/`piTranspose`/`piCounit`/`piApp`/`letSection`/定义级 `β/η/ζ`/`termLawOrigin` 7 支/`DeclKind` 归迭）+ Wall-4 `Sort(u+1)` 分层自证（`StratifiedLayer.{u}`/`wall4_wenli_ucic_stratified.{0,1}`） | `13 / 17 / 6` | `daoli-goal` / `S1` | `291` / `11,885` | `55,935` / `7,093` | `3,416,525` / `3,382,349` | `49,541` / `20`（双核 100% 一致） |
| [`文理名树.wen`](文理名树.wen) | 3 阶 `名`（`InternalName`/`ExactName`/`换名不异真`/`名可名非常名`）、反 Cyc 双边树（`StructEdge [S1]` 生命中立 vs `CalibratedEdge [S2]` `LueV`）、悬崖六案（`古松/飞鸟/石雕鸟/折翼鸟/企鹅/断铁索`）、八阶闭环（`道·律·愿·法·术·器·验·名` + `eightfold_cycle_feedback`） | `37 / 41 / 13` | `daoli-goal` / `S1` | `358` / `37,948` | `222,018` / `16,139` | `10,549,273` / `12,555,377` | `199,884` / `54`（双核 100% 一致） |
| [`文理合阻.wen`](文理合阻.wen) | 律一 `境` 原生纤维丛合阻（`HorizonAtlas`/`LocalSection`/`GlobalSection`/`PairwiseOverlapAgree`/`LocalTriviality`/`PairwiseOverlapConsistent`）、`GluedView` 二片下折、`MobiusTriCycle` 零公理三环扭转障碍（`mobius_tricycle_locally_valid_no_global`）与 `P1×P3` 否去境扁平略（`twisted_atlas_refutes_flat_lueV`） | `11 / 31 / 5` | `daoli-goal` / `S1` | `283` / `13,402` | `69,230` / `18,025` | `4,174,285` / `5,326,789` | `60,128` / `14`（双核 100% 一致） |
| [`文理多纤.wen`](文理多纤.wen) | 句法槽位纤维互斥与解锁算子语义（`SlotSpec`/`SlotFiberDisjoint`/`SlotDecoderExact`/`slotDecoder_exact_iff_disjoint`/`sameSlot_collision_refutes_decoder`）、如字四槽（`RuSlot`/`RuOp`/`bare_ru_forgetting_slot_creates_queV`）、境同态（`HorizonMorphism` `sim_morphism_preserves_{lueV,gfpViable}`）与 `ZheSlice`/`SuoImage` 伴随（`suo_image_adj_pullback`） | `12 / 16 / 6` | `daoli-goal` / `S1` | `276` / `14,008` | `76,084` / `11,183` | `3,593,196` / `4,710,836` | `64,465` / `17`（双核 100% 一致） |
| [`文理总纲.wen`](文理总纲.wen) | 根总束（`引 文理四律; 引 文理七子; 引 文理名树; 引 文理合阻; 引 文理多纤;`）+ **向下收四柱（`文理收四柱`）**：证成 `一观盲 / 二存耗 / 三合阻 / 四展开` 皆为 `境·衡·迭·格` 之推论 | `12 / 8 / 0` | `daoli-goal` / `S1` | `568` / `40,513` | `250,215` / `8,372` | `11,003,760` / `13,795,968` | `211,546` / `58`（双核 100% 一致） |
| **合计** | 6 模块（全部 `< 16 MiB` 堆上限，0 重复定义，独立 `daoli-goal`） | **`146 / 157 / 49`** | **6/6 `daoli-goal` · `S1`** | — | `830,226` / `69,435` | 全部 `< 16 MiB` | `712,702 B` / **`222` 导出定理（0-ax）** |

- **DCERT SHA-256 存证**：
  - `文理四律.wen`：`1fc3aab287b807d4bf2048052edb0788b63addc5d3d348e51da4dc1eaf3181a7`
  - `文理七子.wen`：`afd34fa5a917e36619d13917915a23a160262bf46479c7b99f8857b8e1f19885`
  - `文理名树.wen`：`bc1f1a493514a7f390a2b962fb4dacd78b5469dd7b028f10e2fcd1f6d488ab37`
  - `文理合阻.wen`：`9697fc56fe5264e5eef08ead074c1430b78e5011d7eae7ccfa4863af35649d0e`
  - `文理多纤.wen`：`98c51fb015091402349fcbfdfaa932058736e48f09b448f124d24fc992355e66`
  - `文理总纲.wen`：`37782c703ce5448219628d6b9568d4c8a826577b6274fe42ac65de4ab968faa4`

---

## 三、负向篡改全拦验证（7 类攻击 + 30 组跨模块 Goal 互换 = 37/37 双核 100% 拒绝）

| 序号 | 负向篡改探针 | 冻结 Rust `daoli_kernel_wasm` | 自举 `wen-kernel.wasm` | 双核错误码一致 |
| :-: | :--- | :--- | :--- | :-: |
| 1 | `swapped_goal`（`文理四律` 证书配 `文理七子` 目标） | `ok=false` (`E-CERT-ROOT-MISMATCH`) | `ok=false` (`E-CERT-ROOT-MISMATCH`) | 一致 |
| 2 | `bad_checksum`（DCERT 载荷字节翻转） | `ok=false` (`E-CERT-BAD-CHECKSUM`) | `ok=false` (`E-CERT-BAD-CHECKSUM`) | 一致 |
| 3 | `corrupted_goal_frame`（Goal 帧尾字节翻转） | `ok=false` (`E-CERT-BAD-CHECKSUM`) | `ok=false` (`E-CERT-BAD-CHECKSUM`) | 一致 |
| 4 | `injected_fw2_s2_offer`（S1 声明内注入 S2 offer） | `ok=false` (`E-FW2-TAINT-DROP`) | `ok=false` (`E-FW2-TAINT-DROP`) | 一致 |
| 5 | `injected_fw2_s3_offer`（S1 声明内注入 S3 offer） | `ok=false` (`E-FW2-TAINT-DROP`) | `ok=false` (`E-FW2-TAINT-DROP`) | 一致 |
| 6 | `injected_fw2_u_taint`（注入 `U` 隔离层污点） | `ok=false` (`E-READ-IMPORT`) | `ok=false` (`E-READ-IMPORT`) | 一致 |
| 7 | `non_canonical_unsorted_offer_set`（非规范乱序 `[9, 5]` offer 集） | `ok=false` (`E-CERT-INVALID-TAG`) | `ok=false` (`E-CERT-INVALID-TAG`) | 一致 |
| 8 | 全部 `6 × 5 = 30` 组跨模块 Goal 互换 | **30/30 拒绝** | **30/30 拒绝** | 100% |

---

## 四、可执行「文」核 `文理执核.wen` 实时编译与运行验证

[`文理执核.wen`](文理执核.wen) 由 `wen-stage2.wasm` 直接编译为 `7,818 B` 独立 WASM（`0` imports、`0` float 值类型与浮点指令、`WebAssembly.validate === true`）：

- **衡之认知夹逼 `op=0`（6/6 精确）**：`11110 → 定`、`10110 → 略`、`10100 → 缺`、`00000 → ⊥`（EmptyV）、`10010 → ⊥`（FalseV）、`11111 → 退`（StepRetired）。
- **悬崖六案运行实测（7/7 精确覆盖全 6 实体）**：
  1. `op=1`（`古松`）：`{"case":"古松","status":"定","kind":"DingV","life":1,"s1_intact":1}`
  2. `op=2`（`飞鸟`）：`{"case":"飞鸟","status":"⊥","kind":"FalseV","s1_intact":1}`
  3. `op=3`（`石雕鸟` / `"coarse"`）：`{"case":"石雕鸟","probed":0,"status":"缺","kind":"QueV","s1_intact":1}`
  4. `op=3`（`石雕鸟` / `"probed"`）：`{"case":"石雕鸟","probed":1,"status":"定","kind":"DingV","s1_intact":1}`
  5. `op=4`（`折翼鸟`）：`{"case":"折翼鸟","retired":"退","status":"⊥","kind":"StepRetired+FalseV","life":1,"s1_intact":1}`
  6. `op=5`（`企鹅`）：`{"case":"企鹅","s2_status":"缺","kind":"S2Split","s1_intact":1}`
  7. `op=6`（`断铁索`）：`{"case":"断铁索","retired":"退","status":"⊥","outcome":"坠","kind":"StepRetired+Fall","s1_intact":1}`

---

## 五、可复现一键校验命令

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-li/verify_wen_li_self.py
```

脚本无任何 `assert` 语句（`-O` 不跳过任何检查）、无任何硬编码用户目录路径（优先解析 `daoli-wasm/web/dist/` 并经 `git rev-parse --git-common-dir` 回退主仓 `daoli-wasm/web/dist/`）、不触发任何 `lean`/`lake` 进程。
