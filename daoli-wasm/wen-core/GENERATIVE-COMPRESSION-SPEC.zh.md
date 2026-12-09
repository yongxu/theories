> [!NOTE] ARCHIVED
> **历史归档提示（[`ARCHIVED.md`](ARCHIVED.md)）：** 本目录（`daoli-wasm/wen-core/`，`WEN7`）已正式冻结归档，四柱母核已通过 `文理收四柱` 向下折叠入现行主干 [`daoli-wasm/wen-li/`](../wen-li/WENLI-SELF-VERIFICATION-REPORT.md)；现有文件仅保留作只读向后回归基线。

# 「文 3.0」真结构与生成元压缩规范（`WEN7` 共享基底总纲）

> **状态与边界声明：** 本文定义 `daoli-wasm/wen-core/` 的真结构压缩（True Structural / Generative Compression）准则与零重复共享基底 [`素序.wen`](素序.wen) 及四柱九域折叠图 [`folding_map.json`](folding_map.json)。形式核心与度量受 [`AGENTS.md`](../../AGENTS.md) 规则 1、2 与 `验 ⊭` / `独 ⊭` 边界约束；`素序.wen` 的独立双核验证结果在 `EXACT_LEAN=0` 下实测于 `daoli_elab_wasm.wasm` × 冻结 `daoli_kernel_wasm.wasm` × 自举 `wen-kernel.wasm`。

---

## 一、为何拒绝把「UTF-8 字节比 / 单字改名」当作真压缩

在早期的单体式 `.wen` 移植（`daoli-wasm/wen-becoming/` 的 13 个单体文件）中，尽管通过句法缩写（`compress-v2`：`域.{u}`、`{...}`、`⟨a, b⟩`、`拆/立/推/反`）压低了部分文件行数，但若只盯住 **UTF-8 字节比** 或把标识符缩短成单字（如 `x`、`f`、`a`），会产生两种虚假优化：

1. **只压字符表面，不压生成结构：** UTF-8 中文三字节编码使中文标识符天然比 ASCII 占更多字节；单字改名虽然压低字节数，却摧毁可读性与语义可审计性，并未减少任何逻辑冗余。
2. **掩盖跨文件复制粘贴：** 在 `wen-becoming/` 13 个单体文件中，每个文件都各自重抄一遍 `Exists`、`Prod`、`List`、`Mem`、`Dec`、`Perm`、`Le`、`Process`、`Trace` 以及 `eq_subst/eq_symm/eq_trans`、自然数加法幺半群与序引理；许多下游文件还内联重抄了 `Box`/`Closed`/`Gfp`/`OrderedScale`/`ParamIndep` 等母定律证明。这种“表面精简、骨子里重复 13 遍”的写法不仅浪费算力与人工审阅精力，还会撑爆冻结 `daoli-kernel` 的 `16 MiB` 验证沙盒（arena）。

**真压缩（True Structural / Generative Compression）** 衡量的不是字符编码有多短，而是：**整张 `373` 条零公理 `L0` 定理网，究竟能从多少条不可再约的共享基底与母定律生成出来，且每条真领域洞见还剩多少净增量。**

---

## 二、真结构与生成元压缩的四条正交坐标轴

| 坐标轴 | 英文名 | 数学/工程定义 | `WEN7` 目标与实测基线 |
| --- | --- | --- | --- |
| **1. 生成元压缩比** | Generator Compression Ratio | 不可约母定律总数（`四柱`：`一观盲`、`二存耗`、`三合阻`、`四展开`）→ 所生成的完整 `Init`-only `L0` 定理网规模 | **`45` 条母定律**（落在 `35–50` 区间）→ 生成 **`373` 条** `L0` 定理（**`8.29x`** 定理/生成元；其中 **`212`** 条直接折叠自母定律，**`116`** 条为领域增量反例/构造） |
| **2. 零重复共享率** | Zero-Duplication Rate | 共享归纳型、逻辑/等式组合子、自然数序与列表原语在 [`素序.wen`](素序.wen) 中**只定义一次**，所有柱与域一律通过 `引 素序;` 引用 | **`13 → 0` 重复前导**（消除全部 `Exists`/`Prod`/`List`/`Mem`/`Dec`/`Perm`/`Le`/`Process`/`Trace` 与基础引理的跨文件拷贝） |
| **3. 各域净增量洞见** | Net Incremental Domain Code | 扣除 `引 素序;` 与所依赖母柱之后，各域实例化定理或贡献真结构构造所需的净增量代码行数 | 例：[`FinitePrefixFirewall.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean)（`105` 行 Lean）全部 `6` 定理直接实例化 `一观盲`（`Closed.cannot_entail` / `agree_refutes_closed_cert` / `respecting_reads_alike`），净增量仅约 `6` 行单行实例化 |
| **4. 双镜零公理等价** | Verified Equivalence | 每条生成/折叠链路均须通过 `wen-kernel.wasm` × 冻结 `daoli_kernel_wasm.wasm`（`goal_origin === "daoli-goal"`, `S1`）× `Lean 4.30.0-rc2`（`0` 公理 `↔`）全栈核验 | `素序.wen` 已通过 `daoli-goal` + 双核 `op 1`/`op 2` 字节级一致实测（`1.31 MiB` arena）；全图 `↔` 等价桥继承 `WEN6` `0` 公理标准 |

---

## 三、共享基底 `素序.wen` 设计规范与最小性约束

[`素序.wen`](素序.wen) 是整套 `daoli-wasm/wen-core/` 唯一的前导基底模块，全部声明严格保持 **`S1` 洁净**、采用 `compress-v2` 句法（`域.{u}`、`{...}`、`⟨a, b⟩`、`拆/立/推/反`），禁止塞入任何只在单一领域出现的特化结构（如 `OrderedScale`、`CutAt`、`Unfolds`、`ScopeLadder` 等均留在对应母柱或领域域中）：

1. **共享归纳型与记录（`9` 个）：**
   - `Exists.{u}`、`Prod.{u,v}`（`构` 自动生成 `.mk`/`.fst`/`.snd`/`.rec`）、`List.{u}`、`Mem.{u}`、`Dec`、`Perm.{u}`、`Le`、`Process.{u,v}`（`构` 自动生成 `.mk`/`.step`/`.rec`）、`Trace.{u,v}`。
2. **逻辑与等式组合子（`9` 个）：**
   - `律`：`exfalso_thm`、`fstP`、`sndP`、`ex_elim`、`iff_symm`；
   - `定`（封装于 `域.{u} {A:Type u}` 内）：`eq_subst`、`eq_symm`、`eq_trans`、`eq_congr`。
   - *设计理由：* 将 `eq_subst`/`eq_symm`/`eq_trans`/`eq_congr` 与下面的 `le_trans`/`da_*`/`total`/`listMap` 设为 `定`，使下游母柱（如 `二存耗` 中的 `natOrderedScale : OrderedScale 数`）能够在 `定` 体内直接传入等式与加法证明项，同时对所有下游 `律` 保持隐式参数 `{A:Type u}` `{x y:A}` 的自动综合，完全兼容独立 `daoli-goal` 检查。
3. **自然数序、加法幺半群与列表核心（`14` 个）：**
   - `le_of_succ_le`、`le_trans`（`定`）、`da_zero`（`定`）、`da_succ`（`定`）、`da_assoc`（`定`）、`da_comm`（`定`）、`da_congr`（`定`）、`da_le_add`（`定`）、`pred_le_of_succ_le`、`le_of_add_le_add_left`、`total`（`定`）、`listMap`（`定`）、`mem_nil_absurd`、`mem_cons_cases`。
4. **洁净根定理锚点：**
   - `素序总束`：以极小 `let` 绑定锚定全基底原语，使 `素序.wen` 自身可独立通过 `daoli-goal` 与双核签收，而不把无关膨胀带入目标束。

### 实测核验回执（`素序.wen` 独立运行 × `引 素序;` 冒烟）

- **源码体积：** `86` 总行 / `77` 代码行，`7,336 B` 总字节 / `6,766 B` 代码字节，`3,355` 总词元 / `3,259` 代码词元。
- **`daoli_elab_wasm.wasm` 细化结果：** `ok = true`，**`goal_origin === "daoli-goal"`**，`root_name = 素序总束`，`dcert = 34,202 B`，`goal_dcert = 19,717 B`。
- **双核 `op 1` 核验（`S1` 洁净）：**
  - 冻结 `daoli_kernel_wasm.wasm`（`178,251 B`，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`）：`ok = true`，`root_id = 101`，`stratum = "S1"`，`steps = 8,457`，**`arena_used = 1,373,008 B`（`1.31 MiB` ≪ `3 MiB` 上限，在 `16 MiB` 冻结沙盒中保留超过 `14.6 MiB` 余量）**。
  - 自举 `wen-kernel.wasm`（`194,449 B`，`0` 导入，SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`）：`ok = true`，`root_id = 101`，`sha256 = 5574814ca2165e622ee37a32f1abae92ddecc52e6e0ebb75d289747f61df5fb5`，`stratum = "S1"`，`steps = 8,457`（与冻结 Rust 内核完全一致）。
- **双核 `op 2` Lean 4 导出：** 两核导出字节级完全一致（`24,089 B`，含 `15` 个 `inductive`、`15` 个 `def`、`11` 个 `theorem`、`#print axioms`，`0` `sorry`/`axiom`）。
- **下游 `引 素序;` 冒烟实测：** 下游模块通过 `引 素序;` 导入全部归纳型、等式与单调加法引理（含依赖字段结构实例化 `NatMonoid.mk ... da_assoc da_comm ...`），`dcert = 44,627 B`，冻结内核 `op 1` 通过（`S1`，`13,180` 步，`arena_used = 1,993,832 B`）。

---

## 四、四根不可约母柱与九域折叠总图（摘要）

完整机器可读映射见 [`folding_map.json`](folding_map.json)，对应形式内核总纲见 [`theories/becoming/KERNEL.md`](../../theories/becoming/KERNEL.md)：

| 母柱 | 依赖 | 不可约母定律数 | 吸收 / 折叠的 `L0` 领域与核心机制 |
| --- | --- | ---: | --- |
| **`一观盲`**（观与盲） | `引 素序;` | `13` | `Becoming.Kernel.Modal`（§1–§3, §6）、`FinitePrefixFirewall`（全 `6/6` 直接折叠自 `Closed.cannot_entail` / `agree_refutes_closed_cert` / `respecting_reads_alike`）、`EvaluativeIndependence`（`19` 条 `ParamIndep`/`Closed` 不可推定理） |
| **`二存耗`**（存与耗） | `引 素序; 引 一观盲;` | `19` | `Becoming.Kernel.Modal`（§4–§5 `Gfp`/`Lfp`）、`PredicateIteration`（`23/26` 折叠 + `3` 列表迭代增量）、`DissipativeOpen`（全 `32/32` 收敛到 `6` 缩放幺半群/耗散母律）、`Enriched`（§1–§2 `ScaleTube`/`VSimulation`）、`Viability`（`20` 条直接折叠 + `29` 条扰动/分块过程增量）、`FiniteCounting`（§2 截止线与安全余量） |
| **`三合阻`**（合与阻） | `引 素序; 引 一观盲; 引 二存耗;` | `7` | `Becoming.Kernel.Enriched`（§3–§4 跨脉反序与有限秩稳定）、`FiniteCounting`（§1, §3, §4 鸽巢/有向环/欧几里得互质相位碰撞）、`EvaluativeIndependence`（Specker 无全局截面定理） |
| **`四展开`**（展与开） | `引 素序;` | `6` | `Becoming.Kernel.Diagonal`（Lawvere 对角隙、完全性等值与开放展开永不回返；`12` 条折叠 + `3` 条具体布尔见证） |
| **合计** | **`1` 共享基底 + `4` 母柱** | **`45`** | 覆盖全部 **`9` 个 `Init`-only `L0` 模块 / `373` 条定理**（`45` 母律 + `212` 折叠定理 + `116` 增量领域定理 = `373`；重复前导 `13 → 0`） |
