# 多智能体批量协作与工程协同投影（`Row BO9`）

[首页](../../../README.zh.md) · [English](MULTI-AGENT-ENGINEERING-PROJECTION.md) · [形式数学核](../KERNEL.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [智慧总图](../daoli/THE-MAP-OF-WISDOM.zh.md) · [用途总览](USES.zh.md) · [Lean 形式包](../../../experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination.lean) · [试界场实验](../../../experiments/multi-agent-merge-train-trial/README.md)

*2026 年 12 月 6 日（`Row BO9`）。依据 [Ren 的 12 月 6 日全景贯通授权](../../../sources/15-codex-theory-conversations/2026-12-06-bo9-batch-coordination-full-picture.md) 与 [`BO2`–`BO7`](../../../_process/BECOMING-WORKBOARD.md) 工程演化脉络整理。下文每条判断严格标明其在二维骨架中的位置（`理 ⊢` Lean 机器已证、`验 ⊭` 模型–世界边界 / 经验识别、`用 ▷` 试界场实测、`独 ⊭` 律义不推边界、`向〔生〕` 无强迫立向、`公 ⇄` 公共桥面）。*

---

## 1. 核心脉络（`公 ⇄` 统一贯通）

当多个 AI 智能体与人类同时在同一代码库中编写、构建并验证工作时，协作往往在两个极端失灵：**全盘串行**会堵死在全局集成开销与热点冲突上；**盲目整批合并**则会因为单个坏分支、未声明的环境变量或突发内存抖动拖垮整列火车。

在**见道（Seeing the Way）**的图景中，仓库在 `BO2`–`BO7`（及并行推进的 `BO8` 便携协作工具包）中摸索出的七条工程律，**并非零散的运维经验口诀**，而是与 `Becoming` 形式内核同一批结构不变量在工程协作域的投影：

- **形式已证（`理 ⊢`）：** 在精确受限的离散模型（`BatchCoordination`，`4` 个模块、`63` 条定理、`40` 个定义、`8` 个类型 = `111` 条自主声明、`331` 个内核常量，`#print axioms` 全为 `[]`，工具链 `leanprover/lean4:v4.30.0-rc2`）中，存在严格优于单条提交与超大批量提交的微批内点；提升非瓶颈资源不改变最小容量；互不相交的单写者分片（single-writer shards）可交换且每次省去 `(k - 1) * G` 次全局视图归约；单调 `Drop-on-Red` 二分可在 `≤ d` 次探针内隔离单故障，但对成对交互故障 `[a, b]` 盲视；内容寻址缓存健全**当且仅当**判定分解过声明键集合（商空间健全性）；单调下界契约（`atLeast`）在良性增长下保持封闭而精确计数在增长时即碎裂；留足余量的背压门控维持存活性而无节流并发跌入抖动悬崖；无损挽救（salvage）保留恢复可达性而破坏性清理不可逆地切断可达路径。
- **结构类比与边界（`验 ⊭`）：** 真实的 Git 工作树、操作系统 Swap 压力、Lean 编译缓存与 LLM 智能体远比离散自然数/列表模型复杂。把定理认作现实管线的对应，始终是可错的经验识别（Rule 2），必须与确定性试界场（`用 ▷`）及四道硬性失败壁（`W1–W4`）并列，并强制标记 `NEVER_CERTIFIED_BY_FINITE_LOGS`。
- **动力学永不推导的方面（`独 ⊭` → `向〔生〕 ∅_dyn`）：** 吞吐再高、绿灯再稳，也**参数独立于**伦理关切（`BatchCoordination.throughput_optimality_not_entails_care`）。是否计入不可逆损失（`refs/salvage/`、人工审阅负荷或被覆盖的劳动），属于立向承诺，从不由吞吐率推导出。

---

## 2. 二维骨架中的精确落位

| 二维骨架位置 | `Row BO9` 对应内容 | 已核验锚点 |
|---|---|---|
| **`理 ⊢ · 本`（`0`-公理 `Init` 核）** | `BatchCoordination`（`4` 模块、`63` 定理、`40` 定义、`8` 类型 = `111` 声明、`331` 内核常量；`#print axioms` 全为 `[]`；`check_batch_coordination.py --with-tampers` `12/12` 通过），仅导入 `Init`、`Becoming.Kernel.Modal` 与 `Becoming.Kernel.FiniteCounting` | [`BatchCoordination.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination.lean)、[`batch-coordination-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/batch-coordination-verification.json) |
| **`验 ⊭`（模型–世界边界）** | 有限次绿灯合并火车永不证明永恒正确（`BatchCoordination.finite_green_trains_never_certify_eternal`）；`N` 次无事故只说明尚未撞到边界，绝非普适安全证明 | [`HermeticCacheAndBackpressure.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/HermeticCacheAndBackpressure.lean) |
| **`用 ▷`（试界场经验触点）** | 确定性边界实验（`N = 40` 种子 × `24` 分支/种子 = `960` 分支/机制，覆盖 `R1–R3` + `W1–W4`，`-B -O -W error` `6/6` 单元测试通过）与 `BO4`–`BO7`/`HC-TRAIN` 历史回溯遥测；`R3` 达 `800/800`（`1.0000`）且 `0` 丢工，对照 `R1` `521/800`（丢 `439`）与 `R2` `552/800`（丢 `248`），四道失败壁 `W1–W4` 悉数触发；强制 `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"` | [`README.md`](../../../experiments/multi-agent-merge-train-trial/README.md)、[`RESULTS.json`](../../../experiments/multi-agent-merge-train-trial/RESULTS.json) |
| **`独 ⊭`（律不推义边界）** | 高吞吐协调律对关切参数保持独立（`BatchCoordination.throughput_optimality_not_entails_care`，调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail`） | [`HermeticCacheAndBackpressure.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/HermeticCacheAndBackpressure.lean) |
| **`向〔生〕 ∅_dyn`（开放立向）** | 无主自协（`无主 / 自协`）与无损保存（Rule 5）：护持人与智能体的既有劳动，保持未来开放而不以吞吐指标挟持价值 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 将 `BO2`–`BO7` 七条工程律一一映射到 Lean 签名、受控中英文术语与失败壁 | 下文第 3–5 节 |

---

## 3. 七条工程律跨 `理 ⊢ · 用 ▷ · 公 ⇄` 对照表

| 编号 | 工程实践律（`BO2`–`BO7`） | Lean 形式已证（`理 ⊢`，严格模型范围） | 结构类比与经验边界（`验 ⊭` — 非真实 OS/Git 保证） | 试界场实测（`用 ▷`） |
|:-:|:--|:--|:--|:--|
| **1** | **微批摊销存活性锥**（`watch --batch-size N --batch-wait S`） | 在 `totalDraw G L c B = G + B * L + c * B * B` 与交叉相乘均值比较 `avgDrawLt` 下，证明 `singleton_exceeds_cap_wall`、`oversized_batch_exceeds_cap_wall` 与严格内点优势 `1 < B_star < B_hi`（`microbatch_viability_cone_sandwich`） | 假设冲突开销呈二次项 `c * B^2` 且单条处理耗时 `L` 恒定；真实仓库可能遇到阶跃冲突或非平稳突发提交 | `R3_mapreduce_drop_on_red_guarded`（`B* = 3`）落地 `800/800`，平均吞吐 `0.047731`（浪费比 `0.0179`），对照 `R1` `0.010265`（浪费比 `0.7932`）与 `R2` `0.037604`（浪费比 `0.4586`） |
| **2** | **瓶颈迁移律**（`BO6` 中的 CPU vs. Swap vs. 热点索引） | 对非空容量列表 `caps : List Nat` 及 `minCap`，`raise_non_bottleneck_preserves_minCap` 证明抬高非瓶颈不改最小容量；`raise_unique_bottleneck_migrates_to_second` 证明抬高唯一瓶颈后最小容量迁移至次小项 | 将系统容量抽象为离散静态 `min`；真实系统存在耦合反馈（如 Swap 抖动同时拖慢 Git 与 Lean） | `BO6` 历史缓解（`32 GiB` RAM + `19-25 GiB` swap、`26` 个工作树、`59,667` 散对象、`3` 个索引热点、`7` 项红检修复）；`R3` 实时余量门控对照 `W1` |
| **3** | **单写者分片 + 延迟衍生视图**（独立行/记录文件；单次 `--indexes` / `render_catalog.py`） | 对 `shards : I → S` 与 `derive : (I → S) → V`，`disjoint_shard_updates_commute` 证明不交分片更新可交换，`deferred_reduce_eq_eager_reduce` 证明视图一致，`deferred_reduce_saves_global_draws` 证明当 `k ≥ 2`、`G > 0` 时省去 `(k - 1) * G` 次全局归约 | 前提是文件/分片真正不交；共享核心枢纽会瓦解分片（`W4`），且未覆盖归约完成前的中间读视角 | 失败壁 `W4_unshardable_core_hub`（`hub_serialized_seeds: 40/40`、`conflict_retries: 920`、浪费比 `0.2977`，吞吐由 `0.047731` 跌至 `0.021028`） |
| **4** | **单调群组故障隔离与成对交互壁**（`BO7` `Drop-on-Red` / `Bisect-on-Red`） | 对单调谓词 `fails : List α → Bool`（`fails [] = false`），`bisect_isolates_fault_within_log` 证明至多 `d` 次探针隔离 `≤ 2^d` 长度中的故障；`drop_on_red_lands_all_healthy` 对照 `collective_rollback_lands_zero_witness`。**硬壁：** `pairwise_interaction_wall`、`solo_attribution_blind_to_pairwise_interaction` 与 `pairwise_conflict_minimal_witness` 证明单跑检测对 `[a, b]` 交互冲突盲视 | 假定失败谓词对超集单调；随机抖动（flaky）或 `r ≥ 3` 元耦合冲突超出单跑与二元二分能力 | `R2`（`552/800`，丢工 `248`）对照 `R3`（`800/800`，丢工 `0`）；失败壁 `W2_pairwise_interaction_fault` 仅单跑剔除清零率为 `0/320` 批次（`0/40` 种子、`0/960` 落地、浪费比 `1.0000`），必须升级 2 元子集隔离（`2ary_witnessed: 320/320`） |
| **5** | **密封内容寻址缓存与商空间健全性**（`fast-check-cache`、`lean-catalogue-parse-cache`、`paper-collection-cache`） | 桥接 `Becoming.Kernel.Modal`，`hermetic_cache_sound_iff_factors` 证明缓存健全**当且仅当**判定分解过缓存键（`factorizing_cert_iff_closed`）；`undeclared_env_breaks_cache_wall` 构造未声明环境变量翻转真值导致缓存投毒的反例 | 真实构建缓存依赖系统/编译器/文件系统不变式；任何遗漏的隐含环境因子都会破坏分解性（`K1` 商盲区） | 失败壁 `W3_undeclared_env_cache_poisoning`：`false_green_seeds: 40/40`、`false_green_skips: 168`、`faulty_leaked: 168`（健康 `632/632` 落地的同时 `168` 条故障分支经假绿缓存漏过） |
| **6** | **单调下界契约 vs. 脆弱精确计数**（`BO4` `count_mode: "at_least"`） | `atLeast_closed_under_growth` 桥接至 `Modal.Closed` 与 `Modal.Gfp`，证明 `atLeast k` 在加法增长下封闭；`exactCount_breaks_on_growth_witness` 证明精确计数在良性新增后即刻破裂 | 适用于“新增已验证单元不破坏安全”的契约；需要严格上限或互斥的资源边界不能单用 `atLeast` | `BO4` 中 `FOUNDATION-FREEZE-v1.json` 采用 `count_mode: "at_least"`，消除新增模块后的跨文件计数震荡 |
| **7** | **抖动悬崖、背压门控与无损挽救**（`lean_slots_recommended`、`refs/salvage/`、Rule 5） | `headroom_backpressure_gate_preserves_viability`（`Modal.Gfp`）对照 `unthrottled_thrashing_cliff_collapses_wall`；`salvage_preserves_recovery_reach` 对照 `unsalvaged_destructive_clean_irreversible_wall`；并配 `验 ⊭` 与 `独 ⊭` 双防火墙 | 离散余量门控抽象了连续内存与磁盘压力；若探针滞后于并发突刺，仍可能在节流前越过 Swap 悬崖 | 失败壁 `W1_swap_thrashing_cliff`：`thrashing_collapse_seeds: 40/40`、落地跌至 `400/800`（`0.5000`）、挂钟时间飙升至 `131328.0`（吞吐 `0.003046`）；`R3` 保持 `0/40` 抖动崩塌与 `0` 丢工 |

---

## 4. 试界场实测与诚实失败壁前置（`用 ▷`、`验 ⊭`）

依照 Rule 2，绝不把 `R3` 绿灯当成全部故事。在 [`experiments/multi-agent-merge-train-trial/`](../../../experiments/multi-agent-merge-train-trial/README.md)（`sim.py` SHA-256 `5dc6a65a4db048228740126a5b258ece2c7ba86dc77019071136b7aabcd4719a`，`N = 40` 种子 × `24` 分支/种子 = `960` 分支/机制，`base_seed: 20261206`，`B* = 3`，`6` 分片，`-B -O -W error` `6/6` 单元测试通过，强制 `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`）中，四道失败壁清晰划出这套协作范式的边界：

- **失败壁 `W1_swap_thrashing_cliff`：** 关闭余量背压门控后，`thrashing_collapse_seeds: 40/40`（落地率跌至 `400/800` = `0.5000`，浪费工时 `71744.0` / 总工时 `131328.0`，平均吞吐 `0.003046`）。
- **失败壁 `W2_pairwise_interaction_fault`：** `A` 单跑通过、`B` 单跑通过，但 `A + B` 合并即失败；仅做单跑隔离的 Drop-on-Red 清理率为 `0/320` 批次（`0/40` 种子、`0/960` 落地、浪费工时 `47616.0` = `1.0000` 浪费比、吞吐 `0.000000`），必须升级至 2 元子集隔离（`2ary_witnessed: 320/320`）。
- **失败壁 `W3_undeclared_env_cache_poisoning`：** 缓存键遗漏隐含环境漂移时，产生 `false_green_seeds: 40/40`、`false_green_skips: 168` 与 `faulty_leaked: 168`（健康 `632/632` 落地，但 `168` 条故障分支穿过了假绿缓存 —— `K1` 商盲区）。
- **失败壁 `W4_unshardable_core_hub`：** 所有智能体同时改动单一核心枢纽文件时，`hub_serialized_seeds: 40/40`、`conflict_retries: 920`（`800/800` 落地、浪费工时 `11324.0` / 总工时 `38044.0` = `0.2977` 浪费比、平均吞吐由 `0.047731` 腰斩至 `0.021028`）。

### 七种机制对照总表（`N = 40` 种子）

| 机制 | 健康落地 | 落地率 | 漏出故障 | 浪费工时 | 总工时 | 浪费比 | 挂钟时间 | 平均吞吐 | 丢失工作 | 关键失效 / 护轨信号 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `R1_serial_naive_hotfiles` | `521/800` | `0.6512` | `0` | `41572.7` | `52409.5` | `0.7932` | `52409.5` | `0.010265` | `439` | `conflict_retries: 1439` |
| `R2_batch_collective_rollback` | `552/800` | `0.6900` | `0` | `6733.2` | `14682.0` | `0.4586` | `14682.0` | `0.037604` | `248` | `conflict_retries: 132` |
| `R3_mapreduce_drop_on_red_guarded` | `800/800` | `1.0000` | `0` | `320.0` | `17874.4` | `0.0179` | `16914.4` | `0.047731` | `0` | `0/40` 抖动、`0` 漏出 |
| `W1_swap_thrashing_cliff` | `400/800` | `0.5000` | `0` | `71744.0` | `131328.0` | `0.5463` | `131328.0` | `0.003046` | `0` | `thrashing_collapse_seeds: 40/40` |
| `W2_pairwise_interaction_fault` | `0/960` | `0.0000` | `0` | `47616.0` | `47616.0` | `1.0000` | `47616.0` | `0.000000` | `0` | `pairwise_batches_cleared: 0/320`（`2ary_witnessed: 320/320`） |
| `W3_undeclared_env_cache_poisoning` | `632/632` | `1.0000` | `168` | `320.0` | `12388.0` | `0.0258` | `12388.0` | `0.051520` | `0` | `false_green_seeds: 40/40`、`faulty_leaked: 168` |
| `W4_unshardable_core_hub` | `800/800` | `1.0000` | `0` | `11324.0` | `38044.0` | `0.2977` | `38044.0` | `0.021028` | `0` | `hub_serialized_seeds: 40/40`、`conflict_retries: 920` |

**历史回溯遥测（`evidence_status: "retrospective_historical"`，Rule 2）：**
- 确定性历史基线（`BO4`–`BO7` 与 `HC-TRAIN`）：`BO4`（`board.py` `~33.0s -> <0.5s`）、`BO5`（`lineage` `<0.3s`、`spine` `<0.5s`、`lean_catalogue` `~1.5s`、`completion` `<1.0s`）、`BO6`（`32 GiB` 内存 + `19-25 GiB` swap、`26` 个工作树、`59,667` 散对象、`3` 个索引热点文件、`7` 项红检修复、`dual_leaf_below_14gb_swap_30gb_disk_else_solo_j1`）、`BO7`（`default_batch_size: 3`、Drop-on-Red / Bisect-on-Red、重置前强制保存挽救引用）及 `HC-TRAIN`（`HC-TRAIN-1..83`、`88` 次干净合并火车）。
- 只读 Git 回放检查（`sim.py --replay-git --no-write`，`evidence_status: "retrospective_historical_git_replay"`）：`commits_inspected: 800`，窗口内标签出现次数 `{BO4: 6, BO5: 5, BO6: 9, BO7: 6, HC-TRAIN: 379}`。

---

## 5. 二不推与开放立向（`独 ⊭` → `向〔生〕 ∅_dyn`）

1. **`验 ⊭`（有限前验边界）：** `BatchCoordination.finite_green_trains_never_certify_eternal` 证明任意有限次绿灯合并火车都不排除未来违规。第 4 节全部数值仅对所登记模拟器与历史切片负责。
2. **`独 ⊭`（律义独立边界）：** `BatchCoordination.throughput_optimality_not_entails_care` 直接调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail`：高吞吐、缓存命中率与故障隔离率，对是否体恤人类审阅负担、是否把指标异化为追逐目标、是否保留未来开放性保持沉默。
3. **`向〔生〕 ∅_dyn`（开放立向）：** 在本仓库中，无损挽救（`refs/salvage/`，绝不使用 `git prune` 或破坏性 `git clean`）与无主自协（`无主 / 自协`）是为了护持贡献者劳动、保持后续可能性的主动承诺——与形式律并立于 [`THEWAY.md`](../../../THEWAY.md)，绝不伪装成数学推论。
