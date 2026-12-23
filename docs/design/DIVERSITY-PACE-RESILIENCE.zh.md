# 多样性、周转与处境性步速差（N1-03 + T1-21 + N1-04）

> **性质**：零公理形式结构模块（`#[]`）+ 公开 crates.io/OSV 回顾性二次实证（`standing = "external-world"`，总评 **`DEFEATED`**——步速耦合在现有回放数据上被共享依赖与上游修复延迟击败并明确撤回）。  
> **不改动**：`formal/Dao/Alignment.lean`、`docs/LOOP.md`、`empirical/TESTS.{zh.,}md`。

---

## 一、原始问题与处境化来源（`[REN 原话]` 锚点）

- **N1-03 + T1-21**：`archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-speculative-future.md:L291-L294`（2026-06-05）。Ren 对把「不可逆」本身视作唯一危险存疑，指出关键在于保留**不会因同一处境共同消亡的多样系统**、允许生态式死亡与变异，并追问在竞争加速下，人类认知与制度更新能否跟上变化速度。
- **N1-04**：`archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-zhishan.md:L885-L888`（2026-07-03）。Ren 明确纠正把「线性/慢更新」教条化为普遍定律：速度差是对**当下处境**的诊断，危机适应可抬高更新速度，发展速度本身也可放慢。
- **上下文接口**：[LIVING-INQUIRY-WHOLE-PICTURE.zh.md](LIVING-INQUIRY-WHOLE-PICTURE.zh.md) 第 68 行；与 [Lineage.lean](../../formal/Dao/Alignment/Theory/Lineage.lean) 互补而不重复（`Lineage` 将每个版本视为一种暴露类，不区分名义副本数、容量受限下的周转淘汰或步速差）。

---

## 二、形式证明（`DiversityPaceResilience.lean`，纯 `Init` / `#[]`）

模块路径：[DiversityPaceResilience.lean](../../formal/Dao/Alignment/Theory/DiversityPaceResilience.lean)（零 `Mathlib` 导入、零 `sorry`、`autoImplicit = false`、`genInjectivity = false`、纯 camelCase/PascalCase 命名）。

| 主题 | 核心定理 | 结论边界 |
| :--- | :--- | :--- |
| **(a) 名义副本 vs. 有效故障多样性** | `effectiveDiversityLeNominal`、`sharedDepSimultaneousCollapse`、`distinctDepSurvivesSingleShock`、`singleShockDropsDiversityAtMostOne`、`monocultureVsDiverseWitness` | 100 个共享同一依赖的名义副本在单次冲击下同时归零；2 个不同依赖的副本在任意单次依赖冲击后必有幸存者。仅刻画单依赖冲击模型。 |
| **(b) 建设性淘汰/周转 vs. 锁死** | `lockInCollapsesOnShock`、`constructiveTurnoverSavesFixedCapPortfolio`、`irreversibleTurnoverStrictlyBeatsHoarding` | 固定容量（`cap = 2`）下，锁死旧副本在同类冲击下全灭；**不可逆**淘汰一个旧副本腾出槽位引入异类，反而严格提升抗冲击存续力。 |
| **(c) 步速差与未修订漂移** | `paceDriftFormula`、`paceGapStrictlyGrowsDrift`、`unboundedDriftOfPaceGap`、`boundedDriftWhenUpdateMatches`、`expOutpacesLinearUpdate` | 在初始非负漂移（`hInit : s0.modelUpdate ≤ s0.deployment`）且 `updateRate < deployRate` 时，漂移按 `t * (deployRate - updateRate)` 严格无界增长；`2^t` 最终超越任意线性更新 `u0 + r * t`。 |
| **(d) N1-04 处境性反定理** | `recoveryRegimeClosesDrift`、`crisisAdaptationClosesDrift`、`slowdownClosesDrift`、`paceGapIsSituationalNotUniversal` | 从**同一**加速漂移状态出发，危机适应（抬高 `updateRate > deployRate`）**或**部署放慢（降低 `deployRate < updateRate`）均可在有限步内将漂移归零。慢更新**不是**普遍律。 |

> **模世之界与律义之界**：上述定理只证明离散 `Nat`/列表模型中的结构必然与反例，**不**证明现实机构速率必然线性，也**不**替代外部经验核验。

---

## 三、外部回顾性实证（`DEFEATED`——步速耦合撤回）

目录：[empirical/external/n1-03-diversity-pace-v1/](../../empirical/external/n1-03-diversity-pace-v1/)（纯 `Fraction`/`int` 精确有理数运算、零浮点、零裸 `assert`、`FREEZE-SPEC.json` 仅锁定实验本地 4 个文件）。

- **数据来源**：只读引用公开 crates.io + OSV（RustSec/GHSA）快照 `empirical/external/dep-cut-resilience-v1/data/snapshot.json`（提交 `2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3`，SHA-256 `04ea90b89289a41fb6f76032555ebadf59ded82d2e36851b768983dbf91011ef`）：60 个 Rust crate 根、32 个公告组、47 起真实暴露事件、21 个受击根、9 个受影响包。**回顾性二次分析，非前瞻盲测**。
- **预注册对手基线**：
  1. `R1_nominal_count`：名义根数与静态依赖规模（`B1_direct`、`B2_transitive`、`B3_max_fanout`）。
  2. `R2_shared_dep_only`：仅按共同受影响包分组。
  3. `R3_fix_latency_only`：仅按每个公告组的单一上游修复延迟解释。

| 门禁 | 判定 | 核心证据（精确分数与展示小数） |
| :--- | :--- | :--- |
| `G0` 数据充分性 | `PASS` | `60` 根、`21` 受击根、`47` 事件、`13` 命中公告组 |
| `G1` N1-03 共享依赖塌缩 | `DESCRIPTIVE_SUPPORT` | `21` 个受击根塌缩为 `9` 个包（`9/21` ≈ `0.428571`）；`44/47`（`0.936170`）事件属于多根共同受击组（`10/13` 组） |
| `G2a` T1-21 发布频率 vs. 暴露天数 | `DEFEATED` | `activity_prior_365d` 有符号 rho² = `0.044603`（`p = 206/2001` ≈ `0.102949`）劣于 `B2_transitive`（`0.120217`） |
| `G2b` 组内超额滞后 | `DEFEATED` | 全部多根组（`n=44`，`19` 根聚类）有符号 rho² = `0.013084`（root-cluster `p = 1060/2001` ≈ `0.529735`）；非信息性（`n=40`，`18` 根聚类）`0.037386`（`p = 216/667` ≈ `0.323838`） |
| `G2` 步速耦合总判 | **`RETRACTED`** | 全部 9 个非信息性多根组（`openssl`/`rustls`/`h2`/`hashbrown`/`tracing-subscriber`）**组内清除时间极差（spread）`<= 0.004761` 天**（`9/13` 组极差严格为 `0`；绝对延迟可长达如 `hashbrown` 的 `24.277083` 天），`R2+R3` 足以解释 |
| `G3` N1-04 更新速率分离 | **`SUPPLY_LIMITED`** | 快照仅含发布频次 `activity_prior_365d`，无独立认知/治理 `updateRate(t)` 时序 |

> **诚实边界与撤回理由**：
> 1. 仅凭本数据集**必须撤回步速耦合宣称**——在 Cargo 时间戳回放下，上游发布补丁即同时消除所有下游暴露，组内差异几近为零。
> 2. 唯一显著分化的 `RUSTSEC-2024-0436`（`paste`，无维护信息公告）仅 4 根受击（3 根 `155.260` 天同解，`image` 删失 `784.500` 天），不足以支撑步速耦合或 N1-04 判别。
> 3. 若未来要对 T1-21/N1-04 做真外部检验，须收集**含历史 lockfile 与独立审查/合并周期时序**的真实仓库数据，而非在此合成玩具序列。

---

## 四、复现与检验范围

- Lean：`cd formal && ./lakew build Dao.Alignment.Theory.DiversityPaceResilience` + 全部顶层定理 `#print axioms` 核验（`does not depend on any axioms`）。
- Python：`python3 -B -O -m unittest discover -s empirical/external/n1-03-diversity-pace-v1 -p "test_*.py" -v`（含 `mirror.empirical_status.verify_status_manifest` 与零浮点/零裸 `assert` AST 核查）。
- 未运行全仓 `./lakew build` 或全量测试集（遵循共享 Mac 最小检验规则）。
