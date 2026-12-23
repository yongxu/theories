# 开放本体边界、可采信区分生成准入与认知限度（`T1-09` / `T1-05` / `T1-11`）

> **定位与 `L11` 停机线**：本文收口路线 3 的 `T1-09`（源起 `archive/v1-final:sources/15-codex-theory-conversations/2026-10-29-formations-that-read.md:L7-L17` 与 `archive/v1-final:sources/15-codex-theory-conversations/2026-12-03-complete-north-star-situational-awareness-and-morphology.md:L7-L15`），并给出与 `T1-05`（动态行动边界）和 `T1-11`（自知局限）的形式衔接。
> **严格遵守 `docs/LOOP.md` `L11` 停机线**：**零**新增离散玩具 `Q14` 模块、**零**预置菜单或神谕探测电路、**零**宣称闭合 `Q14` 正半边。`Q14` 正半边仍保持 **`open`**。

## 1. 现役落点

| 层 | 文件 | 职责与硬约束 |
|---|---|---|
| **形式内核 (`formal/`)** | [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) | 纯 `Init`、仅依赖 `Dao.Core.{Kernel.{Observation,FiniteLog,Boundaries},Structure.OpenCarrierDynamics}`、严格零公理 `#[]`、`autoImplicit=false`、`genInjectivity=false`。不重复 `DistinctionGenesis`、`OpenProbeWall`、`OpenCarrierDynamics` 已有结论。 |
| **外部供应审计 (`empirical/`)** | [`PROTOCOL.md`](../../empirical/external/t1-09-open-ontology-supply-v1/PROTOCOL.md) · [`audit_matrix.json`](../../empirical/external/t1-09-open-ontology-supply-v1/audit_matrix.json) · [`run_supply_audit.py`](../../empirical/external/t1-09-open-ontology-supply-v1/run_supply_audit.py) · [`RESULTS.md`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md) · [`status.json`](../../empirical/external/t1-09-open-ontology-supply-v1/status.json) · [`FREEZE-SPEC.json`](../../empirical/external/t1-09-open-ontology-supply-v1/FREEZE-SPEC.json) | Gate-0 只读外部真实候选供应审计（`standing="external-world"`，零浮点、零裸 `assert`、`locked_sha256` 仅锁实验本地文件，零编造指标）。 |

## 2. 核心形式定理（全部 `#[]` 零公理）

1. **固定有限菜单 / 特征商负边界（`T1-09`）**
   - `factoredMapCollapsesPair` / `fixedQuotientCannotResolveNovelSplit`：任何经固定商 `q : S → Q` 分解的策略、内部重写（`iterStep rewrite k`）或读出，在 `FiberSplit q Novel` 存在时既无法给出精确判定器，也无法通过内部迭代消除分裂。
   - `featureSigEqIffAgree` / `fixedFiniteMenuBlindToUnindexed`：以 `List (S → Bool)` 表示固定有限特征菜单（避免 `funext`）；若一对在 `Novel` 上分叉的状态在菜单全部特征上一致，则任何仅读 `featureSig` 的解码器均失败、任何可靠警报必漏报 `s₂`（经 `FiniteLog.soundAlarmPassesMate`），且从菜单中选取的任意分类器必给出相同输出。
   - `novelSplitRequiresCarrierRefinement`：若 `VocabRefinement` 消除了旧商上的 `FiberSplit`，新读出 `qNew` 必然真正拆开了某个旧商合并的状态对（内生或外生的载体/词表细化不可省略）。
2. **动态行动边界衔接（`T1-05`）**
   - `escapedTransitionRefutesNoEscape`：在 `CarrierExpansion P₁ P₂` 下，只要出现一条跳出旧载体像域的新转移，即证伪 `NoEscape e`，旧载体的存活核证书不再自动护航前向演进。
   - `noEscapeReflectsExpandedStep`：反之，唯有满足 `NoEscape e`，扩域后从旧像域出发的每一步才反射回原系统 `P₁`。
3. **四项非过家家准入契约（`AdmissibleGenesisWitness`）**
   - 以结构化命题同时要求：(`G1`) `noPreFedMenu`（预置菜单全部折叠见证对）、(`G2`) `verifiablePreHistory`（区分形成前共享历史且 `qOld` 合并）、(`G3`) `nonAuthorGenerator`（生成器独立于作者/评测者）、(`G4`) `separatesBeyondFixedMenu`（`qNew` 真正拆开见证对）。
   - `admissibleWitnessRefutesMenuReduction` 与 `noPreFedSeparatingFeature` 证明四项条件同时排除固定菜单约简；**但本模块不构造任何玩具实例冒充满足 `nonAuthorGenerator`**。
   - `ontologyAdoptionNotEntailed`（`独 ⊭`）：经 `Boundaries.ParamIndep.cannotEntail` 证出动力学本身推不出是否应采纳新区分。
4. **自知局限衔接（`T1-11`）**
   - `selfAuditCannotDetectOwnBlindness` / `noExactSelfAwarenessAlarm`：若观察者自身读出 `o.obs` 在新相关谓词 `Novel` 上分裂，任何仅经 `o.obs` 分解的内部自省标志必在分裂对上返回相同布尔值，无法精确报警。
   - `awarenessLimitViaFiniteLog` / `refinedReadoutRestoresDiscernment`：将有限前缀自省盲区接回 `FiniteLog.splitPassesBad`，并说明恢复辨识需外生/细化读出（复用 `OpenCarrierDynamics.refinementResolvesSplitIff`）。
   - `openOntologyBoundarySynthesis`：联合打包 `T1-09` 菜单盲区、`T1-05` 越界逃逸、`T1-11` 自省盲区与 `独 ⊭` 四项事实。

## 3. Gate-0 外部真实候选供应审计结论：`SUPPLY_LIMITED`

在 [`audit_matrix.json`](../../empirical/external/t1-09-open-ontology-supply-v1/audit_matrix.json) 中，共审计 **10** 个有公开 URL/DOI/arXiv/GitHub 溯源的真实外部系统（生物演化、开源本体/协议演化、开放式人工生命与 LLM 智能体基准）：

- **总评**：**`SUPPLY_LIMITED`**（**`0/10` = `0/1`** 同时通过 `G1`–`G4`）。
- **逐门通过率**：`G1_no_pre_fed_menu = 2/10`（`1/5`） · `G2_verifiable_pre_distinction_history = 7/10` · `G3_non_author_generator = 10/10`（`1/1`） · `G4_separation_from_fixed_feature_selection = 0/10`（`0/1`）。
- **最接近候选**：
  - `CAND-01`（Lenski *E. coli* LTEE `Ara-3` `Cit+` 演化，`3/4`）：满足 `G1`/`G2`/`G3`，但公开基因组数据尚缺乏**预注册的创新前读出 `QOld`** 及配对的非事后固定特征基线坍缩检验。
  - `CAND-08`（Flow-Lenia 连续元胞自动机，`2/4` + `1 UNVERIFIABLE_YET`）：连续物理无预置物种菜单，但缺乏冻结的创新前/后轨迹对与固定特征基线不可分见证。
- **其余 8 项**：Schema.org、Gene Ontology、OpenTelemetry 语义约定、MITRE CWE 属人类委员会撰写的分类演化（`G1`/`G4` 失败）；Avida、Enhanced POET、Voyager、OMNI-EPIC 依赖作者预定义的逻辑表/地形参数化/预训练 LLM 概念先验（`G1`/`G4` 失败）。

## 4. 重开 `Q14` 正半边所缺的精确经验观测量

只有在获得满足以下四要素的**真实外部非作者**冻结数据集后，方可重开 `Q14` 正半边：
1. 在新区分**出现前**冻结并带时间戳归档的旧读出 `QOld`；
2. 真实轨迹/克隆/状态配对：在 `QOld` 下碰撞，而在后续存续/代谢/行为结果上分叉；
3. 无预置候选菜单、无预训练 LLM 本体先验的独立非作者载体；
4. 自动化的非事后对照检验，证实仅依赖 `QOld` 或既有特征模式的固定特征选择器无法分离该对。

## 5. 边界与不宣称事项

- **不改写主干账本**：本轮未修改 `docs/LOOP.md`、`formal/Dao/Alignment.lean`、`formal/layers.toml` 或 `empirical/TESTS*.md`。
- **不以否定定理冒充正面构造**：`OpenOntologyBoundary.lean` 仅确立不可行性边界、四门准入规范及 `T1-05`/`T1-11`/`独 ⊭` 衔接，不声称已解释自主区分如何从无到有生成。
- **与 `archive/v1-final` 的关系**：上述 `2026-10-29`（识与自我更新形成物）与 `2026-12-03`（当下态势感知与自反闭锁）对话为问题来源，本轮结论严格止于现役 `#[]` 证理与 Gate-0 供应审计所及。
