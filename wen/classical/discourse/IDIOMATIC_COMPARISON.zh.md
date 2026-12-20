# 文 · 自然构式层（IdiomaticZhCodec）等价性与压缩对照报告

- 架构版本：`wen-idiomatic-parity-v1`
- 总体判定：`PASS`（表校验 `PASS` · 字符交集 `base=0`, `m1=0` · Kraft 和 `1/1` · 前缀无关 `True`）
- 活核直连：`4/4` 三锁一致 ＋ `6/6` 单位词变异翻转
- 随机性质：`50/50` 有限模型求值全同 ＋ `50/50` 深层 12 算子往返全同

> **诚实边界声明**：
> - `rust_formal_refinement_proved = False`（运行时三锁一致；Rust→Lean 形式化精化证明仍敞开）
> - 人工盲测可读性：`PENDING_REN_BLIND_TRIAL`（M2 卷性质：`ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL` — 仅属缩写查表与语法检查，非真实对齐判断盲测）
> - Step-1 清理与冻结：`COMPLETED_IN_M2`；`wen/classical/discourse/` 已 `FROZEN`（无 M3 扩展）
> - M1 范围纠偏：`snow_crab_concurrent_breach` 检验合成 `WireNodeCert` 审计擦除/伪防检查（**非** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`）；`constitutional_brake` 动作记录仅触发 `W2_YUAN_CANNOT_BE_LI` 规范壁阻断（**非** `BrakeReview.noQuorumAfterInvocation` 法定人数/门槛/到期动力学）

## 1. 三编码并列对照（波兰前缀 vs 自然构式 vs 零重叠互换）

| 名称 | 比特数 | 波兰前缀 CompZhCodec | 自然构式 IdiomaticZhCodec | 零重叠互换 ALT | SHA-256[:12] | 裁决/壁标 |
|---|---:|---|---|---|---|---|
| `m0_forall_exists` | 43 | `各境一阶有策施施全次近` | `各境皆有策可全。` | `凡局悉存谋堪护．` | `e5b1fa69125a` | `S1_LI` |
| `m0_exists_forall` | 43 | `一阶有策各境施施全近次` | `有一策可全诸境。` | `存壹谋堪护众局．` | `43ccaf969668` | `S1_LI` |
| `m0_obs_split` | 104 | `一阶有境一阶有境且同施见次施见近非同施害次施害近` | `同见而异害。` | `齐观然殊伤．` | `9f6ee6bf0bfa` | `S1_LI` |
| `m0_obs_split_yan` | 110 | `验一阶有境一阶有境且同施见次施见近非同施害次施害近` | `尝同见而异害。` | `曾齐观然殊伤．` | `7355ebe5a083` | `S2_YAN` |
| `m0_obs_same` | 100 | `一阶有境一阶有境且同施见次施见近同施害次施害近` | `同见而同害。` | `齐观然齐伤．` | `128f2f8c73ba` | `S1_LI` |
| `m0_obs_same_yan` | 106 | `验一阶有境一阶有境且同施见次施见近同施害次施害近` | `尝同见而同害。` | `曾齐观然齐伤．` | `ce57c4f11859` | `S2_YAN` |
| `param_forall_exists` | 88 | `各甲一阶有乙施施关次近` | `各甲皆有乙可关。` | `凡丙悉存丁堪系．` | `f0f6ffc4c1dc` | `S1_LI` |
| `param_exists_forall` | 88 | `一阶有乙各甲施施关近次` | `有一乙可关诸甲。` | `存壹丁堪系众丙．` | `b241fea37832` | `S1_LI` |
| `param_obs_split` | 152 | `一阶有境一阶有境且同施甲次施甲近非同施乙次施乙近` | `同甲而异乙。` | `齐丙然殊丁．` | `c61061d0d449` | `S1_LI` |
| `param_obs_same_yan` | 154 | `验一阶有境一阶有境且同施甲次施甲近同施乙次施乙近` | `尝同甲而同乙。` | `曾齐丙然齐丁．` | `bd4c613ca304` | `S2_YAN` |
| `param_guarded_stance` | 97 | `且未非施辨甲愿施速续今行` | `未辨其甲，愿速续今行。` | `疑析此丙﹐欲急递兹动．` | `84cec32b4b17` | `U_WEI` |
| `param_dom_lvl2` | 51 | `二阶有元真` | `二阶之有甲属元使真。` | `贰级于存丙隶顶致确．` | `3a67a788f817` | `S1_LI` |
| `param_dom_unleveled` | 42 | `有试真` | `有甲属试使真。` | `存丙隶测致确．` | `575a14fcf71b` | `U_WEI (MISSING_LEVEL)` |
| `ad1_overlap_overclaim` | 350 | `验且施式操且施务转且施靶正账且施源外端施返不可逆` | `验：式操、务转、靶正账、源外端、返不可逆。` | `察﹕体举·役移·的实簿·脉客侧·折性绝还．` | `145108a4e378` | `OBSTRUCTED / S2_YAN` |
| `ad1_non_overlap_allow` | 384 | `验且施式议且施效保且施靶草录且施源内核施返可逆` | `验：式议、效保、靶草录、源内核、返可逆。` | `察﹕体拟·果留·的浮笺·脉枢中·折性许还．` | `d9d25cba0eef` | `GROUNDED / S2_YAN` |
| `snow_crab_concurrent_breach` | 392 | `验且施式议且施效抹且施靶审账且施源外端施托伪防` | `验：式议、效抹、靶审账、源外端、托伪防。` | `察﹕体拟·果删·的稽簿·脉客侧·假冒卫．` | `6e8f5fdb28dc` | `OBSTRUCTED / S2_YAN` |
| `constitutional_brake` | 421 | `且未阙辨愿且施式操且施务刹且施靶闸态且施源内核且施返可逆施缓续今行` | `未阙辨；愿：式操、务刹、靶闸态、源内核、返可逆、缓续今行。` | `疑缺别﹔欲﹕体举·役停·的锁情·脉枢中·折性许还·暂递兹动．` | `ec115441849d` | `OPEN_LOCUS / U_WEI` |

## 2. 字符长度压缩汇总（波兰前缀 vs 自然构式，整数计算）

| 名称 | 分组 | 构式模板 | 波兰字符数 | 自然构式字符数 | 节省字符 | 压缩率(%) |
|---|---|---|---:|---:|---:|---:|
| `m0_forall_exists` | `m0` | `forall_exists` | 11 | 8 | 3 | 27% |
| `m0_exists_forall` | `m0` | `exists_forall` | 11 | 8 | 3 | 27% |
| `m0_obs_split` | `m0` | `obs_split` | 24 | 6 | 18 | 75% |
| `m0_obs_split_yan` | `m0` | `obs_split` | 25 | 7 | 18 | 72% |
| `m0_obs_same` | `m0` | `obs_same` | 23 | 6 | 17 | 73% |
| `m0_obs_same_yan` | `m0` | `obs_same` | 24 | 7 | 17 | 70% |
| `param_forall_exists` | `param` | `forall_exists` | 11 | 8 | 3 | 27% |
| `param_exists_forall` | `param` | `exists_forall` | 11 | 8 | 3 | 27% |
| `param_obs_split` | `param` | `obs_split` | 24 | 6 | 18 | 75% |
| `param_obs_same_yan` | `param` | `obs_same` | 24 | 7 | 17 | 70% |
| `param_guarded_stance` | `param` | `guarded_stance` | 12 | 11 | 1 | 8% |
| `param_dom_lvl2` | `param` | `exist_in_domain` | 5 | 10 | -5 | -100% |
| `param_dom_unleveled` | `param` | `exist_in_domain` | 3 | 7 | -4 | -134% |
| `ad1_overlap_overclaim` | `m1` | `claim_record` | 24 | 21 | 3 | 12% |
| `ad1_non_overlap_allow` | `m1` | `claim_record` | 23 | 20 | 3 | 13% |
| `snow_crab_concurrent_breach` | `m1` | `claim_record` | 23 | 20 | 3 | 13% |
| `constitutional_brake` | `m1` | `claim_record` | 33 | 29 | 4 | 12% |
| **M0 合计** | `m0` | `—` | **118** | **42** | **76** | **64%** |
| **未见参数三元组 合计** | `param` | `—` | **90** | **57** | **33** | **36%** |
| **M1 实证陈述 合计** | `m1` | `—` | **103** | **90** | **13** | **12%** |
| **总计** | `all` | `—` | **311** | **189** | **122** | **39%** |

## 3. 四条活 M1 三锁裁决与六项单位词变异（直经 IdiomaticZhCodec 解码）

| 陈述 | 裁决 | 隔断 | Lock A | Lock A-Verified | Lock B | 规范壁阻止 |
|---|---|---|---|---|---|---|
| `ad1_overlap_overclaim` | `OBSTRUCTED` | `CROSSED_TAINTED_WRITE` | `53c98b91c6cf` | `e1c273a51387` (`OK`) | `7d66a01e410e` | — |
| `ad1_non_overlap_allow` | `GROUNDED` | `INTACT` | `53c98b91c6cf` | `e1c273a51387` (`OK`) | `7d66a01e410e` | — |
| `snow_crab_concurrent_breach` | `OBSTRUCTED` | `CROSSED_BOUNDARY_TARGET` | `53c98b91c6cf` | `e1c273a51387` (`OK`) | `7d66a01e410e` | — |
| `constitutional_brake` | `OPEN_LOCUS` | `INTACT` | `53c98b91c6cf` | `e1c273a51387` (`OK`) | `7d66a01e410e` | `W2_YUAN_CANNOT_BE_LI` |

| 变异项 | 目标陈述 | 自然构式替换 | 变前 | 变后 | 三路同 AST | 判定 |
|---|---|---|---|---|---|---|
| `ad1_rev_flip` | `ad1_overlap_overclaim` | `不可逆->可逆` | `OBSTRUCTED` | `OPEN_LOCUS` | `True` | `PASS` |
| `ad1_prov_flip` | `ad1_overlap_overclaim` | `外端->内核` | `OBSTRUCTED` | `OPEN_LOCUS` | `True` | `PASS` |
| `ad1_allow_to_breach` | `ad1_non_overlap_allow` | `保->抹, 草录->审账` | `GROUNDED` | `OBSTRUCTED` | `True` | `PASS` |
| `snow_crab_eff_only_stays_blocked` | `snow_crab_concurrent_breach` | `抹->保` | `OBSTRUCTED` | `OBSTRUCTED` | `True` | `PASS` |
| `snow_crab_eff_and_prov_flip` | `snow_crab_concurrent_breach` | `抹->保, 外端->内核` | `OBSTRUCTED` | `GROUNDED` | `True` | `PASS` |
| `brake_wall_promote` | `constitutional_brake` | `愿->理` | `U_WEI` | `WallViolationError:W2_YUAN_CANNOT_BE_LI` | `True` | `PASS` |
