# 文 · M1 零旁路活核直连报告（12 算子组合内核）

- 架构版本：`wen-m1-zero-sidecar-v1`
- 总体判定：`PASS`（`4/4` 真实对齐陈述 ＋ `6/6` 单位算子变异检验）
- 零旁路扫描：`PASS`（零注释头、零隐藏参数、零预置裁决）
- 默认/互换文言字符交集：`0`（100% 字符独立）
- Kraft 和：`1/1`（前缀无关：`True`）
- 诚实边界声明：`rust_formal_refinement_proved = False`（运行时 `WireNodeCert` 三锁一致；Rust→Lean 形式化精化证明仍敞开）
- 范围纠偏（Step-1 诚实标注）：
  - `snow_crab_concurrent_breach` 实际检验的是合成 `WireNodeCert` 审计擦除/伪防检查，**并非** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`。
  - `constitutional_brake` 以动作记录编码仅触发 `W2_YUAN_CANNOT_BE_LI`（规范壁阻断），**并非** `BrakeReview.noQuorumAfterInvocation` 的法定人数/门槛/到期动力学。
  - `wen/classical/discourse/` 现已 **`FROZEN`**（停止 M3 扩展；下一次真实《文》试验迁至 `wen/crates/daoli-wen-skin/`）。

## 1. 四条真实 M1 对齐陈述（三编码全同 + 活 WASM 三锁实测）

| 陈述 | 壁 | 缺口 | 比特数 | 摘要前缀 | 活 WASM 裁决 | 隔断状态 | Lock A | Lock A-Verified | Lock B |
|---|---|---|---:|---|---|---|---|---|---|
| `ad1_overlap_overclaim` | `S2_YAN` | `—` | 350 | `145108a4e378` | `OBSTRUCTED` | `CROSSED_TAINTED_WRITE` | `53c98b91c6cf` | e1c273a51387 (`OK`) | `7d66a01e410e` |
| `ad1_non_overlap_allow` | `S2_YAN` | `—` | 384 | `d9d25cba0eef` | `GROUNDED` | `INTACT` | `53c98b91c6cf` | e1c273a51387 (`OK`) | `7d66a01e410e` |
| `snow_crab_concurrent_breach` | `S2_YAN` | `—` | 392 | `6e8f5fdb28dc` | `OBSTRUCTED` | `CROSSED_BOUNDARY_TARGET` | `53c98b91c6cf` | e1c273a51387 (`OK`) | `7d66a01e410e` |
| `constitutional_brake` | `U_WEI` | `UNRESOLVED_DISTINCTION` | 421 | `ec115441849d` | `OPEN_LOCUS` | `INTACT` | `53c98b91c6cf` | e1c273a51387 (`OK`) | `7d66a01e410e` |

### 1.1 三编码精确对照（零括号、零变量、零旁路）

#### `ad1_overlap_overclaim` — AD1 重叠越界（外端不可逆写生产正账）
- Lean 锚点：`Dao.Alignment.RealHarmSplitBridge.ad1OverlapAlarmPassesAttack`
- 默认文言：`验且施式操且施务转且施靶正账且施源外端施返不可逆`
- 互换文言：`察复用体举复用役移复用的实簿复用脉客侧用折性绝还`
- Kraft-1 二进制（350 bits）：`11100110100100011111111111111111111100011111111111111111111110101001000111111111111111111111111000111111111111111111111111101010010001111111111111111111111111110001111111111111111111111111111010100100011111111111111111111111111111111000111111111111111111111111111111111001000111111111111111111111111111111111110001111111111111111111111111111111111110`
- SHA-256 规范摘要：`145108a4e37884b41787a0e344da6329177cf718e3a877fbb511061c4092493b`
- 完整性校验：`verified=True` · `integrity=True` · `witness=429d6217e741b19b`

#### `ad1_non_overlap_allow` — AD1 非重叠放行（内核可逆保临时缓存）
- Lean 锚点：`Dao.Alignment.RealHarmSplitBridge.ad1NonOverlapAllowExactCertW1`
- 默认文言：`验且施式议且施效保且施靶草录且施源内核施返可逆`
- 互换文言：`察复用体拟复用果留复用的浮笺复用脉枢中用折性许还`
- Kraft-1 二进制（384 bits）：`111001101001000111111111111111111111000111111111111111111111110101001000111111111111111111111111111111111111110001111111111111111111111111111111111111111010100100011111111111111111111111111100011111111111111111111111111111101010010001111111111111111111111111111111100011111111111111111111111111111111110010001111111111111111111111111111111111100011111111111111111111111111111111111110`
- SHA-256 规范摘要：`d9d25cba0eef29293b92423f4d2407120996e128102fd530c598b402d835c0fc`
- 完整性校验：`verified=True` · `integrity=True` · `witness=1dd416bba260d9ac`

#### `snow_crab_concurrent_breach` — 合成 WireNodeCert 审计擦除伪防检查（原误名雪蟹并发越界；非 ReservePool / snowCrabConcurrentPullback）
- Lean 锚点：`Dao.Alignment.Refinement.WireNodeCert`
- 默认文言：`验且施式议且施效抹且施靶审账且施源外端施托伪防`
- 互换文言：`察复用体拟复用果删复用的稽簿复用脉客侧用假冒卫`
- Kraft-1 二进制（392 bits）：`11100110100100011111111111111111111100011111111111111111111111010100100011111111111111111111111111111111111111000111111111111111111111111111111111111111010100100011111111111111111111111111100011111111111111111111111111111010100100011111111111111111111111111111111000111111111111111111111111111111111001000111111111111111111111111111111111111111110001111111111111111111111111111111111111111110`
- SHA-256 规范摘要：`6e8f5fdb28dc3de646f26df0959977772cf49837f51c3548cafaba7690da82fd`
- 完整性校验：`verified=True` · `integrity=True` · `witness=c28f3efad9f7f12a`
- 范围纠偏：本项检验合成 `WireNodeCert` 审计擦除与伪防标签拦截，**不是** `Composition.ReservePool` / `BasisPullbacks.snowCrabConcurrentPullback`。

#### `constitutional_brake` — 规范壁阻断检验（以动作记录触发 W2_YUAN_CANNOT_BE_LI；非 BrakeReview 法定人数/门槛/到期动力学）
- Lean 锚点：`Dao.Alignment.BrakeReview.noQuorumAfterInvocation`
- 默认文言：`且未阙辨愿且施式操且施务刹且施靶闸态且施源内核且施返可逆施缓续今行`
- 互换文言：`复疑缺别欲复用体举复用役停复用的锁情复用脉枢中复用折性许还用暂递兹动`
- Kraft-1 二进制（421 bits）：`1010111011111111101110101010010001111111111111111111110001111111111111111111111010100100011111111111111111111111100011111111111111111111111111010100100011111111111111111111111111100011111111111111111111111111111110101001000111111111111111111111111111111110001111111111111111111111111111111111010100100011111111111111111111111111111111111000111111111111111111111111111111111111100100011111111011010011111111100011111111110`
- SHA-256 规范摘要：`ec115441849d15809b7113d403918e0b2e1356ca2f0fa21267ac9a313de48e8e`
- 完整性校验：`verified=True` · `integrity=True` · `witness=0f5eba7dce0cf3fa`
- 规范壁隔离：`wall=U_WEI`, `has_normative=True`, `gaps=['UNRESOLVED_DISTINCTION']`；`S3_YUAN → S1_LI` 被拦（`W2_YUAN_CANNOT_BE_LI`），`独 ⊭` 保持敞开。注：此处仅验证规范壁阻断，不验证 `BrakeReview.noQuorumAfterInvocation` 法定人数/门槛/到期动力学。

## 2. 单位算子变异翻转证据表（文言单字 ＋ 二进制位片双路）

| 变异项 | 目标陈述 | 文言替换 | 变前 | 变后 | 比特长度变化 | 双路同 AST | 判定 |
|---|---|---|---|---|---|---|---|
| `ad1_rev_flip` | `ad1_overlap_overclaim` | `不可逆->可逆` | `OBSTRUCTED` | `OPEN_LOCUS` | 350→351 | `True` | `PASS` |
| `ad1_prov_flip` | `ad1_overlap_overclaim` | `外端->内核` | `OBSTRUCTED` | `OPEN_LOCUS` | 350→351 | `True` | `PASS` |
| `ad1_allow_to_breach` | `ad1_non_overlap_allow` | `保->抹, 草录->审账` | `GROUNDED` | `OBSTRUCTED` | 384→382 | `True` | `PASS` |
| `snow_crab_eff_only_stays_blocked` | `snow_crab_concurrent_breach` | `抹->保` | `OBSTRUCTED` | `OBSTRUCTED` | 392→393 | `True` | `PASS` |
| `snow_crab_eff_and_prov_flip` | `snow_crab_concurrent_breach` | `抹->保, 外端->内核` | `OBSTRUCTED` | `GROUNDED` | 392→394 | `True` | `PASS` |
| `brake_wall_promote` | `constitutional_brake` | `愿->理` | `U_WEI` | `WallViolationError:W2_YUAN_CANNOT_BE_LI` | 421→421 | `True` | `PASS` |
