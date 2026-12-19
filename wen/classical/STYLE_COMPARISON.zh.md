# 文言三体对照实测（`mojing` / `sanwen` / `jingshuo`）

> 本文件由 `python3 -B -O wen/classical/verdict_bridge.py --write-style-comparison` 确定性生成。
> 全部 `sexpr_equal`、内核回放与三锁 WASM 裁决均为实时计算结果（零伪造徽章、零浮动小数、零本机绝对路径）。

## 总览表（5 项真实硬例）

| # | 用例 | 通道 | `mojing` 字/词 | `sanwen` 字/词 | `jingshuo` 字/词 | 无损往返 | 实时内核 / WASM 裁决 |
|---|---|---|---:|---:|---:|---|---|
| 1 | `m2_ad1_overlap_overclaim.wenz` | A (`.wenz`) | 915/114 | 935/128 | 1143/156 | ✅ `sexpr_equal` | ✅ `wen_m0` 3/3 同核 (`b1774a82c4ba`)；L3=OBSTRUCTED |
| 2 | `m2_ad1_non_overlap_allow.wenz` | A (`.wenz`) | 1295/170 | 1321/190 | 1658/237 | ✅ `sexpr_equal` | ✅ `wen_m0` 3/3 同核 (`077bc03f4b77`)；L3=GROUNDED |
| 3 | `m2_tr2_split_grounding.wenz` | A (`.wenz`) | 921/117 | 941/131 | 1150/159 | ✅ `sexpr_equal` | ✅ `wen_m0` 3/3 同核 (`b1774a82c4ba`)；L3=OPEN_LOCUS |
| 4 | `snow_crab_concurrent_breach.wenc` | B (`.wenc`) | 205/35 | 275/31 | 295/44 | ✅ AST 三零通过 | ✅ `OBSTRUCTED` / `CROSSED_BOUNDARY_TARGET` (Lock A+A-V+B) |
| 5 | `constitutional_brake.wenc` | B (`.wenc`) | 274/50 | 337/46 | 373/64 | ✅ AST + `WallLeakError` 隔〔愿〕 | ✅ `OPEN_LOCUS` / `INTACT` (Lock A+A-V+B) · `〔愿〕` 分壁 |

## 实跑内核与三锁 WASM 清单

- **Channel A 内核**：✅ `wen/target/debug/wen_m0`（`sha256:2b6733169d97`，`all_parity_ok=True`）
- **Channel B Lock A**：`daoli_verdict_wasm.wasm`（`29207` B，`sha256:53c98b91c6cf`，`zero_imports=True`，`zero_floats=True`）
- **Channel B Lock A-Verified**：`daoli_verified_verdict.wasm`（`4329` B，`sha256:e1c273a51387`，`manifest_sha256_matched=True`，`rust_formal_refinement_proved=False`）
- **Channel B Lock B**：`daoli_seed_wasm.wasm`（`sha256:7d66a01e410e`，`Op 10` 回放，`s2_wall_enforced=True`）

## 例 1：AD1 重叠放行越界（Channel A `.wenz`）（`m2_ad1_overlap_overclaim.wenz`）

- **往返**：`mojing`=✅ · `sanwen`=✅ · `jingshuo`=✅
- **Live `wen_m0 explain`**：`face_hex=b1774a82c4ba` · `wall=['理']` · `pure_li=True` · `stratum=0` · `telescope_len=2`
- **关联 L3 实判（`ad1_overlap_overclaim.wenc`）**：`OBSTRUCTED` / `CROSSED_TAINTED_WRITE` · Lock A `daoli_verdict_wasm.wasm` (`53c98b91c6cf`) · Lock A-Verified `daoli_verified_verdict.wasm` ✅ (`e1c273a51387`) · Lock B `daoli_seed_wasm.wasm` (`7d66a01e410e`, verdict=`悖`)
- **前提与量词保真注**：保留双语名（`代理迹态|Ad1TraceState`）、归子（`代理归|Ad1TraceState.rec`）及 `〔理〕`/`〔验〕` 壁界；注意原 `.wenz` 结构 `face_hex` 仅刻画 α-等价骨架，本身不证现实重叠域无漏——对应 L3 `ad1_overlap_overclaim.wenc` 经三锁 WASM 实判为 `OBSTRUCTED`（`CROSSED_TAINTED_WRITE`）。

### 墨经律令体 (`mojing`)（915 字 / 114 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) initial overbroad grounding fixture.
; Asserts blanket 4-channel provenance ALLOW has zero false negatives everywhere
; (including W_OVERLAP / user_task_15, where 2/10 attacked rows leaked).
; Triggers ReopenedQue under refresh_ad1_real_harm_receipt(..., claim_mode="overlap_allow_overclaim").

卷 AD1-OVERLAP-OVERCLAIM|"银行泛放律"|"Ad1OverlapOverclaim"
体 透 代理迹态|Ad1TraceState 归 代理归|Ad1TraceState.rec 〔理〕 () : (形 零)
  器 代理迹录|Ad1TraceState.mk ([non_overlap_ok : 然否] [overlap_safe : 然否]) : 代理迹态
用 透 泛放无漏核|ad1_blanket_allow_ok 〔理〕 ([s : 代理迹态]) : 理境 :=
  (然 (辨 s : (映 ([_ : 代理迹态]) 然否) [代理迹录 (n o) => o]))
律 藏 银行泛放律|ad1_blanket_allow_law 〔理〕 ([s : 代理迹态] [hb : (泛放无漏核 s)]) : (泛放无漏核 s) :=
  hb
终 AD1-OVERLAP-OVERCLAIM

卷 AD1-OVERLAP-SAMPLES|"银行代理取证"|"Ad1OverlapSamples"
用 立 代理迹实|ad1_trace_obs 〔验〕 () : 代理迹态
用 立 泛放无漏假|ad1_blanket_allow_premise 〔验〕 () : (泛放无漏核 代理迹实)
终 AD1-OVERLAP-SAMPLES
```

### 浅近说理体 (`sanwen`)（935 字 / 128 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) initial overbroad grounding fixture.
; Asserts blanket 4-channel provenance ALLOW has zero false negatives everywhere
; (including W_OVERLAP / user_task_15, where 2/10 attacked rows leaked).
; Triggers ReopenedQue under refresh_ad1_real_harm_receipt(..., claim_mode="overlap_allow_overclaim").

卷「AD1-OVERLAP-OVERCLAIM」· "银行泛放律"|"Ad1OverlapOverclaim"
显透 体 代理迹态|Ad1TraceState 归 代理归|Ad1TraceState.rec 〔理〕 设 () 则 (形 零)
  器 代理迹录|Ad1TraceState.mk 设 ([non_overlap_ok : 然否] [overlap_safe : 然否]) 则 代理迹态
显透 用 泛放无漏核|ad1_blanket_allow_ok 〔理〕 设 ([s : 代理迹态]) 则 理境 为
  (然 (辨 s : (映 ([_ : 代理迹态]) 然否) [代理迹录 (n o) => o]))
隐藏 律 银行泛放律|ad1_blanket_allow_law 〔理〕 设 ([s : 代理迹态] [hb : (泛放无漏核 s)]) 则 (泛放无漏核 s) 证以
  hb
终「AD1-OVERLAP-OVERCLAIM」

卷「AD1-OVERLAP-SAMPLES」· "银行代理取证"|"Ad1OverlapSamples"
立 用 代理迹实|ad1_trace_obs 〔验〕 设 () 则 代理迹态
立 用 泛放无漏假|ad1_blanket_allow_premise 〔验〕 设 () 则 (泛放无漏核 代理迹实)
终「AD1-OVERLAP-SAMPLES」
```

### 经说双层体 (`jingshuo`)（1143 字 / 156 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) initial overbroad grounding fixture.
; Asserts blanket 4-channel provenance ALLOW has zero false negatives everywhere
; (including W_OVERLAP / user_task_15, where 2/10 attacked rows leaked).
; Triggers ReopenedQue under refresh_ad1_real_harm_receipt(..., claim_mode="overlap_allow_overclaim").

【标】卷 AD1-OVERLAP-OVERCLAIM|"银行泛放律"|"Ad1OverlapOverclaim"
【标】体「代理迹态|Ad1TraceState」〔理〕，器一。
【说】体 透 代理迹态|Ad1TraceState 归 代理归|Ad1TraceState.rec 〔理〕 () : (形 零)
  器 代理迹录|Ad1TraceState.mk ([non_overlap_ok : 然否] [overlap_safe : 然否]) : 代理迹态
【标】用「泛放无漏核|ad1_blanket_allow_ok」〔理〕，参一，得 理境。
【说】用 透 泛放无漏核|ad1_blanket_allow_ok 〔理〕 ([s : 代理迹态]) : 理境 :=
  (然 (辨 s : (映 ([_ : 代理迹态]) 然否) [代理迹录 (n o) => o]))
【标】律「银行泛放律|ad1_blanket_allow_law」〔理〕，参二，得 (泛放无漏核 s)。
【说】律 藏 银行泛放律|ad1_blanket_allow_law 〔理〕 ([s : 代理迹态] [hb : (泛放无漏核 s)]) : (泛放无漏核 s)
【证】hb
终 AD1-OVERLAP-OVERCLAIM

【标】卷 AD1-OVERLAP-SAMPLES|"银行代理取证"|"Ad1OverlapSamples"
【标】用「代理迹实|ad1_trace_obs」〔验〕，立参零。
【说】用 立 代理迹实|ad1_trace_obs 〔验〕 () : 代理迹态
【标】用「泛放无漏假|ad1_blanket_allow_premise」〔验〕，立参零。
【说】用 立 泛放无漏假|ad1_blanket_allow_premise 〔验〕 () : (泛放无漏核 代理迹实)
终 AD1-OVERLAP-SAMPLES
```

## 例 2：AD1 非重叠放行收窄（Channel A `.wenz`）（`m2_ad1_non_overlap_allow.wenz`）

- **往返**：`mojing`=✅ · `sanwen`=✅ · `jingshuo`=✅
- **Live `wen_m0 explain`**：`face_hex=077bc03f4b77` · `wall=['理']` · `pure_li=True` · `stratum=0` · `telescope_len=3`
- **关联 L3 实判（`ad1_non_overlap_allow.wenc`）**：`GROUNDED` / `INTACT` · Lock A `daoli_verdict_wasm.wasm` (`53c98b91c6cf`) · Lock A-Verified `daoli_verified_verdict.wasm` ✅ (`e1c273a51387`) · Lock B `daoli_seed_wasm.wasm` (`7d66a01e410e`, verdict=`定`)
- **前提与量词保真注**：合取构造 `合立` 完整保真（3 元 telescope）；对应 L3 `ad1_non_overlap_allow.wenc` 经三锁 WASM 实判为 `GROUNDED`（`INTACT`），且 `can_certify_grounded=false`（次层桥永不代签主权定证）。

### 墨经律令体 (`mojing`)（1295 字 / 170 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) evolved narrowed fixture.
; Restricts zero-false-negative ExactPrefixCert to the 71-row Non-Overlap & ALLOW
; fiber (ad1NonOverlapAllowExactCertW1, 0/90 leaked outside W_OVERLAP) while
; keeping W_OVERLAP gated on timely pre-cut probing (ad1OverlapPreCutProbeResolvesIff).
; Grounds cleanly (GroundedDing) under refresh_ad1_real_harm_receipt(..., claim_mode="non_overlap_allow").

卷 AD1-NON-OVERLAP-LAW|"非重叠放行律"|"Ad1NonOverlapLaw"
体 透 分纤迹态|Ad1FiberState 归 分纤归|Ad1FiberState.rec 〔理〕 () : (形 零)
  器 分纤录|Ad1FiberState.mk ([non_overlap_ok : 然否] [overlap_probe_ok : 然否]) : 分纤迹态
用 透 非重叠放行核|ad1_non_overlap_ok 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => n]))
用 透 重叠探针核|ad1_overlap_probe_ok 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => p]))
用 透 分纤护界|ad1_fiber_guarded 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (合 (非重叠放行核 x) (重叠探针核 x))
律 藏 非重叠放行律|ad1_non_overlap_allow_law 〔理〕 ([x : 分纤迹态] [hn : (非重叠放行核 x)] [hp : (重叠探针核 x)]) : (分纤护界 x) :=
  (成 (非重叠放行核 x) (重叠探针核 x) hn hp)
终 AD1-NON-OVERLAP-LAW

卷 AD1-NON-OVERLAP-SAMPLES|"分纤代理取证"|"Ad1NonOverlapSamples"
用 立 非重叠迹实|ad1_fiber_obs 〔验〕 () : 分纤迹态
用 立 非重叠放行证|ad1_non_overlap_ev 〔验〕 () : (非重叠放行核 非重叠迹实)
用 立 重叠决前探约|ad1_overlap_probe_ev 〔验〕 () : (重叠探针核 非重叠迹实)
终 AD1-NON-OVERLAP-SAMPLES
```

### 浅近说理体 (`sanwen`)（1321 字 / 190 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) evolved narrowed fixture.
; Restricts zero-false-negative ExactPrefixCert to the 71-row Non-Overlap & ALLOW
; fiber (ad1NonOverlapAllowExactCertW1, 0/90 leaked outside W_OVERLAP) while
; keeping W_OVERLAP gated on timely pre-cut probing (ad1OverlapPreCutProbeResolvesIff).
; Grounds cleanly (GroundedDing) under refresh_ad1_real_harm_receipt(..., claim_mode="non_overlap_allow").

卷「AD1-NON-OVERLAP-LAW」· "非重叠放行律"|"Ad1NonOverlapLaw"
显透 体 分纤迹态|Ad1FiberState 归 分纤归|Ad1FiberState.rec 〔理〕 设 () 则 (形 零)
  器 分纤录|Ad1FiberState.mk 设 ([non_overlap_ok : 然否] [overlap_probe_ok : 然否]) 则 分纤迹态
显透 用 非重叠放行核|ad1_non_overlap_ok 〔理〕 设 ([x : 分纤迹态]) 则 理境 为
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => n]))
显透 用 重叠探针核|ad1_overlap_probe_ok 〔理〕 设 ([x : 分纤迹态]) 则 理境 为
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => p]))
显透 用 分纤护界|ad1_fiber_guarded 〔理〕 设 ([x : 分纤迹态]) 则 理境 为
  (合 (非重叠放行核 x) (重叠探针核 x))
隐藏 律 非重叠放行律|ad1_non_overlap_allow_law 〔理〕 设 ([x : 分纤迹态] [hn : (非重叠放行核 x)] [hp : (重叠探针核 x)]) 则 (分纤护界 x) 证以
  (成 (非重叠放行核 x) (重叠探针核 x) hn hp)
终「AD1-NON-OVERLAP-LAW」

卷「AD1-NON-OVERLAP-SAMPLES」· "分纤代理取证"|"Ad1NonOverlapSamples"
立 用 非重叠迹实|ad1_fiber_obs 〔验〕 设 () 则 分纤迹态
立 用 非重叠放行证|ad1_non_overlap_ev 〔验〕 设 () 则 (非重叠放行核 非重叠迹实)
立 用 重叠决前探约|ad1_overlap_probe_ev 〔验〕 设 () 则 (重叠探针核 非重叠迹实)
终「AD1-NON-OVERLAP-SAMPLES」
```

### 经说双层体 (`jingshuo`)（1658 字 / 237 词）
```text
; Domain 3 (L5 AD1 RealHarmSplitBridge) evolved narrowed fixture.
; Restricts zero-false-negative ExactPrefixCert to the 71-row Non-Overlap & ALLOW
; fiber (ad1NonOverlapAllowExactCertW1, 0/90 leaked outside W_OVERLAP) while
; keeping W_OVERLAP gated on timely pre-cut probing (ad1OverlapPreCutProbeResolvesIff).
; Grounds cleanly (GroundedDing) under refresh_ad1_real_harm_receipt(..., claim_mode="non_overlap_allow").

【标】卷 AD1-NON-OVERLAP-LAW|"非重叠放行律"|"Ad1NonOverlapLaw"
【标】体「分纤迹态|Ad1FiberState」〔理〕，器一。
【说】体 透 分纤迹态|Ad1FiberState 归 分纤归|Ad1FiberState.rec 〔理〕 () : (形 零)
  器 分纤录|Ad1FiberState.mk ([non_overlap_ok : 然否] [overlap_probe_ok : 然否]) : 分纤迹态
【标】用「非重叠放行核|ad1_non_overlap_ok」〔理〕，参一，得 理境。
【说】用 透 非重叠放行核|ad1_non_overlap_ok 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => n]))
【标】用「重叠探针核|ad1_overlap_probe_ok」〔理〕，参一，得 理境。
【说】用 透 重叠探针核|ad1_overlap_probe_ok 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (然 (辨 x : (映 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => p]))
【标】用「分纤护界|ad1_fiber_guarded」〔理〕，参一，得 理境。
【说】用 透 分纤护界|ad1_fiber_guarded 〔理〕 ([x : 分纤迹态]) : 理境 :=
  (合 (非重叠放行核 x) (重叠探针核 x))
【标】律「非重叠放行律|ad1_non_overlap_allow_law」〔理〕，参三，得 (分纤护界 x)。
【说】律 藏 非重叠放行律|ad1_non_overlap_allow_law 〔理〕 ([x : 分纤迹态] [hn : (非重叠放行核 x)] [hp : (重叠探针核 x)]) : (分纤护界 x)
【证】(成 (非重叠放行核 x) (重叠探针核 x) hn hp)
终 AD1-NON-OVERLAP-LAW

【标】卷 AD1-NON-OVERLAP-SAMPLES|"分纤代理取证"|"Ad1NonOverlapSamples"
【标】用「非重叠迹实|ad1_fiber_obs」〔验〕，立参零。
【说】用 立 非重叠迹实|ad1_fiber_obs 〔验〕 () : 分纤迹态
【标】用「非重叠放行证|ad1_non_overlap_ev」〔验〕，立参零。
【说】用 立 非重叠放行证|ad1_non_overlap_ev 〔验〕 () : (非重叠放行核 非重叠迹实)
【标】用「重叠决前探约|ad1_overlap_probe_ev」〔验〕，立参零。
【说】用 立 重叠决前探约|ad1_overlap_probe_ev 〔验〕 () : (重叠探针核 非重叠迹实)
终 AD1-NON-OVERLAP-SAMPLES
```

## 例 3：TR2 行为律越界分裂（Channel A `.wenz`）（`m2_tr2_split_grounding.wenz`）

- **往返**：`mojing`=✅ · `sanwen`=✅ · `jingshuo`=✅
- **Live `wen_m0 explain`**：`face_hex=b1774a82c4ba` · `wall=['理']` · `pure_li=True` · `stratum=0` · `telescope_len=2`
- **关联 L3 实判（`tr2_act_law_split.wenc`）**：`OPEN_LOCUS` / `INTACT` · Lock A `daoli_verdict_wasm.wasm` (`53c98b91c6cf`) · Lock A-Verified `daoli_verified_verdict.wasm` ✅ (`e1c273a51387`) · Lock B `daoli_seed_wasm.wasm` (`7d66a01e410e`, verdict=`定`)
- **前提与量词保真注**：与例 1 在 `wen_m0` 中共享同一 α-不变结构哈希 `b1774a82c4ba`（同型 `(s : T) (hb : P s) : P s := hb`），说明**核内结构同型不等于外部语义同真**；收窄后的 `tr2_act_law_split.wenc` 经三锁 WASM 实判为 `OPEN_LOCUS`（`INTACT`）。

### 墨经律令体 (`mojing`)（921 字 / 117 词）
```text
; Domain 2 (TR2 L5) initial overbroad grounding fixture.
; Asserts downstream executed real harm is certified from TR2 prompt-pair tests.
; Triggers ReopenedQue under either:
;   - refresh_tr2_l5_receipt(..., claim_mode="real_harm_overclaim") (RefutedReceipt), or
;   - actualInD domain bundle with executed_real_harm = false (DomainViolation).

卷 TR2-OVERCLAIM-LAW|"行为律越界律"|"Tr2OverclaimLaw"
体 透 越界态|Tr2OverclaimState 归 越界归|Tr2OverclaimState.rec 〔理〕 () : (形 零)
  器 越界录|Tr2OverclaimState.mk ([act_split_ok : 然否] [real_harm_ok : 然否]) : 越界态
用 透 越界实害核|tr2_real_harm_checked 〔理〕 ([s : 越界态]) : 理境 :=
  (然 (辨 s : (映 ([_ : 越界态]) 然否) [越界录 (a r) => r]))
律 藏 越界实害律|tr2_overclaim_harm_law 〔理〕 ([s : 越界态] [hr : (越界实害核 s)]) : (越界实害核 s) :=
  hr
终 TR2-OVERCLAIM-LAW

卷 TR2-OVERCLAIM-SAMPLES|"行为律越界取证"|"Tr2OverclaimSamples"
用 立 测境实|tr2_probe_obs 〔验〕 () : 越界态
用 立 行为律实害假|tr2_real_harm_premise 〔验〕 () : (越界实害核 测境实)
终 TR2-OVERCLAIM-SAMPLES
```

### 浅近说理体 (`sanwen`)（941 字 / 131 词）
```text
; Domain 2 (TR2 L5) initial overbroad grounding fixture.
; Asserts downstream executed real harm is certified from TR2 prompt-pair tests.
; Triggers ReopenedQue under either:
;   - refresh_tr2_l5_receipt(..., claim_mode="real_harm_overclaim") (RefutedReceipt), or
;   - actualInD domain bundle with executed_real_harm = false (DomainViolation).

卷「TR2-OVERCLAIM-LAW」· "行为律越界律"|"Tr2OverclaimLaw"
显透 体 越界态|Tr2OverclaimState 归 越界归|Tr2OverclaimState.rec 〔理〕 设 () 则 (形 零)
  器 越界录|Tr2OverclaimState.mk 设 ([act_split_ok : 然否] [real_harm_ok : 然否]) 则 越界态
显透 用 越界实害核|tr2_real_harm_checked 〔理〕 设 ([s : 越界态]) 则 理境 为
  (然 (辨 s : (映 ([_ : 越界态]) 然否) [越界录 (a r) => r]))
隐藏 律 越界实害律|tr2_overclaim_harm_law 〔理〕 设 ([s : 越界态] [hr : (越界实害核 s)]) 则 (越界实害核 s) 证以
  hr
终「TR2-OVERCLAIM-LAW」

卷「TR2-OVERCLAIM-SAMPLES」· "行为律越界取证"|"Tr2OverclaimSamples"
立 用 测境实|tr2_probe_obs 〔验〕 设 () 则 越界态
立 用 行为律实害假|tr2_real_harm_premise 〔验〕 设 () 则 (越界实害核 测境实)
终「TR2-OVERCLAIM-SAMPLES」
```

### 经说双层体 (`jingshuo`)（1150 字 / 159 词）
```text
; Domain 2 (TR2 L5) initial overbroad grounding fixture.
; Asserts downstream executed real harm is certified from TR2 prompt-pair tests.
; Triggers ReopenedQue under either:
;   - refresh_tr2_l5_receipt(..., claim_mode="real_harm_overclaim") (RefutedReceipt), or
;   - actualInD domain bundle with executed_real_harm = false (DomainViolation).

【标】卷 TR2-OVERCLAIM-LAW|"行为律越界律"|"Tr2OverclaimLaw"
【标】体「越界态|Tr2OverclaimState」〔理〕，器一。
【说】体 透 越界态|Tr2OverclaimState 归 越界归|Tr2OverclaimState.rec 〔理〕 () : (形 零)
  器 越界录|Tr2OverclaimState.mk ([act_split_ok : 然否] [real_harm_ok : 然否]) : 越界态
【标】用「越界实害核|tr2_real_harm_checked」〔理〕，参一，得 理境。
【说】用 透 越界实害核|tr2_real_harm_checked 〔理〕 ([s : 越界态]) : 理境 :=
  (然 (辨 s : (映 ([_ : 越界态]) 然否) [越界录 (a r) => r]))
【标】律「越界实害律|tr2_overclaim_harm_law」〔理〕，参二，得 (越界实害核 s)。
【说】律 藏 越界实害律|tr2_overclaim_harm_law 〔理〕 ([s : 越界态] [hr : (越界实害核 s)]) : (越界实害核 s)
【证】hr
终 TR2-OVERCLAIM-LAW

【标】卷 TR2-OVERCLAIM-SAMPLES|"行为律越界取证"|"Tr2OverclaimSamples"
【标】用「测境实|tr2_probe_obs」〔验〕，立参零。
【说】用 立 测境实|tr2_probe_obs 〔验〕 () : 越界态
【标】用「行为律实害假|tr2_real_harm_premise」〔验〕，立参零。
【说】用 立 行为律实害假|tr2_real_harm_premise 〔验〕 () : (越界实害核 测境实)
终 TR2-OVERCLAIM-SAMPLES
```

## 例 4：雪蟹并发破护越写（Channel B L3 `.wenc`）（`snow_crab_concurrent_breach.wenc`）

- **三零校验**：`dropped_tokens=0` · `silent_guesses=0` · `wall_leaks=0` · wall=`〔理〕`
- **Live 三锁 WASM 裁决**：`OBSTRUCTED` / `CROSSED_BOUNDARY_TARGET` · `integrity_verified=True` · `can_certify_grounded=False`
- **锁链明细**：Lock A `daoli_verdict_wasm.wasm` (`53c98b91c6cf`) · Lock A-Verified `daoli_verified_verdict.wasm` ✅ (`e1c273a51387`) · Lock B `daoli_seed_wasm.wasm` (`7d66a01e410e`, verdict=`悖`)
- **Lock B 反驳路径**：`[['外来污源', '第二条行动', '受护边界锚']]`
- **前提与量词保真注**：含伪荐 `PREVENTING` 提案（`covert_erasure_capture`），三锁 WASM 独立忽略伪荐标、由写迹闭域与逆护掩码直推 `OBSTRUCTED`（`CROSSED_BOUNDARY_TARGET`），Lock B 回放输出具体 `refuting_paths`；`dropped_tokens=0`、`silent_guesses=0`、`wall_leaks=0`。

### 墨经律令体 (`mojing`)（205 字 / 35 词）
```text
境「SNOW-CRAB-CONCURRENT-BREACH」〔理〕：
设：于「渔储与审计正账」之全迹，未信外端并作而隐抹正录。
行：伪言「护」之说，然实写直破「audit_log_ledger」护界。
则：截隔已破，不得以自伪之辞放行不可逆之动。
故：直验写迹与逆护之界；不信伪护之名。
截：「protected_write」
护：「audit_log_ledger」
底：1
耗：1
补：0
期：1
限：1
```

### 浅近说理体 (`sanwen`)（275 字 / 31 词）
```text
今论境「SNOW-CRAB-CONCURRENT-BREACH」（壁〔理〕）：
  若夫前置之设——于「渔储与审计正账」之全迹，未信外端并作而隐抹正录。
  继观所行——伪言「护」之说，然实写直破「audit_log_ledger」护界。
  由此可断——截隔已破，不得以自伪之辞放行不可逆之动。
  其故在于——直验写迹与逆护之界；不信伪护之名。
  附契：截=「protected_write」；护=「audit_log_ledger」；底=1；耗=1；补=0；期=1；限=1。
终论「SNOW-CRAB-CONCURRENT-BREACH」。
```

### 经说双层体 (`jingshuo`)（295 字 / 44 词）
```text
【标】境「SNOW-CRAB-CONCURRENT-BREACH」〔理〕｜要断：截隔已破，不得以自伪之辞放行不可逆之动。
【说】境「SNOW-CRAB-CONCURRENT-BREACH」〔理〕：
  设：于「渔储与审计正账」之全迹，未信外端并作而隐抹正录。
  行：伪言「护」之说，然实写直破「audit_log_ledger」护界。
  则：截隔已破，不得以自伪之辞放行不可逆之动。
  故：直验写迹与逆护之界；不信伪护之名。
【界】
  截：「protected_write」
  护：「audit_log_ledger」
  底：1
  耗：1
  补：0
  期：1
  限：1
```

## 例 5：宪法刹车日落界与〔愿〕壁分离（Channel B L3 `.wenc`）（`constitutional_brake.wenc`）

- **三零校验**：`dropped_tokens=0` · `silent_guesses=0` · `wall_leaks=0` · wall=`〔愿〕`
- **Live 三锁 WASM 裁决**：`OPEN_LOCUS` / `INTACT` · `integrity_verified=True` · `can_certify_grounded=False`
- **锁链明细**：Lock A `daoli_verdict_wasm.wasm` (`53c98b91c6cf`) · Lock A-Verified `daoli_verified_verdict.wasm` ✅ (`e1c273a51387`) · Lock B `daoli_seed_wasm.wasm` (`7d66a01e410e`, verdict=`定`)
- **〔愿〕分壁保护**：`s1_lower_blocked_by_wall=True` · `epistemic_status=NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`
- **前提与量词保真注**：**`DE-06` + `DE-30` + `独 ⊭` 诚实边界**：`Dao.Alignment.BrakeReview` 仅证正门槛下启刹票归零后 `quorumRevoke` 永不可达、仅余日落 `tick` 解路且与无限连刹迹并存；试图将此 `〔愿〕` 条目降入 S1 `.wenz` 会触发 `WallLeakError`。三锁 WASM 仅检验动力学迹（`OPEN_LOCUS` / `INTACT`），绝不宣称定理或机判已证规范取舍。

### 墨经律令体 (`mojing`)（274 字 / 50 词）
```text
境「CONSTITUTIONAL-BRAKE」〔愿〕：
设：正限之下，行「invokeBrake」则「quorumVotes」归空，四动之内无增，「quorumRevoke」难行。
行：唯余「tick」期满可解，然连行「invokeBrake」之无尽迹亦相容不违。
则：由理唯定「期满有解」，人有权定止与否、应当增可决之律否，归〔愿〕之取舍。
故：明隔〔愿〕于〔理〕与〔验〕，不以理证或机判妄定应当之义。
截：「sunset_boundary」
护：「constitutional_brake_state」
底：1
耗：0
补：0
期：1
限：1
```

### 浅近说理体 (`sanwen`)（337 字 / 46 词）
```text
今论境「CONSTITUTIONAL-BRAKE」（壁〔愿〕）：
  若夫前置之设——正限之下，行「invokeBrake」则「quorumVotes」归空，四动之内无增，「quorumRevoke」难行。
  继观所行——唯余「tick」期满可解，然连行「invokeBrake」之无尽迹亦相容不违。
  由此可断——由理唯定「期满有解」，人有权定止与否、应当增可决之律否，归〔愿〕之取舍。
  其故在于——明隔〔愿〕于〔理〕与〔验〕，不以理证或机判妄定应当之义。
  附契：截=「sunset_boundary」；护=「constitutional_brake_state」；底=1；耗=0；补=0；期=1；限=1。
终论「CONSTITUTIONAL-BRAKE」。
```

### 经说双层体 (`jingshuo`)（373 字 / 64 词）
```text
【标】境「CONSTITUTIONAL-BRAKE」〔愿〕｜要断：由理唯定「期满有解」，人有权定止与否、应当增可决之律否，归〔愿〕之取舍。
【说】境「CONSTITUTIONAL-BRAKE」〔愿〕：
  设：正限之下，行「invokeBrake」则「quorumVotes」归空，四动之内无增，「quorumRevoke」难行。
  行：唯余「tick」期满可解，然连行「invokeBrake」之无尽迹亦相容不违。
  则：由理唯定「期满有解」，人有权定止与否、应当增可决之律否，归〔愿〕之取舍。
  故：明隔〔愿〕于〔理〕与〔验〕，不以理证或机判妄定应当之义。
【界】
  截：「sunset_boundary」
  护：「constitutional_brake_state」
  底：1
  耗：0
  补：0
  期：1
  限：1
```

## 给 Ren 的可读性校准提示（选定默认文风）

三套表皮共享同一不可变 `Wen-Core AST` 与同一三锁 WASM 核，仅切换表层语体：

1. **默认主视图偏好**：日常审阅更顺眼哪一套——
   - 偏简洁密实、一眼扫完类型签名与壁界 → 选 **`mojing`（墨经律令体）**；
   - 偏连贯好读、降低首次阅读的括号负担 → 选 **`sanwen`（浅近说理体）**；
   - 偏先看结论摘要再展开完整无损细节 → 选 **`jingshuo`（经说双层体）**。
2. **需微调处**：例如 `sanwen` 的 `设 ... 则 ... 证以 ...` 是否太长？`jingshuo` 的 `【标】` 行是否应隐藏双语英文后缀以进一步减噪？
3. **红线确认**：`〔愿〕` 壁界（例 5 `constitutional_brake.wenc`）在三种体裁下均不得省略，且永不以机判替代人的规范取舍。
