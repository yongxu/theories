# 《文》M0 三层论述原理验证报告（Proof of Life）

> 本报告由 `python3 -B -O wen/classical/discourse/experiment_m0.py --write-report` 确定性生成；所有条目均真实走完 `codec.encode -> codec.decode -> elaborate -> eval_formula`，不含硬编码答案查找表或 `; @bridge` 旁路元数据。

- **机器门禁结果**：`6/6` 通过（`all_ok=True`）
- **人工可读性终裁**：`PENDING_REN_BLIND_TRIAL`（机器门禁不可替代 Ren 亲读判断）
- **二进制前缀码 Kraft 和**：`1/1`（`is_prefix_free=True`）
- **两套中文词表字符重叠数**：`0`

## 一、四句核心目标句与换字不变性

| 流名 | `DEFAULT_ZH_LEXICON` | `ALT_SWAPPED_LEXICON` | 二进制比特串 | 比特长 | `digest_sha256[:12]` |
|---|---|---|---|---:|---|
| `forall_exists` | 各境皆有策可全。 | 凡局俱存谋获护． | `0010010010101000` | 16 | `c6b5c0bd2646` |
| `exists_forall` | 有一策可全诸境。 | 存单谋获护群局． | `0100100100101000` | 16 | `702d4993ad45` |
| `obs_split_li` | 同见而异害。 | 齐观复殊伤． | `0110000` | 7 | `37cf84e6aa2a` |
| `stance_hold` | 愿缓其行。 | 欲暂斯动． | `11000000` | 8 | `e7ff2552d17f` |

代表性 `ALT_SWAPPED_LEXICON` 槽位替换（全表字符零重叠，共覆盖所有标点、量词、壁标、论域与阶数词）：

| 槽位 | 默认词 | 替换词 | 槽位 | 默认词 | 替换词 |
|---|---|---|---|---|---|
| `scalar.forall_lead` | 各 | 凡 | `scalar.forall_scope` | 皆 | 俱 |
| `scalar.forall_obj` | 诸 | 群 | `scalar.exists_lead` | 有 | 存 |
| `scalar.safe_pred` | 可全 | 获护 | `scalar.evidential_finite` | 尝 | 曾 |
| `scalar.obs_same` | 同见 | 齐观 | `scalar.harm_diff` | 异害 | 殊伤 |
| `scalar.all_safe` | 皆安 | 悉泰 | `scalar.bridge_no_split` | 无分异 | 莫别歧 |
| `scalar.necessity_marker` | 必 | 定 | `scalar.stance_marker` | 愿 | 欲 |
| `scalar.level_marker` | 阶 | 级 | `sort.SIT` | 境 | 局 |
| `sort.ACT` | 策 | 谋 | `stance_action.HOLD` | 缓 | 暂 |
| `stance_action.ACT` | 速 | 急 | `domain.TRIAL` | 试域 | 验囿 |

## 二、量词不坍缩与 `Continuation.lean` 焦点等价类

| 流名 | 句式 | `M_SPLIT` | `M_UNIFORM` | `M_SEP` | `digest_sha256[:12]` |
|---|---|---|---|---|---|
| `forall_exists` | 各境皆有策可全。 | `True` | `True` | `True` | `c6b5c0bd2646` |
| `exists_forall` | 有一策可全诸境。 | `False` | `True` | `False` | `702d4993ad45` |

| 模型 | 粗观测等价类 (`default_coarse_classes`) | 探测后等价类 (`default_probed_classes`) | 类数变化 |
|---|---|---|---|
| `M_SPLIT` | `(s0, s1)` | `(s0), (s1)` | 1 → 2 |
| `M_UNIFORM` | `(s0, s1)` | `(s0, s1)` | 1 → 1 |
| `M_SEP` | `(s0), (s1)` | `(s0), (s1)` | 2 → 2 |

## 三、15 条样例流三编解码器不变性全表

> 说明：`exist_trial_omitted` 在 `LibraryContext({"TRIAL": (1,)})` 下求值，其余 14 条均在空上下文下求值。

| 流名 | `DEFAULT_ZH_LEXICON` | `ALT_SWAPPED_LEXICON` | 二进制比特串 | 比特长 | `digest[:12]` | 壁标 | `M_SPLIT/UNIFORM/SEP` | 一致 |
|---|---|---|---|---:|---|---|---|---|
| `forall_exists` | 各境皆有策可全。 | 凡局俱存谋获护． | `0010010010101000` | 16 | `c6b5c0bd2646` | `S1_LI` | `True/True/True` | PASS |
| `exists_forall` | 有一策可全诸境。 | 存单谋获护群局． | `0100100100101000` | 16 | `702d4993ad45` | `S1_LI` | `False/True/False` | PASS |
| `obs_split_li` | 同见而异害。 | 齐观复殊伤． | `0110000` | 7 | `37cf84e6aa2a` | `S1_LI` | `True/False/False` | PASS |
| `obs_split_yan` | 尝同见而异害。 | 曾齐观复殊伤． | `10000110000` | 11 | `2ece463b5995` | `S2_YAN` | `True/False/False` | PASS |
| `obs_all_safe_li` | 同见而皆安。 | 齐观复悉泰． | `0111000` | 7 | `31149af8df2f` | `S1_LI` | `False/False/False` | PASS |
| `obs_all_safe_yan` | 尝同见而皆安。 | 曾齐观复悉泰． | `10000111000` | 11 | `a12fd80aba6c` | `S2_YAN` | `False/False/False` | PASS |
| `obs_all_safe_bridged` | 尝同见而皆安，且无分异，故必恒安。 | 曾齐观复悉泰；兼莫别歧；是定常泰． | `1000011110011010000` | 19 | `35f983d4c18c` | `S1_LI` | `False/False/False` | PASS |
| `universal_safe_li` | 必恒安。 | 定常泰． | `1010000` | 7 | `851a886a3c88` | `S1_LI` | `False/False/False` | PASS |
| `stance_hold` | 愿缓其行。 | 欲暂斯动． | `11000000` | 8 | `e7ff2552d17f` | `S3_YUAN` | `None/None/None` | PASS |
| `stance_act` | 愿速其行。 | 欲急斯动． | `11001000` | 8 | `635c93dffb82` | `S3_YUAN` | `None/None/None` | PASS |
| `guarded_stance_hold` | 未辨其异，愿缓其行。 | 尚疑端倪；欲暂斯动． | `101111000000` | 12 | `1ac79d99a21d` | `S3_YUAN` | `None/None/None` | PASS |
| `guarded_stance_act` | 未辨其异，愿速其行。 | 尚疑端倪；欲急斯动． | `101111001000` | 12 | `b991a1096e74` | `S3_YUAN` | `None/None/None` | PASS |
| `exist_trial_omitted` | 有甲属试域使真。 | 存乙隶验囿令确． | `11110010101010100010100100100100101000001010011000000` | 53 | `ddeead1935ca` | `S1_LI` | `True/True/True` | PASS |
| `exist_trial_l1` | 一阶之有甲属试域使真。 | 壹级厥存乙隶验囿令确． | `11110010101010100010100100100100101000001010011001011000` | 56 | `ddeead1935ca` | `S1_LI` | `True/True/True` | PASS |
| `exist_trial_l2` | 二阶之有甲属试域使真。 | 贰级厥存乙隶验囿令确． | `1111001010101010001010010010010010100000101001100100101000` | 58 | `3afed08fb8fe` | `S1_LI` | `True/True/True` | PASS |

## 四、真理解与操作字变异检验（零旁路）

- `discourse/` 与两套词表均不含 `; @bridge` 旁路：`True`

| 对比项 | 原句 | 变异句 | 表层换字实测 | `digest[:12]` 变化 | `M_SPLIT` 真值 | 结果 |
|---|---|---|---|---|---|---|
| `stance_hold_vs_act` | 愿缓其行。 | 愿速其行。 | PASS | `e7ff2552d17f` → `635c93dffb82` | `None` → `None` | PASS |
| `guarded_stance_hold_vs_act` | 未辨其异，愿缓其行。 | 未辨其异，愿速其行。 | PASS | `1ac79d99a21d` → `b991a1096e74` | `None` → `None` | PASS |
| `quantifier_order` | 各境皆有策可全。 | 有一策可全诸境。 | 未适用 | `c6b5c0bd2646` → `702d4993ad45` | `True` → `False` | PASS |
| `obs_harm_split_vs_all_safe` | 同见而异害。 | 同见而皆安。 | PASS | `37cf84e6aa2a` → `31149af8df2f` | `True` → `False` | PASS |
| `universe_level_1_vs_2` | 一阶之有甲属试域使真。 | 二阶之有甲属试域使真。 | PASS | `ddeead1935ca` → `3afed08fb8fe` | `True` → `True` | PASS |

## 五、诚实省略检验（`有甲属试域使真。`）

| 用例 | 句式 | `TRIAL` 上下文 | 结果 | `digest[:12]` | 检验 |
|---|---|---|---|---|---|
| `omitted_empty_ctx` | 有甲属试域使真。 | `()` | `UnresolvedOmissionError(AMBIGUOUS_UNIVERSE_LEVEL, candidates=())` | — | PASS |
| `omitted_ambiguous_ctx` | 有甲属试域使真。 | `(1, 2)` | `UnresolvedOmissionError(AMBIGUOUS_UNIVERSE_LEVEL, candidates=(1, 2))` | — | PASS |
| `omitted_unique_l1_ctx` | 有甲属试域使真。 | `(1,)` | `ExistsInDomain(TRIAL, L1)` | `ddeead1935ca` | PASS |
| `omitted_unique_l2_ctx` | 有甲属试域使真。 | `(2,)` | `ExistsInDomain(TRIAL, L2)` | `3afed08fb8fe` | PASS |
| `explicit_l1_empty_ctx` | 一阶之有甲属试域使真。 | `()` | `ExistsInDomain(TRIAL, L1)` | `ddeead1935ca` | PASS |
| `explicit_l2_ambiguous_ctx` | 二阶之有甲属试域使真。 | `(1, 2)` | `ExistsInDomain(TRIAL, L2)` | `3afed08fb8fe` | PASS |

## 六、四壁不漏检验（W1 / W2 与 `S3_YUAN`）

| 用例 | 句式 | 预期 | 实际结果 | 检验 |
|---|---|---|---|---|
| `w1_finite_all_safe_to_universal` | 尝同见而皆安，故必恒安。 | `W1_YAN_NOT_ENTAILS_LI` | `BLOCKED:W1_YAN_NOT_ENTAILS_LI (S2_YAN->S1_LI)` | PASS |
| `w1_finite_split_promote_li` | 尝同见而异害，故实为理。 | `W1_YAN_NOT_ENTAILS_LI` | `BLOCKED:W1_YAN_NOT_ENTAILS_LI (S2_YAN->S1_LI)` | PASS |
| `w1_bridged_all_safe_to_universal` | 尝同见而皆安，且无分异，故必恒安。 | `ALLOW` | `ALLOWED:S1_LI evidence=DEDUCTIVE,OBSERVATION` | PASS |
| `w2_li_entailed_ought` | 必恒安，故当缓其行。 | `W2_DU_NOT_ENTAILS_YUAN` | `BLOCKED:W2_DU_NOT_ENTAILS_YUAN (S1_LI->S3_YUAN)` | PASS |
| `w2_yan_entailed_ought` | 尝同见而异害，故当速其行。 | `W2_DU_NOT_ENTAILS_YUAN` | `BLOCKED:W2_DU_NOT_ENTAILS_YUAN (S2_YAN->S3_YUAN)` | PASS |
| `w2_yuan_promote_li` | 愿缓其行，故实为理。 | `W2_YUAN_CANNOT_BE_LI` | `BLOCKED:W2_YUAN_CANNOT_BE_LI (S3_YUAN->S1_LI)` | PASS |
| `w2_guarded_yuan_to_universal` | 未辨其异，愿缓其行，故必恒安。 | `W2_YUAN_CANNOT_BE_LI` | `BLOCKED:W2_YUAN_CANNOT_BE_LI (S3_YUAN->S1_LI)` | PASS |

`S3_YUAN` 愿景/立场句在纯动力学模型（`preference_pred=None`）下的求值：

| 流名 | 句式 | `M_SPLIT` | `M_UNIFORM` | `M_SEP` | 壁标 | 检验 |
|---|---|---|---|---|---|---|
| `stance_hold` | 愿缓其行。 | `None` | `None` | `None` | `S3_YUAN` | PASS |
| `stance_act` | 愿速其行。 | `None` | `None` | `None` | `S3_YUAN` | PASS |
| `guarded_stance_hold` | 未辨其异，愿缓其行。 | `None` | `None` | `None` | `S3_YUAN` | PASS |
| `guarded_stance_act` | 未辨其异，愿速其行。 | `None` | `None` | `None` | `S3_YUAN` | PASS |

## 七、编解码器一致性审计与诚实边界

| 编解码器 | 抽样流数 | `round_trip` | `deterministic` | `non_empty_unique` | `fail_closed_empty` | `fail_closed_garbage` | `slot_checks` | `wall_checks` | 总评 |
|---|---:|---|---|---|---|---|---|---|---|
| `wen-m0-classical-zh-default` | 15 | True | True | True | True | True | True | True | PASS |
| `wen-m0-classical-zh-alt-swapped` | 15 | True | True | True | True | True | True | True | PASS |
| `binary-prefix` | 15 | True | True | True | True | True | True | True | PASS |

### M0 已经证明了什么

- 三层解耦（Layer 0 模型论语义 / Layer 1 符号无关话语演算 / Layer 2 可替换表层编解码器）在 15 条样例流与 3 套编码（默认文言、零重叠换字文言、Kraft-1 二进制前缀码）上保持完全同构。
- 量词次序（`∀s∃a` 与 `∃a∀s`）、观测分裂等价类（`Continuation.lean` 粗分 vs 探测细分）、操作字替换、省略阶数 fail-closed（`UnresolvedOmissionError`）、W1/W2 越壁拦截与 `S3_YUAN` 动力学不可定性均在零 `; @bridge` 旁路下端到端成立。

### M0 尚未证明什么（诚实欠账）

- **人类可读性终裁未定**：`check_codec_consistency` 只证明无损、确定与 fail-closed，绝不能代替 Ren 盲读文言句式是否自然、清晰、无歧义的判断。
- **Step-1 编译器旁路未替换**：`wen/classical/compiler.py` 与 `verdict_bridge.py` 目前仍保留 `; @bridge` 旁路；须待 Ren 审定 M0 后，才进入 M1 迁移。
- **语言片段与模型范围有限**：M0 仅覆盖 13 个 `OpCode` 与 3 个有限玩具模型，尚未对接完整自然语言文言、`.wenz` 全量语法或 Lean 全内核的端到端形式化精化证明。
