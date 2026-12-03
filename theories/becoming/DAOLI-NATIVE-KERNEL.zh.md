# 道理原生「字 × 数学」完整形式脊梁总览（Complete `12/12` Native Glyph × Math Spine）

[English README](../../README.md) · [Canonical Map](CANONICAL-MAP.md) · [Formal Kernel](KERNEL.md) · [全图无环释字总谱](DAOLI-GLYPH-ATLAS.zh.md) · [L2 无损规范](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [《道理经》三层对照](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)

> **Scope / 自动生成声明**：本页由 [`tools/research/daoli_glyph_dag.py`](../../tools/research/daoli_glyph_dag.py) 从 [`results/data/daoli-glyph-dag.json`](results/data/daoli-glyph-dag.json)（`schema_version: 2.4.0`）自动生成，并通过 **Check 17–19** 实时锁定 `12/12` Rosetta 槽位（`K1–K12` + `F1` + `F2`）、源码与 `#print axioms` 一致性（请勿手改）。

## 一、融洽而不封：统一符号平面与三层架构定位

> **形式边界说明**：`«码易律不异»` 证明沿任意互逆双射拉回 `(R, P, G)` 时四项指定构造（`闭`、`及`、`核[守步]`、`同`）严格不变（为字与数学符号的转码对等提供形式化支点，而非自然语言使用习惯的经验断言）；`«四盾判真伪»` 是四条各自具备显式前提的限制性定理的合取封装（空前提坍塌、对角不可穷尽、有限窗无法充要分类、参量独立定律不蕴涵反参量目标），并非统一的“真理性充分判据”；现实系统是否满足前提仍须由 Rule 2 经验识别与实证测试裁定。

1. **第一层 · 完整 `12/12` 原生「字 × 数学」脊梁**：[`DaoliNativeKernel.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean)（**`41`** 条严格 **`0` 公理** `Init`-only 声明）+ [`DaoliNativePeriphery.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean)（**`10`** 条操作空间声明）+ [`DaoliNativeSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean)（**`10`** 条构造综合支柱声明）= **`61`** 条定理，全覆盖 **`K1–K12` + `F1` + `F2`**（`14/14`），并由 [`check_daoli_native.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/check_daoli_native.py) 执行静态禁词预检（`initialize`/`#eval`/`run_cmd`/`sorry`/`axiom`）与**分离编译输入**两进程核验（先以 `-DwarningAsError=true` 独立编译 `.olean`，再由另一 Lean 进程通过标准前端导入该 `.olean` 审计，避免共享 `FileMap`/输入缓冲：`58/58` 汉字原语 `abbrev` 精确集合闭锁与 `rfl` 全钉死 + `17` 条核心/防火墙/反排与旗舰合一裸类型钉死 + `61/61` 镜像 `rfl` 与 `Expr`/`levelParams` 全检 + `Lean.collectAxioms` 内核公理审计 + 候选模块独立传递导入闭集全审），锁定于 SHA-256 收据 [`daoli-native-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json)。表达式记号全部采用裸汉字配 **`52`** 个 `@[app_unexpander]`；所有标识符 **`0 OOV`** 落于 `307` 闭集（`Δ|ROOTS|=0, Δ|GLYPHS|=0`），词法层与内核常量表双锁硬禁 Stratum-3 定向字（`生 / 计 / 愿`）。
2. **第二层 · 零拷贝后端引擎**：现有 `Becoming.*`、`OperationalSpace.*`、`ConstructiveSynthesis.*` 等文件零改动，由 `abbrev` 定义等价（`6` 项 `rfl` 实编自检）无缝衔接，零破坏既有论文收据与 Mathlib 生态。
3. **第三层 · `公` 公共底座双轨镜像**：全部 **`61`** 条原生定理均在 `Daoli.EN.Core` / `Daoli.EN.Periphery` / `Daoli.EN.Synthesis` 具备 `1:1` 机器核验的 ASCII/English 镜像，兼顾去范式化构思与国际可检互通。

## 二、原生跨层证明、合取封装与精确前提范围（全部 `0` 公理 `Init`-only）

| 原生定理 | ASCII 镜像 | 类型 | 公理 | 精确证明内容与前提边界 |
| :--- | :--- | :---: | :---: | :--- |
| **`«闭不推»` → `«四盲合一»`** | `closed_not_entails` → `four_blindnesses_unified` | `native_join` | `0` | 由同一条 1 行定理 `«闭不推»` 分别实例化：**商盲**（`«同盲不可两全»`）、**读盲**（摘要判官盲）、**Firewall 1 充要否定**（给定 `闭[«窗同» T] M` 与不可分好/坏轨对，排除充要分类，仍允许保守未拒）、**Firewall 2**（给定 `独[«律»]`、成立见证与同动力学反参量，否定蕴涵） |
| **`«码易律不异»`** | `symbol_relabeling_preserves_invariants` | `native_proof` | `0` | 沿互逆双射 `互逆[f, g]` 对 `(R, P, G)` 作拉回时，四项指定构造（`闭` / `及` / `核[守步]` / `同`）严格等价 |
| **`«无实皆可推»`** | `vacuous_premise_entails_anything` | `native_proof` | `0` | 纯逻辑空前提坍塌（空谓词蕴涵任意谓词）与见证阻爆（存在逻辑见证则不蕴涵 `False`）；经验前提识别属 Rule 2 |
| **`«通而不封»`** | `coherent_yet_unsealed` | `native_join` | `0` | 三条独立已证定理之合取封装（`«自指无全言»` ∧ `«宽界必分盲»` ∧ `«裕足开界无封»`），不另行宣称跨系统统一融洽定理 |
| **`«四盾判真伪»`** | `four_gates_against_fake_symbol_systems` | `native_join` | `0` | 四条独立限制性定理之合取封装（`«无实皆可推»` ∧ `«自指无全言»` ∧ `«窗验不证全»` 充要否定 ∧ `«独不推义»`），非充分真理判据 |
| **`«闭核合一»`** | `closed_gfp_dissipative_unification` | `native_join` | `0` | 在 `耗 ≤ 补` 下，从单步闭性 `闭` 并行导出传递保持（`«闭之及»`）与最大不动点（`«核为至大守»`），再由核导出全有限迹守界（含空子水平与守卫死锁） |
| **`«验独并锁»`** | `dual_firewall_joint_lock` | `native_join` | `0` | 在 Firewall 1 前提（窗闭 + 不可分好/坏轨对）与 Firewall 2 前提（`独[«律»]` + 成立见证 + 同动力学反参量）下，并列给出有限窗充要分类否定（仍允许保守未拒）与定律不蕴涵目标 |

## 三、零公理原生内核全表（[`DaoliNativeKernel.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean) · `41/41` `0`-axiom）

> **编辑摘要说明**：下述三表中末列均为便于阅读的压缩编辑摘要，不替代权威类型；完整机器核验类型以所链 `.lean` 源码与 [`check_daoli_native.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/check_daoli_native.py) 实编收据 [`daoli-native-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json) 为准。

| # | 原生定理名（`Daoli.Native`） | `1:1` ASCII 镜像（`Daoli.EN.Core`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |
| :---: | :--- | :--- | :---: | :---: | :--- |
| 1 | `«闭之及»` | `closed_along_reach` | `native_proof` | `K3` | `闭[R] P → P x → 及[R] x y → P y` |
| 2 | `«闭即所闭»` | `closed_along_closure` | `backend_bridge` | `K3` | `闭[R] P → P x → 所闭[R] x y → P y` |
| 3 | `«核即自守»` | `gfp_is_fixed` | `backend_bridge` | `K3` | `保序[F] → ∀ x, 核[F] x ↔ F (核[F]) x` |
| 4 | `«核为至大守»` | `gfp_greatest_guard` | `native_proof` | `K3` | `(∀ x, K x → G x) → 闭[R] K → ∀ x, K x → 核[守步[R, G]] x` |
| 5 | `«核即全步守»` | `gfp_iff_all_traces_guard` | `backend_bridge` | `K3` | `核[守步[P, G]] s ↔ ∀ t, (∃ as, Trace P s as t) → G t` |
| 6 | `«闭不推»` | `closed_not_entails` | `native_proof` | `K1` | `闭[R] C → 同[R] u₁ u₂ → C u₁ → ¬P u₂ → ¬(∀ u, C u → P u)` |
| 7 | `«同盲不可两全»` | `quotient_blindness_no_exact_cert` | `native_proof` | `K1` | `同[R] u₁ u₂ → P u₁ → ¬P u₂ → 闭[R] C → ¬(∀ u, C u ↔ P u)` |
| 8 | `«同盲三判»` | `quotient_blindness_trilemma` | `backend_bridge` | `K1` | `同[R] u₁ u₂ → P u₁ → ¬P u₂ → 闭[R] C → (健全→¬C u₁) ∧ (完备→C u₂) ∧ ¬(完备∧健全)` |
| 9 | `«闭证即标闭»` | `closed_cert_iff_target_closed` | `backend_bridge` | `K1` | `(∃ C, 闭[R] C ∧ ∀ u, C u ↔ P u) ↔ 闭[R] P` |
| 10 | `«拟确即分同»` | `exact_summary_iff_fibers` | `backend_bridge` | `K1` | `拟确[L, q] ↔ ∀ s t, q s = q t → 界同[L] s t` |
| 11 | `«宽界必分盲»` | `widening_refines_separates` | `backend_bridge` | `K1` | `细[R', R] → 同[R] u₁ u₂ → P u₁ → ¬P u₂ → (∃ C, 闭[R'] C ∧ C ↔ P) → ¬同[R'] u₁ u₂ ∧ ...` |
| 12 | `«错局无全序»` | `crossed_contexts_refute_total_order` | `backend_bridge` | `K4` | `全序[LE] → L c a → ¬L c b → L d b → ¬L d a → ¬(∀ x y, LE x y → ∀ k, L k x → L k y)` |
| 13 | `«限秩必同»` | `bounded_rank_stabilizes` | `backend_bridge` | `K4` | `C : BoundedRankChain N → ∃ k ≤ N - rank 0, rank k = rank (k + 1)` |
| 14 | `«移遗不言»` | `diagonal_gap_unsaid` | `backend_bridge` | `K5` | `全移[E, f] → ¬言[E, ψ] (遗[f, ψ])` |
| 15 | `«自指无全言»` | `claims_incomplete` | `backend_bridge` | `K5` | `¬∀ g : A → Prop, 言[Iff, ψ] g` |
| 16 | `«限态不尽异»` | `finite_stock_unheld` | `backend_bridge` | `K5` | `(∀ m < n, ¬∀ x, E (d m x) (d n x)) → ¬∀ n, ∃ i < L, ∀ x, E (r i x) (d n x)` |
| 17 | `«步储补耗衡»` | `nat_stretch_balance` | `backend_bridge` | `K2` | `储[D](x (S + n)) + ∑补[D] ≤ 储[D](x S) + ∑耗[D]` |
| 18 | `«偶环中和守核»` | `cyclic_pair_neutral_gfp` | `backend_bridge` | `K2` | `(耗₁ + 耗₂ ≤ 补₁ + 补₂) → 闭(储₁+储₂≤R) ∧ 核(储₁+储₂≤R) ∧ 全迹守界` |
| 19 | `«闭核合一»` | `closed_gfp_dissipative_unification` | `native_join` | `K2` | `(耗[D] ≤ 补[D]) → 闭[步] 守 ∧ (守→及→守) ∧ (守→核[守步]) ∧ (守→Trace→守)（含空子水平/守卫死锁）` |
| 20 | `«窗验不证全»` | `finite_prefix_monitor_cannot_certify_eternal` | `native_join` | `F1` | `闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬P tr₂ → ((∀ tr, P tr → M tr) → M tr₂ 未拒) ∧ ¬(∀ tr, M tr ↔ P tr)` |
| 21 | `«窗验无常证»` | `finite_prefix_no_green_light_witness` | `backend_bridge` | `F1` | `∃ trGood trBad, 窗同[T] trGood trBad ∧ premise trGood ∧ ¬tail trBad ∧ ∀ sound m, refutes = false` |
| 22 | `«独不推义»` | `paramIndep_cannot_entail_target` | `native_join` | `F2` | `独[«律»] → «律» d v → ¬«义» d v₀（同动力学 d）→ ¬(∀ d' v', «律» d' v' → «义» d' v')` |
| 23 | `«四盲合一»` | `four_blindnesses_unified` | `native_join` | `K1` | `同盲不可两全 ∧ 读盲 ∧ 窗验不证全(F1) ∧ 独不推义(F2) — 四者同源于一行母律 闭不推` |
| 24 | `«验独并锁»` | `dual_firewall_joint_lock` | `native_join` | `F2` | `(闭[«窗同» T] M ∧ 窗同分岔) ∧ (独[«律»] ∧ 成立见证 ∧ 同动反参量) → ¬(∀ tr, M tr ↔ P tr) ∧ ¬(∀ d' v', «律» d' v' → «义» d' v')` |
| 25 | `«察转早于三限»` | `reflective_competing_clocks_iff` | `backend_bridge` | `K7` | `(∃ π, 解锁[C] π) ↔ 几[C]` |
| 26 | `«撤接保返»` | `revocable_handoff_preserves_open_future` | `backend_bridge` | `K7` | `返[P, T] s₀ → 可撤 P Q π s₀ c₀ → 返[Q, 升标 π T] c₀` |
| 27 | `«返大于守»` | `open_future_strictly_stronger_than_safety` | `backend_bridge` | `K7` | `构造性安全陷阱反例：.hub 在 Kernel 内且各目标初可达，但 ¬返[irreversibleBranchProcess, branchTargets] .hub` |
| 28 | `«复耗必外补»` | `fed_from_beyond` | `backend_bridge` | `K2` | `Balances ∧ Dissipative ∧ Around ∧ 复取 → ¬∀ t ≥ N, ¬外补[L, ds](t)` |
| 29 | `«并溃序守»` | `concurrent_serial_dichotomy` | `backend_bridge` | `K2` | `具体见证（ConcurrentSerialWitness）：单请各自守核 ∧ 并发陈旧快照 4→3→1→0 破核 ∧ 序读重验恒守核` |
| 30 | `«中界在粗细间»` | `boundary_sweet_spot_sandwich` | `backend_bridge` | `K3` | `粗盲败 ∧ 细维超限败 ∧ 中可行 → classCount O_coarse < classCount O* < classCount O_fine` |
| 31 | `«常律二限步»` | `pace_law` | `backend_bridge` | `K5` | `x ≠ y → (StretchFixes O N L ↔ 2N - 1 ≤ L)` |
| 32 | `«私探破伪»` | `private_challenge_catches_facade_before_collapse` | `backend_bridge` | `K9` | `响应有辨 ∧ 伪盲于探 → (∃ c, 探破伪且保底) ∧ (∀ c, 诚恒过且守核)` |
| 33 | `«借复守核»` | `catalytic_block_gfp_viability` | `backend_bridge` | `K11` | `段内有界借 B ∧ 段末还清 → 闭[步] 借复 ∧ 核[守步] x₀ ∧ 全迹守卫` |
| 34 | `«二步逾一步»` | `catalytic_stride_two_strict_separation` | `backend_bridge` | `K11` | `catBuf B (0<B) 具体见证：排除任意储量亚水平集闭集、任意含初态 (R, false) 之保卫储量闭集与指定单步松弛模拟证书 ∧ 二步催化块认证永续核与振荡活轨` |
| 35 | `«谬证无全合»` | `contradicts_noGlobal` | `backend_bridge` | `K12` | `S.Contradicts ws → «无全合» S.support` |
| 36 | `«及尽即自证»` | `lobAt_iff` | `backend_bridge` | `K12` | `(∀ P, 自证[R, P] x) ↔ (∀ y z, R x y → R y z → R x z) ∧ 尽[R] x` |
| 37 | `«裕足开界无封»` | `open_ontology_universal_non_sealing` | `backend_bridge` | `K12` | `存活本体阶段 ∧ 一步余裕 → ∃ 合法交接, 不封[ext] ∧ 双向保核且锚定` |
| 38 | `«码易律不异»` | `symbol_relabeling_preserves_invariants` | `native_proof` | `K1` | `互逆[f, g] 下沿 (R, P, G) 拉回保持四项构造：(闭↔闭') ∧ (及↔及') ∧ (核↔核') ∧ (同↔同')` |
| 39 | `«无实皆可推»` | `vacuous_premise_entails_anything` | `native_proof` | `F1` | `纯逻辑空前提坍塌 ((∀ x, ¬H x) → ∀ P x, H x → P x) ∧ 逻辑见证阻爆 ((∃ x₀, H x₀) → ¬∀ x, H x → False)` |
| 40 | `«通而不封»` | `coherent_yet_unsealed` | `native_join` | `K12` | `三条独立定理合取封装：自指无全言 ∧ 宽界必分盲 ∧ 裕足开界无封` |
| 41 | `«四盾判真伪»` | `four_gates_against_fake_symbol_systems` | `native_join` | `F1` | `四条独立边界定理合取封装：无实皆可推 ∧ 自指无全言 ∧ 窗验充要否定 ∧ 独不推义` |

## 四、操作空间原生外核全表（[`DaoliNativePeriphery.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean) · `10/10` 标准三公理）

| # | 原生定理名（`Daoli.NativePeriphery`） | `1:1` ASCII 镜像（`Daoli.EN.Periphery`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |
| :---: | :--- | :--- | :---: | :---: | :--- |
| 1 | `«正渠不增距»` | `baseDist_dpi` | `backend_bridge` | `K6` | `距[B₂](渠[Φ](ρ), 渠[Φ](σ)) ≤ 距[B₁](ρ.val, σ.val)` |
| 2 | `«不对易混态不可传»` | `no_faithful_qubit_pair_broadcasting` | `backend_bridge` | `K6` | `∀ Φ_Kraus, ¬同时忠实广播 (2/3|0⟩⟨0|+1/3|+⟩⟨+|) 与 (1/3|0⟩⟨0|+2/3|+⟩⟨+|) 两混合态` |
| 3 | `«对易即相通»` | `comm_eq_zero_iff` | `backend_bridge` | `K6` | `易[A, B] ↔ A * B = B * A` |
| 4 | `«非易实证»` | `pauli_xz_noncommuting` | `backend_bridge` | `K6` | `¬易[pauliX, pauliZ]` |
| 5 | `«无差确可挽»` | `kl_zero_exact_reversibility` | `backend_bridge` | `K6` | `ΔKL(p, q; K) = 0 → p = 挽[q, K](K p)` |
| 6 | `«险差即熵»` | `dv_gap_eq_kl` | `backend_bridge` | `K6` | `险[S, π, ℓ](θ) - 势[S, π, ℓ](θ, q) = (1 / θ) * 熵[S](q, 倾[S, π, ℓ, θ])` |
| 7 | `«自由能即相对熵»` | `free_energy_eq_divergence` | `backend_bridge` | `K6` | `潜[s](q, p) = 熵[s](q, p)` |
| 8 | `«趋拐缓升»` | `stationary_variance_tendsto` | `backend_bridge` | `K10` | `0 < s → Tendsto (fun a => 缓[a, s]) (nhdsWithin 1 (< 1)) atTop` |
| 9 | `«小耦环守核»` | `quadratic_small_gain_certifies_kernel` | `backend_bridge` | `K2` | `γ₁ * γ₂ ≤ 1 → 耦储[C₁, C₂, γ₁, γ₂](x) ≤ R → 维[交耦[C₁, C₂], guard] x` |
| 10 | `«逾耦环必逸»` | `small_gain_gt_one_escapes` | `backend_bridge` | `K2` | `1 < γ₁ * γ₂ → x₀ ≠ 0 → (∃ k, 超界 R) ∧ ¬维[交耦[gainComp γ₁, gainComp γ₂], 储≤R] x₀` |

## 五、构造性综合原生支柱全表（[`DaoliNativeSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean) · `10/10` 标准三公理）

| # | 原生定理名（`Daoli.NativeSynthesis`） | `1:1` ASCII 镜像（`Daoli.EN.Synthesis`） | 类型 | 槽位 | `字 × 数学` 编辑摘要（以 Lean 源码为准） |
| :---: | :--- | :--- | :---: | :---: | :--- |
| 1 | `«守信即有策»` | `winningBelief_iff_exists_safe_obs_policy` | `backend_bridge` | `K3` | `B₀ ∈ 信核[G] ↔ ∃ π, 守策[G, B₀] π` |
| 2 | `«余足探乃守»` | `probe_resolution_reserve_iff` | `backend_bridge` | `K3` | `probeInitBelief res ∈ 信核[probeGame floor probeDraw] ↔ floor + probeDraw ≤ res` |
| 3 | `«自复即共衡»` | `mem_selfGenSet_iff_ppe` | `backend_bridge` | `K8` | `v₀ ∈ 自复[G, 1] ↔ ∃ σ V, V [] = v₀ ∧ 共衡[G](σ, V)` |
| 4 | `«单偏止多偏»` | `one_shot_deviation_principle` | `backend_bridge` | `K8` | `共衡[G](σ, V) ∧ 仅 i 偏离 → v' i ≤ (V h).1 i` |
| 5 | `«折足自协»` | `coop_in_selfGenSet_iff_ge_crit` | `backend_bridge` | `K8` | `gc2CoopVec P ∈ 自复[gc2Game P, 1] ↔ 折限(P.g, P.γ) ≤ P.δ` |
| 6 | `«正鞅随限误»` | `anytime_ville_inequality` | `backend_bridge` | `K9` | `0<α ∧ 非负上鞅 M ∧ M [] ≤ 1 → ∀ T, 阶率[K, T](穿障[M, 1/α], []) ≤ α` |
| 7 | `«止时不低于熵率»` | `wald_chernoff_lower_bound` | `backend_bridge` | `K9` | `ActionAbsCont ∧ alarmProb P₀ ≤ αBar ∧ 1-alarmProb P₁ ≤ βBar ∧ αBar+βBar≤1 ∧ 0<极熵 → 误熵(1-βBar, αBar)/极熵(P₁, P₀) ≤ 止时[P₁, test, T]（截断至 T）` |
| 8 | `«势障限穿率»` | `crossing_le_exp_of_dvObjective` | `backend_bridge` | `K10` | `0<β ∧ 满支 ∧ 每步 DV_β ≤ 0 → ∀ T, 阶率[K, T](穿障[V, U], []) ≤ exp(-β * (U - V []))` |
| 9 | `«协步界守核»` | `moving_target_sgd_certifies_kernel` | `backend_bridge` | `K10` | `星协强制 ∧ 步缩(μ,L,η)*R + η*b + δ ≤ R → ∀ s ∈ 球, 追核[...] s` |
| 10 | `«逾步必逸»` | `sgd_overshoot_diverges_wall` | `backend_bridge` | `K10` | `一维二次实例（quad1DGrad，0<L ∧ 2/L<η ∧ w₀≠w*）→ 几何发散且 ∀ R, ∃ t, R < ‖w_t - w*‖` |

## 六、Lean 4 词法、闭集与全脊梁硬规则（Check 17–19 机器守卫）

1. **裸字记号 + 书名号标识**：Lean `v4.30.0-rc2` 词法器允许 `scoped notation` 中直接使用裸汉字（如 `闭[R] P`、`同[R] u₁ u₂`、`独[«律»]`、`信核[G]`、`自复[G, 1]`），仅要求汉字声明标识符加 `«...»`；配合 `@[app_unexpander]` 后，InfoView 证明目标与 `#check` 均直接呈现裸字数学表达式。
2. **Firewall 2 词法硬锁（Check 17）**：扫描三文件全部原生 `abbrev` 与 `theorem` 声明，凡含 Stratum-3 定向字（`生 / 计 / 愿`）即刻报错，永久阻断同形跨层污染。
3. **`0 OOV` 闭集与反展开守卫（Check 18）**：所有原生原语与定理名 100% 落于既有 `307` 闭集（`Δ|ROOTS|=0, Δ|GLYPHS|=0`），并锁死全部 `@[app_unexpander]` 完整性。
4. **`12/12` Rosetta 槽位完备守卫（Check 19）**：强制要求原生脊梁全覆盖 `K1–K12` + `F1` + `F2`（`14/14`），缺任一槽位即失败。
