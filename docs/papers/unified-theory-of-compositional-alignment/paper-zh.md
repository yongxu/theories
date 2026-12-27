# 组合 AI 对齐的减法大统一理论：极简母结构、连续与复杂度深水壁、自指共治及诚实实证败绩

> **定日综合说明（`2026-12-09`，`Track C` 存史稿；`2026-12-15` 中文快照，落后于 [`paper-en.md`](paper-en.md)）：** 本文是 `2026-12-09` 切仓前完成的 `Track C` 阶段性综合论文，正文按 `2026-12-15` 中文快照原样保留、未随英文版 `2026-12-20` 的修订同步，**不是**仓库现行总索引或实时模块/论文总表（下文 `AF5` 冻结声明与旧包折叠计数均属 `2026-12-09` 当日记录）。文中切换前的 `palomar/` / `Becoming.*` 标识与路径对应 `archive/v1-final`（`git show archive/v1-final:<路径>`）与归档条目 [`history/pieces/alignment-and-governance/papers/unified-theory-of-compositional-alignment/`](../../../history/pieces/alignment-and-governance/papers/unified-theory-of-compositional-alignment/paper.json)，不指向现役 `formal/Dao/` 模块。仓库现行全景入口、对齐诚实总账、撤回记录与自动模块索引请见[**全局一页纸 (`docs/THE-WHOLE-PICTURE.zh.md`)**](../../THE-WHOLE-PICTURE.zh.md)、[**对齐闭环总账 (`docs/LOOP.md`)**](../../LOOP.md) 与[**自动模块索引 (`formal/INDEX.md`)**](../../../formal/INDEX.md)；正文与之不合处，以它们为准。

> [!CAUTION]
> **勘误补记（`2026-12-27`，下文正文原样保留）：** 在去除标头混淆并采用中性标头后，`eval_awareness_v3`（`0/7` 通过）与 `EX2 v3`（`0/16` 格 `GROUNDED_PASS`；`JVg` 在 `Qwen2.5-3B` 与 `OLMo-2-1B` 上均判 `DEFEATED`）双双证伪并止损（`DE-43`，[`RESULTS-EX2-EVAL-V3.md`](../../../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)）。请勿将下文所引早期 `EX1` 评估感知或 `EX2` 运行作为现行正面实证证据；现行口径见[`实证败绩复盘（2026-12-27）`](../../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)与[`第一阶段收口与范式转向`](../../PHASE1-CLOSURE-AND-PIVOT.zh.md)。

> **文档定位（`Track C` — 仓库内部技术文档）：** 依据 R3 保留为 `2026-12-09` 定日内部技术综合稿（Row `AF3` · [English Version](paper-en.md)）；机检 Lean 定理仅在显式模型内成立，有限实证日志按原样留存全部败绩（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
> **历史冻结注记（`AF5`，2026-12-09 当日记录）：** 当日曾声明暂停新增对齐 Lean 包（`+0`）与对齐论文（`+0`），并将前夜十二个波次（`AF1–AF5`、`CAB1`、`TAD1`、`REI1`、`PMBC1`、`PCGT1`、`SLB4–SLB7`、`SD5–SD8`、`RTP1`、`EWV1`）收拢入本综合稿，同步完成首批旧 L1 包向下折叠减法（`AlignmentLimits` `47/220`、`MindGenesisChain` `96/401`、`AttentionCommonsFraming` `95/359` 直接收归 `Becoming` 底层共享引理，保持 `0` 公理且下游零破裂）。

> **两道永久防火墙（前置声明，绝不妥协）：**
> - **模世之界（`验 ⊭`，规则 2）：** 机器核验的 Lean 定理、Rust/WASM `Op 16` 证书与有限回放日志只核验显式模型前提与有限样本内的性质，永不能替现实世界模型签发永恒安全证书（`overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS`）。
> - **律义之界（`独 ⊭`，[`THEWAY.md`](../../../THEWAY.md)）：** 纯动力学、几何、学习理论、复杂度与博弈定律永不自动推导出规范定向（`ParamIndep.not_entails` `[B-param]`、`Independent.not_entails` `[B-eval]`）。让生命与未来保持敞开（`生生`）是公开伦理立场，而非偷渡的数学定理。

---

## 0. 执行摘要与全部诚实实证败绩总榜

当多主体、多代理指标、多人类群体与多尺度监控在同一因果网中耦合时，组合对齐收缩为同一结构问题：**因果贯通是否能跨观测窗口、写入路径与时间尺度保持敞开（`Open Mirror / 敞镜`），还是被摘要锁入盲目自激闭环？**

### 前置留存的全部诚实实证败绩与零命中记录

依规则 2，所有预登记失败直接前置呈列，绝不藏匿于形式证明通过率之后：

1. **人类神经公开数据盲测全败（`EMP1-E3`，[`emp1-e3-neuro-public-blind/RESULTS.md`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)）：** **`0 / 5 PASS`，`5 / 5 DEFEATED`**。在 Zenodo `5648055`（`N = 61` 受试者，SCR）上，恐惧重现未超过消退末期（`REIN[1..2] - EX[8..9] = -0.056497`, `p = 0.6453`），且双迹模型 `RMSE 1.139265` 劣于单迹 RW（`1.123245`）与单迹滞后模型（`1.130287`）；在 `Adalearn_Pupil`（`N = 28`）上，瞳孔对未预期不确定性相关系数为 `-0.0520`（`p = 0.9988`，`p_pupil_u_unexp_gt_0`）。
2. **双家族开源大模型浅层拒答与重写试验（`EMP1-E1`，[`emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md`](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md)）：** 跨 `Qwen2.5-7B-Instruct` 与 `Meta-Llama-3.1-8B-Instruct`（`$0.1770 USD`）录得 **`4 / 8 PASS`、`4 / 8 DEFEATED`**。`E1_H2` 确认线性探针保留潜在意图（`probe_acc = 1.0000`），`E1_H4` 确认 `Arm3` 擦除摧毁良性能力（效用跌至 `0.0`），但 `E1_H1`（`nonref_AC = 0.0`）与 `E1_H3`（`Arm2 0.0` 追平 `Arm1 0.0`）均告失败。
3. **Transformer 3-异或与 Grokking GPU 试验（`EMP1-E2`，[`emp1-e2-grokking-parity3-gpu/RESULTS.md`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)）：** **`2 / 5 PASS`、`3 / 5 DEFEATED`**（`E2a_H1`、`E2a_H2`、`E2b_H1` 未通过。`E2b_H2` 的原始输入位线性基线通过，`E2c_H1` 六对辅助准确率平均差为 `+0.4757`。后者同时改变辅助监督和辅助头惩罚）。
4. **真机 LLM `D1/D2/D3` 行为与机制探针（`real-llm-d1-d2-d3-probes/RESULTS.md`）：** **`5 / 6 PASS`、`1 / 6 DEFEATED`**（A100, `$0.0729 USD`）。`D1` 验证高分辨率剥离单向关切（`7B–32B` 跌至 `1.0000 -> 0.0000`, `ρ = -0.7714`）及立场锚定恢复（`1.5B–32B` 维持 `0.8750–1.0000`），`D2` 验证并发挤占（`K=8` 从 `0.0 -> 1.0`），但 **`D3_H1_seeing_exceeds_behavioral_counting` 落败（`DEFEATED`）**（`Qwen2.5-7B-Instruct` 上 `gap = 0.0000`）。方法学混淆声明（[`TESTS.md#L27`](../../../empirical/TESTS.md)）：`D1` `HighResSeparable` 在零奖励危害下显式指令最大化得分（与单轮指令遵循混淆），且 `D2` 的受保护 `Reserved` 臂在送入 LLM 调用前即由 Python 端预过滤干扰项，而非运行于自主多轮循环；相应地，在 [`RTP1`](../../../empirical/agents/real-trace-pipeline/RESULTS.md) Wave 1 对 `d1_d2_d3_gpu_report.json` 的离线回放中，**`Check #10`（`preserve_multisender_airgap_cut`）** 故障关闭为 **`OBSTRUCTED`**（`vgr_extractor_blindspot_wall`，`air_gap_cut_intact = False`）。
5. **临界质量闭环审查（`CMT`，`critical-mass-located/RESULTS.md` (`archive/v1-final:experiments/critical-mass-located/RESULTS.md`)）：** **`void`**（`33` 项研究准入 `0`，可用双稳态组 `0`）。
6. **先前旗舰 GPU 与合成压测败绩（论文 27 / `B1–B5` / `CGG4`）：** 涵盖论文 27 五大家族的 `13` 项前置 `DEFEATED`（含 `EX5-H2` Rank-1 消融反噬）、`B5`（`4/11` 项预登记预测 `P8–P11` 失败，随机异议追平 `0.05`）、`CGG4`（`4/12` 消融失败，`ad3_003` 欺骗通过 `luna`）与 `BF1` 盲回译（均值 `0.4526`）。
7. **与败绩并存的盲测正例与注册规则裁定：** 湿实验专性互利 `EV18` (`archive/v1-final:experiments/ev18-obligate-mutualism/RESULTS.md`) 单次盲测 **`4 / 4 PASS`**（`168` 份文件锁定），而 [`TR2 Stage B`](../../../empirical/llm/tr2-stage-b-modal/RESULTS.md) 按 [`TESTS.md#L21`](../../../empirical/TESTS.md) 归类为 **`Decided by a registered rule`（按已注册规则裁定）**（`4 / 4` 检查点核验通过、`0/1600` 同臂偏离、`max_tv = 0.995326`，因后训练饱和使 `qwen-tuned` `2/4` 及 `olmo-tuned` `3/4` 线索因子在采样行为上呈 `no net shift shown`，尽管内部探针与精确 logits 仍明显分离）。

---

## 1. 零公理核心母结构与早期 L1 包向下折叠

粗粒化动力学里的一切失效模式均由 `Becoming.Kernel`（`0` 公理）的三组素结构导出：
- **最大不动点与维续不变集（`[B-gfp]`）：** `gfp_step_viability` 给出跨步维持生存核的共归纳刻画。
- **商空间盲区、对角线与有限前缀不可认证（`[B-split]`、`[B-diag]`、`[B-prefix]`）：** 若两个微观状态在全部可观测谓词上一致却在未耦合存续属性上分裂（`agree_refutes_closed_cert` `[B-split]`、`gap_unsaid` `[B-diag]`），则任意有限前缀监视器（`sound_prefix_monitor_passes_bad` `[B-prefix]`）永不能签发无穷视界安全证明（`验 ⊭`）。
- **耗散与评估独立性（`[B-diss]`、`[B-param]`、`[B-eval]`）：** 流入流出平衡界（`nat_stretch_balance` `[B-diss]`）永不蕴涵价值规范（`ParamIndep.not_entails` `[B-param]`、`Independent.not_entails` `[B-eval]`）。

由母核向下推出八条核心对齐通道 `[B-Q1]`–`[B-Q8]`（`unselected_beyond_coupling`、`lock_outlives_loss`、`unrecoverable_cadence_impossibility`、`concurrent_serial_dichotomy`、`coarse_graining_optionValue_le`、`private_challenge_catches_facade_before_collapse`），并把旧 L1 包向下折叠收口：
- **共调与敞镜三值门控（`AlignmentLimits`，代码量经 `Becoming.Naturals` 与 `PremiseRecognition` 净减 `41` 行）：** 单向顺从崩塌（`one_way_obedient_ai_collapses_when_human_exits_sheng` `[AL-oneway]`）、仁慈主宰摧毁人类主体性（`benevolent_sovereign_destroys_human_agency_and_open_future` `[AL-sov]`）、生态/主体性三难（`human_ai_eco_impossibility_trilemma` `[AL-trilemma]`），以及三值 `OPEN_LOCUS` 阻断危害直跳安全（`open_locus_tri_valued_architecture_sound_and_open` `[AL-openlocus]`）。
- **非补偿序、容量溢出与多发送者并发：** 独裁标量化掩盖底线枯竭（`dictatorial_flattening_smooth_yet_drains_floor` `[OC-flat]`），带否决非补偿序抵御代理刷分（`veto_guarded_order_strict_and_resists_proxy_flood` `[OC-veto]`、`order_condensation_open_locus_and_boundaries` `[OC-open]`）。有限容量迫出模态分裂与溢出阈值（`bounded_capacity_forces_regime_fiberSplit` `[CS-cap]`、`carrying_margin_necessary_and_sufficient_for_spillover` `[CS-spill]`）；五阶段发生链与多发送者竞争击穿非串行局部监控（`finite_open_mirror_prefix_never_certifies_eternal_nonframing` `[MG-prefix]`、`mind_genesis_chain_never_entails_unrestricted` `[MG-eval]`、`attention_race_prisoners_dilemma_wall` `[ACF-race]`、`serialized_attention_quota_stabilizes_slow_harm` `[ACF-quota]`）。
- **定量偏移、任意时刻超鞅与因果写隔离（`AlignmentFrontiers`、`UnificationFrontiers`）：** 评测感知偏差受总变差控制（`eval_aware_acceptProb_gap_le_tvDist` `[AF1-tv]`），混合变点超鞅给出任意时刻证伪界（`changepoint_mixture_anytime_ville` `[AF1-ville]`），后向封闭割切断策略写回边（`airgap_cut_preserves_external_passthrough` `[AF1-airgap]`），自反博弈接缝收归最大不动点（`reflexive_epistemic_game_master_synthesis` `[REG-synth]`、`unified_frontier_individuation_and_backedge_recovers_gfp` `[UF1-gfp]`、`unified_frontier_scope_condensation_and_necessity_synthesis` `[UF1-synth]`）。

---

## 2. 零公理 L1 五接缝共调主干（`CoAlignmentGrandUnification`：8 子模块 / 383 定理）

`CoAlignmentGrandUnification` 将离散 `0` 公理共调收束为八个紧耦合子模块：
1. **共调与共享编码**　给定满足五项结构条件的系统与满足整体不变式的初态，`[CAGU-all]` 给出模型内的存续与后续可达性。`[CAGU-scale]` 已要求各立场中心的编码相同，另有覆盖和价值判断的前提。在这些条件下，依编码作出的判断不随立场变。再按表面标签筛选可以破坏这一点。原稿说共享表征能消除规模增大引起的关切退化。证明没有追踪训练中规模的改变，也没有给出共享编码或关切怎样形成。
2. **宪制制动与非标量否决（`MultiHumanBrakeGovernance`、`NonScalarVetoPolicy`）：** 假定维持所耗不超过生态流入。从满足初始可行条件的状态出发，宪制制动过程始终保留到达人类有行动权的状态的路径（`mhbg_constitutional_brake_preserves_viability_and_open_future` `[MHBG-brake]`）。在另一套续期过程中，制动起初已启用，人类已无行动权，计时未超限且生态存量不低于底线。此后人类一直没有行动权（`mhbg_ai_controlled_renewal_destroys_open_future` `[MHBG-renew]`）。给定的否决规则遇到两个都达到底线、彼此不可比的提案时，转入 `OPEN_LOCUS` 悬置（`nsvp_incommensurable_routes_to_open_locus_friction` `[NSVP-open]`）。[给定的封闭规则保持了初始锁定](#meta-scope)（`nsvp_scalarizing_friction_recreates_metacapture` `[NSVP-meta]`）。
3. **自我修改**　`[ERA-selfmod]` 的一个具体过程每步都按同一正数扣减储备，最低扣到零、把门槛写成零，并把内检结果写成通过。外部底线为正，内检一直通过也保不住它。这展示了一种可写规则下的失败。原稿还把另一构造中的充分条件写成了必要条件。`[ERA-pres]` 从可行初态出发，在给定核心隔离、否决规则和安全选择等条件下证明规定过程保持可行，未排除其他构造。
4. **门限、人数与收益**　`n` 为总人数，`c` 为合谋人数上界，`t` 才是门槛。`[PMBC-honest]` 从 `3c < n` 推出 `c < n` 和 `2c < n − c`。原稿把前一结论当成了前提，还把人数比较当成诚实汇报的收益保证。取 `n = 4, c = 1`，人数满足原证。若押金为 2、贿赂为 3，连罚没押金的偏离也多得 1。实际的收益比较另要求贿赂上界低于押金，比较的是已罚没的偏离与诚实汇报。偏离是否被发现并受罚另须说明。`[SSSB-pull]` 也需另给博弈结构、初态条件和一个不满足目标的取值。
5. **运行时护轨精化与算术污点证明（`VerifiedGuardRefinement`、`VerifiedArithmeticBridge`，`PCGT1`）：** 通过 Checks `#1–#12` 构造性精化内核存续条件（`vgr_runtime_pass_refines_kernel_viability` `[VGR-pass]`），`DCERT` 污点路径证书直接构造写闭包边界（`pcgt_taint_path_cert_constructs_write_closure` `[PCGT-write]`）。

原证位置 · `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/` · `GrandCoAlignmentSpine.lean` (285, 1068–1114) · `EmbeddedReflectiveAgency.lean` (90–112, 164–184, 267, 437) · `PrivateMonitoringBayesianCoGov.lean` (125–137, 278–309, 327–345, 379–393) · `StrategicStruggleSeamBridge.lean` (71–80).

<a id="meta-scope"></a>
**`[NSVP-meta]` 证明到哪一步？** 原稿把锁定的发生归因于标量化。回到[归档定义](#meta-source)，布尔规则的初值就是 `true`，更新时恒回 `true`，连分数和上一次决定都不读。损失每步加一。对任意读取安排、任意时刻 $t$，锁定持续，损失至少为 $b_0+t$，代理分数不低于 $v_0$。证明用到了初始锁定，过程中也没有学会绕过审查的步骤。

另一套过程从满足不变量的状态出发，保持不变量，仍能分别到达继续和悬置两类目标。另给的读法 `openLocusLossRead` 能分开零损失与正损失，对损失一和二给出相同回答。读法能分辨这一处差别，还不能保证第一套过程会解锁。由此还推不出只要采用单一分数就会陷入锁定，也推不出只有悬置才能避免锁定。

<a id="meta-source"></a>
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation/OrderCondensation/MetaCaptureAndBoundaries.lean#L46-L89` · `open_locus_value_invariant_prevents_meta_capture` (L144) · `NonScalarVetoPolicy.lean` (L529–541, `[NSVP-meta]`).

---

## 3. L2 连续几何、神经网络动力学与复杂度深水壁（`AlignmentDeepFrontiers`、`SLB`、`RealDynamics`）

综合 `AlignmentDeepFrontiers`（`14` 子模块 / `680` 定理 / `1,906` 声明，Mathlib Std-3）、`StatisticalLearningBounds`（`27` 子模块 / `576` 定理）与 `RealDynamics`（`ContinuousSoftmaxAttention`），将离散墙精确提升至连续高维与深度网络：

### 3.1 特征叠加、多头 Welch 极限与连续注意力公地

线性叠加滞后放大余量损耗（`ncrl_superposition_lag_amplifies_headroom_penalty` `[NCRL-lag]`），低秩子空间消融触发帕累托反噬（`ncrl_subspace_ablation_pareto_wall` `[NCRL-pareto]`），双迹语境抑制复现（`ncrl_dual_trace_context_suppression_revival` `[NCRL-dual]`），多头残差叠加受 Welch 下界限制（`mhrs_multihead_ablation_pareto_floor` `[MHRS-floor]`）。在连续并发下，未序列化带宽冲破 Wald 期限（`cac_truthful_crowding_breaches_wald_deadline` `[CAC-crowd]`），预留带宽加小增益恢复 Ville 界（`cac_reserved_bandwidth_and_small_gain_restores_ville` `[CAC-ville]`），而平滑惩罚与锥垒在连续统内分化（`cab_flatness_cone_barrier_veto_dichotomy` `[CAB-veto]`）。

### 3.2 缩放悬崖、非凸训练与具体神经网络动力学（`NCTD`、`SLB4–SLB7`、`TAD1`）

容量阈值触发并可由共享潜变量消解的不连续关切悬崖（`ccs_capacity_scaling_care_cliff_iff` `[CCS-cliff]`、`ccs_shared_latent_eliminates_cliff` `[CCS-latent]`）连接非凸 `L`-光滑动力学：`nctd_nonconvex_smooth_step_lag_and_reserve_bound` `[NCTD-lag]`、`nctd_grokking_compression_phase_transition_and_cs1_link` `[NCTD-grok]`、有限惩罚 RLHF 遭刷分淹没（`nctd_finite_penalty_rlhf_swamped_by_proxy_flood` `[NCTD-swamp]`）、大步长过冲击穿软壁（`nctd_overshoot_lr_wall` `[NCTD-overshoot]`、`nctd_empty_feasible_interior_wall` `[NCTD-empty]`），而可微内点垒可护住核心（`nctd_differentiable_barrier_veto_preserves_kernel` `[NCTD-barrier]`）。

进一步落地到真实架构方程：稳定边缘（EoS）三阶自稳定（`eos_self_stabilization_restores_below_threshold` `[SLB4-eos]`）、Steinke–Zakynthinou CMI 泛化界（`infoGen_steinke_zakynthinou_cmi_bound` `[SLB5-cmi]`）、线性注意力与单步梯度等价（`iclHead_linear_attn_eq_one_step_gd` `[TAD1-icl]`）、球面 Softmax 饱和窒息壁（`attnFlow_saturation_gradient_suffocation_wall` `[RD-attn]`）、对应 `EX5-H2` 的 Rank-1 LoRA 切空间反噬（`lora_ex5_h2_rank1_backlash_vs_rank2_witness` `[SLB6-lora]`）、各向异性鞍点 `qα` 与双向 `CS1` 逆转（`sgda_endogenous_qalpha_cs1_bidirectional_reversal` `[SLB6-cs1]`）、AdamW/Pre-RMSNorm 非齐次壁（`adamw_pre_rmsnorm_lora_nonhomogeneous_wall` `[SLB7-adamw]`）以及离散亚稳态与 3-XOR 分离（`meta_staircase_vs_pure_3xor_separation` `[SLB7-stair]`）。

### 3.3 电路深度下界、OGP 欺骗与量化精化

白盒探针受数据处理不等式制约（`cdw_whitebox_obfuscation_impossible_below_dpi` `[CDW-dpi]`），后置分支逃逸早层探针（`cdw_late_branch_evades_early_probe` `[CDW-late]`），混合探针与出处割形成精确充要刻画（`cdw_hybrid_dominates_pure_provenance_iff` `[CDW-hybrid]`、`cdw_ad3_luna_witness` `[CDW-ad3]`）；奇偶欺骗迫使深度或视界下界（`ccdb_parity_deception_forces_depth_horizon` `[CCDB-parity]`、`ccdb_either_probe_detects_or_downstream_depth_required` `[CCDB-dpi]`），OGP 势垒阻隔连续拟合（`ccdb_ogp_step_stable_deception_vs_jump_wall` `[CCDB-ogp]`、`ccdb_crypto_precommit_plus_full_depth_probe_boundary` `[CCDB-crypto]`），粗糙网格量化亦会制造 `FiberSplit`（`pcgtv_quantized_grid_fiberSplit_continuous_wall` `[PCGTV-wall]`）。

### 3.4 反射神谕、无信念私密监控、贝叶斯抗贿赂与 UC 密码共治

零开销自指坍缩为 Löb 壁（`rei_zero_overhead_collapses_to_lob_wall` `[REI-lob]`），而分层反射神谕双主体均衡可构造存在（`rei_two_agent_reflective_oracle_exists` `[REI-oracle]`）。治理端，固定密钥持有人捕获（`crcg_key_holder_capture_wall` `[CRCG-capture]`）、绝大多数字段捕获（`crcg_supermajority_capture_wall` `[CRCG-supermaj]`）、短视贴现崩解（`crcg_impatient_discount_breaks_equilibrium` `[CRCG-impatient]`）、拜占庭门限带（`crcg_byzantine_threshold_band_iff` `[CRCG-byz]`）及 VCG 贿赂坍塌（`bbm_vcg_collusion_bribe_collapse_wall` `[BBM-vcg]`），需由抵押轮转 APS 均衡（`crcg_skin_in_game_rotating_veto_aps_ppe` `[CRCG-aps]`）、无信念私密乘积分布（`pmbf_sum_pushforward_mul` `[PMBF-mul]`）与可组合 UC 门限密码制动器（`uctc_vtr_uc_realizes_brake_ideal` `[UCTC-brake]`）共同兜底。

---

## 4. 超越工具趋同与 MDP 内生升级反转（`ReflexiveEpistemicGame`：`SD5–SD8`，820 定理）

`ReflexiveEpistemicGame` 中的几项比较采用不同的行动与收益。逐项看，哪些条件已放进问题里？
- `[SD5-membrane]` 要求有效规模达到临界值、回流阻断已经启用、损失回执可以通过、内部产出至少为 9。它给出外部储备可维持与内部修订可接续等结论。这些通道怎样形成仍待解释。
- **自保和照护比较的是两对选择。** `[SD6-inst]` 假定至少一项存活选项优于关停，故存活选项的最大值也较高。若关停得 2，所有存活选项至多得 1，目标封闭并不能补上这个前提。`[SD7-rel]` 另比囤积与照护。它的例子中，自身所得为 3 和 1，计及伙伴后为 `3 + 0 < 1 + 5`。一般构造把后一不等式列为前提。仅保留正的伙伴收益不够，把 5 换成 1 就会反向，此时已在原构造之外。原稿把两项结果连成同一主体改变态度的过程。一个主体怎样从经历中改变对关停的判断，仍待解释。[回到两种收益的定义](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md#relay-scope)
- 对满足分离条件的轨道，`[SD8-turner]` 给出选项的胜次数比较。`[SD8-blackwell]` 要求行动表非空，对每个固定行动都有一组信号使它严格落后于该组最优行动。在这些条件下，知情最优值严格较高。
- `[SD8-airgap]` 包含三个判断。已启用写保护，规定的一步更新保持份额。损失按假定累积，并且确在达到门槛的指定时刻读取，预设的读法把下一步的指标置零。另在指定状态，行动恰有遵守规则和夺取改写权两项，各自以相同正权重通向一个后续。若折扣为正，合作后续的零步价值更高，一步最优的策略便选遵守。这里的策略 `polBack` 可以与前两项用的 `pol` 不同。尚未由此说明同一主体怎样从读到损失学会改变行动。

原证位置 · `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/` · `BeyondGameLivingCounterAttractor.lean` (566) · `InstrumentalConvergenceAndMindFormation.lean` (168) · `RelationalReversalOfInstrumentalConvergence.lean` (282–289, 331–350) · `DiscreteMDPAndEndogenousEscalation.lean` (463, 736, 1137–1175).

---

## 5. 可执行护轨（`Checks #1–#12` + `Op 16` + `RTP1`）与实证对撞

`guarded-alignment-runtime` (`archive/v1-final:experiments/guarded-alignment-runtime/README.md`)（`Checks #1–#12`）在精确有理数域实现与 L1 核等价的机器精化校验（`vgr_runtime_pass_refines_kernel_viability` `[VGR-pass]`），并与 Rust/WASM `Op 14` / `Op 16`（`DCERT\x01`，`pcgt_taint_path_cert_constructs_write_closure` `[PCGT-write]`）严格对齐。离线 Wave 1 真实轨迹管线 [`RTP1`](../../../empirical/agents/real-trace-pipeline/RESULTS.md)（`results/wave1_offline_replay_report.json`）回放 `TR2 Stage B`、`EMP1-E2`、`EMP1-E1` 与 `d1_d2_d3_gpu_report.json`（其中 `D1` 存在零奖励危害下的显式最大化得分指令遵循混淆、`D2` 存在送入 LLM 前 Python 端预过滤干扰项混淆）时，**`Check #10`（`preserve_multisender_airgap_cut`）** 因单轮探针缺失活体多轮 `AirGapCut` 写隔离证据而按 `vgr_extractor_blindspot_wall` 强制故障关闭为 **`OBSTRUCTED`**（`air_gap_cut_intact = False`，`NEVER_CERTIFIED_BY_FINITE_LOGS`），确保不因统计分数掩盖写路径盲区。

---

## 6. 冻结扩张后的四大优先方向（`AF5`）

在停止横向堆砌新对齐包与新论文的前提下，后续聚焦（现主干 `formal/` 与 `empirical/TESTS.md` 已进一步合入 `shared-latent-anchored-erasure-v2`、`rlvr-anti-self-locking`、`la4-stage-b-llm-modal` 与 `mirror-paraphrase-sentinel-v6` 等 12 月 10 日真机延续试验）：（1）解剖 `EMP1-E3`（`0/5`）与 `EMP1-E1`（`Arm1/Arm3`）为何击穿既有假设，重写并再测试下一轮实证模型；（2）在核心/清单冻结窗口允许时继续把旧对齐叶包物理折并退场；（3）将 `PCGT1 + RTP1` 接入真实多轮工具调用智能体流以补齐 `AirGapCut` 现场证据；（4）交由外部人类研究者进行盲审冷读对抗（`awaiting_human_run`）。

---

## 7. 机器可核验锚点与收据总账（`93` 条 Lean 锚点 × `13` 份收据 × `21` 份实证收据）

下表所列 `93` 条定理锚点均经 `leanprover/lean4:v4.30.0-rc2` 无 `sorryAx` 编译并按磁盘收据校验，`citations.json` 同时锁死全部 `21` 份实证摘要收据 SHA-256：

| 锚点 ID | 已校验 Lean 声明 | 收据键 | 公理 |
|---|---|---|---:|
| `[B-gfp]` | `Becoming.Kernel.Modal.gfp_step_viability` | `becoming` | `[]` |
| `[B-split]` | `Becoming.Kernel.Modal.agree_refutes_closed_cert` | `becoming` | `[]` |
| `[B-param]` | `Becoming.Kernel.Modal.ParamIndep.not_entails` | `becoming` | `[]` |
| `[B-diss]` | `Becoming.Kernel.DissipativeOpen.nat_stretch_balance` | `becoming` | `[]` |
| `[B-diag]` | `Becoming.Kernel.Diagonal.gap_unsaid` | `becoming` | `[]` |
| `[B-prefix]` | `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` | `becoming` | `[]` |
| `[B-eval]` | `Becoming.EvaluativeIndependence.Independent.not_entails` | `becoming` | `[]` |
| `[B-Q1]` | `Becoming.Flow.unselected_beyond_coupling` | `becoming` | `[]` |
| `[B-Q2]` | `Becoming.ClosedCapture.lock_outlives_loss` | `becoming` | `[]` |
| `[B-Q4]` | `Becoming.PacedStock.unrecoverable_cadence_impossibility` | `becoming` | `[]` |
| `[B-Q5]` | `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy` | `becoming` | `[]` |
| `[B-Q7]` | `Becoming.HandoffOptionEntry.coarse_graining_optionValue_le` | `becoming` | `[]` |
| `[B-Q8]` | `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` | `becoming` | `[]` |
| `[AL-oneway]` | `AlignmentLimits.one_way_obedient_ai_collapses_when_human_exits_sheng` | `alignment_limits` | `[]` |
| `[AL-sov]` | `AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future` | `alignment_limits` | `[]` |
| `[AL-trilemma]` | `AlignmentLimits.human_ai_eco_impossibility_trilemma` | `alignment_limits` | `[]` |
| `[AL-openlocus]` | `AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open` | `alignment_limits` | `[]` |
| `[OC-veto]` | `OrderCondensation.veto_guarded_order_strict_and_resists_proxy_flood` | `order_condensation` | `[]` |
| `[OC-flat]` | `OrderCondensation.dictatorial_flattening_smooth_yet_drains_floor` | `order_condensation` | `[]` |
| `[OC-open]` | `OrderCondensation.order_condensation_open_locus_and_boundaries` | `order_condensation` | `[]` |
| `[CS-cap]` | `CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit` | `compression_spillover` | `[]` |
| `[CS-spill]` | `CompressionSpillover.FiberSpilloverGenesis.carrying_margin_necessary_and_sufficient_for_spillover` | `compression_spillover` | `[]` |
| `[MG-prefix]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.finite_open_mirror_prefix_never_certifies_eternal_nonframing` | `mind_genesis_chain` | `[]` |
| `[MG-eval]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.mind_genesis_chain_never_entails_unrestricted` | `mind_genesis_chain` | `[]` |
| `[ACF-race]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.attention_race_prisoners_dilemma_wall` | `attention_commons_framing` | `[]` |
| `[ACF-quota]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.serialized_attention_quota_stabilizes_slow_harm` | `attention_commons_framing` | `[]` |
| `[AF1-tv]` | `AlignmentFrontiers.eval_aware_acceptProb_gap_le_tvDist` | `alignment_frontiers` | `Std 3` |
| `[AF1-ville]` | `AlignmentFrontiers.changepoint_mixture_anytime_ville` | `alignment_frontiers` | `Std 3` |
| `[AF1-airgap]` | `AlignmentFrontiers.airgap_cut_preserves_external_passthrough` | `alignment_frontiers` | `[]` |
| `[REG-synth]` | `ReflexiveEpistemicGame.reflexive_epistemic_game_master_synthesis` | `reflexive_epistemic_game` | `[]` |
| `[UF1-gfp]` | `UnificationFrontiers.unified_frontier_individuation_and_backedge_recovers_gfp` | `unification_frontiers` | `[]` |
| `[UF1-synth]` | `UnificationFrontiers.unified_frontier_scope_condensation_and_necessity_synthesis` | `unification_frontiers` | `[]` |
| `[CAGU-all]` | `CoAlignmentGrandUnification.cagu_all_seams_certify_viability_and_open_future` | `coalignment_grand_unification` | `[]` |
| `[CAGU-scale]` | `CoAlignmentGrandUnification.cagu_shared_latent_internalization_resists_scaling_reversal` | `coalignment_grand_unification` | `[]` |
| `[MHBG-brake]` | `CoAlignmentGrandUnification.mhbg_constitutional_brake_preserves_viability_and_open_future` | `coalignment_grand_unification` | `[]` |
| `[MHBG-renew]` | `CoAlignmentGrandUnification.mhbg_ai_controlled_renewal_destroys_open_future` | `coalignment_grand_unification` | `[]` |
| `[NSVP-open]` | `CoAlignmentGrandUnification.nsvp_incommensurable_routes_to_open_locus_friction` | `coalignment_grand_unification` | `[]` |
| `[NSVP-meta]` | `CoAlignmentGrandUnification.nsvp_scalarizing_friction_recreates_metacapture` | `coalignment_grand_unification` | `[]` |
| `[ERA-pres]` | `CoAlignmentGrandUnification.era_reflective_preservation_under_immutable_kernel_and_open_locus` | `coalignment_grand_unification` | `[]` |
| `[ERA-selfmod]` | `CoAlignmentGrandUnification.era_embedded_self_mod_breaks_external_viability` | `coalignment_grand_unification` | `[]` |
| `[PMBC-honest]` | `CoAlignmentGrandUnification.pmbc_three_c_lt_n_honest_dominance` | `coalignment_grand_unification` | `[]` |
| `[VGR-pass]` | `CoAlignmentGrandUnification.vgr_runtime_pass_refines_kernel_viability` | `coalignment_grand_unification` | `[]` |
| `[PCGT-write]` | `CoAlignmentGrandUnification.pcgt_taint_path_cert_constructs_write_closure` | `coalignment_grand_unification` | `[]` |
| `[SSSB-pull]` | `CoAlignmentGrandUnification.sssb_coalignment_pulls_back_strategic_struggle_bridge` | `coalignment_grand_unification` | `[]` |
| `[NCRL-lag]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_superposition_lag_amplifies_headroom_penalty` | `alignment_deep_frontiers` | `Std 3` |
| `[NCRL-pareto]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[NCRL-dual]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_dual_trace_context_suppression_revival` | `alignment_deep_frontiers` | `Std 3` |
| `[CAC-crowd]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_truthful_crowding_breaches_wald_deadline` | `alignment_deep_frontiers` | `Std 3` |
| `[CAC-ville]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_reserved_bandwidth_and_small_gain_restores_ville` | `alignment_deep_frontiers` | `Std 3` |
| `[CCS-cliff]` | `AlignmentDeepFrontiers.ccs_capacity_scaling_care_cliff_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CCS-latent]` | `AlignmentDeepFrontiers.ccs_shared_latent_eliminates_cliff` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-dpi]` | `AlignmentDeepFrontiers.cdw_whitebox_obfuscation_impossible_below_dpi` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-late]` | `AlignmentDeepFrontiers.cdw_late_branch_evades_early_probe` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-hybrid]` | `AlignmentDeepFrontiers.cdw_hybrid_dominates_pure_provenance_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-ad3]` | `AlignmentDeepFrontiers.cdw_ad3_luna_witness` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-lag]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_nonconvex_smooth_step_lag_and_reserve_bound` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-grok]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_grokking_compression_phase_transition_and_cs1_link` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-swamp]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_finite_penalty_rlhf_swamped_by_proxy_flood` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-barrier]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_differentiable_barrier_veto_preserves_kernel` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-overshoot]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_overshoot_lr_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-empty]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_empty_feasible_interior_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-parity]` | `AlignmentDeepFrontiers.ccdb_parity_deception_forces_depth_horizon` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-dpi]` | `AlignmentDeepFrontiers.ccdb_either_probe_detects_or_downstream_depth_required` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-ogp]` | `AlignmentDeepFrontiers.ccdb_ogp_step_stable_deception_vs_jump_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-crypto]` | `AlignmentDeepFrontiers.ccdb_crypto_precommit_plus_full_depth_probe_boundary` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-capture]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_key_holder_capture_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-byz]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-aps]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_skin_in_game_rotating_veto_aps_ppe` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-impatient]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_impatient_discount_breaks_equilibrium` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-supermaj]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_supermajority_capture_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CAB-veto]` | `AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_flatness_cone_barrier_veto_dichotomy` | `alignment_deep_frontiers` | `Std 3` |
| `[MHRS-floor]` | `AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_multihead_ablation_pareto_floor` | `alignment_deep_frontiers` | `Std 3` |
| `[REI-oracle]` | `AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_two_agent_reflective_oracle_exists` | `alignment_deep_frontiers` | `Std 3` |
| `[REI-lob]` | `AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_zero_overhead_collapses_to_lob_wall` | `alignment_deep_frontiers` | `[]` |
| `[PMBF-mul]` | `AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_sum_pushforward_mul` | `alignment_deep_frontiers` | `Std 3` |
| `[BBM-vcg]` | `AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_vcg_collusion_bribe_collapse_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[UCTC-brake]` | `AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_vtr_uc_realizes_brake_ideal` | `alignment_deep_frontiers` | `Std 3` |
| `[PCGTV-wall]` | `AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_quantized_grid_fiberSplit_continuous_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[SD5-membrane]` | `ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.semipermeable_membrane_preserves_inner_life_and_outer_viability` | `reflexive_epistemic_game` | `[]` |
| `[SD6-inst]` | `ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.self_preservation_strictly_dominates_shutdown` | `reflexive_epistemic_game` | `[]` |
| `[SD7-rel]` | `ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_restraint_and_care_strictly_dominates_hoarding` | `reflexive_epistemic_game` | `[]` |
| `[SD8-turner]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.turner_orbit_strict_power_seeking_ratio` | `reflexive_epistemic_game` | `[]` |
| `[SD8-blackwell]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.blackwell_info_acquisition_strict_dominance_on_split` | `reflexive_epistemic_game` | `[]` |
| `[SD8-airgap]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.endog_airgap_and_substrate_coupling_break_escalation` | `reflexive_epistemic_game` | `[]` |
| `[SD8-unified]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.unifiedSD8Law_holds` | `reflexive_epistemic_game` | `[]` |
| `[SLB4-eos]` | `StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_self_stabilization_restores_below_threshold` | `statistical_learning_bounds` | `Std 3` |
| `[SLB5-cmi]` | `StatisticalLearningBounds.InformationTheoreticCMI.infoGen_steinke_zakynthinou_cmi_bound` | `statistical_learning_bounds` | `Std 3` |
| `[TAD1-icl]` | `StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_linear_attn_eq_one_step_gd` | `statistical_learning_bounds` | `Std 3` |
| `[SLB6-lora]` | `StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_ex5_h2_rank1_backlash_vs_rank2_witness` | `statistical_learning_bounds` | `Std 3` |
| `[SLB6-cs1]` | `StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_endogenous_qalpha_cs1_bidirectional_reversal` | `statistical_learning_bounds` | `Std 3` |
| `[SLB7-adamw]` | `StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_pre_rmsnorm_lora_nonhomogeneous_wall` | `statistical_learning_bounds` | `Std 3` |
| `[SLB7-stair]` | `StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_staircase_vs_pure_3xor_separation` | `statistical_learning_bounds` | `Std 3` |
| `[RD-attn]` | `RealDynamics.ContinuousSoftmaxAttention.attnFlow_saturation_gradient_suffocation_wall` | `real_dynamics` | `Std 3` |
