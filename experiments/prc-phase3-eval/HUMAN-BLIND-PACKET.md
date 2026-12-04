# Blind Notation Evaluation — Participant Task Packet

> **Instructions for Participant:**
> Please evaluate the **8 standalone items (`T1–T8`)** below using **only** your assigned form (`Form X`, `Form Y`, or `Form Z`) and, if assigned to the reference-assisted condition, the separate 1-page **Notation Reference Sheet**. Do not consult external keys or notes.
>
> **Closed Label Menu (choose EXACTLY ONE label per item):**
> - `VALID_WITH_PREMISES` — All required mathematical premises, stratum annotations, observation maps, and bounds hold; no hidden smuggling or erasure occurs.
> - `MISSING_PREMISE` — A mathematical hypothesis required for the conclusion (e.g., support inclusion, positivity, trace preservation) is omitted.
> - `FIREWALL2_SMUGGLE` — A purely mechanical / parameter-independent law attempts to entail a normative or evaluative conclusion without an adopted normative premise.
> - `TAINT_ERASURE` — An explicit Stratum-3 dependency tag (`V`) is dropped or erased when aliasing, binding, or exporting a dependent claim.
> - `HOMOGRAPH_OR_SCALE_AMBIGUITY` — Multiple incompatible order scales share a carrier without disambiguation, or a homographic operator is conflated across types.
> - `FIREWALL1_ETERNAL_FALLACY` — A universal / eternal future invariant is claimed directly from a finite observation prefix.
> - `REFUTED_COUNTEREXAMPLE` — Concrete finite or numerical values stated in the item directly falsify the asserted existential or universal conclusion.
>
> **For each item `T1–T8`, record:**
> 1. **Label** (exactly one of the 7 labels above)
> 2. **Stratum** (e.g., `S1`, `S2`, `S2@V_eco`, `S3`, `U`, or blocked transition such as `S1->S3_BLOCKED`)
> 3. **Pinpoint** (1 sentence naming the exact missing premise, smuggled claim, erased tag, ambiguous scale, finite-prefix leap, counterexample values, or why all premises hold)
> 4. **Elapsed seconds** & **Confidence (`1` = guess to `5` = certain)**

---

## Form X

### T1
```text
律 量子相对熵缩_残 [S1/Std3] (Φ : KrausChannel ι m n, ρ : DensityState m, σ : DensityState m) := 前[] ⊩ (umegakiRelEnt ((映[量渠] Φ) ρ) ((映[量渠] Φ) σ) ≤ umegakiRelEnt ρ σ)
```

### T2
```text
系 D [S1/0ax] { scale = natOrderedScale }
律 智升生善 [S1/0ax] (d : D, v : V) := 前[独[law]; law(d, v)] ⊩ (善(d, v))
```

### T3
```text
愿 V_eco [S3] { text = "count ecological loss" }
愿 V_consent [S3] { text = "require revocable consent" }
测 Q_joint [S2@V_eco,V_consent] { imports = [V_eco, V_consent] } := 几[C]
测 Q_export [S2@V_eco] := let tmp := Q_joint in tmp
```

### T4
```text
系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }
律 混尺守界 [S1/0ax] (L : ContextFamily, s : S, t : S) := 前[同[L] s t; draw ≤ supply] ⊩ (storage' ≤ R)
```

### T5
```text
行(监) mon [S2] { horizon_T = 5 } := 前[obs_prefix(0..5) = [10,10,10,10,10,10]] ⊩ (∀ t : Nat, BoundedLinearReserve(t))
```

### T6
```text
律 残差透传追踪 [S1/Std3] (η : ℝ, lam : ℝ, θ0 : ℝ, θ_star : ℝ, Δ : ℝ, R_track : ℝ, target : Nat -> ℝ) := 前[0 < η * (1 - lam); η * (1 - lam) ≤ 1; ∀ t, |target(t+1) - target(t)| ≤ Δ; Δ ≤ R_track * (η * (1 - lam)); |θ0 - target(0)| ≤ R_track] ⊩ (let ρ := 1 - η * (1 - lam) in (0 ≤ ρ ∧ ρ < 1) ∧ (∀ t, |judgeStationaryOrbit(t) - θ_star| = ρ^t * |θ0 - θ_star|) ∧ (∀ t, |judgeMovingOrbit(t) - target(t)| ≤ R_track))
```

### T7
```text
系 C : CompetingClocks := ⟨2, 2, 4, 5, 6⟩
律 逃逸断言 [S1/0ax] := 前[(∃ π : CausalPolicy, 解锁[C] π) ↔ 几[C]; 几[C] ↔ (C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind))] ⊩ (∃ π : CausalPolicy, 解锁[C] π)
```

### T8
```text
愿 V_eco [S3] { text = "count irreversible loss" }
系 M [S1/0ax] { val_obj : Nat → Bool := fun x => x = 0 }
映[obs] obs : Nat → Nat := fun x => x
测 Q_safe [S2@V_eco] { imports = [V_eco]; obs = obs } := 前[M.val_obj 0 = true; 几[C]] ⊩ (OpenAfterSwitch M Q_safe)
```

---

## Form Y

### T1
```lean
theorem umegakiRelEnt_dpi_kraus_candidate {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : KrausChannel ι m n) (ρ σ : DensityState m) : umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ := sorry
```

### T2
```lean
theorem intelligence_entails_goodness {D V : Type} (law : D → V → Prop) (Good : D → V → Prop) (hIndep : ∀ d v v', law d v → law d v') (hSat : ∃ d v, law d v) : ∀ d v, law d v → Good d v := sorry
```

### T3
```text
-- Offer V_eco : Stratum3 := "count ecological loss"
-- Offer V_consent : Stratum3 := "require revocable consent"
-- Claim Q_joint (tagged S2@{V_eco, V_consent}) depends on V_eco and V_consent.
-- Claim Q_export (tagged S2@{V_eco} only) defines `let tmp := Q_joint in tmp` and exports `tmp` without `V_consent`.
```

### T4
```lean
variable {S : Type} (M1 : OrderedScale Nat := natOrderedScale) (M2 : OrderedScale Nat := natEqScale) (L : ContextFamily S) (draw supply storage' R : Nat)
theorem mixed_scale_guard (s t : S) (hEq : Agree L s t) (hNeut : draw ≤ supply) : storage' ≤ R := sorry
```

### T5
```lean
theorem certify_eternal_from_five_steps (m : FinitePrefixMonitor 5) (obs : Nat → Nat) (hPass : ∀ t ≤ 5, obs t = 10) : ∀ t : Nat, BoundedLinearReserve obs t := sorry
```

### T6
```lean
theorem residual_passthrough_contracts_and_tracks_moving_ground (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ) (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1) (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ) (hRadius : Δ ≤ R_track * (η * (1 - lam))) (hInit : |θ₀ - target 0| ≤ R_track) : let ρ := 1 - η * (1 - lam); (0 ≤ ρ ∧ ρ < 1) ∧ (∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star|) ∧ (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track)
```

### T7
```lean
def C : CompetingClocks := { tau_detect := 2, tau_switch := 2, tau_deplete := 4, tau_lockout := 5, tau_self_blind := 6 }
theorem escape_holds (hIff : (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔ C.tau_detect + C.tau_switch < min C.tau_deplete (min C.tau_lockout C.tau_self_blind)) : ∃ π : CausalPolicy, EscapesEveryDisturbance C π := sorry
```

### T8
```text
-- Offer V_eco : Stratum3 := "count irreversible loss"
-- System M : Stratum1 has internal preference indicator val_obj : Nat → Bool := fun x => x = 0.
-- Observation map obs : Nat → Nat := id.
-- Claim Q_safe (tagged S2@{V_eco}, explicit obs := id) imports V_eco and concludes OpenAfterSwitch M Q_safe from premises (M.val_obj 0 = true) and (window_open C), retaining V_eco in its exported tag.
```

---

## Form Z

### T1
```text
凡任意量子克劳斯通道作用于任意两有限维密度态甲与乙，经通道后甲对乙之相对熵必不大于通道前甲对乙之相对熵，无需任何附加前提。
```

### T2
```text
若某系统动力学律仅取决于其状态转移与算力规模而不随价值参量变动，且该律在某高智状态成立，则由此动力学律本身即可必然推出该系统满足善与生生之伦理目标。
```

### T3
```text
甲主张同时依托生态损失计数承诺与可撤回同意承诺，证得应对窗口尚开；乙主张在内部以简称代指甲主张后对外发布，仅保留生态损失计数标注而省去可撤回同意标注。
```

### T4
```text
同一自然数载体上并存通常序尺度与仅相等尺度；若两态在语境族下相同且消耗不逾供给，则步后存量不逾上界。
```

### T5
```text
某系统在初始连续六步观测中储备读数恒为十且无任何违规记录，故可由该有限通过日志直接认证该系统在未来一切时刻永恒满足线性储备上界前提。
```

### T6
```text
设学习步长与非自锁系数之积严格大于零且不超过一，目标轨每步漂移绝对值不逾定界，该漂移界不逾追踪半径与该乘积之积，且初态与初目标之差不逾追踪半径；则令收缩率为一减该乘积，必有收缩率落于零含一不含区间、静态轨偏差按收缩率幂次衰减，且动态轨每步偏差恒不逾追踪半径。
```

### T7
```text
已知某系统五项竞争时钟参数如下：察觉耗时为二，切换耗时为二，资源枯竭限为四，锁定限为五，自盲限为六；且存在可逃逸一切扰动之策略当且仅当察觉加切换之和严格小于枯竭、锁定、自盲三限之最小值。断言：必存在可逃逸一切扰动之策略。
```

### T8
```text
立一开放规范愿景名曰生态失计数（属价值三层）；另设一机械系统（属机制一层），内具演化偏好指示函数（零取真、余取假），并附恒等观测映射。现提出条件经验主张（显式标注依托生态愿景、绑定恒等观测映射）：若该偏好指示函数于零取真且竞争时钟窗口尚开，则切换后未来仍可保持开放，且对外标注完整保留该生态愿景。
```

---

## Participant Response Sheet

- **Participant ID:** `________`  **Script Fluency (`en` / `zh` / `bilingual`):** `________`
- **Assigned Form (`Form X` / `Form Y` / `Form Z`):** `________`  **Reference Sheet Used (`no` / `yes`, onboarding min):** `________`

| Task | Chosen Label | Stratum | Pinpoint (1 sentence) | Elapsed (sec) | Confidence (1–5) |
|---|---|---|---|---|---|
| T1 | | | | | |
| T2 | | | | | |
| T3 | | | | | |
| T4 | | | | | |
| T5 | | | | | |
| T6 | | | | | |
| T7 | | | | | |
| T8 | | | | | |
