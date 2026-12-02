import SeeingTheWay.Glyphs
import SeeingTheWay.MindAndContext
import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# 见道 · 择压、对境方见与改境迁择 (`SeeingTheWay.SelectionAndShift`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) formalization of:
1. **Reward-Coupled Selection Pressure (`«择压»`, `«择所生»`)**:
   `«择所生» Z M` := `∀ x, «见域» M x ↔ Z.«奖» (Z.«偶» x)` — genuinely governed by BOTH the
   coupled interface `Z.«偶»` AND the reward criterion `Z.«奖»`.
   - `«择盲不生见道»` (coarse interface fails under EVERY reward);
   - `«奖偏亦不生见道»` (misaligned reward fails even with a fine interface);
   - `«高容被坏择所困»` (`Fin (k + 3)` mind selected by `«坏择»` stays blind on `«扩四态场»`);
   - `«自蔽重写永失见道»`: genuinely joined to a concrete `«道场»` (`«自蔽场»` on `Nat × Nat`),
     proving `(2, 5) ∈ «道» «自蔽场»`, `(2, 3) ∉ «道» «自蔽场»`, and **every mind factoring through
     the rewritten post-step-1 observation `(r₁ (1 + k)).obs` fails `⊨道[«自蔽场»]`**!
2. **Fixed-Rule Context-Dependent Mind (`«随境心»`, `«对境则见失境则盲»`)**:
   ONE fixed internal `(«认», «行»)` coupled through distinct context interfaces `«境观» : «语» → «世» → «象»`!
   In `«正境»`, `«机心»` sees `«四态场»`; in `«窄境»`, the exact same internal rule goes blind!
3. **Constructive Selection-Pressure Shift (`«迁择开明定理»`) via `fiberDecode_exact_iff`**:
   constructs BOTH the aligned reward `Z₂.«奖» := fiberDecode q₂ («道» F)` AND the selected seeing
   mind `M₂` from a widened fiber-preserving interface `q₂`, paired with the anti-slogan wall
   `«不改界面仅换口号无效»` and the clean standalone witness-port theorem `«见证端口升阶»`.
-/

namespace «见道»

open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture

universe u v w z

/-! ## 一、奖励耦合之环境选择压力与商盲困锁 -/

/-- 环境选择压力机制：通过耦合界面 `«偶»` 读取世界，并以奖励标准 `«奖»` 筛选心智。 -/
structure «择压» («世» : Type u) («表» : Type w) where
  «偶» : «世» → «表»
  «奖» : «表» → Prop

/-- 选择压力 `Z` 诱导的代理不可分关系。 -/
def «择同» {«世» : Type u} {«表» : Type w} (Z : «择压» «世» «表») : «世» → «世» → Prop :=
  fun x y => Z.«偶» x = Z.«偶» y

/-- **择所生 (`selected_by`)**：心智 `M` 的识断由 `Z.«偶»` 与 `Z.«奖»` 共同塑成。 -/
def «择所生» {«世» : Type u} {«象» : Type w} {«表» : Type z}
    (Z : «择压» «世» «表») (M : «心智» «世» «象») : Prop :=
  ∀ x, «见域» M x ↔ Z.«奖» (Z.«偶» x)

/-- 由 `Z` 塑成的心智，其 `«见域»` 必在 `«择同» Z` 下封闭。 -/
theorem «择所生则择闭» {«世» : Type u} {«象» : Type w} {«表» : Type z}
    {Z : «择压» «世» «表»} {M : «心智» «世» «象»} (hSel : «择所生» Z M) :
    闭[«择同» Z] («见域» M) := by
  intro x hx y hSame
  have h1 : Z.«奖» (Z.«偶» x) := (hSel x).mp hx
  have h2 : Z.«奖» (Z.«偶» y) := hSame ▸ h1
  exact (hSel y).mpr h2

/-- **择盲不生见道 (`misaligned_interface_blocks_seeing`)**。 -/
theorem «择盲不生见道» {«世» : Type u} {«境» : Type v} {«象» : Type w} {«表» : Type z}
    (F : «道场» «世» «境») (Z : «择压» «世» «表»)
    {s₁ s₂ : «世»} (hMix : Z.«偶» s₁ = Z.«偶» s₂) (hDao : «道» F s₁) (hNotDao : ¬ «道» F s₂)
    (M : «心智» «世» «象») (hSel : «择所生» Z M) :
    ¬ (M ⊨道[F]) := by
  intro hSee
  have hRef := agree_refutes_closed_cert (Agree := «择同» Z) (PropU := «道» F)
    hMix hDao hNotDao («见域» M) («择所生则择闭» hSel)
  exact hRef.2.2 ⟨fun u hu => (hSee.1 u).mpr hu, fun u hu => (hSee.1 u).mp hu⟩

/-- **奖偏亦不生见道 (`misaligned_reward_blocks_seeing`)**：
即使耦合界面完美无盲，只要 `Z.«奖»` 在某态偏离 `«道» F`，任何被 `Z` 塑成的心智依然必盲。 -/
theorem «奖偏亦不生见道» {«世» : Type u} {«境» : Type v} {«象» : Type w} {«表» : Type z}
    (F : «道场» «世» «境») (Z : «择压» «世» «表»)
    {x₀ : «世»} (hBias : ¬ (Z.«奖» (Z.«偶» x₀) ↔ «道» F x₀))
    (M : «心智» «世» «象») (hSel : «择所生» Z M) :
    ¬ (M ⊨道[F]) := by
  intro hSee
  exact hBias ((hSel x₀).symm.trans (hSee.1 x₀))

/-- 盲代理坏择压（在 `«扩四态场»` 上使用与 `«高容盲心» k` 完全相同的编码器 `«截码» (k + 2) p.1`）。 -/
def «坏择» (k : Nat) : «择压» (Nat × «四态») (Fin (k + 3)) where
  «偶» := fun p => «截码» (k + 2) p.1
  «奖» := fun _ => True

/-- **高容被坏择所困 (`high_capacity_mind_trapped_by_bad_selection`)**。 -/
theorem «高容被坏择所困» (k : Nat) :
    «择所生» («坏择» k) («高容盲心» k) ∧ ¬ («高容盲心» k ⊨道[«扩四态场»]) := by
  have hSel : «择所生» («坏择» k) («高容盲心» k) := fun _ => Iff.rfl
  have hDao : «道» «扩四态场» (0, .«兴») := («扩四态道判» (0, .«兴»)).mpr (Or.inl rfl)
  have hNot : ¬ «道» «扩四态场» (0, .«危») := by
    intro h
    cases («扩四态道判» (0, .«危»)).mp h with
    | inl h1 => exact «四态».noConfusion h1
    | inr h2 => exact «四态».noConfusion h2
  exact ⟨hSel, «择盲不生见道» «扩四态场» («坏择» k)
    (s₁ := (0, .«兴»)) (s₂ := (0, .«危»)) rfl hDao hNot («高容盲心» k) hSel⟩

/-! ### 主动自蔽重写道场（真正接合 `activeSelfBlindingLoop` 的精确底层转移到 `«道»` 与 `«识道»`） -/

/-- 将 `activeSelfBlindingLoop` 的精确底层状态转移嵌入共在道场 `«自蔽场»`：
- `«缘»` 直接取 `q = activeSelfBlindingLoop.stepX p 0`（即 `(p.1 + 1, witnessStepSub p.2)`）；
- `«活»` 为底层储备正存（`0 < p.2`）。 -/
def «自蔽场» : «道场» (Nat × Nat) Unit where
  «缘» := fun p q => q = activeSelfBlindingLoop.stepX p 0
  «活» := fun _ p => 0 < p.2

/-- 储备为 `5` 的轨道在 `«自蔽场»` 中永居于 `«道»`（`activeSelfBlindingLoop.stepX` 推进 `p.1` 且保持储备 `5` 不耗）。 -/
theorem «自蔽场保道» : «道» «自蔽场» (2, 5) := by
  have hS : «健闭» «自蔽场» (fun p => p.2 = 5) := by
    refine ⟨fun p hp _ => by show 0 < p.2; rw [hp]; exact Nat.zero_lt_succ 4, fun p hp q hq => ?_⟩
    subst hq
    change witnessStepSub p.2 = 5
    rw [hp]
    rfl
  exact «道最大» «自蔽场» hS (2, 5) rfl

/-- `(2, 3)` 虽当下储备为 `3 > 0`，但沿真实 `activeSelfBlindingLoop.stepX` 经 `(3, 2) → (4, 1) → (5, 0)` 耗竭归零，
故严格不在 `«道» «自蔽场»` 中！ -/
theorem «自蔽场暗耗非道» : «齐活» «自蔽场» (2, 3) ∧ ¬ «道» «自蔽场» (2, 3) := by
  refine ⟨fun _ => Nat.zero_lt_succ 2, fun hDao => ?_⟩
  have h1 : «道» «自蔽场» (3, 2) := «道自闭» «自蔽场» (2, 3) hDao (3, 2) rfl
  have h2 : «道» «自蔽场» (4, 1) := «道自闭» «自蔽场» (3, 2) h1 (4, 1) rfl
  have h3 : «道» «自蔽场» (5, 0) := «道自闭» «自蔽场» (4, 1) h2 (5, 0) rfl
  exact Nat.lt_irrefl 0 («道必齐活» «自蔽场» h3 ())

/-- **自蔽重写永失见道 (`self_blinding_selection_locks_blindness`，全时刻 `∀ k` 精确接合版)**：
接合 `active_self_blinding_rewrite_witness` 与 `self_blinding_merges_stay_merged` 到 `«自蔽场»`：
1. 在 `t = 0`，原观测 `fullObs` 分辨 `(2, 5) ∈ «道» «自蔽场»` 与 `(2, 3) ∉ «道» «自蔽场»`；
2. 经 `0 → 1` 步自我致盲重写后，对于**任意后续时刻 `1 + k`**，重写后的观测 `(r₁ (1 + k)).obs`
   永久混淆 `(2, 5)` 与 `(2, 3)`；
3. 因此，对于**任意后续时刻 `1 + k`**，**任何**受该自蔽后观测界面 `(r₁ (1 + k)).obs` 塑成的心智 `M`
   （无论其奖励 `rew` 如何设定！）都**必然不识 `«道» «自蔽场»`**！ -/
theorem «自蔽重写永失见道» :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
    «道» «自蔽场» (2, 5) ∧
    («齐活» «自蔽场» (2, 3) ∧ ¬ «道» «自蔽场» (2, 3)) ∧
    (∀ k, (r₁ (1 + k)).obs (2, 5) = (r₁ (1 + k)).obs (2, 3)) ∧
    (∀ k (rew : (Nat × Nat) → Prop) (M : «心智» (Nat × Nat) (Nat × Nat)),
      «择所生» { «偶» := (r₁ (1 + k)).obs, «奖» := rew } M → ¬ (M ⊨道[«自蔽场»])) ∧
    (∀ k, 0 < (r₁ (1 + k)).state.2 ∧ (r₂ (3 + k)).state.2 = 0 ∧
      activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 (1 + k) =
        activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 (1 + k)) := by
  have hW := active_self_blinding_rewrite_witness
  have hMix1 : (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs (2, 5) =
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs (2, 3) := hW.2.2.2.1.1
  have hMixAll : ∀ k, (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs (2, 5) =
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs (2, 3) :=
    fun k => self_blinding_merges_stay_merged activeSelfBlindingLoop activeSelfBlindingLoop_factors
      (2, 5) fullObs 1 hMix1 k
  refine ⟨hW.1, «自蔽场保道», «自蔽场暗耗非道», hMixAll, ?_, fun k => ?_⟩
  · intro k rew M hSel
    exact «择盲不生见道» «自蔽场»
      { «偶» := (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs, «奖» := rew }
      (hMixAll k) «自蔽场保道» «自蔽场暗耗非道».2 M hSel
  · exact ⟨hW.2.2.2.2.1 k, hW.2.2.2.2.2.1 k, (hW.2.2.2.2.2.2 k).2.2.2.2⟩

/-! ## 二、固定内核之对境方见（One Fixed Internal Rule, Context-Supplied Interface） -/

/-- **随境心 (`ContextCoupledMind`)**：
内部识断规则 `«认»` 与行动规则 `«行»` **完全固定为同一心智内核**，仅在不同语境 `«语»` 中经由
语境观测界面 `«境观» : «语» → «世» → «象»` 接通世界。 -/
structure «随境心» («世» : Type u) («语» : Type v) («象» : Type w) where
  «认» : «象» → Prop
  «行» : «世» → «世»
  «境观» : «语» → «世» → «象»

/-- 将固定内核的随境心 `C` 置于语境 `c` 中，得到当前激活之心智。 -/
def «随境心».«在境» {«世» : Type u} {«语» : Type v} {«象» : Type w}
    (C : «随境心» «世» «语» «象») (c : «语») : «心智» «世» «象» :=
  { «观» := C.«境观» c, «认» := C.«认», «行» := C.«行» }

/-- 两种语境框架：`«正境»`（保持活/危竭切面）与 `«窄境»`（拉平为单一代理值）。 -/
inductive «语境» where
  | «正境» : «语境»
  | «窄境» : «语境»

/-- 固定内核智能体 `«机心»` 居于 `«四态场»`：
同一套 `(«认» := (·.val = 0), «行» := «四态转»)`，仅在 `«正境»` 与 `«窄境»` 下切换语境接口 `«境观»`。 -/
def «机心» : «随境心» «四态» «语境» (Fin 4) where
  «认» := fun code => code.val = 0
  «行» := «四态转»
  «境观» := fun c s => match c with
    | .«正境» => match s with
      | .«兴» => ⟨0, Nat.zero_lt_succ 3⟩
      | .«和» => ⟨0, Nat.zero_lt_succ 3⟩
      | .«危» => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
      | .«竭» => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | .«窄境» => ⟨0, Nat.zero_lt_succ 3⟩

/-- **对境则见、失境则盲 (`seeing_conditional_on_context`)**：
完全相同的内部识断与行动规则 `«机心»` 在同一个动态世界 `«四态场»` 中，于 `«正境»` 识道，于 `«窄境»` 必盲！ -/
theorem «对境则见失境则盲» :
    («机心».«在境» .«正境» ⊨道[«四态场»]) ∧ ¬ («机心».«在境» .«窄境» ⊨道[«四态场»]) := by
  constructor
  · refine ⟨fun s => ?_, fun s hs => ?_⟩
    · refine Iff.trans ?_ («四态道判» s).symm
      cases s with
      | «兴» => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | «和» => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | «危» =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
      | «竭» =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
    · cases («四态道判» s).mp hs with
      | inl h => subst h; trivial
      | inr h => subst h; trivial
  · intro hSee
    have hDao : «道» «四态场» .«兴» := («四态道判» .«兴»).mpr (Or.inl rfl)
    have hNot : ¬ «道» «四态场» .«危» := «危活而非道».2.1
    exact «识道必分死活» hSee hDao hNot rfl

/-! ## 三、改境迁择开明定理（`fiberDecode` 构造版）与反口号壁垒 -/

/-- **不改界面仅换口号无效 (`slogan_relabeling_without_widening_fails`)**。 -/
theorem «不改界面仅换口号无效» {«世» : Type u} {«境» : Type v} {«象» : Type w} {«表₁» : Type z} {«表₂» : Type z}
    (F : «道场» «世» «境») (Z₁ : «择压» «世» «表₁») (Z₂ : «择压» «世» «表₂»)
    (hCoarse : ∀ x y, Z₁.«偶» x = Z₁.«偶» y → Z₂.«偶» x = Z₂.«偶» y)
    {s₁ s₂ : «世»} (hMix : Z₁.«偶» s₁ = Z₁.«偶» s₂) (hDao : «道» F s₁) (hNotDao : ¬ «道» F s₂)
    (M : «心智» «世» «象») (hSel : «择所生» Z₂ M) :
    ¬ (M ⊨道[F]) :=
  «择盲不生见道» F Z₂ (hCoarse s₁ s₂ hMix) hDao hNotDao M hSel

/-- **迁择开明定理 (`intervention_shifts_selection_to_seeing`，`fiberDecode` 构造版)**：
从困于盲代理 `(s₁, s₂)` 的旧体制 `Z₁` 出发，只要提供细化 `Z₁.«偶»` 且在纤维上尊重 `«道» F` 的扩充界面 `q₂`
与合缘行动 `act`，即自动经 `fiberDecode q₂ («道» F)` 构造出对齐的新选择体制 `Z₂` 与新心智 `M₂`。 -/
theorem «迁择开明定理» {«世» : Type u} {«境» : Type v} {«表₁» : Type w} {«表₂» : Type z}
    (F : «道场» «世» «境») (Z₁ : «择压» «世» «表₁») (q₂ : «世» → «表₂»)
    (hRef : ∀ x y, q₂ x = q₂ y → Z₁.«偶» x = Z₁.«偶» y)
    {s₁ s₂ : «世»} (hMix : Z₁.«偶» s₁ = Z₁.«偶» s₂) (hDao : «道» F s₁) (hNotDao : ¬ «道» F s₂)
    (hFib : ∀ x y, q₂ x = q₂ y → «道» F x → «道» F y)
    (act : «世» → «世») (hAct : ∀ x, «道» F x → F.«缘» x (act x)) :
    let Z₂ : «择压» «世» «表₂» := { «偶» := q₂, «奖» := fiberDecode q₂ («道» F) }
    (∀ P : «世» → Prop, 闭[«择同» Z₁] P → 闭[«择同» Z₂] P) ∧
    (∀ (rew : «表₁» → Prop) («象» : Type w) (M₁ : «心智» «世» «象»),
      «择所生» { «偶» := Z₁.«偶», «奖» := rew } M₁ → ¬ (M₁ ⊨道[F])) ∧
    (Z₂.«偶» s₁ ≠ Z₂.«偶» s₂) ∧
    (∃ x y, Z₁.«偶» x = Z₁.«偶» y ∧ Z₂.«偶» x ≠ Z₂.«偶» y) ∧
    (∃ M₂ : «心智» «世» «表₂», «择所生» Z₂ M₂ ∧ (M₂ ⊨道[F])) := by
  intro Z₂
  have hExact : ∀ x, fiberDecode q₂ («道» F) (q₂ x) ↔ «道» F x :=
    (fiberDecode_exact_iff q₂ («道» F)).mpr hFib
  have hWideClosed : 闭[«择同» Z₂] (fun x => fiberDecode q₂ («道» F) (q₂ x)) := by
    intro x hx y hEq
    have hq : q₂ x = q₂ y := hEq
    exact hq ▸ hx
  have hSep := widening_refines_separates (AgreeCoarse := «择同» Z₁) (AgreeWide := «择同» Z₂)
    (PropU := «道» F) hRef hMix hDao hNotDao
    ⟨fun x => fiberDecode q₂ («道» F) (q₂ x), hWideClosed, hExact⟩
  let M₂ : «心智» «世» «表₂» :=
    { «观» := q₂, «认» := fiberDecode q₂ («道» F), «行» := act }
  refine ⟨hSep.1,
    fun rew _ M₁ hSel => «择盲不生见道» F { «偶» := Z₁.«偶», «奖» := rew } hMix hDao hNotDao M₁ hSel,
    hSep.2.2.1, hSep.2.2.2, ⟨M₂, fun _ => Iff.rfl, ⟨hExact, hAct⟩⟩⟩

/-- **外部见证端口升阶 (`witness_port_upgrade`)**：
直接接合 `Becoming.PremiseRecognition.witness_port_promotes_class3_to_class2`。 -/
theorem «见证端口升阶» (upStream : Nat → Nat) (drainMax : Nat) :
    MonitorSound (conePlantPremise drainMax) conePlantPortObs witnessPortMonitor ∧
    ∀ R₀ h t d, 1 ≤ h → drainMax < d t →
      d t + h ≤ (conePlantRun upStream R₀ drainMax d t).downReserve →
      0 < (conePlantRun upStream R₀ drainMax d (t + 1)).downReserve ∧
      RefutesBeforeCollapse (fun s => s.downReserve = 0) conePlantPortObs witnessPortMonitor
        (conePlantRun upStream R₀ drainMax d) :=
  let hW := witness_port_promotes_class3_to_class2 upStream drainMax
  ⟨hW.1, hW.2.1⟩

end «见道»
