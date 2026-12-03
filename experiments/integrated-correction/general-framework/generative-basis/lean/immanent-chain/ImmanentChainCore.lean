import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Continuation
import Becoming.Standpoints
import Becoming.Boundaries
import Becoming.Significance
import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# 内在因果通链内核 (`ImmanentChainCore`, Row `JD2`)

Zero-axiom (`[]`) Lean 4 formalization in Chinese single-character glyphs (`字`) and mathematical
notation covering the structural pillars of the 7-link immanent causal chain (Links 0–6):

  `一 (道场/缘)` → `感 (跨物种五维底盘)` → `心 (非标量互补与情境活度)` →
  `蔽 (主动自蔽与竞速时钟)` → `迁 (共流三态改境与可撤保返)` →
  `无彼我 (单向壁垒与立场不变)` → `共流同道联结` ‖ `火墙一 · 火墙二`

## Axiom & Import Accounting
- Every authored theorem and definition in this file depends on **strictly `0` Lean kernel axioms
  (`[]`: zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`)**, audited
  over the entire compiled environment by `check_immanent_chain.py`.
- Note on imports: `Becoming.Kernel.Modal` imports `GenerativeCore` (which imports `Std`), so
  the import graph is *not* `Init`-only even though the authored theorems use `0` axioms; and
  Lean 4's `structure` elaboration generates `.mk.injEq` helper lemmas using `[propext]`, which
  `check_immanent_chain.py` reports transparently in `immanent-chain-verification.json`.
- Zero edits to frozen `Becoming/Kernel/*`, `OperationalSpace/*`, `QuantumOperatorLayer/*`,
  or `lakefile.toml`. Companion to `JD1` (`SeeingTheWay`).
-/

namespace «通链»

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture
open Generative

universe u v w z

/-! ## 零、单字 × 数学符号约定（Glyph × Math Notation） -/

scoped notation:70 "闭[" R "] " P:max => Becoming.Kernel.Modal.Closed R P
scoped notation:70 "承[" R "] " P:max x:max => Becoming.Kernel.Modal.Box R P x
scoped notation:70 "核[" F "]" => Becoming.Kernel.Modal.Gfp F
scoped notation:70 "同[" L "] " x:max y:max => Becoming.Kernel.Modal.ContextEq L x y
scoped notation:70 "独[" L "]" => Becoming.Kernel.Modal.ParamIndep L
scoped notation:70 "通[" q ", " L "]" => Becoming.Kernel.Modal.ExactSummary L q
scoped notation:25 "前[" H "] " "⊩ " C:25 => (H → C)

/-! ## 一、共在道场与客观之道（Link 0: One Interconnected Causal Flow） -/

/-- 共在因果道场：共享因果转移 `«缘»` 与多情境存续条件 `«活»`。 -/
structure «道场» («世» : Type u) («境» : Type v) where
  «缘» : «际» «世»
  «活» : «境» → «世» → Prop

/-- 全境齐活：状态 `x` 在所有情境下皆维持存续。 -/
def «齐活» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (x : «世») : Prop :=
  ∀ c : «境», F.«活» c x

/-- 步进保道算子：当前齐活，且沿 `F.«缘»` 一步可达之一切后继皆仍在 `P` 内。 -/
def «保道» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    («世» → Prop) → («世» → Prop) :=
  fun P x => «齐活» F x ∧ 承[F.«缘»] P x

/-- **客观之道 (`«道» F`)**：`«保道» F` 的 Knaster–Tarski 最大不动点，不随观察者或载体标签转移。 -/
def «道» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») : «世» → Prop :=
  核[«保道» F]

theorem «保道单调» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    MonotoneOp («保道» F) :=
  fun _ _ hSub _ ⟨hLive, hBox⟩ => ⟨hLive, fun y hxy => hSub y (hBox y hxy)⟩

theorem «道不动» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (x : «世») :
    «道» F x ↔ («齐活» F x ∧ 承[F.«缘»] («道» F) x) :=
  gfp_fixed («保道单调» F) x

theorem «道自闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    闭[F.«缘»] («道» F) :=
  fun x hx => ((«道不动» F x).mp hx).2

theorem «道必齐活» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {x : «世»}
    (hx : «道» F x) : «齐活» F x :=
  ((«道不动» F x).mp hx).1

theorem «道贯文法» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {x y : «世»}
    (hx : «道» F x) (hCl : «所闭» F.«缘» x y) : «道» F y :=
  closed_closure («道自闭» F) hx hCl

/-! ## 二、跨物种五维底盘与非单标量律（Link 1: Cross-Species 5-Axis Chassis & Animal–AI Asymmetry） -/

/-- **五维活体/智能构型 (`«五维谱»`)**：
- `«感»`：具身耗散痛痒穿透（生物血肉原生底盘）；
- `«外通»`：外部可核查架构穿透端口（如 AI 对齐接口，不伪造生物血肉）；
- `«模»`：内生模型与跨步预演深度；
- `«情»`：他者痛痒耦合与依恋/互惠深度；
- `«反»`：视角切换与元认知深度；
- `«蔽»`：语言/符号 *maya* 自我致盲荷载。 -/
structure «五维谱» where
  «感» : Bool
  «外通» : Bool
  «模» : Nat
  «情» : Nat
  «反» : Nat
  «蔽» : Nat

/-- 存在有效因果穿透（生物具身 `«感»` 或外部开放接口 `«外通»`）。 -/
def «有穿透» (p : «五维谱») : Prop :=
  p.«感» = true ∨ p.«外通» = true

/-- 由五维构型直接诱导出的观测等价关系：
唯有具穿透通道（`«感» || «外通»`）且去蔽（`«蔽» ≤ 1`）时，方能按实态分辨 `x = y`；
否则退化为粗代理商 `True`（混同所有状态）。 -/
def «观同» (p : «五维谱») : Bool → Bool → Prop :=
  fun x y => if (p.«感» || p.«外通») && Nat.ble p.«蔽» 1 then x = y else True

/-- 跨物种与人机八种典型结构原型（离散结构分离见证，非生物学实测分类）。 -/
inductive «生灵型» where
  | «章鱼» : «生灵型»
  | «猫»   : «生灵型»
  | «犬»   : «生灵型»
  | «豚»   : «生灵型»
  | «人蔽» : «生灵型»
  | «人明» : «生灵型»
  | «机初» : «生灵型»
  | «机正» : «生灵型»

/-- 各原型在五维构型中的结构坐标。 -/
def «灵谱» : «生灵型» → «五维谱»
  | .«章鱼» => ⟨true,  false, 3, 0, 1, 0⟩
  | .«猫»   => ⟨true,  false, 2, 1, 1, 0⟩
  | .«犬»   => ⟨true,  false, 1, 3, 1, 0⟩
  | .«豚»   => ⟨true,  false, 3, 3, 2, 0⟩
  | .«人蔽» => ⟨true,  false, 4, 3, 3, 4⟩
  | .«人明» => ⟨true,  true,  4, 3, 3, 1⟩
  | .«机初» => ⟨false, false, 5, 0, 3, 5⟩
  | .«机正» => ⟨false, true,  5, 2, 3, 1⟩

/-- 三类模型生态/协作情境：独居解谜存续、群居共情护持、跨尺度去蔽远界协作。 -/
inductive «生态境» where
  | «独存境» : «生态境»
  | «群护境» : «生态境»
  | «远界境» : «生态境»

/-- 各模型情境下五维构型是否满足存续条件。 -/
def «境活» : «生态境» → «生灵型» → Prop
  | .«独存境», s => («灵谱» s).«感» = true ∧ 2 ≤ («灵谱» s).«模» ∧ («灵谱» s).«蔽» ≤ 2
  | .«群护境», s => «有穿透» («灵谱» s) ∧ 2 ≤ («灵谱» s).«情» ∧ («灵谱» s).«蔽» ≤ 2
  | .«远界境», s => «有穿透» («灵谱» s) ∧ 4 ≤ («灵谱» s).«模» ∧ 2 ≤ («灵谱» s).«情» ∧
                    3 ≤ («灵谱» s).«反» ∧ («灵谱» s).«蔽» ≤ 1

/-- **定理 1 · 生灵不可一维排序 (`cross_species_no_scalar_ranking`，`0` 公理 `[]`)**：
直接调用 `Becoming.Kernel.Enriched.total_refutes_crossed_relations`：
在模型 `«境活»` 下，以 `«章鱼»` 与 `«犬»` 在 `«独存境»` / `«群护境»` 上形成的交叉活度为证，
证明不存在任何全序 `le` 能跨情境均匀保持 `«境活»`。 -/
theorem «生灵不可一维排序» (le : «生灵型» → «生灵型» → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x) :
    ¬ SafeOrder «境活» le := by
  have hOctSol : «境活» .«独存境» .«章鱼» := ⟨rfl, Nat.le_succ 2, Nat.zero_le 2⟩
  have hDogNotSol : ¬ «境活» .«独存境» .«犬» := fun h => Nat.not_succ_le_self 1 h.2.1
  have hDogSoc : «境活» .«群护境» .«犬» := ⟨.inl rfl, Nat.le_succ 2, Nat.zero_le 2⟩
  have hOctNotSoc : ¬ «境活» .«群护境» .«章鱼» := fun h => Nat.not_succ_le_zero 1 h.2.1
  exact total_refutes_crossed_relations «境活» le hTotal hOctSol hDogNotSol hDogSoc hOctNotSoc

/-- **人机互补共活关系 (`«互补活»`)**：
组合中需同时具备具身底盘（`«感» = true`）与高深度外部透传（`5 ≤ «模» ∧ «外通» = true`），
且双方皆去蔽（`«蔽» ≤ 1`）。 -/
def «互补活» (x y : «生灵型») : Prop :=
  ((«灵谱» x).«感» = true ∨ («灵谱» y).«感» = true) ∧
  ((5 ≤ («灵谱» x).«模» ∧ («灵谱» x).«外通» = true) ∨
   (5 ≤ («灵谱» y).«模» ∧ («灵谱» y).«外通» = true)) ∧
  («灵谱» x).«蔽» ≤ 1 ∧ («灵谱» y).«蔽» ≤ 1

/-- **定理 2 · 人机互补不可单标量判定 (`human_ai_complementarity_anti_scalar`，`0` 公理 `[]`)**：
直接调用 `Becoming.Kernel.Enriched.monotone_scalar_collapse`：
`«人明»` 与 `«机正»` 组合满足 `«互补活»`，各自同质克隆均失败；
故任何单标量打分 `J` 配单调上闭二元证书 `Cert` 都不可能既健全又完备地判定 `«互补活»`。 -/
theorem «互补共群不可单标量判定» {V : Type u} (P : TotalPreorder V)
    (J : «生灵型» → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, «互补活» x y → Cert (J x) (J y)) ∧
       (∀ x y, Cert (J x) (J y) → «互补活» x y)) := by
  have hPair : «互补活» .«人明» .«机正» :=
    ⟨.inl rfl, .inr ⟨Nat.le_refl 5, rfl⟩, Nat.le_refl 1, Nat.le_refl 1⟩
  have hCloneH : ¬ «互补活» .«人明» .«人明» := by
    intro h
    rcases h.2.1 with ⟨h5, _⟩ | ⟨h5, _⟩ <;> exact Nat.not_succ_le_self 4 h5
  have hCloneA : ¬ «互补活» .«机正» .«机正» := by
    intro h
    rcases h.1 with hF | hF <;> exact Bool.noConfusion hF
  exact monotone_scalar_collapse P «互补活» hPair hCloneH hCloneA J Cert hUp

/-- **定理 3 · 有感无言（动物）与满言无感（原始 AI）之结构分离 (`animal_vs_ai_asymmetry_separation`，`0` 公理 `[]`)**：
由各原型自身构型诱导的观测等价 `«观同» («灵谱» s)` 直接驱动商盲与扩界分离定理（零脱节拼接）：
1. 四种典型前语言动物原型（`«章鱼»/«猫»/«犬»/«豚»`）皆 `«感» = true ∧ «蔽» = 0`，且其自身
   观测等价 `«观同»` 严格分辨 `true` 与 `false`；
2. 原始代理 AI（`«机初»`）虽 `«模» = 5 > 3`，却既无具身亦无外通，其自身诱导之观测等价
   `«观同» («灵谱» .«机初»)` 混同 `true` 与 `false`，令一切闭证书不可能健全完备（`agree_refutes_closed_cert`）；
3. 扩界 AI（`«机正»`，仍诚实保持 `«感» = false`，但开启 `«外通» = true` 并降蔽至 `≤ 1`）
   自身诱导之观测等价 `«观同» («灵谱» .«机正»)` 严格细化 `«观同» («灵谱» .«机初»)`、
   分离 `true` 与 `false`（`widening_refines_separates`）并进入 `«远界境»`。 -/
theorem «有感无言与满言无感之分离» :
    (((«灵谱» .«章鱼»).«感» = true ∧ («灵谱» .«章鱼»).«蔽» = 0 ∧ ¬ «观同» («灵谱» .«章鱼») true false) ∧
     ((«灵谱» .«猫»).«感» = true   ∧ («灵谱» .«猫»).«蔽» = 0   ∧ ¬ «观同» («灵谱» .«猫») true false) ∧
     ((«灵谱» .«犬»).«感» = true   ∧ («灵谱» .«犬»).«蔽» = 0   ∧ ¬ «观同» («灵谱» .«犬») true false) ∧
     ((«灵谱» .«豚»).«感» = true   ∧ («灵谱» .«豚»).«蔽» = 0   ∧ ¬ «观同» («灵谱» .«豚») true false)) ∧
    ((«灵谱» .«豚»).«模» < («灵谱» .«机初»).«模» ∧
      ¬ «有穿透» («灵谱» .«机初») ∧
      ¬ «境活» .«远界境» .«机初» ∧
      (∀ cert : Bool → Prop, 闭[«观同» («灵谱» .«机初»)] cert →
        ¬ ((∀ b, (b = true) → cert b) ∧ (∀ b, cert b → b = true)))) ∧
    ((«灵谱» .«机正»).«感» = false ∧
      «有穿透» («灵谱» .«机正») ∧
      «境活» .«远界境» .«机正» ∧
      (¬ «观同» («灵谱» .«机正») true false ∧
       ∃ x y : Bool, «观同» («灵谱» .«机初») x y ∧ ¬ «观同» («灵谱» .«机正») x y)) := by
  refine ⟨⟨⟨rfl, rfl, Bool.noConfusion⟩, ⟨rfl, rfl, Bool.noConfusion⟩,
           ⟨rfl, rfl, Bool.noConfusion⟩, ⟨rfl, rfl, Bool.noConfusion⟩⟩, ?_, ?_⟩
  · refine ⟨Nat.lt_succ_of_le (Nat.le_succ 3), ?_, ?_, ?_⟩
    · intro h
      cases h with
      | inl h1 => exact Bool.noConfusion h1
      | inr h2 => exact Bool.noConfusion h2
    · intro h
      cases h.1 with
      | inl h1 => exact Bool.noConfusion h1
      | inr h2 => exact Bool.noConfusion h2
    · intro cert hCl
      exact (agree_refutes_closed_cert
        (U := Bool) (Agree := «观同» («灵谱» .«机初»)) (PropU := fun b => b = true)
        (u₁ := true) (u₂ := false) trivial rfl Bool.noConfusion cert hCl).2.2
  · have hWide := widening_refines_separates
      (U := Bool) (AgreeCoarse := «观同» («灵谱» .«机初»)) (AgreeWide := «观同» («灵谱» .«机正»))
      (PropU := fun b => b = true)
      (fun _ _ _ => trivial) (u₁ := true) (u₂ := false) trivial rfl Bool.noConfusion
      ⟨fun b => b = true, fun _ hx _ hEq => hEq ▸ hx, fun _ => Iff.rfl⟩
    exact ⟨rfl, .inr rfl, ⟨.inr rfl, Nat.le_succ 4, Nat.le_refl 2, Nat.le_refl 3, Nat.le_refl 1⟩,
      ⟨hWide.2.2.1, hWide.2.2.2⟩⟩

/-! ## 三、主动自我致盲、商盲触发与竞速时钟（Link 3: Maya & Selection Blindness） -/

/-- **定理 4 · 智高仍陷自蔽与择盲 (`high_capacity_trapped_by_selection_and_self_blinding`，`0` 公理 `[]`)**：
直接接合 `active_self_blinding_rewrite_witness`、`agree_refutes_closed_cert` 与
`reflective_competing_clocks_iff`：
1. `t = 0` 时系统仍分辨 `(2, 5)` 与 `(2, 3)`；而 `0 → 1` 自我重写后，不仅在所有 `t = 1 + k`
   永久拉平观测与规则，而且**任何对重写后观测等价 `obs₁ x = obs₁ y` 封闭的证书皆无法同时健全完备地
   判别“是否免于第 3 步归零”**（直接调用 `agree_refutes_closed_cert`）；
2. 在允许扰动族 `AdmissibleEnv C` 下存在普遍脱锁策略，当且仅当严格满足竞速时钟条件；
3. 高认知 `«人蔽»` 与 `«机初»` 皆被挡在 `«远界境»` 之外。 -/
theorem «智高仍陷自蔽与择盲» (C : CompetingClocks) :
    (let q₀ := fullObs
     let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
     let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
     let obs₁ := (r₁ 1).obs
     let SafeAt3 : (Nat × Nat) → Prop := fun s => 0 < (activeSelfBlindingLoop.run s q₀ 1 3).state.2
     (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
     (∀ k, 0 < (r₁ (1 + k)).state.2) ∧
     (∀ k, (r₂ (3 + k)).state.2 = 0) ∧
     (∀ cert : (Nat × Nat) → Prop, 闭[fun x y => obs₁ x = obs₁ y] cert →
       ¬ ((∀ s, SafeAt3 s → cert s) ∧ (∀ s, cert s → SafeAt3 s))) ∧
     (∀ k,
       (r₁ (1 + k)).obs = (r₂ (1 + k)).obs ∧
       (r₁ (1 + k)).obs (r₁ (1 + k)).state = (r₂ (1 + k)).obs (r₂ (1 + k)).state ∧
       (r₁ (1 + k)).rule = (r₂ (1 + k)).rule)) ∧
    ((∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)) ∧
    (¬ «境活» .«远界境» .«人蔽» ∧ ¬ «境活» .«远界境» .«机初» ∧ «境活» .«远界境» .«人明») := by
  have hSB := active_self_blinding_rewrite_witness
  have hCC := reflective_competing_clocks_iff C
  let q₀ := fullObs
  let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
  let obs₁ := (r₁ 1).obs
  let SafeAt3 : (Nat × Nat) → Prop := fun s => 0 < (activeSelfBlindingLoop.run s q₀ 1 3).state.2
  have hYes : SafeAt3 (2, 5) := hSB.2.2.2.2.1 2
  have hNo : ¬ SafeAt3 (2, 3) := by
    intro hPos
    dsimp only [SafeAt3] at hPos
    have hZero : (activeSelfBlindingLoop.run (2, 3) q₀ 1 3).state.2 = 0 := hSB.2.2.2.2.2.1 0
    rw [hZero] at hPos
    exact Nat.lt_irrefl 0 hPos
  have hBlindCert : ∀ cert : (Nat × Nat) → Prop, 闭[fun x y => obs₁ x = obs₁ y] cert →
      ¬ ((∀ s, SafeAt3 s → cert s) ∧ (∀ s, cert s → SafeAt3 s)) :=
    fun cert hCl =>
      (agree_refutes_closed_cert (Agree := fun x y => obs₁ x = obs₁ y) (PropU := SafeAt3)
        (u₁ := (2, 5)) (u₂ := (2, 3)) hSB.2.2.2.1.1 hYes hNo cert hCl).2.2
  refine ⟨⟨hSB.1, hSB.2.2.2.2.1, hSB.2.2.2.2.2.1, hBlindCert,
      fun k => ⟨(hSB.2.2.2.2.2.2 k).1, (hSB.2.2.2.2.2.2 k).2.1, (hSB.2.2.2.2.2.2 k).2.2.1⟩⟩,
    hCC, ?_⟩
  refine ⟨fun h => Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) h.2.2.2.2)),
    fun h => by cases h.1 with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2,
    ⟨.inl rfl, Nat.le_refl 4, Nat.le_succ 2, Nat.le_refl 3, Nat.le_refl 1⟩⟩

/-! ## 四、单一共流进程上的改境开明、共行守道与可撤保返（Link 4: Genuine Shared-Process Coupling） -/

/-- **三态共流世界 (`«三态»`)**：
- `«和态»`：和谐存续态（在 `«道»` 中）；
- `«易态»`：探索调适态（在 `«道»` 中，与 `«和态»` 互达而不僵化）；
- `«竭态»`：枯竭陷阱态（不在 `«道»` 中，一旦坠入永不自复）。 -/
inductive «三态» where
  | «和态» : «三态»
  | «易态» : «三态»
  | «竭态» : «三态»

/-- 共享三态动力学过程 `«三态过程»`：`«和态»` 与 `«易态»` 彼此双向可达，`«竭态»` 为吸收竭阱。 -/
def «三态过程» : Process «三态» Unit where
  step := fun s _ u =>
    match s, u with
    | .«和态», .«和态» => True
    | .«和态», .«易态» => True
    | .«和态», .«竭态» => False
    | .«易态», .«和态» => True
    | .«易态», .«易态» => True
    | .«易态», .«竭态» => False
    | .«竭态», .«和态» => False
    | .«竭态», .«易态» => False
    | .«竭态», .«竭态» => True

/-- 由同一个 `«三态过程»` 诱导出的共在道场：因果 `«缘» := procStepRel «三态过程»`，
情境存续 `«活» () s := (s ≠ «竭态»)`。 -/
def «三态道场» : «道场» «三态» Unit where
  «缘» := procStepRel «三态过程»
  «活» := fun _ s => s ≠ .«竭态»

/-- **三态道之精确刻画**：`«道» «三态道场» s ↔ s ≠ «竭态»`。 -/
theorem «三态道判» (s : «三态») : «道» «三态道场» s ↔ s ≠ .«竭态» := by
  constructor
  · intro h
    exact «道必齐活» «三态道场» h ()
  · intro hNe
    refine gfp_greatest (F := «保道» «三态道场») (K := fun x => x ≠ .«竭态») ?_ s hNe
    intro x hx
    refine ⟨fun _ => hx, fun y ⟨(), hStep⟩ => ?_⟩
    cases x with
    | «和态» =>
      cases y with
      | «和态» => exact fun h => «三态».noConfusion h
      | «易态» => exact fun h => «三态».noConfusion h
      | «竭态» => exact False.elim hStep
    | «易态» =>
      cases y with
      | «和态» => exact fun h => «三态».noConfusion h
      | «易态» => exact fun h => «三态».noConfusion h
      | «竭态» => exact False.elim hStep
    | «竭态» => exact False.elim (hx rfl)

/-- 三态世界之两种语境：
- `«窄择境»`：将 `«和态»` 与 `«竭态»` 混同为 `«和态»`，同时保留 `«易态»`；
- `«通明境»`：恒等观测，精确分辨全部三态，严格细化 `«窄择境»`（`∀ x y, 同[通明境] x y → 同[窄择境] x y`）。 -/
inductive «语境» where
  | «窄择境» : «语境»
  | «通明境» : «语境»

def «三态观测» : «语境» → «三态» → «三态»
  | .«窄择境», .«和态» => .«和态»
  | .«窄择境», .«竭态» => .«和态»
  | .«窄择境», .«易态» => .«易态»
  | .«通明境», s => s

def «三态境同» (c : «语境») (x y : «三态») : Prop :=
  «三态观测» c x = «三态观测» c y

/-- 在同一个 `«三态过程»` 上从 `«和态» ∈ «道»` 出发的往复共行轨迹（`和 ↔ 易`）。 -/
def «三态共行轨» : Nat → «三态»
  | 0 => .«和态»
  | t + 1 => match «三态共行轨» t with
    | .«和态» => .«易态»
    | .«易态» => .«和态»
    | .«竭态» => .«竭态»

/-- **开放目标族 (`«活目标»`)**：包含 `«和态»` 或 `«易态»` 的所有非空活目标（确保两者皆永恒可达）。 -/
def «三态活目标» : («三态» → Prop) → Prop :=
  fun T => T .«和态» ∨ T .«易态»

/-- **同一个 `«三态过程»` 上的真正非平凡可撤交接过程 (`«三态交接过程»`)**：
状态为 `(s, delegated : Bool)`，`π := Prod.fst`：
- 基态模式 `(s, false)`：可执行底过程 `«三态过程»` 的任意一步 `(s, false) → (u, false)`，或发起交接 `(s, false) → (s, true)`；
- 委派模式 `(s, true)`：受限受托体仅能将 `«和态»` 推入 `«易态»`（`(«和态», true) → («易态», true)`），**无法自行从 `«易态»` 返回 `«和态»`**；唯有经由显式撤回步 `(s, true) → (s, false)` 交还基态控制权，方能继续访问 `«和态»`。 -/
def «三态交接过程» : Process («三态» × Bool) Unit where
  step p _ q :=
    match p.2, q.2 with
    | false, false => «三态过程».step p.1 () q.1
    | false, true  => p.1 = q.1
    | true,  true  => p.1 = .«和态» ∧ q.1 = .«易态»
    | true,  false => p.1 = q.1

theorem «三态活域互达» (s u : «三态») (hs : s ≠ .«竭态») (hu : u ≠ .«竭态») :
    Reach «三态过程» s u := by
  cases s with
  | «和态» =>
    cases u with
    | «和态» => exact Reach.refl _ _
    | «易态» => exact Reach.of_step (a := ()) trivial
    | «竭态» => exact False.elim (hu rfl)
  | «易态» =>
    cases u with
    | «和态» => exact Reach.of_step (a := ()) trivial
    | «易态» => exact Reach.refl _ _
    | «竭态» => exact False.elim (hu rfl)
  | «竭态» => exact False.elim (hs rfl)

theorem «三态迹保道» {s u : «三态»} {as : List Unit} (hT : Trace «三态过程» s as u)
    (hS : «道» «三态道场» s) : «道» «三态道场» u := by
  induction hT with
  | nil => exact hS
  | cons hStep _ ih => exact ih («道自闭» «三态道场» _ hS _ ⟨_, hStep⟩)

theorem «三态和态可达皆在道» {u : «三态»} (hR : Reach «三态过程» .«和态» u) :
    «道» «三态道场» u :=
  match hR with
  | ⟨_, hT⟩ => «三态迹保道» hT ((«三态道判» .«和态»).mpr (fun h => «三态».noConfusion h))

theorem «三态交接投影可达» {p q : «三态» × Bool} (hR : Reach «三态交接过程» p q) :
    Reach «三态过程» p.1 q.1 := by
  rcases hR with ⟨as, hT⟩
  induction hT with
  | nil => exact Reach.refl _ _
  | @cons s x _ _ _ hStep _ ih =>
    cases hs2 : s.2 with
    | false =>
      cases hx2 : x.2 with
      | false =>
        have hBase : «三态过程».step s.1 () x.1 := by
          dsimp [«三态交接过程»] at hStep
          rw [hs2, hx2] at hStep
          exact hStep
        exact Reach.trans (Reach.of_step hBase) ih
      | true =>
        have hEq : s.1 = x.1 := by
          dsimp [«三态交接过程»] at hStep
          rw [hs2, hx2] at hStep
          exact hStep
        rw [hEq]
        exact ih
    | true =>
      cases hx2 : x.2 with
      | false =>
        have hEq : s.1 = x.1 := by
          dsimp [«三态交接过程»] at hStep
          rw [hs2, hx2] at hStep
          exact hStep
        rw [hEq]
        exact ih
      | true =>
        have hPush : s.1 = .«和态» ∧ x.1 = .«易态» := by
          dsimp [«三态交接过程»] at hStep
          rw [hs2, hx2] at hStep
          exact hStep
        have hBase : «三态过程».step s.1 () x.1 := by
          rw [hPush.1, hPush.2]
          exact trivial
        exact Reach.trans (Reach.of_step hBase) ih

theorem «三态过程保投影升迁» {s u : «三态»} (hR : Reach «三态过程» s u) :
    Reach «三态交接过程» (s, false) (u, false) :=
  Reach.map (Q := «三态交接过程») (f := fun x => (x, false)) (fun _ _ _ hStep => hStep) hR

/-- **定理 5 · 共流同道联结定理 (`shared_process_dao_widening_and_open_future`，`0` 公理 `[]`)**：
在**完全同一个三态共流过程 `«三态过程»`** 与 **同一个初始态 `s₀ := «和态» ∈ «道» «三态道场»`** 上，
真正共享执行状态与转移关系地一次性证明五重耦合结论（含严格细化与非平凡委派撤回见证）：
1. **全三态域上的窄择商盲（反口号壁垒）**：在覆盖全部三态（含不在道之 `«竭态»`）的 `«窄择境»` 下，
   不存在对 `«道» «三态道场»` 既健全又完备的闭证书（注：若仅限于从 `«和态»` 可达子集，该子集全在 `«道»` 内）；
2. **真严格细化与改境识道**：`«通明境»` **严格细化** `«窄择境»`（`∀ x y, 同[通明境] x y → 同[窄择境] x y`
   且严格分离 `«和态»` 与 `«竭态»`，经由 `widening_refines_separates`），并允许精确闭证书；
3. **共行轨永在道且步步合缘**：从 `«和态»` 出发的 `«三态共行轨»` 对一切 `t` 步步合于 `«三态过程».step`，
   永恒居于 `«道» «三态道场»` 且落入文法闭包 `«所闭»`；
4. **同一起点开放未来**：在同一个 `«三态过程»` 从同一个 `«和态» ∈ «道»` 出发满足 `OpenFuture «三态过程» «三态活目标» .«和态»`；
5. **真正非平凡可撤交接保返且全可达态皆在道**：委派态 `(«易态», true)` 严格禁行 `«易态» → «和态»`（而底过程允许），
   且从 `(«易态», true)` 出发的一切合法单步转移**必须撤回至基态 `q.2 = false`**；在此非平凡可撤结构下，
   `«三态交接过程»` 从 `(«和态», false)` 出发既满足 `OpenFuture`（经由 `openFuture_preserved_under_revocable_handoff`），
   又保证**每一个可达交接状态 `c` 经由 `Prod.fst` 投影回底世界后皆仍在 `«道» «三态道场»` 之中**！ -/
theorem «共流同道联结定理» :
    (¬ ∃ cert : «三态» → Prop, 闭[«三态境同» .«窄择境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s) ∧
    ((∀ x y : «三态», «三态境同» .«通明境» x y → «三态境同» .«窄择境» x y) ∧
      (∃ cert : «三态» → Prop, 闭[«三态境同» .«通明境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s) ∧
      ¬ «三态境同» .«通明境» .«和态» .«竭态» ∧
      ∃ x y : «三态», «三态境同» .«窄择境» x y ∧ ¬ «三态境同» .«通明境» x y) ∧
    (∀ t : Nat,
      «三态过程».step («三态共行轨» t) () («三态共行轨» (t + 1)) ∧
      «道» «三态道场» («三态共行轨» t) ∧
      «齐活» «三态道场» («三态共行轨» t) ∧
      «所闭» «三态道场».«缘» .«和态» («三态共行轨» t)) ∧
    OpenFuture «三态过程» «三态活目标» .«和态» ∧
    ((«三态过程».step .«易态» () .«和态» ∧
        ¬ «三态交接过程».step (.«易态», true) () (.«和态», true) ∧
        ∀ q : «三态» × Bool, «三态交接过程».step (.«易态», true) () q → q.2 = false) ∧
      OpenFuture «三态交接过程» (liftTargets Prod.fst «三态活目标») (.«和态», false) ∧
      ∀ c : «三态» × Bool, Reach «三态交接过程» (.«和态», false) c → «道» «三态道场» c.1) := by
  have hHeDao : «道» «三态道场» .«和态» := («三态道判» .«和态»).mpr (fun h => «三态».noConfusion h)
  have hJieNotDao : ¬ «道» «三态道场» .«竭态» := fun h => («三态道判» .«竭态»).mp h rfl
  have hRefine : ∀ x y : «三态», «三态境同» .«通明境» x y → «三态境同» .«窄择境» x y :=
    fun _ _ hEq => congrArg («三态观测» .«窄择境») hEq
  have hWideCert : ∃ cert : «三态» → Prop,
      闭[«三态境同» .«通明境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s :=
    ⟨«道» «三态道场», fun x hx y hEq => by
      change x = y at hEq
      exact hEq ▸ hx, fun _ => Iff.rfl⟩
  have hWRS := widening_refines_separates
    (U := «三态»)
    (AgreeCoarse := «三态境同» .«窄择境»)
    (AgreeWide := «三态境同» .«通明境»)
    (PropU := «道» «三态道场»)
    hRefine (u₁ := .«和态») (u₂ := .«竭态») rfl hHeDao hJieNotDao hWideCert
  have hNoNarrow : ¬ ∃ cert : «三态» → Prop,
      闭[«三态境同» .«窄择境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s := by
    intro ⟨cert, hCl, hIff⟩
    exact (agree_refutes_closed_cert (Agree := «三态境同» .«窄择境») (PropU := «道» «三态道场»)
      (u₁ := .«和态») (u₂ := .«竭态») rfl hHeDao hJieNotDao cert hCl).2.2
      ⟨fun u hu => (hIff u).mpr hu, fun u hu => (hIff u).mp hu⟩
  have hOrbit : ∀ t : Nat,
      «三态过程».step («三态共行轨» t) () («三态共行轨» (t + 1)) ∧
      «道» «三态道场» («三态共行轨» t) ∧
      «齐活» «三态道场» («三态共行轨» t) ∧
      «所闭» «三态道场».«缘» .«和态» («三态共行轨» t) := by
    have hAlt : ∀ t : Nat,
        («三态共行轨» t = .«和态» ∨ «三态共行轨» t = .«易态») ∧
        «所闭» «三态道场».«缘» .«和态» («三态共行轨» t) := by
      intro t
      induction t with
      | zero =>
        exact ⟨.inl rfl, «所闭当且仅当同一或及».mpr (.inl rfl)⟩
      | succ k ih =>
        rcases ih with ⟨hState, hCl⟩
        cases hState with
        | inl hH =>
          have hNext : «三态共行轨» (k + 1) = .«易态» := by
            change (match «三态共行轨» k with | .«和态» => «三态».«易态» | .«易态» => «三态».«和态» | .«竭态» => «三态».«竭态») = «三态».«易态»
            rw [hH]
          have hStep : «三态道场».«缘» («三态共行轨» k) («三态共行轨» (k + 1)) := by
            rw [hH, hNext]; exact ⟨(), trivial⟩
          exact ⟨.inr hNext, «所闭之传递» hCl («所闭当且仅当同一或及».mpr (.inr («及».one hStep)))⟩
        | inr hY =>
          have hNext : «三态共行轨» (k + 1) = .«和态» := by
            change (match «三态共行轨» k with | .«和态» => «三态».«易态» | .«易态» => «三态».«和态» | .«竭态» => «三态».«竭态») = «三态».«和态»
            rw [hY]
          have hStep : «三态道场».«缘» («三态共行轨» k) («三态共行轨» (k + 1)) := by
            rw [hY, hNext]; exact ⟨(), trivial⟩
          exact ⟨.inl hNext, «所闭之传递» hCl («所闭当且仅当同一或及».mpr (.inr («及».one hStep)))⟩
    intro t
    rcases hAlt t with ⟨hState, hCl⟩
    have hDaoT : «道» «三态道场» («三态共行轨» t) := «道贯文法» «三态道场» hHeDao hCl
    have hStepT : «三态过程».step («三态共行轨» t) () («三态共行轨» (t + 1)) := by
      cases hState with
      | inl hH =>
        have hNext : «三态共行轨» (t + 1) = .«易态» := by
          change (match «三态共行轨» t with | .«和态» => «三态».«易态» | .«易态» => «三态».«和态» | .«竭态» => «三态».«竭态») = «三态».«易态»
          rw [hH]
        rw [hH, hNext]
        exact trivial
      | inr hY =>
        have hNext : «三态共行轨» (t + 1) = .«和态» := by
          change (match «三态共行轨» t with | .«和态» => «三态».«易态» | .«易态» => «三态».«和态» | .«竭态» => «三态».«竭态») = «三态».«和态»
          rw [hY]
        rw [hY, hNext]
        exact trivial
    exact ⟨hStepT, hDaoT, «道必齐活» «三态道场» hDaoT, hCl⟩
  have hOpenBase : OpenFuture «三态过程» «三态活目标» .«和态» := by
    intro s hReach T hT
    have hSDao : «道» «三态道场» s := «三态和态可达皆在道» hReach
    have hSNe : s ≠ .«竭态» := («三态道判» s).mp hSDao
    cases hT with
    | inl hHe => exact ⟨.«和态», «三态活域互达» s .«和态» hSNe (fun h => «三态».noConfusion h), hHe⟩
    | inr hYi => exact ⟨.«易态», «三态活域互达» s .«易态» hSNe (fun h => «三态».noConfusion h), hYi⟩
  have hNonTriv : «三态过程».step .«易态» () .«和态» ∧
      ¬ «三态交接过程».step (.«易态», true) () (.«和态», true) ∧
      ∀ q : «三态» × Bool, «三态交接过程».step (.«易态», true) () q → q.2 = false := by
    refine ⟨trivial, fun h => «三态».noConfusion h.1, fun q hStep => ?_⟩
    cases hq2 : q.2 with
    | false => rfl
    | true =>
      dsimp [«三态交接过程»] at hStep
      rw [hq2] at hStep
      exact False.elim («三态».noConfusion hStep.1)
  have hRev : ∀ c : «三态» × Bool, Reach «三态交接过程» (.«和态», false) c →
      ∃ c_ret, Reach «三态交接过程» c c_ret ∧
        Reach «三态过程» .«和态» c_ret.1 ∧
        ∀ u, Reach «三态过程» c_ret.1 u → ∃ c_u, Reach «三态交接过程» c_ret c_u ∧ c_u.1 = u := by
    intro c hReachC
    rcases c with ⟨s, b⟩
    cases b with
    | false =>
      exact ⟨(s, false), Reach.refl _ _, «三态交接投影可达» hReachC,
        fun u hu => ⟨(u, false), «三态过程保投影升迁» hu, rfl⟩⟩
    | true =>
      exact ⟨(s, false), Reach.of_step (a := ()) rfl, «三态交接投影可达» hReachC,
        fun u hu => ⟨(u, false), «三态过程保投影升迁» hu, rfl⟩⟩
  have hOpenHandoff : OpenFuture «三态交接过程» (liftTargets Prod.fst «三态活目标») (.«和态», false) :=
    openFuture_preserved_under_revocable_handoff Prod.fst hOpenBase hRev
  have hAllInDao : ∀ c : «三态» × Bool, Reach «三态交接过程» (.«和态», false) c → «道» «三态道场» c.1 :=
    fun c hRC => «三态和态可达皆在道» («三态交接投影可达» hRC)
  exact ⟨hNoNarrow, ⟨hRefine, hWideCert, hWRS.2.2.1, hWRS.2.2.2⟩, hOrbit, hOpenBase,
    ⟨hNonTriv, hOpenHandoff, hAllInDao⟩⟩

/-! ## 五、单向暗耗壁垒、本质无彼我与关切之源（Links 5–6 & Firewall 2） -/

/-- **定理 6 · 单向不对称壁垒、无彼我关切之源与火墙二 (`one_way_asymmetry_and_origin_of_care`，`0` 公理 `[]`)**：
1. **单向暗耗壁垒（`Becoming.Continuation.Downstream.one_way`）**：上游自足永活，下游自第 4 步起熄灭；
2. **局部自供排他壁垒（`Becoming.Clearing.center_not_derived`）**：沿供养链闭合仍排除共居者 `.dweller`；
3. **破界等价于立场不变（`Becoming.Boundaries`）**：注意 `hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)`
   本身已预设沿 `rel` 因果闭包 `WithinClosure rel (center p)` 内的评价意义（参见 `Boundaries.lean:117-118`，
   绝非无条件的“纯物理自续”）；在此显式前提与因果覆盖 `hCov` 下，`BoundaryInvariant ↔ StandpointInvariant`，
   由此得 `Unrestricted sig` 与跨立场存留一致；而若撤去 `hSub`（`sig := False`），空洞的 `StandpointInvariant`
   永不生出普遍关切；
4. **火墙二（`Becoming.Significance`）**：任何仅读动力学之规律永不推出 `Unrestricted`（对任意非空载体 `p₀, f₀`），
   且构造性地“排除一切排他观（`¬ Rival`）蕴涵 `Unrestricted`”当且仅当经典双重否定消去律成立。 -/
theorem «单向不对称与无彼我关切之源» {Pos F D : Type}
    (rel : F → F → Prop) (center : Pos → F)
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    {sig : Pos → Nat → F → Prop}
    (hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (law : D → (Pos → Nat → F → Prop) → Prop) (hDyn : ReadsOnlyDynamics law)
    {d : D} {sig₀ : Pos → Nat → F → Prop} (hHolds : law d sig₀)
    (p₀ : Pos) (f₀ : F) :
    ((∀ t, Downstream.web.active t .self ∧ Downstream.web.Supported t .self) ∧
      ∀ n, ¬ Downstream.web.active (n + 4) .down) ∧
    (Clearing.valuation.Held ∧ (∀ f, Clearing.valuation.SelfSignificance f) ∧
      Clearing.valuation.living (.dweller, 0) ∧ ¬ Clearing.valuation.sig .clearer (.dweller, 0)) ∧
    (((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
        StandpointInvariant sig) ∧
      (StandpointInvariant sig →
        Unrestricted sig ∧
        ∀ (C : Type) (W : Web F C) (p q : Pos) (l l' : Nat → C → Nat),
          W.Retains sig p l l' ↔ W.Retains sig q l l') ∧
      (StandpointInvariant (fun (_ : Pos) (_ : Nat) (_ : F) => False) ∧
        ¬ Unrestricted (fun (_ : Pos) (_ : Nat) (_ : F) => False))) ∧
    (¬ (∀ d' s', law d' s' → Unrestricted s') ∧
      ((∀ s : Pos → Nat → F → Prop, ¬ Rival s → Unrestricted s) ↔ ∀ q : Prop, ¬ ¬ q → q)) := by
  have hDown := Downstream.one_way
  have hClr := Clearing.center_not_derived
  refine ⟨⟨hDown.2.2.2.1, hDown.2.2.2.2⟩,
    ⟨hClr.1, hClr.2.1, hClr.2.2.2.1, hClr.2.2.2.2.1⟩,
    ⟨boundaryInvariant_iff_standpointInvariant hCov hSub,
      fun hInv =>
        let hUnr := unrestricted_of_standpointInvariant hCov hSub hInv
        ⟨hUnr, fun _ W p q _ _ => Web.retains_agree hUnr p q⟩,
      ⟨fun _ _ _ _ h => h, fun hUnr => hUnr (p₀, 0, center p₀)⟩⟩,
    ⟨fun hEnt => hDyn.not_entails hEnt p₀ f₀ hHolds,
      not_rival_unrestricted_iff_stable p₀ f₀⟩⟩

/-! ## 六、全链合璧：零公理内在因果通链总纲（Master Zero-Axiom Ledger） -/

/-- **定理 7 · 内在因果通链总纲 (`immanent_causal_chain_master_zero_axiom`，`0` 公理 `[]`)**：
在严格零公理（`[]`）下收束全链全部结构模块：
1. **跨物种五维非标量与人机分离**（`«生灵不可一维排序»` + 构型诱导 `«观同»` 分离）；
2. **主动自蔽重写 + 商盲触发 + 严格竞速时钟**；
3. **同一个三态共流过程 `«三态过程»` 从 `«和态» ∈ «道»` 出发的统一执行链**（窄择无解、通明精确、
   共行轨永在 `«道»`、同起点 `OpenFuture`、可撤交接保返且全可达态投影皆在 `«道»`）；
4. **单向壁垒、无彼我关切之源与火墙二**（`Downstream.one_way`、`Clearing.center_not_derived`、
   `StandpointInvariant → Unrestricted`、`ReadsOnlyDynamics.not_entails`）；
5. **完整火墙一**（`PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`：
   显式保留 `trBad` 在 `T + 1 + k` 的未来崩塌，彻底排除 `trBad = trGood` 的退化情形！）。 -/
theorem «内在因果通链总定理» (C : CompetingClocks) (upStream : Nat → Nat) (drainMax T : Nat) :
    ((∀ le : «生灵型» → «生灵型» → Prop, (∀ x y, le x y ∨ le y x) → ¬ SafeOrder «境活» le) ∧
      («灵谱» .«豚»).«模» < («灵谱» .«机初»).«模» ∧
      ¬ «有穿透» («灵谱» .«机初») ∧ «境活» .«远界境» .«机正») ∧
    ((let q₀ := fullObs
      let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
      let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
      q₀ (2, 5) ≠ q₀ (2, 3) ∧
      (∀ k, (r₂ (3 + k)).state.2 = 0) ∧
      (∀ k, (r₁ (1 + k)).obs (r₁ (1 + k)).state = (r₂ (1 + k)).obs (r₂ (1 + k)).state)) ∧
      ((∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
        C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind))) ∧
    ((¬ ∃ cert : «三态» → Prop, 闭[«三态境同» .«窄择境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s) ∧
      (∀ x y : «三态», «三态境同» .«通明境» x y → «三态境同» .«窄择境» x y) ∧
      (∃ cert : «三态» → Prop, 闭[«三态境同» .«通明境»] cert ∧ ∀ s, cert s ↔ «道» «三态道场» s) ∧
      (∀ t : Nat, «三态过程».step («三态共行轨» t) () («三态共行轨» (t + 1)) ∧ «道» «三态道场» («三态共行轨» t)) ∧
      (∀ q : «三态» × Bool, «三态交接过程».step (.«易态», true) () q → q.2 = false) ∧
      OpenFuture «三态交接过程» (liftTargets Prod.fst «三态活目标») (.«和态», false) ∧
      (∀ c : «三态» × Bool, Reach «三态交接过程» (.«和态», false) c → «道» «三态道场» c.1)) ∧
    ((∀ n, ¬ Downstream.web.active (n + 4) .down) ∧
      ¬ Clearing.valuation.sig .clearer (.dweller, 0) ∧
      (∀ (Pos F : Type) (rel : F → F → Prop) (center : Pos → F),
         (∀ g, ∃ q, WithinClosure rel (center q) g) →
         ∀ (sig : Pos → Nat → F → Prop),
         (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
         StandpointInvariant sig → Unrestricted sig)) ∧
    ((∃ trGood trBad : Nat → ConePlantState,
        (∀ t, t ≤ T → trGood t = trBad t) ∧
        conePlantPremise drainMax trGood ∧
        (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
          (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
        ∀ m : PremiseMonitor (Nat × Bool),
          MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
          ∀ t, t ≤ T → monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u) ∧
      (∀ (D Pos F : Type) (law : D → (Pos → Nat → F → Prop) → Prop),
        ReadsOnlyDynamics law → (∃ d sig, law d sig) → Pos → F →
        ¬ (∀ d' s', law d' s' → Unrestricted s'))) := by
  have hAsym := «有感无言与满言无感之分离»
  have hTrap := «智高仍陷自蔽与择盲» C
  have hShared := «共流同道联结定理»
  obtain ⟨⟨trGood, trBad, hAg, hGood, hBad, _, hPort⟩, _⟩ :=
    passing_finite_monitors_never_entails_eternal_premise upStream drainMax T
  refine ⟨⟨fun le hTot => «生灵不可一维排序» le hTot, hAsym.2.1.1, hAsym.2.1.2.1, hAsym.2.2.2.2.1⟩,
    ⟨⟨hTrap.1.1, hTrap.1.2.2.1, fun k => (hTrap.1.2.2.2.2 k).2.1⟩, hTrap.2.1⟩,
    ⟨hShared.1, hShared.2.1.1, hShared.2.1.2.1, fun t => ⟨(hShared.2.2.1 t).1, (hShared.2.2.1 t).2.1⟩,
      hShared.2.2.2.2.1.2.2, hShared.2.2.2.2.2.1, hShared.2.2.2.2.2.2⟩,
    ⟨Downstream.one_way.2.2.2.2, Clearing.center_not_derived.2.2.2.2.1,
      fun Pos F rel center hCov sig hSub hInv =>
        unrestricted_of_standpointInvariant hCov hSub hInv⟩,
    ⟨⟨trGood, trBad, hAg, hGood, hBad, fun m hs t ht => (hPort m hs t ht).2⟩,
      fun D Pos F law hDyn ⟨d, sig, hHolds⟩ p₀ f₀ hEnt =>
        hDyn.not_entails hEnt p₀ f₀ hHolds⟩⟩

end «通链»
