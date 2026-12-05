import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched

/-!
# 见道 · 字与数 (`SeeingTheWay.Glyphs`)

`0`-axiom (`[]`, zero Mathlib, zero L2/L3; depends only on `Init`, `Becoming.*`, and transitive
`Std` via `GenerativeCore`) formal glyph × mathematics base for `SeeingTheWay` (`«见道»`), joined
directly to `Becoming.Grammar`, `Becoming.GrammarLaws`, `Becoming.Kernel.Modal`,
`Becoming.Kernel.DissipativeOpen`, and `Becoming.Kernel.Enriched`.

## 核心字表与数学记号（Glyph × Math Lexicon）
- `«世»` / `«境»` : 共在因果世界载体 / 情境空间
- `«缘»` (`«际» «世»`) : 因果转移关系
- `«活»` : 情境存续谓词 (`«境» → «世» → Prop`)
- `闭[R] P` := `Becoming.Kernel.Modal.Closed R P`
- `承[R] P x` := `Becoming.Kernel.Modal.Box R P x`
- `核[F]` := `Becoming.Kernel.Modal.Gfp F`
- `同[L] x y` := `Becoming.Kernel.Modal.ContextEq L x y`
- `独[L]` := `Becoming.Kernel.Modal.ParamIndep L`
- `通[q, L]` := `Becoming.Kernel.Modal.ExactSummary L q`
- `前[H] ⊩ C` := `H → C` (显式 Rule 2 前提闸门)
- `«道» F` := `核[«保道» F]` (共在世界 `F` 中全境存活且在 `«缘»` 下自闭的最大安全不变量核；
  注：作为安全核，无后继的存活终态在空后继集合上自动满足 `承[F.«缘»]`，故持续演化须配以后继存在前提，
  由 `«识道»` 与轨迹定理显式提供。)
-/

namespace «见道»

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z

/-- 关系闭包记号：`闭[R] P` 表示 `P` 在 `R` 下封闭。 -/
scoped notation:70 "闭[" R "] " P:max => Becoming.Kernel.Modal.Closed R P

/-- 模态全承记号：`承[R] P x` 表示 `x` 的每一步 `R`-后继皆满足 `P`。 -/
scoped notation:70 "承[" R "] " P:max x:max => Becoming.Kernel.Modal.Box R P x

/-- Knaster–Tarski 最大不动点核记号：`核[F]`。 -/
scoped notation:75 "核[" F "]" => Becoming.Kernel.Modal.Gfp F

/-- 情境等价记号：`同[L] x y`。 -/
scoped notation:70 "同[" L "] " x:max y:max => Becoming.Kernel.Modal.ContextEq L x y

/-- 参数无关记号（Firewall 2 护栏）：`独[L]`。 -/
scoped notation:70 "独[" L "]" => Becoming.Kernel.Modal.ParamIndep L

/-- 因果穿透精确摘要记号：`通[q, L]`。 -/
scoped notation:70 "通[" q ", " L "]" => Becoming.Kernel.Modal.ExactSummary L q

/-- 显式前提闸门（Firewall 1 / Rule 2）：`前[H] ⊩ C`。 -/
scoped notation:25 "前[" H "] " "⊩ " C:25 => (H → C)

/-- 共在因果道场：共享世界载体 `«世»`、因果关系 `«缘»` 与情境存续 `«活»`。 -/
structure «道场» («世» : Type u) («境» : Type v) where
  «缘» : «际» «世»
  «活» : «境» → «世» → Prop

/-- 全境齐活：状态 `x` 在一切情境 `c : «境»` 中皆存活。 -/
def «齐活» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (x : «世») : Prop :=
  ∀ c : «境», F.«活» c x

/-- 保道算子：当下全境齐活，且所有因果后继皆落入 `P`。 -/
def «保道» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») : («世» → Prop) → («世» → Prop) :=
  guardBoxOp F.«缘» («齐活» F)

/-- **道 (`«道» F`)**：共在世界 `(«世», «缘», «活»)` 中全境存活且因果自闭的最大不动点安全核。 -/
def «道» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») : «世» → Prop :=
  核[«保道» F]

/-- `P` 是 `F` 上的健全自闭不变量：全境齐活且在 `«缘»` 下封闭。 -/
def «健闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (P : «世» → Prop) : Prop :=
  (∀ x, P x → «齐活» F x) ∧ 闭[F.«缘»] P

/-- `P` 是 `F` 上的极大健全自闭不变量（无自蔽截断）。 -/
def «极闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (P : «世» → Prop) : Prop :=
  «健闭» F P ∧ ∀ Q : «世» → Prop, «健闭» F Q → ∀ x, Q x → P x

/-- 保道算子单调。 -/
theorem «保道单调» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    MonotoneOp («保道» F) :=
  guardBoxOp_mono F.«缘» («齐活» F)

/-- **道之不动点律 (`dao_fixed`)**。 -/
theorem «道之不动» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») (x : «世») :
    «道» F x ↔ «齐活» F x ∧ 承[F.«缘»] («道» F) x :=
  gfp_fixed («保道单调» F) x

/-- **道必齐活 (`dao_viable`)**。 -/
theorem «道必齐活» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {x : «世»} (hx : «道» F x) :
    «齐活» F x :=
  ((«道之不动» F x).mp hx).1

/-- **道自闭 (`dao_closed`)**：在道中者，其一切因果后继皆不离道。 -/
theorem «道自闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    闭[F.«缘»] («道» F) :=
  fun x hx => ((«道之不动» F x).mp hx).2

/-- **道为健闭 (`dao_sound_closed`)**。 -/
theorem «道为健闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    «健闭» F («道» F) :=
  ⟨fun _ hx => «道必齐活» F hx, «道自闭» F⟩

/-- **道最大律 (`dao_greatest`)**：一切健全自闭不变量皆含于 `«道»`。 -/
theorem «道最大» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {P : «世» → Prop}
    (hS : «健闭» F P) : ∀ x, P x → «道» F x :=
  gfp_greatest (fun x hx => ⟨hS.1 x hx, hS.2 x hx⟩)

/-- **道为极闭 (`dao_maximal`)**。 -/
theorem «道为极闭» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») :
    «极闭» F («道» F) :=
  ⟨«道为健闭» F, fun _ hS => «道最大» F hS⟩

/-- **极闭即道 (`maximal_sound_closed_iff_dao`)**。 -/
theorem «极闭即道» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {P : «世» → Prop}
    (hM : «极闭» F P) : ∀ x, P x ↔ «道» F x :=
  fun x => ⟨«道最大» F hM.1 x, hM.2 («道» F) («道为健闭» F) x⟩

/-- **道贯文法闭包 (`dao_preserved_along_grammar_closure`)**：接合 `Becoming.GrammarLaws` 的 `«所闭»`。 -/
theorem «道贯文法» {«世» : Type u} {«境» : Type v} (F : «道场» «世» «境») {x y : «世»}
    (hx : «道» F x) (hCl : «所闭» F.«缘» x y) : «道» F y :=
  closed_closure («道自闭» F) hx hCl

/-- **道不因外部标签而变（表征卫生护栏，`dao_label_independent`）**：
形式规格卫生检查（同 `ParamIndep`）：仅依赖 `F : «道场»` 的 `«道» F x` 对外部无关标签 `«主»` 满足 `独[...]`。 -/
theorem «道不因名变» {«世» : Type u} {«境» : Type v} {«主» : Type w} (x : «世») :
    独[fun (F : «道场» «世» «境») (_ : «主») => «道» F x] :=
  paramIndep_of_dynamics (fun F : «道场» «世» «境» => «道» F x)

/-- **穿透明律 (`passthrough_iff_context_eq`)**：直接接合 `exactSummary_iff_fibers`。 -/
theorem «穿透明律» {«世» : Type u} {«境» : Type v} {«象» : Type w}
    (L : «境» → «世» → Prop) (q : «世» → «象») :
    通[q, L] ↔ ∀ s t, q s = q t → 同[L] s t :=
  exactSummary_iff_fibers L q

/-- **耗散互养入道 (`dissipative_cyclic_enters_dao`)**：
显式使用 Rule 2 前提闸门 `前[...] ⊩ ...`，接合 `cyclic_pair_dissipative_invariant`。 -/
theorem «耗散入道» {X₁ : Type u} {U₁ : Type v} {Y₁ : Type w}
    {X₂ : Type u} {U₂ : Type v} {Y₂ : Type w}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat) :
    前[∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
        D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
        D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)] ⊩
      let F : «道场» (X₁ × X₂) Unit :=
        { «缘» := (coupledPair D₁ D₂).allowedStepRel Allow
          «活» := fun _ p => D₁.storage p.1 + D₂.storage p.2 ≤ R }
      ∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R → «道» F (x₁, x₂) := by
  intro hNeu F x₁ x₂ hSub
  have hInv := (cyclic_pair_dissipative_invariant D₁ D₂ Allow R hNeu).1
  exact «道最大» F ⟨fun p hp _ => hp, hInv⟩ (x₁, x₂) hSub

end «见道»
