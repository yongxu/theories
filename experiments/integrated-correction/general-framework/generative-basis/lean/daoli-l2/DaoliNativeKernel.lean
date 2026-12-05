import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.DissipativeOpen
import Becoming.Continuation
import Becoming.PolyComposition
import Becoming.Pace
import Becoming.PerformativeRecognition
import Becoming.CatalyticBlockViability
import Becoming.LinearGluing
import Becoming.LobFrame
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import GenerativeViability.Core
import OpenOntology.Core
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Daoli Native Glyph × Math Kernel (`daoli-l2/DaoliNativeKernel.lean`)

Strictly **`0`-axiom** (`Init`-only, zero Mathlib) native `字 × 数学` Lean 4 core spine:
- Every glyph operator is a zero-cost `abbrev` (`rfl`-identical to the existing `Becoming.Kernel.*`
  and `ConstructiveSynthesis.ReflectiveCapture` backends — zero proof duplication, zero receipt
  breakage).
- Every notation macro uses bare CJK glyphs (`闭[R] P`, `同[R] u₁ u₂`, `独[law]`, `核[F] x`,
  `及[R] x y`, `窗同[T] tr₁ tr₂`, `返[P, T] s`, `几[C]`, ...) paired with an `@[app_unexpander]`
  pretty-printer so Lean's InfoView renders proof goals and `#check` types cleanly in `字 × 数学`.
  (Note: Lean 4's lexer requires `«...»` guillemets on CJK identifier names while allowing bare
  CJK tokens in `scoped notation`.)
- Every theorem identifier is `0 OOV` inside the `307`-character closed Daoli vocabulary
  (`Δ|ROOTS| = 0`, `Δ|GLYPHS| = 0`) and contains **zero** Stratum-3 orientation glyphs
  (`生 / 计 / 愿`), enforcing Firewall 2 at the lexical level.
- Every native theorem carries a 1:1 ASCII/English mirror in `Daoli.EN.Core` (`公` common ground).
- Proves native cross-layer unifications directly inside the `字 × 数学` calculus:
  - **`«闭不推»` → `«四盲合一»`**: proves by actual Lean 4 proof terms that (1) Quotient Blindness
    (`«同盲不可两全»`), (2) Summary-Judging Blindness (`读盲`), (3) Firewall 1 Finite-Prefix Monitor
    Blindness (`«窗验不证全»`), and (4) Firewall 2 Evaluative Non-Entailment (`«独不推义»`) are all
    direct instantiations of ONE single 1-line `0`-axiom theorem `«闭不推»`.
  - **`«闭核合一»`**: joins modal closure (`闭`), dissipative neutrality (`耗 ≤ 补`), greatest fixed
    point (`核`), relational reach (`及`), and finite process traces (`Trace`) in one proof.
  - **`«验独并锁»`**: couples Firewall 1 and Firewall 2 into a joint non-sufficiency theorem.
-/

namespace Daoli

namespace Native

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal
open Becoming.Kernel.FiniteCounting
open Becoming.Kernel.DissipativeOpen
open ConstructiveSynthesis.ReflectiveCapture

universe u v w z v₂ w₂ z₂

/-! ## 一、零拷贝原生原语与反展开器（`abbrev` = `rfl` 同构 + `@[app_unexpander]`） -/

/-- 有向一步关系 / 耦合际（Tier-0 极核 `际`）。 -/
abbrev «际» (S : Type u) : Type u := S → S → Prop

/-- 沿关系 `R` 的闭性（`rfl` 同构于 `Becoming.Kernel.Modal.Closed`）。 -/
abbrev «闭» {S : Type u} (R : «际» S) (P : S → Prop) : Prop :=
  Becoming.Kernel.Modal.Closed R P

/-- 两态在关系 `R` 下不可分 / 相同（Tier-0 极核 `同`）。 -/
abbrev «同» {U : Type u} (R : «际» U) (u₁ u₂ : U) : Prop := R u₁ u₂

/-- 跨局等价（`rfl` 同构于 `Becoming.Kernel.Modal.ContextEq`）。 -/
abbrev «界同» {C : Type u} {S : Type v} (L : C → S → Prop) (s t : S) : Prop :=
  Becoming.Kernel.Modal.ContextEq L s t

/-- 细化 / 扩界关系：`R'` 比 `R` 更细（每对 `R'`-相同必 `R`-相同）。 -/
abbrev «细» {U : Type u} (R' R : «际» U) : Prop := ∀ x y, R' x y → R x y

/-- 算子保序性（`rfl` 同构于 `Becoming.Kernel.Modal.MonotoneOp`）。 -/
abbrev «保序» {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  Becoming.Kernel.Modal.MonotoneOp F

/-- 最大不动点核（`rfl` 同构于 `Becoming.Kernel.Modal.Gfp`）。 -/
abbrev «核» {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  Becoming.Kernel.Modal.Gfp F x

/-- 守卫单步盒算子（`rfl` 同构于 `Becoming.Kernel.Modal.guardBoxOp`）。 -/
abbrev «守步» {S : Type u} (R : «际» S) (G : S → Prop) : (S → Prop) → (S → Prop) :=
  Becoming.Kernel.Modal.guardBoxOp R G

/-- 传递可达关系（`rfl` 同构于 `Becoming.«及»`）。 -/
abbrev «及» {S : Type u} (R : «际» S) (x y : S) : Prop := Becoming.«及» R x y

/-- 自反传递闭包（`rfl` 同构于 `Becoming.«所闭»`）。 -/
abbrev «所闭» {S : Type u} (R : «际» S) (x y : S) : Prop := Becoming.«所闭» R x y

/-- 精确摘要存在性（`rfl` 同构于 `Becoming.Kernel.Modal.ExactSummary`）。 -/
abbrev «拟确» {C : Type u} {S : Type v} {Q : Type w} (L : C → S → Prop) (q : S → Q) : Prop :=
  Becoming.Kernel.Modal.ExactSummary L q

/-- 参量独立性（Firewall 2，`rfl` 同构于 `Becoming.Kernel.Modal.ParamIndep`）。 -/
abbrev «独» {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  Becoming.Kernel.Modal.ParamIndep law

/-- 同动力学等价关系（`(d, v) ~ (d, v')` 仅比较第一分量动力学 `d`）。 -/
abbrev «同际» {D : Type u} {V : Type v} : «际» (D × V) := fun p₁ p₂ => p₁.1 = p₂.1

/-- Lawvere 对角遗漏项（`rfl` 同构于 `Becoming.Kernel.Diagonal.gap`）。 -/
abbrev «遗» {A : Type u} {B : Type v} (f : B → B) (ψ : A → A → B) : A → B :=
  Becoming.Kernel.Diagonal.gap f ψ

/-- 族内可言性（`rfl` 同构于 `Becoming.Kernel.Diagonal.Says`）。 -/
abbrev «言» {A : Type u} {B : Type v} (E : B → B → Prop) (ψ : A → A → B) (g : A → B) : Prop :=
  Becoming.Kernel.Diagonal.Says E ψ g

/-- 遍移自映射（`rfl` 同构于 `Becoming.Kernel.Diagonal.Moves`）。 -/
abbrev «全移» {B : Type u} (E : B → B → Prop) (f : B → B) : Prop :=
  Becoming.Kernel.Diagonal.Moves E f

/-- 全序可比性：`∀ x y, LE x y ∨ LE y x`。 -/
abbrev «全序» {S : Type u} (LE : S → S → Prop) : Prop := ∀ x y, LE x y ∨ LE y x

/-- 耗散组件之储量、补给、消耗投影（供无歧义记号与反展开使用）。 -/
abbrev «储» {V : Type u} {M : OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (x : X) : V := D.storage x

abbrev «补» {V : Type u} {M : OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (u : U) (y : Y) : V := D.outRate u y

abbrev «耗» {V : Type u} {M : OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (u : U) (y : Y) : V := D.inRate u y

/-- 有限时间窗 `0..T` 前缀一致关系（Firewall 1 抽象原语）。 -/
abbrev «窗同» {S : Type u} (T : Nat) : «际» (Nat → S) :=
  fun tr₁ tr₂ => ∀ t, t ≤ T → tr₁ t = tr₂ t

/-- 可返未来（`rfl` 同构于 `ConstructiveSynthesis.ReflectiveCapture.OpenFuture`）。 -/
abbrev «返» {S : Type u} {A : Type v} (P : Process S A) (T : (S → Prop) → Prop) (s : S) : Prop :=
  ConstructiveSynthesis.ReflectiveCapture.OpenFuture P T s

/-- 竞争时钟窗口：`τ_detect + τ_switch < min(τ_deplete, τ_lockout, τ_self_blind)`。 -/
abbrev «几» (C : CompetingClocks) : Prop :=
  C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind)

/-- 统一脱锁策略条件（`rfl` 同构于 `EscapesEveryDisturbance`）。 -/
abbrev «解锁» (C : CompetingClocks) (π : CausalPolicy) : Prop :=
  ConstructiveSynthesis.ReflectiveCapture.EscapesEveryDisturbance C π

/-- 可撤交接条件（保可返未来前提封装）。 -/
abbrev «可撤» {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    (P : Process S A) (Q : Process C B) (π : C → S) (s₀ : S) (c₀ : C) : Prop :=
  ∀ c, Reach Q c₀ c →
    ∃ c_ret, Reach Q c c_ret ∧ Reach P s₀ (π c_ret) ∧
      ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u

/-- 目标沿投影提升（`rfl` 同构于 `liftTargets`）。 -/
abbrev «升标» {S : Type u} {C : Type w} (π : C → S) (T : (S → Prop) → Prop) : (C → Prop) → Prop :=
  ConstructiveSynthesis.ReflectiveCapture.liftTargets π T

/-- 族受外源补给（`rfl` 同构于 `Becoming.Flow.FedFromBeyond`）。 -/
abbrev «外补» {F C : Type} (L : Becoming.Flow F C) (ds : List C) (t : Nat) : Prop :=
  L.FedFromBeyond ds t

/-- 关系在点 `x` 沿每一分支皆终尽（`rfl` 同构于 `Becoming.«尽» R Becoming.«一» x`）。 -/
abbrev «尽» {S : Type u} (R : «际» S) (x : S) : Prop :=
  Becoming.«尽» R Becoming.«一» x

/-- 盒算子 Löb 自证条件（`rfl` 同构于 `Becoming.LobFrame.LobAt`）。 -/
abbrev «自证» {S : Type u} (R : «际» S) (P : S → Prop) (x : S) : Prop :=
  Becoming.LobFrame.LobAt R P x

/-- 线性约束系无全局截面（`rfl` 同构于 `Becoming.NoGlobal`）。 -/
abbrev «无全合» {K C G : Type} (sup : K → (C → G) → Prop) : Prop :=
  Becoming.NoGlobal sup

/-- 催化块可借复态集（`rfl` 同构于 `Becoming.CatalyticBlockViability.catalyticBlockSet`）。 -/
abbrev «借复» {V : Type u} {M : OrderedScale V} {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (σ : Nat → Nat) (Epoch : Nat → X → Prop) (R : V) (x : X) : Prop :=
  Becoming.CatalyticBlockViability.catalyticBlockSet D Allowed σ Epoch R x

/-- 开放本体扩展未封锁条件（`rfl` 同构于 `¬ OpenOntology.SealingConstraint`）。 -/
abbrev «不封» {O O' : OpenOntology.OntologyStage.{u}}
    (ext : OpenOntology.RefiningExtension O O') : Prop :=
  ¬ OpenOntology.SealingConstraint ext

/-- 两套符号载体间的互逆双射（`字` 与 `数学符号` 对等转码之形式定义）。 -/
abbrev «互逆» {A : Type u} {B : Type v} (f : A → B) (g : B → A) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-! ### 记号定义与 `@[app_unexpander]`（让源码与 InfoView 证明目标双向呈现 `字 × 数学`） -/

scoped notation:70 "闭[" R "] " P:max => Daoli.Native.«闭» R P
scoped notation:70 "同[" R "] " u₁:max u₂:max => Daoli.Native.«同» R u₁ u₂
scoped notation:70 "界同[" L "] " s:max t:max => Daoli.Native.«界同» L s t
scoped notation:70 "细[" R' ", " R "]" => Daoli.Native.«细» R' R
scoped notation:70 "保序[" F "]" => Daoli.Native.«保序» F
scoped notation:70 "核[" F "] " x:max => Daoli.Native.«核» F x
scoped notation:75 "守步[" R ", " G "]" => Daoli.Native.«守步» R G
scoped notation:70 "及[" R "] " x:max y:max => Daoli.Native.«及» R x y
scoped notation:70 "所闭[" R "] " x:max y:max => Daoli.Native.«所闭» R x y
scoped notation:70 "拟确[" L ", " q "]" => Daoli.Native.«拟确» L q
scoped notation:70 "独[" law "]" => Daoli.Native.«独» law
scoped notation:75 "遗[" f ", " ψ "]" => Daoli.Native.«遗» f ψ
scoped notation:70 "言[" E ", " ψ "] " g:max => Daoli.Native.«言» E ψ g
scoped notation:70 "全移[" E ", " f "]" => Daoli.Native.«全移» E f
scoped notation:70 "全序[" LE "]" => Daoli.Native.«全序» LE
scoped notation:75 "储[" D "](" x ")" => Daoli.Native.«储» D x
scoped notation:75 "补[" D "](" u ", " y ")" => Daoli.Native.«补» D u y
scoped notation:75 "耗[" D "](" u ", " y ")" => Daoli.Native.«耗» D u y
scoped notation:70 "窗同[" T "] " tr₁:max tr₂:max => Daoli.Native.«窗同» T tr₁ tr₂
scoped notation:70 "返[" P ", " T "] " s:max => Daoli.Native.«返» P T s
scoped notation:70 "几[" C "]" => Daoli.Native.«几» C
scoped notation:70 "解锁[" C "] " π:max => Daoli.Native.«解锁» C π
scoped notation:70 "外补[" L ", " ds "](" t ")" => Daoli.Native.«外补» L ds t
scoped notation:70 "尽[" R "] " x:max => Daoli.Native.«尽» R x
scoped notation:70 "自证[" R ", " P "] " x:max => Daoli.Native.«自证» R P x
scoped notation:70 "不封[" ext "]" => Daoli.Native.«不封» ext
scoped notation:70 "互逆[" f ", " g "]" => Daoli.Native.«互逆» f g

@[app_unexpander «闭»]
def unexpandClosed : Lean.PrettyPrinter.Unexpander
  | `($_ $R $P) => `(闭[$R] $P)
  | _ => throw ()

@[app_unexpander «同»]
def unexpandAgree : Lean.PrettyPrinter.Unexpander
  | `($_ $R $u₁ $u₂) => `(同[$R] $u₁ $u₂)
  | _ => throw ()

@[app_unexpander «界同»]
def unexpandContextEq : Lean.PrettyPrinter.Unexpander
  | `($_ $L $s $t) => `(界同[$L] $s $t)
  | _ => throw ()

@[app_unexpander «细»]
def unexpandRefines : Lean.PrettyPrinter.Unexpander
  | `($_ $R' $R) => `(细[$R', $R])
  | _ => throw ()

@[app_unexpander «保序»]
def unexpandMonotone : Lean.PrettyPrinter.Unexpander
  | `($_ $F) => `(保序[$F])
  | _ => throw ()

@[app_unexpander «核»]
def unexpandGfp : Lean.PrettyPrinter.Unexpander
  | `($_ $F $x) => `(核[$F] $x)
  | _ => throw ()

@[app_unexpander «守步»]
def unexpandGuardBox : Lean.PrettyPrinter.Unexpander
  | `($_ $R $G) => `(守步[$R, $G])
  | _ => throw ()

@[app_unexpander «及»]
def unexpandReach : Lean.PrettyPrinter.Unexpander
  | `($_ $R $x $y) => `(及[$R] $x $y)
  | _ => throw ()

@[app_unexpander «所闭»]
def unexpandClosure : Lean.PrettyPrinter.Unexpander
  | `($_ $R $x $y) => `(所闭[$R] $x $y)
  | _ => throw ()

@[app_unexpander «拟确»]
def unexpandExactSummary : Lean.PrettyPrinter.Unexpander
  | `($_ $L $q) => `(拟确[$L, $q])
  | _ => throw ()

@[app_unexpander «独»]
def unexpandParamIndep : Lean.PrettyPrinter.Unexpander
  | `($_ $law) => `(独[$law])
  | _ => throw ()

@[app_unexpander «遗»]
def unexpandGap : Lean.PrettyPrinter.Unexpander
  | `($_ $f $ψ) => `(遗[$f, $ψ])
  | _ => throw ()

@[app_unexpander «言»]
def unexpandSays : Lean.PrettyPrinter.Unexpander
  | `($_ $E $ψ $g) => `(言[$E, $ψ] $g)
  | _ => throw ()

@[app_unexpander «全移»]
def unexpandMoves : Lean.PrettyPrinter.Unexpander
  | `($_ $E $f) => `(全移[$E, $f])
  | _ => throw ()

@[app_unexpander «全序»]
def unexpandTotalOrder : Lean.PrettyPrinter.Unexpander
  | `($_ $LE) => `(全序[$LE])
  | _ => throw ()

@[app_unexpander «储»]
def unexpandStorage : Lean.PrettyPrinter.Unexpander
  | `($_ $D $x) => `(储[$D]($x))
  | _ => throw ()

@[app_unexpander «补»]
def unexpandSupply : Lean.PrettyPrinter.Unexpander
  | `($_ $D $u $y) => `(补[$D]($u, $y))
  | _ => throw ()

@[app_unexpander «耗»]
def unexpandDraw : Lean.PrettyPrinter.Unexpander
  | `($_ $D $u $y) => `(耗[$D]($u, $y))
  | _ => throw ()

@[app_unexpander «窗同»]
def unexpandWindowEq : Lean.PrettyPrinter.Unexpander
  | `($_ $T $tr₁ $tr₂) => `(窗同[$T] $tr₁ $tr₂)
  | _ => throw ()

@[app_unexpander «返»]
def unexpandOpenFuture : Lean.PrettyPrinter.Unexpander
  | `($_ $P $T $s) => `(返[$P, $T] $s)
  | _ => throw ()

@[app_unexpander «几»]
def unexpandClocks : Lean.PrettyPrinter.Unexpander
  | `($_ $C) => `(几[$C])
  | _ => throw ()

@[app_unexpander «解锁»]
def unexpandEscapes : Lean.PrettyPrinter.Unexpander
  | `($_ $C $π) => `(解锁[$C] $π)
  | _ => throw ()

@[app_unexpander «外补»]
def unexpandFedFromBeyond : Lean.PrettyPrinter.Unexpander
  | `($_ $L $ds $t) => `(外补[$L, $ds]($t))
  | _ => throw ()

@[app_unexpander «尽»]
def unexpandEnds : Lean.PrettyPrinter.Unexpander
  | `($_ $R $x) => `(尽[$R] $x)
  | _ => throw ()

@[app_unexpander «自证»]
def unexpandLobAt : Lean.PrettyPrinter.Unexpander
  | `($_ $R $P $x) => `(自证[$R, $P] $x)
  | _ => throw ()

@[app_unexpander «不封»]
def unexpandNotSealing : Lean.PrettyPrinter.Unexpander
  | `($_ $ext) => `(不封[$ext])
  | _ => throw ()

@[app_unexpander «互逆»]
def unexpandBijection : Lean.PrettyPrinter.Unexpander
  | `($_ $f $g) => `(互逆[$f, $g])
  | _ => throw ()

/-! ### 零拷贝 `rfl` 同构自检（保证无封装漂移） -/
example : @«闭» = @Becoming.Kernel.Modal.Closed := rfl
example : @«核» = @Becoming.Kernel.Modal.Gfp := rfl
example : @«独» = @Becoming.Kernel.Modal.ParamIndep := rfl
example : @«遗» = @Becoming.Kernel.Diagonal.gap := rfl
example : @«言» = @Becoming.Kernel.Diagonal.Says := rfl
example : @«返» = @ConstructiveSynthesis.ReflectiveCapture.OpenFuture := rfl

/-! ## 二、关系、闭包与最大不动点核（`Modal` + `Gfp`） -/

/-- **闭之及**：沿关系 `R` 闭合之谓词 `P`，凡起态满足，沿任意有限可达链 `及[R]` 皆保持。 -/
theorem «闭之及» {S : Type u} {R : «际» S} {P : S → Prop}
    (hClosed : 闭[R] P) {x y : S} (hx : P x) (hReach : 及[R] x y) : P y :=
  match hReach with
  | .one hStep => hClosed _ hx _ hStep
  | .more hStep hRest => «闭之及» hClosed (hClosed _ hx _ hStep) hRest

/-- **闭即所闭**：沿 `R` 闭合之 `P` 在自反传递闭包 `所闭[R]` 上全程保持。 -/
theorem «闭即所闭» {S : Type u} {R : «际» S} {P : S → Prop}
    (hClosed : 闭[R] P) {x y : S} (hx : P x) (hWithin : 所闭[R] x y) : P y :=
  Becoming.Kernel.Modal.closed_closure hClosed hx hWithin

/-- **核即自守**：任一保序算子 `F` 之最大不动点核 `核[F]` 精确满足不动点方程。 -/
theorem «核即自守» {S : Type u} {F : (S → Prop) → (S → Prop)}
    (hMono : 保序[F]) : ∀ x, 核[F] x ↔ F (fun y => 核[F] y) x :=
  Becoming.Kernel.Modal.gfp_fixed hMono

/-- **核为至大守**：凡在守卫 `G` 内且沿 `R` 闭合之区域 `K`，必完全落于 `核[守步[R, G]]` 之内。 -/
theorem «核为至大守» {S : Type u} {R : «际» S} {G K : S → Prop}
    (hGuard : ∀ x, K x → G x) (hClosed : 闭[R] K) :
    ∀ x, K x → 核[守步[R, G]] x :=
  fun _ hx => ⟨K, fun u hu => ⟨hGuard u hu, hClosed u hu⟩, hx⟩

/-- **核即全步守**：过程 `P` 之守卫不动点核精确刻画沿一切有限迹 `Trace` 永不越卫之态集。 -/
theorem «核即全步守» {S : Type u} {A : Type v} (P : Process S A) (G : S → Prop) (s : S) :
    核[守步[procStepRel P, G]] s ↔ ∀ t, (∃ as, Trace P s as t) → G t :=
  Becoming.Kernel.Modal.gfp_step_viability P G s

/-! ## 三、单行母律 `«闭不推»` 与商盲 / 扩界 / 摘要（`Quotient Blindness`） -/

/-- **闭不推（一行母律）**：若 `C` 沿 `R` 闭合，且 `u₁, u₂` 在 `R` 下不可分，
`C u₁` 成立而 `¬ P u₂`，则 `C` 绝不能蕴涵 `P`。
后续的商盲 (`«同盲不可两全»`)、摘要读盲、防火墙 1 (`«窗验不证全»`) 与防火墙 2 (`«独不推义»`)
全部是这一条单行定理的直接证明项特例。 -/
theorem «闭不推» {U : Type u} {R : «际» U} {C P : U → Prop}
    (hClosed : 闭[R] C) {u₁ u₂ : U} (hAgree : 同[R] u₁ u₂) (hHold : C u₁) (hFail : ¬ P u₂) :
    ¬ (∀ u, C u → P u) :=
  fun hImp => hFail (hImp u₂ (hClosed u₁ hHold u₂ hAgree))

/-- **同盲不可两全**：若 `u₁, u₂` 在接口 `R` 下不可分且目标 `P` 在二者上分岔，
则任何 `R`-闭合之判定 `C` 绝不能充要刻画 `P`。 -/
theorem «同盲不可两全» {U : Type u} {R : «际» U} {P C : U → Prop} {u₁ u₂ : U}
    (hAgree : 同[R] u₁ u₂) (hYes : P u₁) (hNo : ¬ P u₂) (hClosed : 闭[R] C) :
    ¬ (∀ u, C u ↔ P u) :=
  fun hIff => «闭不推» hClosed hAgree ((hIff u₁).mpr hYes) hNo (fun u hc => (hIff u).mp hc)

/-- **同盲三判**：完整三难——健全则漏真 (`¬ C u₁`)、完备则误放 (`C u₂`)、二者不可得兼。 -/
theorem «同盲三判» {U : Type u} {R : «际» U} {P : U → Prop} {u₁ u₂ : U}
    (hAgree : 同[R] u₁ u₂) (hYes : P u₁) (hNo : ¬ P u₂) (C : U → Prop) (hClosed : 闭[R] C) :
    ((∀ u, C u → P u) → ¬ C u₁) ∧
    ((∀ u, P u → C u) → C u₂) ∧
    ¬ ((∀ u, P u → C u) ∧ (∀ u, C u → P u)) :=
  Becoming.Kernel.Modal.agree_refutes_closed_cert hAgree hYes hNo C hClosed

/-- **闭证即标闭**：存在充要的 `R`-闭合证书当且仅当目标 `P` 自身沿 `R` 闭合。 -/
theorem «闭证即标闭» {U : Type u} {R : «际» U} {P : U → Prop} :
    (∃ C : U → Prop, 闭[R] C ∧ ∀ u, C u ↔ P u) ↔ 闭[R] P :=
  Becoming.Kernel.Modal.factorizing_cert_iff_closed

/-- **拟确即分同**：摘要 `q` 跨局精确当且仅当其每个纤维内任意两态皆跨局等价 `界同[L]`。 -/
theorem «拟确即分同» {C : Type u} {S : Type v} {Q : Type w}
    (L : C → S → Prop) (q : S → Q) :
    拟确[L, q] ↔ ∀ s t, q s = q t → 界同[L] s t :=
  Becoming.Kernel.Modal.exactSummary_iff_fibers L q

/-- **宽界必分盲**：当细接口 `R'` 细化粗接口 `R` 并具精确闭证时，必保粗证、否粗充要、
并在原盲对 `(u₁, u₂)` 上严格破同。 -/
theorem «宽界必分盲» {U : Type u} {R R' : «际» U} {P : U → Prop}
    (hRef : 细[R', R]) {u₁ u₂ : U} (hCoarse : 同[R] u₁ u₂) (hYes : P u₁) (hNo : ¬ P u₂)
    (hWide : ∃ C : U → Prop, 闭[R'] C ∧ ∀ u, C u ↔ P u) :
    (∀ C : U → Prop, 闭[R] C → 闭[R'] C) ∧
    (¬ ∃ C : U → Prop, 闭[R] C ∧ ∀ u, C u ↔ P u) ∧
    (¬ 同[R'] u₁ u₂) ∧
    (∃ x y, 同[R] x y ∧ ¬ 同[R'] x y) :=
  Becoming.Kernel.Modal.widening_refines_separates hRef hCoarse hYes hNo hWide

/-! ## 四、交错反排序、有界秩、对角遗漏与有限抽屉（`Enriched` + `Diagonal` + `FiniteCounting`） -/

/-- **错局无全序**：一旦两局在两态上交错分活，则无任何全序关系可跨局一致保活。 -/
theorem «错局无全序» {C : Type u} {S : Type v}
    (L : C → S → Prop) (LE : S → S → Prop) (hTotal : 全序[LE])
    {c d : C} {a b : S} (hca : L c a) (hcnb : ¬ L c b) (hdb : L d b) (hdna : ¬ L d a) :
    ¬ (∀ x y, LE x y → ∀ k, L k x → L k y) :=
  Becoming.Kernel.Enriched.total_refutes_crossed_relations L LE hTotal hca hcnb hdb hdna

/-- **限秩必同**：有界单调自然数秩链在剩余余裕 `N - rank 0` 步内必现至少一次相邻平台。 -/
theorem «限秩必同» {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1) :=
  C.stabilizes_within_slack

/-- **移遗不言**：凡遍移映射 `f` 所造对角 `遗[f, ψ]`，必为自指族 `ψ` 所不能言。 -/
theorem «移遗不言» {A : Type u} {B : Type v} {E : B → B → Prop} {f : B → B}
    (hMoves : 全移[E, f]) (ψ : A → A → B) :
    ¬ 言[E, ψ] (遗[f, ψ]) :=
  Becoming.Kernel.Diagonal.gap_unsaid hMoves ψ

/-- **自指无全言**：无任何自指二元命题族 `ψ : A → A → Prop` 能穷尽全部子集谓词。 -/
theorem «自指无全言» {A : Type u} (ψ : A → A → Prop) :
    ¬ ∀ g : A → Prop, 言[Iff, ψ] g :=
  Becoming.Kernel.Diagonal.claims_incomplete ψ

/-- **限态不尽异**：有限 `L` 项读库绝不能覆盖两两可分的无限序列（零可判定性构造证明）。 -/
theorem «限态不尽异» {A : Type u} {B : Type v} {E : B → B → Prop}
    (hSymm : ∀ b b', E b b' → E b' b)
    (hTrans : ∀ b b' b'', E b b' → E b' b'' → E b b'')
    (L : Nat) (r d : Nat → A → B)
    (hDiff : ∀ m n, m < n → ¬ ∀ x, E (d m x) (d n x)) :
    ¬ ∀ n, ∃ i, i < L ∧ ∀ x, E (r i x) (d n x) :=
  Becoming.Kernel.FiniteCounting.indexed_stock_unheld hSymm hTrans L r d hDiff

/-! ## 五、耗散段衡、偶环守核与闭核合一（`DissipativeOpen` × `Modal`） -/

/-- **步储补耗衡**：自然数耗散系统在任意步段 `[S, S + n)` 上恒满足 `储末 + ∑补 ≤ 储初 + ∑耗`。 -/
theorem «步储补耗衡» {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U) (hRun : ∀ t, D.step (x t) (u t) (x (t + 1))) (S n : Nat) :
    储[D](x (S + n)) + Becoming.total (Becoming.steps S n) (fun t => 补[D](u t, D.out (x t) (u t))) ≤
    储[D](x S) + Becoming.total (Becoming.steps S n) (fun t => 耗[D](u t, D.out (x t) (u t))) :=
  Becoming.Kernel.DissipativeOpen.nat_stretch_balance D x u hRun S n

/-- **偶环中和守核**：两耗散组件交耦时，若总耗不逾总补，则合储子水平既闭、入核、且沿一切有限迹保持。 -/
theorem «偶环中和守核» {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hNeu : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      耗[D₁](u₁, D₁.out x₁ u₁) + 耗[D₂](u₂, D₂.out x₂ u₂) ≤
      补[D₁](u₁, D₁.out x₁ u₁) + 补[D₂](u₂, D₂.out x₂ u₂)) :
    闭[(coupledPair D₁ D₂).allowedStepRel Allowed] (fun p => 储[D₁](p.1) + 储[D₂](p.2) ≤ R) ∧
    (∀ x₁ x₂, 储[D₁](x₁) + 储[D₂](x₂) ≤ R →
      核[守步[(coupledPair D₁ D₂).allowedStepRel Allowed,
              fun p => 储[D₁](p.1) + 储[D₂](p.2) ≤ R]] (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, 储[D₁](x₁) + 储[D₂](x₂) ≤ R →
      Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      储[D₁](x₁') + 储[D₂](x₂') ≤ R) :=
  Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant D₁ D₂ Allowed R hNeu

/-- **闭核合一（跨层原生合一）**：对任意单组件自然数耗散系统，只要允许输入下 `耗 ≤ 补`，
则从单步闭性 `闭` 并行导出传递可达保持（`«闭之及»`）与最大不动点核（`«核为至大守»`），再由核导出全有限迹守界（`Trace`）。
*量词精度*：与其他 `Gfp` 安全性陈述一致，本定理不排除空子水平集或守卫内死锁态。 -/
theorem «闭核合一» {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (Allowed : X → U → Prop) (R : Nat)
    (hNeu : ∀ x u, Allowed x u → 耗[D](u, D.out x u) ≤ 补[D](u, D.out x u)) :
    let stepRel := D.allowedStepRel Allowed
    let guard := fun x => 储[D](x) ≤ R
    闭[stepRel] guard ∧
    (∀ x y, guard x → 及[stepRel] x y → guard y) ∧
    (∀ x, guard x → 核[守步[stepRel, guard]] x) ∧
    (∀ x x' us, guard x → Trace (D.toProcess Allowed) x us x' → guard x') := by
  intro stepRel guard
  have hClosed : 闭[stepRel] guard :=
    Becoming.Kernel.DissipativeOpen.nat_neutral_pair_invariant D R hNeu
  refine ⟨hClosed, fun x y hx hReach => «闭之及» hClosed hx hReach, «核为至大守» (fun _ h => h) hClosed, ?_⟩
  intro x x' us hx hTr
  exact («核即全步守» (D.toProcess Allowed) guard x).mp
    («核为至大守» (fun _ h => h) hClosed x hx) x' ⟨us, hTr⟩

/-! ## 六、双防火墙与跨层原生合一（`«窗验不证全»` / `«独不推义»` / `«四盲合一»` / `«验独并锁»`） -/

/-- **窗验不证全（Firewall 1 抽象母律，由 `«同盲不可两全»` 直接导出）**：
前提：检核谓词 `M` 沿有限窗前缀一致关系 `窗同[T]` 闭合，且存在前 `T` 步相同而目标 `P` 分岔的一对轨道 `(tr₁, tr₂)`（`窗同[T] tr₁ tr₂ ∧ P tr₁ ∧ ¬ P tr₂`）。
结论：(1) 若 `M` 健全（凡满足 `P` 皆不被拒，即保持未拒/不定），则 `M` 对恶尾 `tr₂` 亦必返回未拒（`M tr₂`）；
(2) `M` 绝不能充要刻画 `P`（`¬ ∀ tr, M tr ↔ P tr`）；注：该否定仅排除充要分类，仍允许保守监视器在其余前缀上保守报不定。 -/
theorem «窗验不证全» {S : Type u} (T : Nat)
    (M : (Nat → S) → Prop) (hWin : 闭[«窗同» T] M)
    (P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S}
    (hPre : 窗同[T] tr₁ tr₂) (hGood : P tr₁) (hBad : ¬ P tr₂) :
    ((∀ tr, P tr → M tr) → M tr₂) ∧
    ¬ (∀ tr, M tr ↔ P tr) :=
  ⟨fun hSound => hWin tr₁ (hSound tr₁ hGood) tr₂ hPre,
   «同盲不可两全» hPre hGood hBad hWin⟩

/-- **窗验无常证（Firewall 1 实证见证）**：直接桥接 `PremiseRecognition` 实证反例，
任意有限前缀健全监视器在 `0..T` 通过永不蕴涵永续前提成立。 -/
theorem «窗验无常证» (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → Becoming.PremiseRecognition.ConePlantState,
      窗同[T] trGood trBad ∧
      Becoming.PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : Becoming.PremiseRecognition.PremiseMonitor Nat,
        Becoming.PremiseRecognition.MonitorSound
          (Becoming.PremiseRecognition.conePlantPremise drainMax)
          Becoming.PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (Becoming.PremiseRecognition.tracePrefix
            (Becoming.PremiseRecognition.upStreamOf
              Becoming.PremiseRecognition.conePlantUpObs trBad) t) = false) := by
  obtain ⟨⟨trGood, trBad, hPre, hGood, hBad, hMonUp, _⟩, _⟩ :=
    Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise
      upStream drainMax T
  exact ⟨trGood, trBad, hPre, hGood, hBad, fun m hm t ht => (hMonUp m hm t ht).1⟩

/-- **独不推义（Firewall 2 母律，由 `«闭不推»` 一行直接导出）**：
前提：动力学定律满足参量独立性 `独[«律»]`、存在某 `(d, v)` 使 `«律» d v` 成立，且**在同一动力学 `d`** 下存在反参量 `v₀` 使 `¬ «义» d v₀`。
结论：`«律»` 绝不能蕴涵 `«义»`（`¬ ∀ d' v', «律» d' v' → «义» d' v'`）。 -/
theorem «独不推义» {D : Type u} {V : Type v} {«律» «义» : D → V → Prop}
    (hInd : 独[«律»]) {d : D} {v v₀ : V} (hHold : «律» d v) (hFail : ¬ «义» d v₀) :
    ¬ (∀ d' v', «律» d' v' → «义» d' v') := by
  have hClosed : 闭[@«同际» D V] (fun p => «律» p.1 p.2) := by
    intro p hp q hEq
    change p.1 = q.1 at hEq
    have h : «律» p.1 q.2 := hInd p.1 p.2 q.2 hp
    rwa [← hEq]
  have hNo := «闭不推» (P := fun p => «义» p.1 p.2) hClosed (u₁ := (d, v)) (u₂ := (d, v₀)) rfl hHold hFail
  exact fun hImp => hNo (fun p hp => hImp p.1 p.2 hp)

/-- **四盲合一（原生跨层四合一母定理，`0` 公理）**：
用真实 Lean 4 证明项一次证成：
(1) **商盲**（`同[R]` 不可分对击破一切 `R`-闭合充要证）；
(2) **读盲**（经由摘要 `q` 读出之任意判官 `d ∘ q` 必不能区分 `q s = q t` 而真值分岔之两态）；
(3) **验盲 / Firewall 1**（仅读有限前缀 `0..T` 之监视器绝不能充要认证永续前提）；
(4) **独不推义 / Firewall 2**（参量独立动力学定律 `独[«律»]` 绝不能推出有反参量见证之目标 `«义»`）——
四者全由同一条单行定理 **`«闭不推»`** 直接实例化而来。 -/
theorem «四盲合一» :
    (∀ {U : Type u} {R : «际» U} {P C : U → Prop} {u₁ u₂ : U},
      同[R] u₁ u₂ → P u₁ → ¬ P u₂ → 闭[R] C → ¬ (∀ u, C u ↔ P u)) ∧
    (∀ {S : Type u} {Q : Type v} {W : Type w}
      (q : S → Q) (f : S → W) {s t : S},
      q s = q t → f s ≠ f t → ¬ ∃ d : Q → W, ∀ x, d (q x) = f x) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {«律» «义» : D → V → Prop} {d : D} {v v₀ : V},
      独[«律»] → «律» d v → ¬ «义» d v₀ → ¬ (∀ d' v', «律» d' v' → «义» d' v')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U R P C u₁ u₂ hAgree hYes hNo hClosed
    exact «同盲不可两全» hAgree hYes hNo hClosed
  · intro S Q W q f s t hq hne ⟨d, hd⟩
    have hClosed : 闭[fun x y : S => q x = q y] (fun x => d (q x) = f s) := by
      intro x hx y hxy
      change q x = q y at hxy
      rw [← hxy]
      exact hx
    have hNo := «闭不推» (P := fun x => f x = f s) hClosed hq (hd s) (fun hts => hne hts.symm)
    exact hNo (fun x hx => (hd x).symm.trans hx)
  · intro S T M P tr₁ tr₂ hWin hPre hGood hBad
    exact («窗验不证全» T M hWin P hPre hGood hBad).2
  · intro D V «律» «义» d v v₀ hInd hHold hFail
    exact «独不推义» hInd hHold hFail

/-- **验独并锁（双防火墙联合封装定理）**：
给定 Firewall 1 前提（`闭[«窗同» T] M` 及不可分好/坏轨对 `(tr₁, tr₂)`）与 Firewall 2 前提（`独[«律»]`、`«律» d v` 及同动力学反参量 `¬ «义» d v₀`），
同时得到：有限窗检核器 `M` 不能充要分类 `P`（仍允许保守未拒），且 `«律»` 不能蕴涵 `«义»`。 -/
theorem «验独并锁» {S : Type u} {D : Type v} {V : Type w}
    (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S}
    (hWin : 闭[«窗同» T] M) (hPre : 窗同[T] tr₁ tr₂) (hGood : P tr₁) (hBad : ¬ P tr₂)
    {«律» «义» : D → V → Prop} {d : D} {v v₀ : V}
    (hInd : 独[«律»]) (hHold : «律» d v) (hFail : ¬ «义» d v₀) :
    ¬ (∀ tr, M tr ↔ P tr) ∧ ¬ (∀ d' v', «律» d' v' → «义» d' v') :=
  ⟨(«窗验不证全» T M hWin P hPre hGood hBad).2, «独不推义» hInd hHold hFail⟩

/-! ## 七、竞争时钟与可返未来（`ConstructiveSynthesis` Pillar 3 · `0` 公理） -/

/-- **察转早于三限**：存在对一切容许耗损环境皆有效的统一因果脱锁策略，当且仅当察转之和严小于三限之最小者。 -/
theorem «察转早于三限» (C : CompetingClocks) :
    (∃ π : CausalPolicy, 解锁[C] π) ↔ 几[C] :=
  ConstructiveSynthesis.ReflectiveCapture.reflective_competing_clocks_iff C

/-- **撤接保返**：凡原过程保可返未来且交接满足可撤回条件，则新过程亦保提升后之可返未来。 -/
theorem «撤接保返» {S : Type u} {A : Type v} {C : Type w} {B : Type z}
    {P : Process S A} {Q : Process C B} (π : C → S)
    {T : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hOpen : 返[P, T] s₀) (hRev : «可撤» P Q π s₀ c₀) :
    返[Q, «升标» π T] c₀ :=
  ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff
    π hOpen hRev

/-- **返大于守**：构造性安全陷阱反例——`.hub` 满足守卫安全核 `Viability.Kernel` 且各目标初始均可达，
但一旦走入不可逆分支便永久丧失另一目标（`¬ OpenFuture`），证明单纯安全性并不蕴涵可返未来。 -/
theorem «返大于守» :
    (¬ safeGuard .collapsed) ∧
    Becoming.Viability.Kernel irreversibleBranchProcess safeGuard .hub ∧
    (∀ g, branchTargets g → ∃ u, Reach irreversibleBranchProcess .hub u ∧ g u) ∧
    ¬ 返[irreversibleBranchProcess, branchTargets] .hub :=
  ConstructiveSynthesis.ReflectiveCapture.openFuture_strictly_stronger_than_safety

/-! ## 八、补全 `K2 / K3 / K5 / K9 / K11 / K12` 零公理脊梁（开放外补、并发序读、中界、辨步、私探、催化块、线性粘合、Löb 与不封本体） -/

/-- **复耗必外补（`K2`）**：有限无重族在守恒、定额耗散、常在且任意晚仍被取用下，必不可能长期无外源补给。 -/
theorem «复耗必外补» {F C : Type} [DecidableEq C] {L : Becoming.Flow F C} {W : Becoming.Web F C}
    (hBal : L.Balances W) (hDiss : L.Dissipative) {ds : List C} (hDist : Distinct ds)
    {T₀ : Nat} (hAround : ∀ t, T₀ ≤ t → L.Around ds t)
    (hRecurs : ∀ N, ∃ t, N ≤ t ∧ 0 < L.takers ds t) (N : Nat) :
    ¬ ∀ t, N ≤ t → ¬ 外补[L, ds](t) :=
  Becoming.Flow.fed_from_beyond hBal hDiss hDist hAround hRecurs N

/-- **并溃序守（`K2`）**：共享储备下，两独立合法请求各自安全，但陈旧快照并发必溃至零，而提交后重读序列化恒守核。 -/
theorem «并溃序守» :
    (Becoming.PolyComposition.ConcurrentSerialWitness.csProc.step
      Becoming.PolyComposition.ConcurrentSerialWitness.st₀
      (.reconfigA Becoming.PolyComposition.ConcurrentSerialWitness.reqA)
      Becoming.PolyComposition.ConcurrentSerialWitness.stA ∧
     Becoming.Viability.Kernel
      Becoming.PolyComposition.ConcurrentSerialWitness.csProc
      Becoming.PolyComposition.ConcurrentSerialWitness.csGuard
      Becoming.PolyComposition.ConcurrentSerialWitness.stA) ∧
    (Becoming.PolyComposition.ConcurrentSerialWitness.csProc.step
      Becoming.PolyComposition.ConcurrentSerialWitness.st₀
      (.reconfigB Becoming.PolyComposition.ConcurrentSerialWitness.reqB)
      Becoming.PolyComposition.ConcurrentSerialWitness.stB ∧
     Becoming.Viability.Kernel
      Becoming.PolyComposition.ConcurrentSerialWitness.csProc
      Becoming.PolyComposition.ConcurrentSerialWitness.csGuard
      Becoming.PolyComposition.ConcurrentSerialWitness.stB) ∧
    ((Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0).1 () = 4 ∧
     (Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 1).1 () = 3 ∧
     (Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 2).1 () = 1 ∧
     (Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 3).1 () = 0 ∧
     ¬ Becoming.Viability.Kernel
      Becoming.PolyComposition.ConcurrentSerialWitness.concurrentUnguardedProcess
      (fun st => 3 ≤ st.1 ())
      (Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0)) ∧
    (Becoming.Transactions.fresh
      Becoming.PolyComposition.ConcurrentSerialWitness.w₁.installation
      Becoming.PolyComposition.ConcurrentSerialWitness.reqB.req = false ∧
     Becoming.Reconfiguration.reconfigure
      Becoming.PolyComposition.ConcurrentSerialWitness.reqB'.opened
      Becoming.PolyComposition.ConcurrentSerialWitness.reqB'.amount
      Becoming.PolyComposition.ConcurrentSerialWitness.reqB'.depth
      Becoming.PolyComposition.ConcurrentSerialWitness.reqB'.candidate
      Becoming.PolyComposition.ConcurrentSerialWitness.w₁ = none ∧
     (∀ st', ¬ Becoming.PolyComposition.ConcurrentSerialWitness.csProc.step
      Becoming.PolyComposition.ConcurrentSerialWitness.stA
      (.reconfigB Becoming.PolyComposition.ConcurrentSerialWitness.reqB') st') ∧
     Becoming.Viability.Kernel
      Becoming.PolyComposition.ConcurrentSerialWitness.csProc
      Becoming.PolyComposition.ConcurrentSerialWitness.csGuard
      Becoming.PolyComposition.ConcurrentSerialWitness.st₀) :=
  Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy

/-- **中界在粗细间（`K3`）**：当粗划分因盲区失守、细划分因界面维护超限失守而中划分可行时，
严格满足划分粒数夹逼 `classCount O_coarse < classCount O_star < classCount O_fine`。 -/
theorem «中界在粗细间» {X Act : Type}
    (xs : List X) (hNe : xs ≠ []) (acts : List Act)
    (stepDebit : X → Act → Becoming.EndogenousHeadroomDP.ExtNat)
    (ifaceDraw : GenerativeViability.Partition X → Nat)
    (hIfaceMono : ∀ O₁ O₂, GenerativeViability.classCount xs O₁ ≤ GenerativeViability.classCount xs O₂ →
      ifaceDraw O₁ ≤ ifaceDraw O₂)
    (O_coarse O_star O_fine : GenerativeViability.Partition X) (floor R_max : Nat)
    (hCoarseFail : ∃ x, x ∈ xs ∧ GenerativeViability.ExtLt (.fin R_max)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (GenerativeViability.fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs x))))
    (hFineFail : R_max < floor + ifaceDraw O_fine)
    (hViable : Becoming.EndogenousHeadroomDP.ExtLe
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (GenerativeViability.worstTotalBurden xs acts stepDebit ifaceDraw O_star))
      (.fin R_max))
    (hRefCoarse : GenerativeViability.Refines xs O_star O_coarse) :
    (∃ x, x ∈ xs ∧ GenerativeViability.ExtLt (.fin R_max)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (GenerativeViability.totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x)))) ∧
    (∀ x, x ∈ xs → GenerativeViability.ExtLt (.fin R_max)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (GenerativeViability.totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x)))) ∧
    GenerativeViability.classCount xs O_coarse < GenerativeViability.classCount xs O_star ∧
    GenerativeViability.classCount xs O_star < GenerativeViability.classCount xs O_fine :=
  GenerativeViability.boundary_sweet_spot_sandwich xs hNe acts stepDebit ifaceDraw
    hIfaceMono O_coarse O_star O_fine floor R_max hCoarseFail hFineFail hViable hRefCoarse

/-- **常律二限步（`K5`）**：在至少两值输出字母表上，统一辨明全部不超过 `N` 态的常持规则轨道当且仅当步长 `L ≥ 2N - 1`。 -/
theorem «常律二限步» {O : Type w} {x y : O} (hTwo : x ≠ y) (N L : Nat) :
    Becoming.Pace.StretchFixes O N L ↔ N + N - 1 ≤ L :=
  Becoming.Pace.pace_law hTwo N L

/-- **私探破伪（`K9` · `0` 公理）**：只要存在可区分响应且伪装策略盲于私密挑战，
则必存在二元私探在系统崩塌前抓获伪装，同时诚实系统对所有挑战恒过并保核。 -/
theorem «私探破伪»
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : Becoming.PerformativeRecognition.PlantState}
    (hs : Becoming.PerformativeRecognition.plantGuard s) :
    (∃ c : Bool,
      Becoming.PerformativeRecognition.auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub ∧
      1 ≤ (Becoming.PerformativeRecognition.challengeStep expected c (facadePolicy c) true s).sub ∧
      (2 ≤ s.sub → 1 ≤ (Becoming.PerformativeRecognition.plantStep s (.drain 1)).sub)) ∧
    (∀ c : Bool,
      Becoming.PerformativeRecognition.auditCatches expected c (expected c) = false ∧
      Becoming.Viability.Kernel
        (Becoming.PerformativeRecognition.honestChallengeProc expected c)
        Becoming.PerformativeRecognition.plantGuard s) :=
  Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse
    expected hDiff facadePolicy hBlind hs

/-- **借复守核（`K11` · `0` 公理）**：在任意交换右消序标度上，段内有界借 `B` 且段末还清即认证催化块闭性、永续 `核` 与全迹守卫。 -/
theorem «借复守核» {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M) (hCancel : RightCancellative M)
    {Allowed : X → U → Prop} {σ : Nat → Nat} (hStrict : Becoming.Strict σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (s u) (补[D](u, D.out x u)))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (耗[D](u, D.out x u)) (d u))
    (R B : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s))
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u → M.le (M.sum w d) (M.add B (M.sum w s)))
    {guard : X → Prop} (hSound : ∀ x, D.sublevel (M.add R B) x → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : D.sublevel R x₀) :
    闭[D.allowedStepRel Allowed] («借复» D Allowed σ Epoch R) ∧
    核[守步[D.allowedStepRel Allowed, guard]] x₀ ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x₀ us x') → guard x') :=
  Becoming.CatalyticBlockViability.catalytic_block_gfp_viability
    D hI hCancel hStrict hEpochStep s d hs hd R B hReturn hBorrow hSound hEp₀ hSub₀

/-- **二步逾一步（`K11` · `0` 公理）**：`catBuf B`（`0 < B`）具体见证：排除任意储量亚水平集闭集、
任意含初态 `(R, false)` 且蕴涵守卫 `guard` 之储量闭集，以及满足指定条件之单步松弛模拟证书；
但二步催化块严格认证永续 `核`、双向存活性与振荡活轨。 -/
theorem «二步逾一步» (R B : Nat) (hB : 0 < B) :
    let D := Becoming.CatalyticBlockViability.catBuf B
    let guard : (Nat × Bool) → Prop := fun x => 储[D](x) ≤ R + B
    (∃ x u, Becoming.CatalyticBlockViability.catAllowed x u ∧
      补[D](u, D.out x u) < 耗[D](u, D.out x u)) ∧
    (∀ R', ¬ 闭[D.allowedStepRel Becoming.CatalyticBlockViability.catAllowed] (D.sublevel R')) ∧
    (∀ I : Nat → Prop, I (储[D]((R, false))) →
      闭[D.allowedStepRel Becoming.CatalyticBlockViability.catAllowed] (fun x => I (储[D](x))) →
      ¬ ∀ x, I (储[D](x)) → guard x) ∧
    (∀ {ActQ : Type} {R_macro : Process Nat ActQ} {σ : Nat → Nat}
      (sim : Becoming.LaxSim (D.toProcess Becoming.CatalyticBlockViability.catAllowed)
        R_macro D.storage σ Becoming.SlackDist.nat),
      (∀ k, σ (k + 1) = σ k + 1) →
      (∀ q b q', R_macro.step q b q' → q' ≤ q) →
      (∀ t₁ t₂ x, sim.Epoch t₁ x → sim.Epoch t₂ x) →
      (∀ t x y, 储[D](x) = 储[D](y) → sim.Epoch t x → sim.Epoch t y) →
      sim.Epoch (σ 0) (R, false) →
      ∀ Δ : Nat, ¬ (sim.α Δ + sim.ε ≤ Δ)) ∧
    (核[守步[D.allowedStepRel Becoming.CatalyticBlockViability.catAllowed, guard]] (R, false) ∧
      ((Becoming.CatalyticBlockViability.catBuf_stride_two_symmetric_laxSim B).α 0 +
        (Becoming.CatalyticBlockViability.catBuf_stride_two_symmetric_laxSim B).ε ≤ 0) ∧
      Becoming.Viability.Kernel (D.toProcess Becoming.CatalyticBlockViability.catAllowed) guard (R, false) ∧
      Becoming.Viability.Kernel (D.toProcess Becoming.CatalyticBlockViability.catAllowed) guard (R, true) ∧
      (∀ k, (Becoming.CatalyticBlockViability.oscRun R B).state (2 * k) = (R, false) ∧
            (Becoming.CatalyticBlockViability.oscRun R B).state (2 * k + 1) = (R + B, true))) :=
  Becoming.CatalyticBlockViability.catalytic_stride_two_strict_separation R B hB

/-- **谬证无全合（`K12` · `0` 公理）**：交换量线性约束系只要存在抵消而目标和不为零的矛盾见证，就绝无全局截面（`«无全合»`）。 -/
theorem «谬证无全合» {K C G A B : Type} {M : Becoming.Amounts A}
    {S : Becoming.LinearSystem K C G M}
    {N : Becoming.Amounts B} {ws : List (K × Becoming.Amounts.Additive M N)}
    (hContra : S.Contradicts ws) : «无全合» S.support :=
  S.contradicts_noGlobal hContra

/-- **及尽即自证（`K12` · `0` 公理）**：内核盒算子在点 `x` 上对一切谓词满足 Löb 公理，
当且仅当关系在 `x` 上三角传递且 `x` 沿每一分支皆终尽。 -/
theorem «及尽即自证» {S : Type u} {R : «际» S} {x : S} :
    (∀ P : S → Prop, 自证[R, P] x) ↔ ((∀ y z, R x y → R y z → R x z) ∧ 尽[R] x) :=
  Becoming.LobFrame.lobAt_iff

/-- **裕足开界无封（`K12` · `0` 公理）**：任意带一步余裕的存活本体阶段，皆存在锚定、保核且不封锁的开放扩展。 -/
theorem «裕足开界无封» (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State)
    (hKern : Becoming.Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    let O' := OpenOntology.nonSealingExtensionStage O s₀
    let ext := OpenOntology.nonSealingExtensionRefining O s₀
    ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
      h.pullback = ext.pullback ∧
      不封[ext] ∧
      Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
      Becoming.Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
      Becoming.Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
      O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
      O.anchorGuard (h.pullback.projState (.inr PUnit.unit)) :=
  OpenOntology.open_ontology_universal_non_sealing O s₀ hKern hHeadroom

/-! ## 九、符号对等性与破假数学/假道理四盾（原生 `0` 公理证明与合一） -/

/-- **码易律不异（原生 `0` 公理证明 · 双射拉回不变性）**：
对任意两个载体 `A, B` 及互逆双射 `互逆[f, g]`，沿拉回 `R' y₁ y₂ := R (g y₁) (g y₂)`、`P' y := P (g y)`、`G' y := G (g y)`
严格保持四项指定构造：(1) `闭`、(2) `及`、(3) `核[守步]`、(4) `同`。
*边界说明*：本定理陈述的是双射拉回下的四项形式构造不变性（为字与数学符号的转码对等提供形式化支点，而非对自然语言实证使用习惯的经验断言）。 -/
theorem «码易律不异» {A : Type u} {B : Type v} (f : A → B) (g : B → A)
    (hBij : 互逆[f, g]) (R : «际» A) (P G : A → Prop) :
    let R' : «际» B := fun y₁ y₂ => R (g y₁) (g y₂)
    let P' : B → Prop := fun y => P (g y)
    let G' : B → Prop := fun y => G (g y)
    (闭[R] P ↔ 闭[R'] P') ∧
    (∀ x₁ x₂, 及[R] x₁ x₂ ↔ 及[R'] (f x₁) (f x₂)) ∧
    (∀ x, 核[守步[R, G]] x ↔ 核[守步[R', G']] (f x)) ∧
    (∀ u₁ u₂, 同[R] u₁ u₂ ↔ 同[R'] (f u₁) (f u₂)) := by
  intro R' P' G'
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hClosed y₁ hy₁ y₂ hry
      exact hClosed (g y₁) hy₁ (g y₂) hry
    · intro hClosed' x₁ hx₁ x₂ hrx
      have hx₁' : P' (f x₁) := by change P (g (f x₁)); rw [hBij.1 x₁]; exact hx₁
      have hrx' : R' (f x₁) (f x₂) := by change R (g (f x₁)) (g (f x₂)); rw [hBij.1 x₁, hBij.1 x₂]; exact hrx
      have hx₂' : P' (f x₂) := hClosed' (f x₁) hx₁' (f x₂) hrx'
      change P (g (f x₂)) at hx₂'
      rwa [hBij.1 x₂] at hx₂'
  · intro x₁ x₂
    constructor
    · intro hReach
      exact Becoming.«保之及» f (fun a b hab => by
        change R (g (f a)) (g (f b))
        rw [hBij.1 a, hBij.1 b]
        exact hab) hReach
    · intro hReach'
      have hBack : 及[R] (g (f x₁)) (g (f x₂)) :=
        Becoming.«保之及» g (fun y₁ y₂ hy => hy) hReach'
      rwa [hBij.1 x₁, hBij.1 x₂] at hBack
  · intro x
    constructor
    · rintro ⟨K, hPost, hx⟩
      refine ⟨fun y => K (g y), ?_, ?_⟩
      · intro y hy
        exact ⟨(hPost (g y) hy).1, fun y₂ hy₂ => (hPost (g y) hy).2 (g y₂) hy₂⟩
      · change K (g (f x))
        rw [hBij.1 x]
        exact hx
    · rintro ⟨K', hPost', hfx⟩
      refine ⟨fun a => K' (f a), ?_, hfx⟩
      intro a ha
      have hga : G' (f a) := (hPost' (f a) ha).1
      change G (g (f a)) at hga
      rw [hBij.1 a] at hga
      refine ⟨hga, fun b hab => ?_⟩
      have hab' : R' (f a) (f b) := by
        change R (g (f a)) (g (f b))
        rw [hBij.1 a, hBij.1 b]
        exact hab
      exact (hPost' (f a) ha).2 (f b) hab'
  · intro u₁ u₂
    change R u₁ u₂ ↔ R (g (f u₁)) (g (f u₂))
    rw [hBij.1 u₁, hBij.1 u₂]

/-- **无实皆可推（原生 `0` 公理证明 · 逻辑空前提坍塌 vs 见证阻爆）**：
(1) 若谓词 `H` 逻辑上为空（`∀ x, ¬ H x`），则 `∀ x, H x → P x` 对任意 `P` 平凡成立；
(2) 若存在逻辑见证 `∃ x₀, H x₀`，则 `¬ ∀ x, H x → False`。
*边界说明*：本定理刻画纯逻辑空前提坍塌；实际现实系统是否满足前提则归属 Rule 2（Firewall 1 经验识别，不由此定理给出）。 -/
theorem «无实皆可推» {U : Type u} (H : U → Prop) :
    ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
    ((∃ x₀, H x₀) → ¬ ∀ x, H x → False) :=
  ⟨fun hEmpty _ x hx => False.elim (hEmpty x hx),
   fun ⟨x₀, hx₀⟩ hFalse => hFalse x₀ hx₀⟩

/-- **通而不封（原生 `0` 公理三条独立定理之封装合取）**：
将三条已证定理打包为单一入口：(1) `«自指无全言»`、(2) `«宽界必分盲»`、(3) `«裕足开界无封»`。
*边界说明*：本声明是三条各自独立前提定理的合取封装，不另行宣称统一的跨系统融洽性定理。 -/
theorem «通而不封» :
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, 言[Iff, ψ] g) ∧
    (∀ {U : Type u} {R R' : «际» U} {P : U → Prop} {u₁ u₂ : U},
      细[R', R] → 同[R] u₁ u₂ → P u₁ → ¬ P u₂ →
      (∃ C : U → Prop, 闭[R'] C ∧ ∀ u, C u ↔ P u) →
      (∀ C : U → Prop, 闭[R] C → 闭[R'] C) ∧
      (¬ ∃ C : U → Prop, 闭[R] C ∧ ∀ u, C u ↔ P u) ∧
      (¬ 同[R'] u₁ u₂) ∧
      (∃ x y, 同[R] x y ∧ ¬ 同[R'] x y)) ∧
    (∀ (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State),
      Becoming.Viability.Kernel O.proc O.fullGuard s₀ →
      (∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) →
      let O' := OpenOntology.nonSealingExtensionStage O s₀
      let ext := OpenOntology.nonSealingExtensionRefining O s₀
      ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
        h.pullback = ext.pullback ∧ 不封[ext] ∧
        Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
        Becoming.Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
        Becoming.Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
        O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
        O.anchorGuard (h.pullback.projState (.inr PUnit.unit))) :=
  ⟨fun ψ => «自指无全言» ψ,
   fun hRef hCoarse hYes hNo hWide => «宽界必分盲» hRef hCoarse hYes hNo hWide,
   fun O s₀ hKern hHead => «裕足开界无封» O s₀ hKern hHead⟩

/-- **四盾判真伪（原生 `0` 公理四条边界定理之封装合取）**：
将四条各自具备显式前提的否定边界定理打包并列：
(1) `«无实皆可推»`（空前提逻辑坍塌）；(2) `«自指无全言»`（对角不可穷尽）；
(3) `«窗验不证全»` 之充要否定半支（给定窗闭与分岔轨对，排除充要分类，仍允许保守未拒）；
(4) `«独不推义»`（给定 `独[«律»]`、成立见证与同动力学反参量，否定蕴涵）。
*边界说明*：本声明是四条独立限制性定理的合取封装，并非统一的“真理性充分判据”。 -/
theorem «四盾判真伪» :
    (∀ {U : Type u} (H : U → Prop),
      ((∀ x, ¬ H x) → ∀ (P : U → Prop) (x : U), H x → P x) ∧
      ((∃ x₀, H x₀) → ¬ ∀ x, H x → False)) ∧
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, 言[Iff, ψ] g) ∧
    (∀ {S : Type u} (T : Nat) (M P : (Nat → S) → Prop) {tr₁ tr₂ : Nat → S},
      闭[«窗同» T] M → 窗同[T] tr₁ tr₂ → P tr₁ → ¬ P tr₂ → ¬ (∀ tr, M tr ↔ P tr)) ∧
    (∀ {D : Type u} {V : Type v} {«律» «义» : D → V → Prop} {d : D} {v v₀ : V},
      独[«律»] → «律» d v → ¬ «义» d v₀ → ¬ (∀ d' v', «律» d' v' → «义» d' v')) :=
  ⟨fun H => «无实皆可推» H,
   fun ψ => «自指无全言» ψ,
   fun {_} T M P {_ _} hWin hPre hGood hBad => («窗验不证全» T M hWin P hPre hGood hBad).2,
   fun hInd hHold hFail => «独不推义» hInd hHold hFail⟩

end Native

/-! ## 八、1:1 国际 ASCII / English 镜像层（`Daoli.EN.Core` · `公` Common Ground） -/

namespace EN.Core

open Daoli.Native

abbrev closed_along_reach := @«闭之及»
abbrev closed_along_closure := @«闭即所闭»
abbrev gfp_is_fixed := @«核即自守»
abbrev gfp_greatest_guard := @«核为至大守»
abbrev gfp_iff_all_traces_guard := @«核即全步守»
abbrev closed_not_entails := @«闭不推»
abbrev quotient_blindness_no_exact_cert := @«同盲不可两全»
abbrev quotient_blindness_trilemma := @«同盲三判»
abbrev closed_cert_iff_target_closed := @«闭证即标闭»
abbrev exact_summary_iff_fibers := @«拟确即分同»
abbrev widening_refines_separates := @«宽界必分盲»
abbrev crossed_contexts_refute_total_order := @«错局无全序»
abbrev bounded_rank_stabilizes := @«限秩必同»
abbrev diagonal_gap_unsaid := @«移遗不言»
abbrev claims_incomplete := @«自指无全言»
abbrev finite_stock_unheld := @«限态不尽异»
abbrev nat_stretch_balance := @«步储补耗衡»
abbrev cyclic_pair_neutral_gfp := @«偶环中和守核»
abbrev closed_gfp_dissipative_unification := @«闭核合一»
abbrev finite_prefix_monitor_cannot_certify_eternal := @«窗验不证全»
abbrev finite_prefix_no_green_light_witness := @«窗验无常证»
abbrev paramIndep_cannot_entail_target := @«独不推义»
abbrev four_blindnesses_unified := @«四盲合一»
abbrev dual_firewall_joint_lock := @«验独并锁»
abbrev reflective_competing_clocks_iff := @«察转早于三限»
abbrev revocable_handoff_preserves_open_future := @«撤接保返»
abbrev open_future_strictly_stronger_than_safety := @«返大于守»
abbrev fed_from_beyond := @«复耗必外补»
abbrev concurrent_serial_dichotomy := @«并溃序守»
abbrev boundary_sweet_spot_sandwich := @«中界在粗细间»
abbrev pace_law := @«常律二限步»
abbrev private_challenge_catches_facade_before_collapse := @«私探破伪»
abbrev catalytic_block_gfp_viability := @«借复守核»
abbrev catalytic_stride_two_strict_separation := @«二步逾一步»
abbrev contradicts_noGlobal := @«谬证无全合»
abbrev lobAt_iff := @«及尽即自证»
abbrev open_ontology_universal_non_sealing := @«裕足开界无封»
abbrev symbol_relabeling_preserves_invariants := @«码易律不异»
abbrev vacuous_premise_entails_anything := @«无实皆可推»
abbrev coherent_yet_unsealed := @«通而不封»
abbrev four_gates_against_fake_symbol_systems := @«四盾判真伪»

end EN.Core

/-! ## 十、`#print axioms` 全量零公理审计（41/41 声明必须零公理） -/

#print axioms Daoli.Native.«闭之及»
#print axioms Daoli.Native.«闭即所闭»
#print axioms Daoli.Native.«核即自守»
#print axioms Daoli.Native.«核为至大守»
#print axioms Daoli.Native.«核即全步守»
#print axioms Daoli.Native.«闭不推»
#print axioms Daoli.Native.«同盲不可两全»
#print axioms Daoli.Native.«同盲三判»
#print axioms Daoli.Native.«闭证即标闭»
#print axioms Daoli.Native.«拟确即分同»
#print axioms Daoli.Native.«宽界必分盲»
#print axioms Daoli.Native.«错局无全序»
#print axioms Daoli.Native.«限秩必同»
#print axioms Daoli.Native.«移遗不言»
#print axioms Daoli.Native.«自指无全言»
#print axioms Daoli.Native.«限态不尽异»
#print axioms Daoli.Native.«步储补耗衡»
#print axioms Daoli.Native.«偶环中和守核»
#print axioms Daoli.Native.«闭核合一»
#print axioms Daoli.Native.«窗验不证全»
#print axioms Daoli.Native.«窗验无常证»
#print axioms Daoli.Native.«独不推义»
#print axioms Daoli.Native.«四盲合一»
#print axioms Daoli.Native.«验独并锁»
#print axioms Daoli.Native.«察转早于三限»
#print axioms Daoli.Native.«撤接保返»
#print axioms Daoli.Native.«返大于守»
#print axioms Daoli.Native.«复耗必外补»
#print axioms Daoli.Native.«并溃序守»
#print axioms Daoli.Native.«中界在粗细间»
#print axioms Daoli.Native.«常律二限步»
#print axioms Daoli.Native.«私探破伪»
#print axioms Daoli.Native.«借复守核»
#print axioms Daoli.Native.«二步逾一步»
#print axioms Daoli.Native.«谬证无全合»
#print axioms Daoli.Native.«及尽即自证»
#print axioms Daoli.Native.«裕足开界无封»
#print axioms Daoli.Native.«码易律不异»
#print axioms Daoli.Native.«无实皆可推»
#print axioms Daoli.Native.«通而不封»
#print axioms Daoli.Native.«四盾判真伪»

end Daoli
