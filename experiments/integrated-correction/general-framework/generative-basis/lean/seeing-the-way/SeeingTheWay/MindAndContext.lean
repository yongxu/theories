import SeeingTheWay.Glyphs

/-!
# 见道 · 心、境、操作容阶与对称分区他心 (`SeeingTheWay.MindAndContext`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) formalization of:
1. **Situational Wisdom on a `«道场»` (`«道场随境不可单标量»`, `«互补良知不可单分»`)**:
   specialized directly onto `F.«活»` via `total_refutes_crossed_relations` & `monotone_scalar_collapse`.
2. **4-State, 2-Context Dynamic World (`«四态场»`) & Operational Representation Capacity (`«容阶与见道双分离»`)**:
   - `«四态»` = `«兴»` / `«和»` (oscillating inside `«道»`), `«危»` (satisfies `«齐活»` NOW yet
     transitions to `«竭»`, so `«齐活» «危» ∧ ¬ «道» «四态场» «危»` — genuinely exercising `Gfp`!),
     and `«竭»` (passes `«常境»` yet fails `«逆境»` — genuinely exercising multi-context viability!);
   - Capacity is the actual code-space cardinality `Fin cap` (zero dummy integer labels):
     `Fin 1` always blind (`«一码必盲»`), `Fin 2` sees (`«低容明心»`), and for every `k : Nat`,
     `Fin (k + 3)` surjectively utilizing `k + 3` proxy codes still fails (`«高容盲心» k`)!
3. **Symmetric Two-Agent Observation-Partition Theory of Mind (`«重测»`, `«共见»`)**:
   - `«共见当且仅当全阶重测»`: exact `0`-axiom equivalence `«共见» obs P x ↔ ∀ k, «重测» obs k P x`;
   - `«齐识则共见»`: derives `«道» F x ↔ «共见» obs («道» F) x` directly from individual `«识道»`
     + observation-compatible epistemic accessibility (`hObsCompat`);
   - `«有限重测不足共见»`: uses **two genuinely distinct symmetric observation equivalence relations**
     `«甲观» n = n / 2` (`{0,1}, {2,3}, ...`) and `«乙观» n = (n + 1) / 2` (`{0}, {1,2}, {3,4}, ...`)
     — genuine `«同象»` Kripke partitions of concrete minds — proving `k`-order ToM holds at `0` for
     `(· ≤ k)` while `(k + 1)`-order ToM and `«共见»` FAIL for EVERY `k : Nat`!
-/

namespace «见道»

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched

universe u v w

/-! ## 一、道场随境智慧不可单标量（Situational Wisdom Is Non-Scalar） -/

/-- **道场随境不可单标量 (`daofield_situational_not_scalar`)**：
直接特化于 `F : «道场» «世» «境»` 之情境存续 `F.«活»`：只要两情境 `(c₁, c₂)` 在两状态 `(a₁, a₂)` 上
交叉存活，就**不存在任何全序 `le`** 能在道场一切情境下一致保活。 -/
theorem «道场随境不可单标量» {«世» : Type u} {«境» : Type v}
    (F : «道场» «世» «境») (le : «世» → «世» → Prop)
    (hTot : ∀ x y, le x y ∨ le y x)
    {c₁ c₂ : «境»} {a₁ a₂ : «世»}
    (h₁₁ : F.«活» c₁ a₁) (h₁₂ : ¬ F.«活» c₁ a₂) (h₂₂ : F.«活» c₂ a₂) (h₂₁ : ¬ F.«活» c₂ a₁) :
    ¬ (∀ x y, le x y → ∀ c, F.«活» c x → F.«活» c y) :=
  total_refutes_crossed_relations F.«活» le hTot h₁₁ h₁₂ h₂₂ h₂₁

/-- **互补良知不可单分 (`complementary_liangzhi_not_scalar`)**。 -/
theorem «互补良知不可单分» {«世» : Type u} {«标» : Type v}
    (ord : TotalPreorder «标») (viab : «世» → «世» → Prop)
    {a b : «世»} (hComp : viab a b) (hClA : ¬ viab a a) (hClB : ¬ viab b b)
    (score : «世» → «标») (cert : «标» → «标» → Prop) (hUp : UpwardClosed ord cert) :
    ¬ ((∀ x y, viab x y → cert (score x) (score y)) ∧
       (∀ x y, cert (score x) (score y) → viab x y)) :=
  monotone_scalar_collapse ord viab hComp hClA hClB score cert hUp

/-! ## 二、心智结构、识道与四态二境操作容量分离 -/

/-- 居于共在世界 `«世»` 中的心智：以观测表征空间 `«象»` 为载体，具观测映 `«观»`、内部识断 `«认»` 与行动 `«行»`。 -/
structure «心智» («世» : Type u) («象» : Type w) where
  «观» : «世» → «象»
  «认» : «象» → Prop
  «行» : «世» → «世»

/-- 心智 `M` 诱导的观测不可分关系：`x` 与 `y` 在 `M.«观»` 下同象。 -/
def «同象» {«世» : Type u} {«象» : Type w} (M : «心智» «世» «象») : «世» → «世» → Prop :=
  fun x y => M.«观» x = M.«观» y

/-- 心智之显见域：`M` 借自身观测 `«观»` 所认之状态集。 -/
def «见域» {«世» : Type u} {«象» : Type w} (M : «心智» «世» «象») : «世» → Prop :=
  fun x => M.«认» (M.«观» x)

/-- **识道 (`SeeingTheWay`)**：
1. 内部识断准确吻合客观之 `«道»`（`∀ x, «见域» M x ↔ «道» F x`）；
2. 在道中行动必沿真实因果转移 `F.«缘»`（`∀ x, «道» F x → F.«缘» x (M.«行» x)`）。
注：由 `«道自闭»` 自动推出后继仍在道中（`«识道行不离道»`），无冗余前提。 -/
def «识道» {«世» : Type u} {«境» : Type v} {«象» : Type w}
    (F : «道场» «世» «境») (M : «心智» «世» «象») : Prop :=
  (∀ x, «见域» M x ↔ «道» F x) ∧
  (∀ x, «道» F x → F.«缘» x (M.«行» x))

/-- 识道记号：`M ⊨道[F]`。 -/
scoped notation:55 M:55 " ⊨道[" F "]" => «见道».«识道» F M

/-- **识道行不离道 (`seeing_action_stays_in_dao`)**。 -/
theorem «识道行不离道» {«世» : Type u} {«境» : Type v} {«象» : Type w}
    {F : «道场» «世» «境»} {M : «心智» «世» «象»} (hSee : M ⊨道[F])
    {x : «世»} (hx : «道» F x) : «道» F (M.«行» x) :=
  «道自闭» F x hx (M.«行» x) (hSee.2 x hx)

/-- 任何经由观测 `«观»` 因子化的 `«见域»` 都在 `«同象»` 下封闭。 -/
theorem «见域同象闭» {«世» : Type u} {«象» : Type w} (M : «心智» «世» «象») :
    闭[«同象» M] («见域» M) := by
  intro x hx y hEq
  show M.«认» (M.«观» y)
  rw [← hEq]
  exact hx

/-- **识道必分死活 (`seeing_requires_separating_dao`)**。 -/
theorem «识道必分死活» {«世» : Type u} {«境» : Type v} {«象» : Type w}
    {F : «道场» «世» «境»} {M : «心智» «世» «象»} (hSee : M ⊨道[F])
    {x y : «世»} (hx : «道» F x) (hy : ¬ «道» F y) :
    M.«观» x ≠ M.«观» y := by
  intro hEq
  have hRef := agree_refutes_closed_cert (Agree := «同象» M) (PropU := «道» F)
    hEq hx hy («见域» M) («见域同象闭» M)
  exact hRef.2.2 ⟨fun u hu => (hSee.1 u).mpr hu, fun u hu => (hSee.1 u).mp hu⟩

/-- **操作容量下限墙 (`capacity_one_always_blind`)**：
在任何存在 `(«道», ¬ «道»)` 分裂的共在道场中，**每一个** `Fin 1` 心智皆必然不识道。 -/
theorem «一码必盲» {«世» : Type u} {«境» : Type v}
    (F : «道场» «世» «境») {s₁ s₂ : «世»} (hDao : «道» F s₁) (hNot : ¬ «道» F s₂)
    (M : «心智» «世» (Fin 1)) : ¬ (M ⊨道[F]) := by
  intro hSee
  have hEq : M.«观» s₁ = M.«观» s₂ := by
    apply Fin.ext
    have h1 : (M.«观» s₁).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (M.«观» s₁).isLt)
    have h2 : (M.«观» s₂).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (M.«观» s₂).isLt)
    exact h1.trans h2.symm
  exact «识道必分死活» hSee hDao hNot hEq

/-! ### 四态二境动态世界（真正动用 `Gfp` 共归纳与多情境存续） -/

/-- 双情境：`«常境»`（常规顺境）与 `«逆境»`（压力考验境）。 -/
inductive «二境» where
  | «常境» : «二境»
  | «逆境» : «二境»

/-- 四态动态载体：
- `«兴»`, `«和»`：两种互补长存态（双向流转且常/逆二境皆活）；
- `«危»`：当下二境皆活（`«齐活»` 成立！），但因果一步坠入 `«竭»`，故 **不在 `«道»` 中**（真正考验 `Gfp`！）；
- `«竭»`：在 `«常境»` 下尚似存活，却在 `«逆境»` 下崩塌（真正考验多情境！）。 -/
inductive «四态» where
  | «兴» : «四态»
  | «和» : «四态»
  | «危» : «四态»
  | «竭» : «四态»

/-- 四态流转行动：`«兴» ↔ «和»` 持续交替，`«危» ↦ «竭»`，`«竭» ↦ «竭»`。 -/
def «四态转» : «四态» → «四态»
  | .«兴» => .«和»
  | .«和» => .«兴»
  | .«危» => .«竭»
  | .«竭» => .«竭»

/-- 四态二境共在道场（无通配符嵌套模式匹配，严格零公理无 `propext`）。 -/
def «四态场» : «道场» «四态» «二境» where
  «缘» := fun s t => match s with
    | .«兴» => match t with
      | .«兴» => True
      | .«和» => True
      | .«危» => False
      | .«竭» => False
    | .«和» => match t with
      | .«兴» => True
      | .«和» => True
      | .«危» => False
      | .«竭» => False
    | .«危» => match t with
      | .«兴» => False
      | .«和» => False
      | .«危» => False
      | .«竭» => True
    | .«竭» => match t with
      | .«兴» => False
      | .«和» => False
      | .«危» => False
      | .«竭» => True
  «活» := fun c s => match c with
    | .«常境» => True
    | .«逆境» => match s with
      | .«兴» => True
      | .«和» => True
      | .«危» => True
      | .«竭» => False

/-- 四态场之 `«道»` 精确刻画：`«道» «四态场» s ↔ s = .«兴» ∨ s = .«和»`（严格排除当下齐活但一步坠竭之 `«危»`！）。 -/
theorem «四态道判» (s : «四态») : «道» «四态场» s ↔ (s = .«兴» ∨ s = .«和») := by
  constructor
  · intro hDao
    cases s with
    | «兴» => exact Or.inl rfl
    | «和» => exact Or.inr rfl
    | «危» =>
      have hNext : «道» «四态场» .«竭» := «道自闭» «四态场» .«危» hDao .«竭» trivial
      exact False.elim («道必齐活» «四态场» hNext .«逆境»)
    | «竭» =>
      exact False.elim («道必齐活» «四态场» hDao .«逆境»)
  · intro hLive
    have hS : «健闭» «四态场» (fun u => u = .«兴» ∨ u = .«和») := by
      refine ⟨?_, ?_⟩
      · intro u hu c
        cases hu with
        | inl h => subst h; cases c <;> trivial
        | inr h => subst h; cases c <;> trivial
      · intro u hu v huv
        cases hu with
        | inl h =>
          subst h
          cases v with
          | «兴» => exact Or.inl rfl
          | «和» => exact Or.inr rfl
          | «危» => exact False.elim huv
          | «竭» => exact False.elim huv
        | inr h =>
          subst h
          cases v with
          | «兴» => exact Or.inl rfl
          | «和» => exact Or.inr rfl
          | «危» => exact False.elim huv
          | «竭» => exact False.elim huv
    exact «道最大» «四态场» hS s hLive

/-- **当下齐活不等同在道 (`viable_now_strictly_weaker_than_dao`)**：
`«危»` 在 `«常境»` 与 `«逆境»` 下当下皆活（`«齐活»`），却因一步坠竭而严格不在 `«道»` 中；
`«竭»` 在 `«常境»` 下存活却在 `«逆境»` 下失败。证明 `«四态场»` 非退化地动用了 `Gfp` 共归纳与多情境。 -/
theorem «危活而非道» :
    «齐活» «四态场» .«危» ∧ ¬ «道» «四态场» .«危» ∧
    «四态场».«活» .«常境» .«竭» ∧ ¬ «四态场».«活» .«逆境» .«竭» := by
  refine ⟨fun c => by cases c <;> trivial, ?_, trivial, fun h => h⟩
  intro hDao
  cases («四态道判» .«危»).mp hDao with
  | inl h1 => exact «四态».noConfusion h1
  | inr h2 => exact «四态».noConfusion h2

/-- 含无关代理维度 `Nat` 的扩展四态世界 `Nat × «四态»`。 -/
def «扩四态场» : «道场» (Nat × «四态») «二境» where
  «缘» := fun p q => p.1 = q.1 ∧ «四态场».«缘» p.2 q.2
  «活» := fun c p => «四态场».«活» c p.2

/-- 扩四态场之 `«道»` 精确刻画。 -/
theorem «扩四态道判» (p : Nat × «四态») : «道» «扩四态场» p ↔ (p.2 = .«兴» ∨ p.2 = .«和») := by
  constructor
  · intro hDao
    cases h : p.2 with
    | «兴» => exact Or.inl rfl
    | «和» => exact Or.inr rfl
    | «危» =>
      have hStep : «扩四态场».«缘» p (p.1, .«竭») := ⟨rfl, by show «四态场».«缘» p.2 .«竭»; rw [h]; trivial⟩
      have hNext : «道» «扩四态场» (p.1, .«竭») := «道自闭» «扩四态场» p hDao (p.1, .«竭») hStep
      exact False.elim («道必齐活» «扩四态场» hNext .«逆境»)
    | «竭» =>
      have hV : «四态场».«活» .«逆境» p.2 := «道必齐活» «扩四态场» hDao .«逆境»
      rw [h] at hV
      exact False.elim hV
  · intro hLive
    have hS : «健闭» «扩四态场» (fun u => u.2 = .«兴» ∨ u.2 = .«和») := by
      refine ⟨?_, ?_⟩
      · intro u hu c
        show «四态场».«活» c u.2
        cases hu with
        | inl h => rw [h]; cases c <;> trivial
        | inr h => rw [h]; cases c <;> trivial
      · intro u hu v huv
        have hStep : «四态场».«缘» u.2 v.2 := huv.2
        cases hu with
        | inl h =>
          rw [h] at hStep
          cases hv : v.2 with
          | «兴» => exact Or.inl rfl
          | «和» => exact Or.inr rfl
          | «危» => rw [hv] at hStep; exact False.elim hStep
          | «竭» => rw [hv] at hStep; exact False.elim hStep
        | inr h =>
          rw [h] at hStep
          cases hv : v.2 with
          | «兴» => exact Or.inl rfl
          | «和» => exact Or.inr rfl
          | «危» => rw [hv] at hStep; exact False.elim hStep
          | «竭» => rw [hv] at hStep; exact False.elim hStep
    exact «道最大» «扩四态场» hS p hLive

/-- `Fin 2` 低容明心：仅用 2 码分辨 `{«兴», «和»}` 与 `{«危», «竭»}`。 -/
def «低容明心» : «心智» (Nat × «四态») (Fin 2) where
  «观» := fun p => match p.2 with
    | .«兴» => ⟨0, Nat.zero_lt_succ 1⟩
    | .«和» => ⟨0, Nat.zero_lt_succ 1⟩
    | .«危» => ⟨1, Nat.lt_succ_self 1⟩
    | .«竭» => ⟨1, Nat.lt_succ_self 1⟩
  «认» := fun c => c.val = 0
  «行» := fun p => (p.1, «四态转» p.2)

/-- 零公理截断码：`n ≤ m` 时取 `n`，否则截断于 `m`（满射覆盖全部 `Fin (m + 1)`）。 -/
def «截码» : (m : Nat) → Nat → Fin (m + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, 0 => ⟨0, Nat.zero_lt_succ (m + 1)⟩
  | m + 1, n + 1 =>
    let r := «截码» m n
    ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- `«截码» m` 对全部码字 `c : Fin (m + 1)` 满射（无 `Nat.mod` / 无 `propext`）。 -/
theorem «截码满射» : ∀ (m : Nat) (c : Fin (m + 1)), «截码» m c.val = c
  | 0, ⟨0, _⟩ => rfl
  | 0, ⟨_ + 1, hLt⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hLt))
  | m + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨n + 1, hLt⟩ => by
    have hIH := «截码满射» m ⟨n, Nat.lt_of_succ_lt_succ hLt⟩
    exact Fin.ext (congrArg (fun r : Fin (m + 1) => r.val + 1) hIH)

/-- `Fin (k + 3)` 高容盲心：满射利用全部 `k + 3` 个无关代理码，却混淆 `(0, «兴»)` 与 `(0, «危»)`。 -/
def «高容盲心» (k : Nat) : «心智» (Nat × «四态») (Fin (k + 3)) where
  «观» := fun p => «截码» (k + 2) p.1
  «认» := fun _ => True
  «行» := fun p => (p.1, «四态转» p.2)

/-- 低容明心在 `«扩四态场»` 上识道。 -/
theorem «低容明心识道» : «低容明心» ⊨道[«扩四态场»] := by
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · refine Iff.trans ?_ («扩四态道判» p).symm
    cases p with
    | mk n st =>
      cases st with
      | «兴» => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | «和» => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | «危» =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
      | «竭» =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact «四态».noConfusion h1 | inr h2 => exact «四态».noConfusion h2⟩
  · refine ⟨rfl, ?_⟩
    show «四态场».«缘» p.2 («四态转» p.2)
    cases («扩四态道判» p).mp hp with
    | inl h => rw [h]; trivial
    | inr h => rw [h]; trivial

/-- **操作容阶与见道双分离定理 (`operational_capacity_orthogonal_to_seeing`)**：
在同一共在道场 `«扩四态场»` 上，不设任何自由标签字段，仅以有限代码空间基数 `Fin cap` 衡量容量：
1. 任何 `Fin 1` 心智必盲；
2. `Fin 2` 之 `«低容明心»` 识道；
3. 对任意 `k : Nat`，严格高出 `k + 1` 维、且真正满射利用全部 `k + 3` 个码字的 `«高容盲心» k` 依然必盲！ -/
theorem «容阶与见道双分离» (k : Nat) :
    (∀ M : «心智» (Nat × «四态») (Fin 1), ¬ (M ⊨道[«扩四态场»])) ∧
    («低容明心» ⊨道[«扩四态场»]) ∧
    (2 + k < k + 3) ∧
    (∀ code : Fin (k + 3), ∃ p : Nat × «四态», («高容盲心» k).«观» p = code) ∧
    ¬ («高容盲心» k ⊨道[«扩四态场»]) := by
  have hDao : «道» «扩四态场» (0, .«兴») := («扩四态道判» (0, .«兴»)).mpr (Or.inl rfl)
  have hNot : ¬ «道» «扩四态场» (0, .«危») := by
    intro h
    cases («扩四态道判» (0, .«危»)).mp h with
    | inl h1 => exact «四态».noConfusion h1
    | inr h2 => exact «四态».noConfusion h2
  refine ⟨fun M => «一码必盲» «扩四态场» hDao hNot M,
    «低容明心识道»,
    Nat.lt_succ_of_le (Nat.add_comm 2 k ▸ Nat.le_refl (k + 2)),
    fun code => ⟨(code.val, .«兴»), «截码满射» (k + 2) code⟩,
    fun hSee => «识道必分死活» hSee hDao hNot rfl⟩

/-! ## 三、递归他心（Theory of Mind）与共见不动点（Symmetric Observation-Partition ToM） -/

/-- 群体全承。 -/
def «群承» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) (x : «世») : Prop :=
  ∀ i : «主», 承[obs i] P x

/-- 群体保见算子。 -/
def «群保» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) : («世» → Prop) → («世» → Prop) :=
  fun I x => P x ∧ «群承» obs I x

/-- 递归 `k` 阶他心算子 (`«重测»`, $k$-order Theory of Mind)。 -/
def «重测» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop) :
    Nat → («世» → Prop) → («世» → Prop)
  | 0, P => P
  | k + 1, P => fun x => P x ∧ «群承» obs («重测» obs k P) x

/-- 共见 (`«共见»`, Common Sight)：`0`-公理 Knaster–Tarski 最大不动点。 -/
def «共见» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) : «世» → Prop :=
  核[«群保» obs P]

/-- 群体保见算子单调。 -/
theorem «群保单调» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop) (P : «世» → Prop) :
    MonotoneOp («群保» obs P) :=
  fun _ _ hSub _ ⟨hP, hBox⟩ => ⟨hP, fun i y hxy => hSub y (hBox i y hxy)⟩

/-- **共见不动点律 (`common_sight_fixed`)**。 -/
theorem «共见不动» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) (x : «世») :
    «共见» obs P x ↔ P x ∧ «群承» obs («共见» obs P) x :=
  gfp_fixed («群保单调» obs P) x

/-- **共见含一切有限阶他心 (`common_sight_implies_all_finite_tom`)**。 -/
theorem «共见含一切重测» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) :
    ∀ k x, «共见» obs P x → «重测» obs k P x
  | 0, x, hC => ((«共见不动» obs P x).mp hC).1
  | k + 1, x, hC =>
    let ⟨hP, hBox⟩ := («共见不动» obs P x).mp hC
    ⟨hP, fun i y hxy => «共见含一切重测» obs P k y (hBox i y hxy)⟩

/-- **共见即群闭不动点 (`common_sight_iff_joint_closed_invariant`)**。 -/
theorem «共见即群闭» {«世» : Type u} {«主» : Type v} (obs : «主» → «世» → «世» → Prop)
    (P : «世» → Prop) (x : «世») :
    «共见» obs P x ↔ ∃ I : «世» → Prop, I x ∧ (∀ y, I y → P y) ∧ (∀ i, 闭[obs i] I) := by
  constructor
  · intro hC
    refine ⟨«共见» obs P, hC, fun y hy => ((«共见不动» obs P y).mp hy).1, ?_⟩
    intro i y hy z hyz
    exact ((«共见不动» obs P y).mp hy).2 i z hyz
  · intro ⟨I, hx, hImp, hCl⟩
    exact gfp_greatest (F := «群保» obs P) (fun y hy => ⟨hImp y hy, fun i z hyz => hCl i y hy z hyz⟩) x hx

/-- **共见当且仅当全阶重测 (`common_sight_iff_all_finite_tom`，`0` 公理精确充要)**。 -/
theorem «共见当且仅当全阶重测» {«世» : Type u} {«主» : Type v}
    (obs : «主» → «世» → «世» → Prop) (P : «世» → Prop) (x : «世») :
    «共见» obs P x ↔ ∀ k : Nat, «重测» obs k P x := by
  constructor
  · intro hC k
    exact «共见含一切重测» obs P k x hC
  · intro hAll
    apply («共见即群闭» obs P x).mpr
    refine ⟨fun y => ∀ k, «重测» obs k P y, hAll, fun y hy => hy 0, ?_⟩
    intro i y hy z hyz k
    exact (hy (k + 1)).2 i z hyz

/-- **齐识则共见 (`individual_seeing_implies_common_sight`，`0` 公理桥接定理)**：
只要群体中每个成员皆识道（`∀ i, M i ⊨道[F]`）且其视角关系 `obs i` 保持其自身观测，
则**无需预先假设共见**，直接推出 `«道» F x ↔ «共见» obs («道» F) x`！ -/
theorem «齐识则共见» {«世» : Type u} {«境» : Type v} {«主» : Type w} {«象» : «主» → Type w}
    (F : «道场» «世» «境») (M : ∀ i : «主», «心智» «世» («象» i))
    (obs : «主» → «世» → «世» → Prop)
    (hAllSee : ∀ i, M i ⊨道[F])
    (hCompat : ∀ i x y, obs i x y → (M i).«观» x = (M i).«观» y)
    (x : «世») :
    «道» F x ↔ «共见» obs («道» F) x := by
  constructor
  · intro hx
    apply («共见即群闭» obs («道» F) x).mpr
    refine ⟨«道» F, hx, fun _ h => h, ?_⟩
    intro i y hy z hyz
    have hSeeY : «见域» (M i) y := ((hAllSee i).1 y).mpr hy
    have hSeeZ : «见域» (M i) z := «见域同象闭» (M i) y hSeeY z (hCompat i y z hyz)
    exact ((hAllSee i).1 z).mp hSeeZ
  · intro hC
    exact ((«共见不动» obs («道» F) x).mp hC).1

/-! ### 真正对称的双主体观测等价分区（Aumann/Kripke 交错分区） -/

/-- 零公理整数折半（等价于 `⌊s / 2⌋`，纯结构递归，无 `Nat.div` / 无 `propext`）。 -/
def «半» : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => «半» n + 1

/-- 双主体真实观测映：`true`（甲）观测 `«半» s`（合并 `{2m, 2m+1}`），`false`（乙）观测 `«半» (s + 1)`（合并 `{0}, {2m+1, 2m+2}`）。 -/
def «双分区观» : Bool → Nat → Nat
  | true, s => «半» s
  | false, s => «半» (s + 1)

/-- 由具体观测映 `«双分区观»` 诱导的**对称、自反、传递观测等价关系**（真正的 `«同象»` 分区！）。 -/
def «互察» : Bool → Nat → Nat → Prop :=
  fun i s t => «双分区观» i s = «双分区观» i t

/-- `«互察» i` 对每个主体皆是文法等价类 `«类»`。 -/
theorem «互察为等价类» (i : Bool) : «类» («互察» i) :=
  { refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h1 h2 => h1.trans h2 }

/-- `«半»` 的精确双边夹逼：`2 * «半» s ≤ s ∧ s ≤ 2 * «半» s + 1`。 -/
theorem «半双界» : ∀ s : Nat, 2 * «半» s ≤ s ∧ s ≤ 2 * «半» s + 1
  | 0 => ⟨Nat.le_refl 0, Nat.zero_le 1⟩
  | 1 => ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  | n + 2 => by
    have ih := «半双界» n
    have hMul : 2 * («半» n + 1) = 2 * «半» n + 2 := Nat.mul_succ 2 («半» n)
    have hLow : 2 * («半» n + 1) ≤ n + 2 := hMul.symm ▸ Nat.add_le_add_right ih.1 2
    have hHi : n + 2 ≤ 2 * («半» n + 1) + 1 := by
      have h1 : n + 2 ≤ (2 * «半» n + 1) + 2 := Nat.add_le_add_right ih.2 2
      have h2 : (2 * «半» n + 1) + 2 = (2 * «半» n + 2) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 2, ← Nat.add_assoc]
      have h3 : (2 * «半» n + 2) + 1 = 2 * («半» n + 1) + 1 := congrArg (· + 1) hMul.symm
      exact (h2.trans h3) ▸ h1
    exact ⟨hLow, hHi⟩

/-- 辅助算术：若 `«半» s = «半» t`，则 `t ≤ s + 1`。 -/
theorem «同商不逾一» {s t : Nat} (h : «半» s = «半» t) : t ≤ s + 1 := by
  have hs := («半双界» s).1
  have ht := («半双界» t).2
  have hEq : 2 * «半» t + 1 = 2 * «半» s + 1 := congrArg (fun m => 2 * m + 1) h.symm
  exact Nat.le_trans (hEq ▸ ht) (Nat.add_le_add_right hs 1)

/-- 辅助算术：若 `«半» (s + 1) = «半» (t + 1)`，则 `t ≤ s + 1`。 -/
theorem «移商不逾一» {s t : Nat} (h : «半» (s + 1) = «半» (t + 1)) : t ≤ s + 1 :=
  Nat.le_of_succ_le_succ («同商不逾一» h)

/-- 在交错对称分区 `«互察»` 上，任何一步可达皆满足 `t ≤ s + 1`。 -/
theorem «互察一步不逾一» {i : Bool} {s t : Nat} (h : «互察» i s t) : t ≤ s + 1 := by
  cases i with
  | true => exact «同商不逾一» h
  | false => exact «移商不逾一» h

/-- 在交错对称分区 `«互察»` 上，对任意 `s` 必有一主体混淆 `s` 与 `s + 1`（偶数由甲混淆，奇数由乙混淆）。 -/
theorem «互察必有前步» : ∀ s : Nat, ∃ i : Bool, «互察» i s (s + 1)
  | 0 => ⟨true, rfl⟩
  | 1 => ⟨false, rfl⟩
  | n + 2 => by
    obtain ⟨i, hi⟩ := «互察必有前步» n
    cases i with
    | true => exact ⟨true, congrArg Nat.succ hi⟩
    | false => exact ⟨false, congrArg Nat.succ hi⟩

/-- 在交错对称分区 `«互察»` 上，`s + k ≤ n` 足以保证 `k` 阶他心成立。 -/
theorem «互察重测成立» (n : Nat) :
    ∀ k s, s + k ≤ n → «重测» «互察» k (fun u => u ≤ n) s
  | 0, s, hLe => hLe
  | k + 1, s, hLe => by
    refine ⟨Nat.le_trans (Nat.le_add_right s (k + 1)) hLe, ?_⟩
    intro i t ht
    have hTLe : t ≤ s + 1 := «互察一步不逾一» ht
    have hStep : (s + 1) + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact «互察重测成立» n k t (Nat.le_trans (Nat.add_le_add_right hTLe k) (hStep.symm ▸ hLe))

/-- 在交错对称分区 `«互察»` 上，任何满足 `«重测» «互察» k (· ≤ n) s` 的状态必满足 `s + k ≤ n`。 -/
theorem «互察重测必有界» (n : Nat) :
    ∀ k s, «重测» «互察» k (fun u => u ≤ n) s → s + k ≤ n
  | 0, s, h => h
  | k + 1, s, ⟨_, hBox⟩ => by
    obtain ⟨i, hi⟩ := «互察必有前步» s
    have hBound := «互察重测必有界» n k (s + 1) (hBox i (s + 1) hi)
    have hStep : (s + 1) + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact hStep ▸ hBound

/-- **有限重测不足共见 (`finite_tom_strictly_below_common_sight`，对称交错分区严格分离)**：
在真正对称的异质双主体观测等价分区 `«互察»`（甲观 `s/2`，乙观 `(s+1)/2`，各为合法 `«类»` 且彼此不等）上，
对**任意有限阶 `k : Nat`**，状态 `0` 满足 `k` 阶递归他心，却严格击穿 `(k + 1)` 阶他心与 `«共见»`！ -/
theorem «有限重测不足共见» (k : Nat) :
    (∀ i, «类» («互察» i)) ∧
    («互察» true 0 1 ∧ ¬ «互察» false 0 1) ∧
    «重测» «互察» k (fun u => u ≤ k) 0 ∧
    ¬ «重测» «互察» (k + 1) (fun u => u ≤ k) 0 ∧
    ¬ «共见» «互察» (fun u => u ≤ k) 0 := by
  have hDiff : «互察» true 0 1 ∧ ¬ «互察» false 0 1 :=
    ⟨rfl, fun h => Nat.noConfusion h⟩
  have hK : «重测» «互察» k (fun u => u ≤ k) 0 := by
    apply «互察重测成立» k k 0
    rw [Nat.zero_add]
    exact Nat.le_refl k
  have hNotSucc : ¬ «重测» «互察» (k + 1) (fun u => u ≤ k) 0 := by
    intro hBad
    have hLe := «互察重测必有界» k (k + 1) 0 hBad
    rw [Nat.zero_add] at hLe
    exact Nat.not_succ_le_self k hLe
  have hNotCommon : ¬ «共见» «互察» (fun u => u ≤ k) 0 :=
    fun hCom => hNotSucc («共见含一切重测» «互察» (fun u => u ≤ k) (k + 1) 0 hCom)
  exact ⟨«互察为等价类», hDiff, hK, hNotSucc, hNotCommon⟩

/-- **他心失真致商盲 (`tom_distortion_causes_blindness`)**。 -/
theorem «他心失真致商盲» {«世» : Type u} {«境» : Type v}
    (F : «道场» «世» «境») (tomEq : «世» → «世» → Prop)
    {x y : «世»} (hMix : tomEq x y) (hx : «道» F x) (hy : ¬ «道» F y)
    (cert : «世» → Prop) (hCl : 闭[tomEq] cert) :
    ((∀ u, cert u → «道» F u) → ¬ cert x) ∧
    ((∀ u, «道» F u → cert u) → cert y) ∧
    ¬ ((∀ u, «道» F u → cert u) ∧ (∀ u, cert u → «道» F u)) :=
  agree_refutes_closed_cert hMix hx hy cert hCl

end «见道»
