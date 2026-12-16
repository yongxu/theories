import Init

set_option autoImplicit false

/-!
# 无痕落空与可见成功记录的充要刻画

原问：一次没有改动物料、也不留可见痕迹的落空，在什么时候仍不能从过去删去？

本文件仅考察固定目标下、有权暂停或立即完成约定改动的单次全局决策（暂不讨论由谁执行）。
在这类场景中，若读者只能从同一初始记忆出发，仅在见到完整成功事件时做确定性更新、遇无痕落空原地跳过，
则“存在有效读者”当且仅当：每个到期处境以及与之共享同一可见成功记录的所有可达处境都安全。

注意：此处 `out : M → Prop` 仅刻画数学存在性，不声称算法可学、分布式可实现、任意感知通道皆不行，也不假定可预知日程。
-/

namespace QuietAttempts

universe u v w r c

/-- 固定目标下、允许无痕落空尝试的单次全局决策处境。 -/
structure System (H : Type u) (E : Type v) (S : Type w) where
  /-- 每个实际可达处境经历的尝试序列：`none` 为不可见且不更新的落空，`some e` 为可见的完整成功事件。 -/
  attempts : H → List (Option E)
  /-- 必须当即响应的到期处境；未到期处境允许等待，但不承诺日后必有第二次机会。 -/
  due : H → Prop
  /-- 立即完成约定改动并走许可余程的结果关系（允许无结果）。 -/
  finish : H → S → Prop
  /-- 结果满足固定目标（可含全程要求）。 -/
  good : H → S → Prop

/-- 过滤掉无痕落空后留下的可见成功记录。 -/
def System.visible {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S) (h : H) : List E :=
  List.filterMap id (sys.attempts h)

/-- 处境 `h` 上立即完成约定改动安全：存在可行结果，且所有可行结果皆满足目标。 -/
def System.safe {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S) (h : H) : Prop :=
  (∃ s, sys.finish h s) ∧ ∀ s, sys.finish h s → sys.good h s

/-- 仅沿可见成功事件确定性更新、对无痕落空原地跳过的读者与触发规则。 -/
structure Reader (E : Type v) (M : Type r) where
  /-- 共享的初始记忆状态。 -/
  m₀ : M
  /-- 见到成功事件时的确定性更新函数。 -/
  step : M → E → M
  /-- 触发规则（数学存在性，不要求可判定）。 -/
  out : M → Prop

/-- 在更新记忆前对成功事件施加任意消息编码 `enc : E → C`。 -/
def Reader.comap {E : Type v} {C : Type c} {M : Type r}
    (enc : E → C) (rd : Reader C M) : Reader E M where
  m₀ := rd.m₀
  step := fun m e => rd.step m (enc e)
  out := rd.out

/-- 沿尝试序列读入记忆：遇 `none` 跳过，不借步数；遇 `some e` 调用 `step`。 -/
def Reader.readAttempts {E : Type v} {M : Type r}
    (rd : Reader E M) (xs : List (Option E)) : M :=
  xs.foldl (fun m oe => match oe with | none => m | some e => rd.step m e) rd.m₀

/-- 读者在处境 `h` 结束时的记忆状态。 -/
def Reader.read {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    (rd : Reader E M) (sys : System H E S) (h : H) : M :=
  rd.readAttempts (sys.attempts h)

/-- 读者在处境 `h` 上是否触发立即完成约定改动。 -/
def Reader.triggers {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    (rd : Reader E M) (sys : System H E S) (h : H) : Prop :=
  rd.out (rd.read sys h)

/-- 读者在可达处境上有效：到期必触发，触发必安全。 -/
def Reader.Valid {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    (rd : Reader E M) (sys : System H E S) : Prop :=
  (∀ h, sys.due h → rd.triggers sys h) ∧
  (∀ h, rd.triggers sys h → sys.safe h)

/-- 沿尝试序列跳过 `none` 的读取，等价于沿可见成功记录直接 `foldl`。 -/
theorem Reader.readAttempts_eq_foldl_visible {E : Type v} {M : Type r}
    (rd : Reader E M) (xs : List (Option E)) :
    rd.readAttempts xs = (List.filterMap id xs).foldl rd.step rd.m₀ := by
  suffices ∀ (m₀ : M),
      xs.foldl (fun m oe => match oe with | none => m | some e => rd.step m e) m₀ =
      (List.filterMap id xs).foldl rd.step m₀ from this rd.m₀
  intro m₀
  induction xs generalizing m₀ with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | none => exact ih m₀
    | some e => exact ih (rd.step m₀ e)

theorem Reader.read_eq_foldl_visible {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    (rd : Reader E M) (sys : System H E S) (h : H) :
    rd.read sys h = (sys.visible h).foldl rd.step rd.m₀ :=
  rd.readAttempts_eq_foldl_visible (sys.attempts h)

/-- 同一可见成功记录必产生同一记忆状态。 -/
theorem Reader.read_eq_of_visible_eq {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    (rd : Reader E M) (sys : System H E S) {h k : H}
    (hvis : sys.visible h = sys.visible k) :
    rd.read sys h = rd.read sys k := by
  rw [rd.read_eq_foldl_visible sys h, rd.read_eq_foldl_visible sys k, hvis]

/-- 正向（对任意记忆载体宇宙 `r` 成立）：有效读者存在时，与到期处境同可见成功记录的可达处境皆安全。 -/
theorem safe_of_valid_reader {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    {sys : System H E S} {rd : Reader E M} (hvalid : rd.Valid sys)
    {h k : H} (hdue : sys.due h) (hvis : sys.visible h = sys.visible k) :
    sys.safe k := by
  have htrig_h : rd.triggers sys h := hvalid.1 h hdue
  have hread : rd.read sys h = rd.read sys k := rd.read_eq_of_visible_eq sys hvis
  have htrig_k : rd.triggers sys k := by
    unfold Reader.triggers at htrig_h ⊢
    rw [← hread]
    exact htrig_h
  exact hvalid.2 k htrig_k

private theorem append_nil' {α : Type v} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem append_cons_assoc' {α : Type v} (xs : List α) (y : α) (ys : List α) :
    (xs ++ [y]) ++ ys = xs ++ (y :: ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem foldl_append_singleton {E : Type v} (xs init : List E) :
    xs.foldl (fun acc e => acc ++ [e]) init = init ++ xs := by
  induction xs generalizing init with
  | nil => exact (append_nil' init).symm
  | cons e es ih =>
    exact (ih (init ++ [e])).trans (append_cons_assoc' init e es)

/-- 典范日志读者：以 `List E` 为记忆载体、空表为初值、遇成功事件追加到表尾，
    当且仅当存在到期处境产生该成功记录时触发。 -/
def logReader {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S) : Reader E (List E) where
  m₀ := []
  step := fun acc e => acc ++ [e]
  out := fun log => ∃ h, sys.due h ∧ sys.visible h = log

theorem logReader_read {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S) (h : H) :
    (logReader sys).read sys h = sys.visible h :=
  ((logReader sys).read_eq_foldl_visible sys h).trans
    (foldl_append_singleton (sys.visible h) [])

theorem logReader_valid {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S)
    (hsafe : ∀ h k, sys.due h → sys.visible h = sys.visible k → sys.safe k) :
    (logReader sys).Valid sys := by
  constructor
  · intro h hdue
    change ∃ h', sys.due h' ∧ sys.visible h' = (logReader sys).read sys h
    exact ⟨h, hdue, (logReader_read sys h).symm⟩
  · intro k htrig
    change ∃ h, sys.due h ∧ sys.visible h = (logReader sys).read sys k at htrig
    cases htrig with
    | intro h hpair =>
      exact hsafe h k hpair.1 (hpair.2.trans (logReader_read sys k))

/-- 充要刻画：存在沿可见成功事件更新记忆的有效读者（记忆载体取 `Type v`），
    当且仅当每个到期处境及每个与其共享可见成功记录的可达处境都安全。 -/
theorem exists_reader_iff {H : Type u} {E : Type v} {S : Type w}
    (sys : System H E S) :
    (∃ (M : Type v) (rd : Reader E M), rd.Valid sys) ↔
      (∀ h k, sys.due h → sys.visible h = sys.visible k → sys.safe k) := by
  constructor
  · intro hex h k hdue hvis
    cases hex with
    | intro M hrest =>
      cases hrest with
      | intro rd hvalid =>
        exact safe_of_valid_reader hvalid hdue hvis
  · intro hsafe
    exact ⟨List E, logReader sys, logReader_valid sys hsafe⟩

/-- 直接推论（任意记忆载体宇宙 `r`）：若某到期处境与另一可达处境共享同一可见成功记录，
    且后者存在具体坏结果，则任意记忆载体上的该类读者都失败。 -/
theorem no_valid_reader_of_bad_twin {H : Type u} {E : Type v} {S : Type w} {M : Type r}
    {sys : System H E S} {h k : H} {s : S}
    (hdue : sys.due h) (hvis : sys.visible h = sys.visible k)
    (hfin : sys.finish k s) (hbad : ¬ sys.good k s)
    (rd : Reader E M) :
    ¬ rd.Valid sys := by
  intro hvalid
  have hsafe : sys.safe k := safe_of_valid_reader hvalid hdue hvis
  exact hbad (hsafe.2 s hfin)

/-- 直接推论（任意记忆载体宇宙 `r` 与任意消息编码宇宙 `c`）：
    即使先对成功事件施加任意消息编码，同一坏孪生反例仍使该类读者失败。 -/
theorem no_valid_encoded_reader_of_bad_twin
    {H : Type u} {E : Type v} {S : Type w} {C : Type c} {M : Type r}
    {sys : System H E S} {h k : H} {s : S}
    (hdue : sys.due h) (hvis : sys.visible h = sys.visible k)
    (hfin : sys.finish k s) (hbad : ¬ sys.good k s)
    (enc : E → C) (rd : Reader C M) :
    ¬ (rd.comap enc).Valid sys :=
  no_valid_reader_of_bad_twin hdue hvis hfin hbad (rd.comap enc)

end QuietAttempts

#print axioms QuietAttempts.exists_reader_iff
#print axioms QuietAttempts.no_valid_reader_of_bad_twin
#print axioms QuietAttempts.no_valid_encoded_reader_of_bad_twin
