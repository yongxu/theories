import Dao.Core.Continuation

/-!
# 从一次局部标记中保留下来的组织关系

重写归档 WhatLasts.TwoPairs.partner 与 Founded.across 的两个置换。
标记随唯一供给边移动，读者只能在甲读到标记。标记、同步时钟、四拍记录、
固定接线和撤去输入后的任务均为本次新增条件。这里不导入旧档的收支定理。
-/

namespace ReturnMap

universe u v

def run {S : Type u} (f : S → S) (x : S) : Nat → S
  | 0 => x
  | n + 1 => f (run f x n)

theorem advance {S : Type u} (f : S → S) (x : S) (n : Nat) :
    run f (f x) n = run f x (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- 断开输入后，任意多拍都能从自己的状态给出相同读数。 -/
def Tracks {S : Type u} {M : Type v} (f : S → S) (see : S → Bool)
    (g : M → M) (out : M → Bool) (x : S) (m : M) : Prop :=
  ∀ n, out (run g m n) = see (run f x n)

theorem Tracks.next {S : Type u} {M : Type v} {f : S → S} {see : S → Bool}
    {g : M → M} {out : M → Bool} {x : S} {m : M} (h : Tracks f see g out x m) :
    Tracks f see g out (f x) (g m) := by
  intro n
  rw [advance, advance]
  exact h (n + 1)

/-- 对任意可逆向消去的步，若甲是唯一亮点，能走到甲的相位由预测状态唯一确定。 -/
theorem phaseForced {S : Type u} {M : Type v} {f : S → S} {see : S → Bool}
    {g : M → M} {out : M → Bool} {x y : S} {m : M}
    (inj : ∀ a b, f a = f b → a = b)
    (unique : ∀ a b, see a = true → see b = true → a = b)
    (p : Tracks f see g out x m) (q : Tracks f see g out y m)
    (n : Nat) (hit : see (run f x n) = true) : x = y := by
  have eq := unique _ _ hit ((q n).symm.trans ((p n).trans hit))
  clear hit
  induction n with
  | zero => exact eq
  | succ n ih => exact ih (inj _ _ eq)

abbrev Site := Bool × Bool
def a : Site := (true, true)
def c : Site := (false, true)
def partner (x : Site) : Site := (x.1, !x.2)
def across (x : Site) : Site := (!x.1, if x.1 then x.2 else !x.2)
def atA (x : Site) : Bool := x.1 && x.2

/-- 从甲出发，原配对只经过甲乙，新环经过四处。 -/
inductive Phase where
  | pair (side : Bool)
  | ring (site : Site)

def move : Phase → Phase
  | .pair s => .pair (!s)
  | .ring x => .ring (across x)

def site : Phase → Site
  | .pair s => (true, s)
  | .ring x => x

def flash (p : Phase) := atA (site p)
def start : Bool → Phase
  | false => .pair true
  | true => .ring a

theorem actual (r : Bool) (n : Nat) :
    site (run move (start r) n) = run (if r then across else partner) a n := by
  cases r
  · suffices h : ∀ s, site (run move (.pair s) n) = run partner (true, s) n from h true
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [← advance, ← advance]; exact ih (!s)
  · suffices h : ∀ x, site (run move (.ring x) n) = run across x n from h a
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [← advance, ← advance]; exact ih (across x)

theorem reachable (p : Phase) : ∃ r n, run move (start r) n = p := by
  match p with
  | .pair true => exact ⟨false, 0, rfl⟩
  | .pair false => exact ⟨false, 1, rfl⟩
  | .ring (true, true) => exact ⟨true, 0, rfl⟩
  | .ring (false, true) => exact ⟨true, 1, rfl⟩
  | .ring (true, false) => exact ⟨true, 2, rfl⟩
  | .ring (false, false) => exact ⟨true, 3, rfl⟩

abbrev Tape := Bool × Bool × Bool × Bool

def record {S : Type u} (f : S → S) (see : S → Bool) (x : S) : Tape :=
  (see x, see (f x), see (f (f x)), see (f (f (f x))))

def rotate (t : Tape) : Tape := (t.2.1, t.2.2.1, t.2.2.2, t.1)
def tape := record move flash

/-- 逐拍写入。读者只接收亮灭，初始四位无关。 -/
def push (t : Tape) (b : Bool) : Tape := (t.2.1, t.2.2.1, t.2.2.2, b)

def listen (p : Phase) (t : Tape) : Nat → Tape
  | 0 => t
  | n+1 => push (listen p t n) (flash (run move p n))

theorem heard (p : Phase) (t : Tape) : listen p t 4 = tape p := rfl

theorem four (p : Phase) : run move p 4 = p := by
  match p with
  | .pair true | .pair false | .ring (true, true) | .ring (false, true)
  | .ring (true, false) | .ring (false, false) => rfl

theorem commutes (p : Phase) : rotate (tape p) = tape (move p) := by
  have h : move (move (move (move p))) = p := four p
  unfold tape record rotate
  rw [h]

/-- 记录四拍后停读。从第五次读数起，轮转记录即可永远报对。 -/
theorem replay (p : Phase) : Tracks move flash rotate Prod.fst (run move p 4) (tape p) := by
  rw [four]
  intro n
  have h : run rotate (tape p) n = tape (run move p n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg rotate ih).trans (commutes _)
  rw [h]
  rfl

private theorem separate (p q : Phase) (eq : tape p = tape q) : p = q := by
  match p with
  | .pair true | .pair false | .ring (true, true) | .ring (false, true)
  | .ring (true, false) | .ring (false, false) =>
    match q with
    | .pair true | .pair false | .ring (true, true) | .ring (false, true)
    | .ring (true, false) | .ring (false, false) => first | rfl | contradiction

/-- 不论内部怎样编码，所有报准的机器都能从其可达预测状态读出相位。
    读出只需让同一机器再空走三步，包含当前一拍。 -/
theorem forced {M : Type v} {g : M → M} {out : M → Bool} {m : M} {p q : Phase}
    (h : Tracks move flash g out p m) (k : Tracks move flash g out q m) : p = q := by
  have read (x : Phase) (r : Tracks move flash g out x m) :
      record g out m = tape x := by
    change (out (run g m 0), out (run g m 1), out (run g m 2), out (run g m 3)) = _
    rw [r 0, r 1, r 2, r 3]
    rfl
  exact separate p q ((read p h).symm.trans (read q k))

/-- 两次可能的训练各留下一个状态。只沿着这两个起点向前走。 -/
def Along {M : Type v} (g : M → M) (init : Bool → M) (p : Phase) (m : M) : Prop :=
  ∃ r n, run move (start r) n = p ∧ run g (init r) n = m

def SameFuture {M : Type v} (g : M → M) (out : M → Bool) (x y : M) : Prop :=
  ∀ n, out (run g x n) = out (run g y n)

/-- 每一相都实际到达。可达机器状态按未来同答归并后，恰好沿六相行走。
    不要求所有内部状态可达，也不要求同相时物理状态相等。 -/
theorem induced {M : Type v} (g : M → M) (out : M → Bool) (init : Bool → M)
    (ok : ∀ r, Tracks move flash g out (start r) (init r)) :
    (∀ p, ∃ m, Along g init p m) ∧
    (∀ p m, Along g init p m → Along g init (move p) (g m)) ∧
    (∀ p q x y, Along g init p x → Along g init q y → (SameFuture g out x y ↔ p = q)) := by
  have correct (p m) (h : Along g init p m) : Tracks move flash g out p m := by
    obtain ⟨r, n, rfl, rfl⟩ := h
    induction n with
    | zero => exact ok r
    | succ _ ih => exact ih.next
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨r, n, e⟩ := reachable p
    exact ⟨_, r, n, e, rfl⟩
  · rintro _ _ ⟨r, n, rfl, rfl⟩
    exact ⟨r, n + 1, rfl, rfl⟩
  · intro p q x y hx hy
    have u := correct p x hx
    have v := correct q y hy
    constructor
    · intro h
      exact forced u (q := q) (fun n => (h n).trans (v n))
    · rintro rfl n
      exact (u n).trans (v n).symm

theorem trained (t : Tape) (r : Bool) :
    Tracks move flash rotate Prod.fst (start r) (listen (start r) t 4) := by
  have h := replay (start r)
  rw [four] at h
  exact h

/-- 新环的局部记录还能按原来的两组归并。 -/
def side (t : Tape) : Bool := t.1 || t.2.2.1

theorem folded (x : Site) :
    side (tape (.ring x)) = x.1 ∧ side (rotate (tape (.ring x))) = !x.1 := by
  match x with
  | (true, true) | (true, false) | (false, true) | (false, false) => exact ⟨rfl,rfl⟩

/-- 把丙丁对调，得到反向四环。 -/
def swap (x : Site) : Site := (x.1, if x.1 then x.2 else !x.2)
def reverseRing (x : Site) : Site := swap (across (swap x))

theorem sameReturns (n : Nat) : atA (run across a n) = atA (run reverseRing a n) := by
  have symm (x : Site) : reverseRing (swap x) = swap (across x) := by
    cases x with | mk b d => cases b <;> cases d <;> rfl
  have inv (x : Site) : atA (swap x) = atA x := by
    cases x with | mk b d => cases b <;> cases d <;> rfl
  have h : run reverseRing a n = swap (run across a n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg reverseRing ih).trans (symm _)
  rw [h, inv]

open Dao.Core.Continuation

abbrev World := (Site → Site) × Option Site
def hop (s : World) (_ : Unit) : World := (s.1, s.2.map s.1)
def eraseC (s : World) (_ : Unit) : World :=
  (s.1, if s.2 = some c then none else s.2)
def here (_ : Unit) (s : World) : Prop := s.2.any atA = true

theorem passive : Same hop here (across, some a) (reverseRing, some a) := by
  have walk (f : Site → Site) (xs : List Unit) (x : Site) :
      xs.foldl hop (f, some x) = (f, some (run f x xs.length)) := by
    induction xs generalizing x with
    | nil => rfl
    | cons _ xs ih => rw [List.foldl_cons, List.length_cons, ← advance]; exact ih (f x)
  rintro ⟨xs, u⟩
  change here u (xs.foldl hop (across, some a)) ↔ here u (xs.foldl hop (reverseRing, some a))
  rw [walk, walk]
  exact iff_of_eq (congrArg (fun b => b = true) (sameReturns xs.length))

/-- 第一跳后只在丙处擦掉标记，再等三跳。两边仍只在甲处发问。 -/
theorem namedIntervention :
    ¬ Same (extendStep hop eraseC) here (across, some a) (reverseRing, some a) := by
  intro h
  have bad : false = true :=
    (h ([.inl (), .inr (), .inl (), .inl (), .inl ()], ())).mpr rfl
  exact Bool.noConfusion bad

/-- 改接成甲乙丙丁。甲的回返节律仍相同，原两组却不再自己决定下一组。 -/
def exchangeBC (x : Site) : Site := (x.2, x.1)
def adjacent (x : Site) := exchangeBC (across (exchangeBC x))

theorem groupingLost :
    (∀ n, atA (run adjacent a n) = atA (run across a n)) ∧
    ¬ ∃ g : Bool → Bool, ∀ x : Site, (adjacent x).1 = g x.1 := by
  constructor
  · intro n
    have h : run adjacent a n = exchangeBC (run across a n) := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg adjacent ih
    rw [h]
    generalize run across a n = x
    cases x with | mk b d => cases b <;> cases d <;> rfl
  · rintro ⟨g, hg⟩
    exact Bool.noConfusion ((hg a).trans (hg (true,false)).symm)

/-- 直接读取任何报准机器的两个输出，无须把内部存成四位带。 -/
theorem readsGroup {M : Type v} {g : M → M} {out : M → Bool} {m : M} {x : Site}
    (ok : Tracks move flash g out (.ring x) m) :
    (out m || out (g (g m))) = x.1 := by
  change (out (run g m 0) || out (run g m 2)) = x.1
  rw [ok 0, ok 2]
  exact (folded x).1

/-- 换一种接线时，换问第二位又能交替，旧分组已由 groupingLost 排除。 -/
theorem regroup (x : Site) : (adjacent x).2 = !x.2 := rfl

end ReturnMap

#print axioms ReturnMap.phaseForced
#print axioms ReturnMap.actual
#print axioms ReturnMap.reachable
#print axioms ReturnMap.heard
#print axioms ReturnMap.commutes
#print axioms ReturnMap.replay
#print axioms ReturnMap.forced
#print axioms ReturnMap.induced
#print axioms ReturnMap.trained
#print axioms ReturnMap.folded
#print axioms ReturnMap.sameReturns
#print axioms ReturnMap.passive
#print axioms ReturnMap.namedIntervention
#print axioms ReturnMap.groupingLost
#print axioms ReturnMap.readsGroup
#print axioms ReturnMap.regroup
