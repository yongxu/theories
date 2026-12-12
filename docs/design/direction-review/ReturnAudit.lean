import ReturnReopen

/-!
# 回片模型能辨认什么

独立复核，基线 1f07352686。只使用已有的动作与状态。

复核方法见同目录 RETURN-PASS-2026-12-12.zh.md 末段。
-/

namespace ReturnAudit
open ReturnPass ReturnMeeting ReturnPressure ReturnReopen

/-- 只在出发前查有没有第二枚，不读回片和格内信息。 -/
def twoOrMore : List Piece → Bool
  | [] | [_] => false
  | _ :: _ :: _ => true

def preset (w : Bool) (s : State) := send w (twoOrMore s.stock) s

/-- 有回片时两种办法同选。无回片时，选择不会改变状态。 -/
theorem sameStep (w : Bool) (s : State) : localStep w s = preset w s := by
  obtain ⟨q,r,l,t⟩ := s
  cases q with
  | nil => rfl
  | cons p q =>
    cases r
    · cases q <;> cases l <;> rfl
    · cases q <;> cases t <;> rfl

def followPath (step : Bool → State → State) (width : Nat → Bool) (s : State) :
    Nat → State
  | 0 => s
  | n+1 => step (width n) (followPath step width s n)

/-- 任何初态和任意同一宽度时序，包括变长与变短，完整状态逐拍相同。 -/
theorem sameHistory (width : Nat → Bool) (s : State) (n : Nat) :
    followPath localStep width s n = followPath preset width s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [followPath,followPath,ih,sameStep]

/-- 只有显式增加一次干预才在这里分得开。只让接触失去作用，
事先选定的路线仍能执行。若两者都被强制改道，仍分不开。 -/
theorem blockOnlyContact (d : Piece) :
    let s := runFrom d true 4
    (send true false s).stock = (preset true s).stock ∧
    (send true false s).right ≠ (preset true s).right ∧
    (localStep true (send true false s)).rightCell = .empty ∧
    occupied (preset true (preset true s)).rightCell = true := by
  have e : runFrom d true 4 =
      ⟨[.a,.b],false,.last .c,.spare d⟩ := rfl
  rw [e]
  exact ⟨rfl,fun h => Bool.noConfusion h,rfl,rfl⟩

def units : Cell → Nat
  | .empty => 0
  | .last _ | .spare _ => 1

def total (s : State) := s.stock.length + units s.leftCell + units s.rightCell

private theorem pushLength (q : List Piece) (p : Piece) :
    (q ++ [p]).length = q.length + 1 := by
  induction q with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem backLength (d r : Bool) (q : List Piece) (l : Cell) :
    (back (if d then .bypass else .normal) r q (held l)).2.length =
      q.length + units l := by
  cases d <;> cases l <;> first | rfl | exact pushLength _ _

/-- 对任意碰板或绕板动作，队长和队列加两格的有效片总数都不会增加。 -/
theorem budget (w d : Bool) (s : State) :
    let t := send w d s
    t.stock.length ≤ s.stock.length ∧ total t ≤ total s := by
  obtain ⟨q,r,l,t⟩ := s
  cases q with
  | nil =>
    cases l <;> cases t <;>
      exact ⟨Nat.le.refl, by first | exact Nat.le.refl | exact Nat.le_succ _ | exact Nat.zero_le _⟩
  | cons p q =>
    cases r
    · let k := (back (if d then .bypass else .normal) (out (if d then .bypass else .normal) false)
        q (held l)).2.length
      change k ≤ q.length+1 ∧ k + 1 + units (idle t) ≤ q.length+1 + units l + units t
      unfold k
      rw [backLength]
      cases l <;> cases t <;> constructor <;> first | exact Nat.le.refl | exact Nat.le_succ _
    · let k := (back (if d then .bypass else .normal) (out (if d then .bypass else .normal) true)
        q (held t)).2.length
      change k ≤ q.length+1 ∧ k + units (idle l) + units (if w then .spare p else .last p)
          ≤ q.length+1 + units l + units t
      unfold k
      rw [backLength]
      cases w <;> cases l <;> cases t <;> constructor <;>
        first | exact Nat.le.refl | exact Nat.le_succ _

/-- 在没有外来交付时，一旦没有第二枚，任意久以后也不会再有。
因此有回片时，沿用此规则只能从绕板变为碰板，不能自行变回绕板。 -/
theorem noRestart (width : Nat → Bool) (s : State) (n k : Nat)
    (h : twoOrMore (followPath localStep width s n).stock = false) :
    twoOrMore (followPath localStep width s (n+k)).stock = false := by
  have down (p q : List Piece) (le : q.length ≤ p.length)
      (low : twoOrMore p = false) : twoOrMore q = false := by
    cases q with
    | nil => rfl
    | cons _ tail =>
      cases tail with
      | nil => rfl
      | cons i rest =>
        cases p with
        | nil => exact False.elim (Nat.not_succ_le_zero _ le)
        | cons _ rem =>
          cases rem with
          | nil => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ le))
          | cons _ _ => exact Bool.noConfusion low
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,followPath]
    apply down _ _ _ ih
    exact (budget _ _ _).1

/-- 交付前后两处队列的总片数相等。两边格内的片原样保留。 -/
theorem transferBudget (s t : State) :
    let z := give s t
    z.1.stock.length + z.2.stock.length = s.stock.length + t.stock.length ∧
    z.1.leftCell = s.leftCell ∧ z.1.rightCell = s.rightCell ∧
    z.2.leftCell = t.leftCell ∧ z.2.rightCell = t.rightCell := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  let n := s.stock.length - 2
  change (s.stock.take n).length + (t.stock ++ s.stock.drop n).length =
    s.stock.length + t.stock.length
  have cat (p q : List Piece) : (p ++ q).length = p.length + q.length := by
    induction p with
    | nil => exact (Nat.zero_add _).symm
    | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
  have split (k : Nat) (p : List Piece) :
      (p.take k).length + (p.drop k).length = p.length := by
    induction k generalizing p with
    | zero => exact Nat.zero_add _
    | succ k ih =>
      cases p with
      | nil => rfl
      | cons _ q => exact (Nat.succ_add _ _).trans (congrArg Nat.succ (ih q))
  rw [cat,Nat.add_comm t.stock.length,← Nat.add_assoc,split]

#print axioms sameStep
#print axioms sameHistory
#print axioms blockOnlyContact
#print axioms budget
#print axioms noRestart
#print axioms transferBudget
end ReturnAudit
