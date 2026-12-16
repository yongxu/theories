import RoleCycle
import RoleOptions

/-!
# A response after every observation

Both holders use the same rule, seeing the ordered pair (own bit, other
bit). They have access to their work sites and see whether the inner
end is still present. All random draws are private and independent.
Each action selects its use of the light before observing the other
person's current action. No agreement or future sanction is enforced.
-/

namespace RoleGame

open RoleCycle RoleOptions WorkReserve
noncomputable section

structure Mix where
  rest : ℝ
  outer : ℝ
  inner : ℝ
  saveOuter : ℝ
  saveInner : ℝ

structure Legal (p : Mix) : Prop where
  idle : 0 ≤ p.rest
  slow : 0 ≤ p.outer
  fast : 0 ≤ p.inner
  fund : 0 ≤ p.saveOuter
  spare : 0 ≤ p.saveInner
  total : p.rest + p.outer + p.inner + p.saveOuter + p.saveInner = 1

def avg (p : Mix) (f : Act → ℝ) :=
  p.rest * f .rest + p.outer * f .outer + p.inner * f .inner +
  p.saveOuter * f .saveOuter + p.saveInner * f .saveInner

theorem Legal.mono {p : Mix} (ok : Legal p) {f g : Act → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h _) ok.idle) (mul_le_mul_of_nonneg_left (h _) ok.slow))
    (mul_le_mul_of_nonneg_left (h _) ok.fast)) (mul_le_mul_of_nonneg_left (h _) ok.fund))
    (mul_le_mul_of_nonneg_left (h _) ok.spare)

theorem Legal.constant {p : Mix} (ok : Legal p) (b : ℝ) : avg p (fun _ => b) = b := by
  unfold avg
  rw [← add_mul,← add_mul,← add_mul,← add_mul,ok.total,one_mul]

theorem Legal.shift {p : Mix} (ok : Legal p) (f : Act → ℝ) (b : ℝ) :
    avg p (fun x => f x + b) = avg p f + b := by
  have e := ok.constant b
  unfold avg at *
  linarith

def turn : Mix := ⟨0,0,1,0,0⟩
def fund : Mix := ⟨0,0,0,1,0⟩
def outsideOnly : Mix := ⟨0,1,0,0,0⟩
def openMix (t i : ℝ) : Mix := ⟨0,1-t-i,i,t,0⟩

def play (t i : ℝ) : Stage → Mix
  | .ready true false => turn
  | .ready false true => fund
  | .ready true true => openMix t i
  | .ready false false => openMix t i
  | .spent _ _ => outsideOnly

def price (a : ℝ) : Cut → ℝ
  | .skip => 0
  | .outer => a
  | .inner => 1

def value (d a c : ℝ) : Stage → ℝ
  | .ready true false => first d
  | .ready false true => second d
  | .ready true true => c
  | .ready false false => c
  | .spent l _ => if l then a else 0

def reply (d a : ℝ) (rule : Stage → Mix) (v : Stage → ℝ) (s : Stage) (x : Act) :=
  avg (rule (flip s)) (fun y => price a (income s x) + d * v (next s x y))

def Optimal (d a : ℝ) (rule : Stage → Mix) (v : Stage → ℝ) (s : Stage) :=
  (∀ x, reply d a rule v s x ≤ v s) ∧ avg (rule s) (reply d a rule v s) = v s

variable {d a c t i : ℝ}

theorem lawful (z : Lottery d a c t i) (s : Stage) : Legal (play t i s) := by
  have openOk : Legal (openMix t i) :=
    ⟨le_rfl,sub_nonneg.mpr z.sum,z.grab.le,z.paid,le_rfl,by
      unfold openMix
      dsimp only
      ring⟩
  cases s with
  | spent l r => exact ⟨le_rfl,zero_le_one,le_rfl,le_rfl,le_rfl,by simp [play,outsideOnly]⟩
  | ready l r =>
    cases l <;> cases r
    · exact openOk
    · exact ⟨le_rfl,le_rfl,le_rfl,zero_le_one,le_rfl,by simp [play,fund]⟩
    · exact ⟨le_rfl,le_rfl,zero_le_one,le_rfl,le_rfl,by simp [play,turn]⟩
    · exact openOk

theorem tieTable (h : Terms d a) (t i c : ℝ) (b : Bool) (x : Act) :
    reply d a (play t i) (value d a c) (.ready b b) x =
    match x with
    | .rest => againstOuter d a c t - a
    | .outer => againstOuter d a c t
    | .inner => againstInner d a c t i
    | .saveOuter => againstSave d c t
    | .saveInner => againstSave d c t - i*d*(first d-a) := by
  have eq := h.renew
  have sec : second d = d * first d := rfl
  have live : d * second d = first d - 1 := by linarith
  have f : i*d*first d = i*second d := by rw [sec]; ring
  have g : t*d*second d = t*first d-t := by rw [mul_assoc,live]; ring
  have k : (1-t-i)*d*first d = (1-t-i)*second d := by rw [sec]; ring
  cases b <;> cases x <;>
    simp [reply,avg,play,RoleCycle.flip,openMix,income,pocket,pledge,cut,next,inside,price,
      value,againstInner,againstOuter,againstSave,strip] <;> linarith

private theorem tie (h : Terms d a) (z : Lottery d a c t i) (b : Bool) :
    Optimal d a (play t i) (value d a c) (.ready b b) := by
  have read : value d a c (.ready b b) = c := by cases b <;> rfl
  have rule : play t i (.ready b b) = openMix t i := by cases b <;> rfl
  unfold Optimal
  rw [read,rule]
  constructor
  · intro x
    rw [tieTable h]
    cases x
    · exact (sub_le_self _ h.cheap).trans z.canKeep
    · exact z.canKeep
    · exact z.takes.le
    · exact z.invests.le
    · exact (sub_le_self _ (mul_nonneg (mul_nonneg z.grab.le h.time)
        (sub_nonneg.mpr (h.order.trans h.bounds.2.2)))).trans z.invests.le
  · simp only [avg,openMix,zero_mul,zero_add,add_zero,tieTable h,z.invests,z.takes]
    rcases z.supported with hi | hc
    · rw [hi]; ring
    · rw [hc]; ring

private theorem distinct (h : Terms d a) (p : Possible d a) (z : Lottery d a c t i)
    (b : Bool) : Optimal d a (play t i) (value d a c) (.ready b (!b)) := by
  have outside := (h.keepIff _).mp p.2
  have atMost := mul_le_mul_of_nonneg_left z.ceiling h.time
  have small := mul_le_of_le_one_left h.cheap h.finite.le
  have user := p.1
  unfold strip at user
  have e := h.renew
  have f : d * first d = second d := rfl
  have u := h.cheap
  have v := h.order
  have w := h.bounds.2.1
  constructor
  · intro x
    cases b <;> cases x <;>
      simp [play,avg,reply,value,RoleCycle.flip,next,income,pocket,price,cut,inside,pledge,turn,fund] <;>
      linarith
  · cases b <;>
      simp [play,avg,reply,value,RoleCycle.flip,next,income,pocket,price,cut,inside,pledge,turn,fund] <;>
      linarith

private theorem remaining (h : Terms d a) (c t i : ℝ) (l r : Bool) :
    Optimal d a (play t i) (value d a c) (.spent l r) := by
  have lim := mul_le_of_le_one_left h.cheap h.finite.le
  constructor
  · intro x
    cases l <;> cases x <;>
      simp [play,avg,reply,value,RoleCycle.flip,next,income,pocket,price,cut,outside,pledge,outsideOnly] <;>
      linarith [h.cheap]
  · cases l <;>
      simp [play,avg,reply,value,RoleCycle.flip,next,income,pocket,price,cut,outside,pledge,outsideOnly]

/-- Includes both ways to reinvest, keeping either light, and refusal to draw. -/
theorem bellman (h : Terms d a) (p : Possible d a) (z : Lottery d a c t i)
    (s : Stage) : Optimal d a (play t i) (value d a c) s := by
  cases s with
  | spent l r => exact remaining h c t i l r
  | ready l r =>
    cases l <;> cases r
    · exact tie h z false
    · exact distinct h p z false
    · exact distinct h p z true
    · exact tie h z true

#print axioms lawful
#print axioms tieTable
#print axioms bellman

end
end RoleGame
