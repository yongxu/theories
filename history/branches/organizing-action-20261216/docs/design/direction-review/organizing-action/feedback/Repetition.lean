import TraceBit

/-! Each symbol arrives twice. Even an observer retaining the complete
sequence of receiver ports can miss arbitrarily many such symbols. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
open Dao.Core.Continuation

def twice (h : H) (o : Option Bool) := contact (contact h o) o

theorem twice_outside (h : H) (o : Option Bool) :
    outside (twice h o) = outside h := by
  rw [twice,contact.eq_def,contact.eq_def,inject_outside,inject_outside]
  omega

def takePairs (h : H) (xs : List (Option Bool)) := xs.foldl twice h

theorem endpoint (h : H) (xs : List (Option Bool)) :
    outside (takePairs h xs) = outside h := by
  induction xs generalizing h with
  | nil => rfl
  | cons b xs ih =>
    change outside (takePairs (twice h b) xs) = _
    rw [ih,twice_outside]

def readings (h : H) : List (Option Bool) → List (Option Bool)
  | [] => [port h]
  | x::xs => port h :: port (contact h x) :: readings (twice h x) xs

theorem invisible (h : H) (high : 2 ≤ size h) (o : Option Bool) :
    port (contact h o) = (port h).map (!·) := by
  have bound (e : Event) : -1 ≤ value e ∧ value e ≤ 1 := by
    obtain ⟨a,b⟩ := e
    cases a <;> cases b <;> decide
  unfold size at high
  rw [contact.eq_def,read_outside,inject_outside,read_outside]
  have flip (e : Event) : sign (-(outside h + value e)) = (sign (outside h)).map (!·) := by
    have := bound e
    unfold sign
    repeat' first | omega | split | rfl
  exact flip _

/-- Symbols may be positive, negative, or a connected but inactive
event. This comparison keeps both clocks running. -/
theorem erased (h : H) (high : 2 ≤ size h) (xs ys : List (Option Bool))
    (same : xs.length = ys.length) :
    readings h xs = readings h ys ∧
      Same (extendStep inject react) (extendAsk observe observe)
        (takePairs h xs) (takePairs h ys) := by
  refine ⟨?_,by rw [outside_exact,endpoint,endpoint]⟩
  suffices e : ∀ (x y : H) (us vs : List (Option Bool)), outside x = outside y →
      2 ≤ size x → us.length = vs.length → readings x us = readings y vs from
    e h h xs ys rfl high same
  intro x y us
  induction us generalizing x y with
  | nil =>
    intro vs eq _ len
    cases vs with
    | nil => rw [readings,readings,read_outside,read_outside,eq]
    | cons => simp at len
  | cons b bs ih =>
    intro vs eq hx len
    cases vs with
    | nil => simp at len
    | cons c cs =>
      have hy : 2 ≤ size y := by unfold size at *; omega
      have next : 2 ≤ size (twice x b) := by unfold size; rw [twice_outside]; exact hx
      rw [readings,readings,invisible x hx,invisible y hy,
        ih (twice x b) (twice y c) cs (by rw [twice_outside,twice_outside,eq]) next (by simpa using len),
        read_outside,read_outside,eq]

def Binary (h : H) := port (hit h true) ≠ port (hit h false)

theorem binary_iff (h : H) : Binary h ↔ size h ≤ 1 := by
  rw [← Nat.zero_add 1,← first_read]
  simp [Future.record,Binary]

/-- Listen to the middle port of each pair. No later reading can
compensate for a lost distinction between those two possibilities. -/
theorem faithful (h : H) (small : size h ≤ 1) (xs ys : List Bool)
    (same : readings h (xs.map some) = readings h (ys.map some)) : xs = ys := by
  induction xs generalizing h ys with
  | nil => cases ys <;> simp_all [readings]
  | cons b bs ih =>
    cases ys with
    | nil => simp [readings] at same
    | cons c cs =>
      simp only [List.map_cons,readings,List.cons.injEq,true_and] at same
      have diff := (binary_iff h).mpr small
      have eq : b = c := by
        cases b <;> cases c <;> first | rfl | exact False.elim (diff same.1) |
          exact False.elim (diff same.1.symm)
      subst c
      have next : size (twice h (some b)) ≤ 1 := by
        unfold size; rw [twice_outside]; exact small
      rw [ih _ next _ same.2]

theorem three_symbols (h : H) :
    (∀ p q, port (contact h p) = port (contact h q) → p = q) ↔ size h = 0 := by
  constructor
  · intro ok
    have small := (binary_iff h).mp (fun e => by cases ok _ _ e)
    apply Classical.byContradiction
    intro nz
    have one : outside h = 1 ∨ outside h = -1 := by unfold size at *; omega
    rcases one with pos|neg
    · have eq : port (contact h (some true)) = port (contact h none) := by
        rw [read_outside,read_outside,contact.eq_def,contact.eq_def,inject_outside,inject_outside,pos]
        rfl
      cases ok _ _ eq
    · have eq : port (contact h (some false)) = port (contact h none) := by
        rw [read_outside,read_outside,contact.eq_def,contact.eq_def,inject_outside,inject_outside,neg]
        rfl
      cases ok _ _ eq
  · intro zero p q
    have z : outside h = 0 := by unfold size at zero; omega
    rw [read_outside,read_outside,contact.eq_def,contact.eq_def,inject_outside,inject_outside,z]
    rcases p with _|(_|_) <;> rcases q with _|(_|_) <;> decide

theorem before_pairs (h : H) (i : Nat) :
    Binary (drain h i) ↔ size h ≤ i+1 := by
  rw [binary_iff,drain_size]; omega

end Organizing.Ports.Drafts.Feedback
