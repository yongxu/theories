import AlreadyThere

/-! The same final command may be sent by two people. Keep each
attempt and its response atomic, not the entire plan. Neither
participant reads the other's private feedback. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite
universe u
variable {G : Type u} [Group G] [DecidableEq G]

/-- All shuffles that respect both local decision trees.
When the first tree is done, finish the second on its own. -/
inductive Weave : State G → ℕ → Plan G → ℕ → Plan G → State G → Prop where
  | done {s n p m q} (out : n = 0 ∨ p = .stop) : Weave s n p m q (finish s m q)
  | left {s n x y a b m q t}
      (rest : Weave (step s x y) n (if enabled s x y then a else b) m q t) :
      Weave s (n+1) (.ask x y a b) m q t
  | right {s n p m x y a b t}
      (rest : Weave (step s x y) n p m (if enabled s x y then a else b) t) :
      Weave s n p (m+1) (.ask x y a b) t

theorem serial (s : State G) (n : ℕ) (p : Plan G) (m : ℕ) (q : Plan G) :
    Weave s n p m q (finish (finish s n p) m q) := by
  induction n generalizing s p with
  | zero => exact .done (.inl rfl)
  | succ n ih =>
    cases p with
    | stop => exact .done (.inr rfl)
    | ask x y a b =>
      have e : finish s (n+1) (.ask x y a b) = finish (step s x y) n
          (if enabled s x y then a else b) := by rw [finish,path,run];rfl
      rw [e]
      exact .left (ih ..)

theorem againEnabled (s : State G) (x y : G) :
    enabled (step s x y) x y ↔ enabled s x y := by
  exact ⟨fun h => by simpa using stay h,stay⟩

/-- Two identical trees can take turns in pairs. Each pair returns
the entire stock to the starting point. Their feedback bits agree. -/
theorem paired (s : State G) (n : ℕ) (p : Plan G) : Weave s n p n p s := by
  induction n generalizing p with
  | zero => exact .done (.inl rfl)
  | succ n ih =>
    cases p with
    | stop => exact .done (.inr rfl)
    | ask x y a b =>
      apply Weave.left
      apply Weave.right
      rw [undo,if_congr (againEnabled s x y) rfl rfl]
      exact ih _

theorem orderMatters {s t : State G} (ne : s ≠ t) {n : ℕ} {p : Plan G}
    (ok : finish s n p = t) (repeatable : finish t n p = t) :
    Weave s n p n p t ∧ Weave s n p n p s ∧ ¬∀ z, Weave s n p n p z → z = t := by
  have seq := serial s n p n p
  rw [ok,repeatable] at seq
  exact ⟨seq,paired ..,fun eq => ne (eq _ (paired ..))⟩

end JointDecision.Attempts
