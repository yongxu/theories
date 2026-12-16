import Feedback

/-! Exact convergence and feedback. A fixed list is reversible,
even when it contains unsuccessful attempts. The receipt of a
hit or a miss can make the *next* call different. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t z : State G} {n : ℕ} {a : Plan G}

theorem neverTogether (ne : s ≠ t) (L : Script G) : run s L ≠ run t L := by
  intro e
  exact ne (by rw [← rewind s L,e,rewind])

theorem noEarlierFeedback (a : Plan G) (h : n ≤ 1) : path s n a = path t n a := by
  match n with
  | 0 => rfl
  | 1 => cases a <;> rfl
  | _+2 => omega

def sameEnd (s t z : State G) (n : ℕ) (a : Plan G) :=
  run s (path s n a) = z ∧ run t (path t n a) = z

theorem differentPaths (ne : s ≠ t) (ok : sameEnd s t z n a) :
    path s n a ≠ path t n a := by
  intro e
  exact neverTogether ne _ (ok.1.trans ((congrArg (run t) e).trans ok.2).symm)

theorem notOne (ne : s ≠ t) (ok : sameEnd s t z n a) : 2 ≤ n := by
  by_contra short
  exact differentPaths ne ok (noEarlierFeedback _ (by omega))

/-- At most two attempts. Some branch has to make a first
contact which the other starting state cannot make. -/
theorem mustSplit (ne : s ≠ t) (ok : sameEnd s t z 2 a) :
    ∃ x y, (enabled s x y ∧ ¬enabled t x y ∧
        ∃ L : Script G, L.length ≤ 1 ∧ run (step s x y) L = z) ∨
      (enabled t x y ∧ ¬enabled s x y ∧
        ∃ L : Script G, L.length ≤ 1 ∧ run (step t x y) L = z) := by
  have diff := differentPaths ne ok
  cases a with
  | stop => exact (diff rfl).elim
  | ask x y yes no =>
    have h : ¬ (enabled s x y ↔ enabled t x y) := by
      intro e
      apply diff
      rw [path,path,if_congr e rfl rfl,noEarlierFeedback (s := step s x y)
        (t := step t x y) _ (le_refl 1)]
    refine ⟨x,y,?_⟩
    by_cases l : enabled s x y
    · exact .inl ⟨l,fun r => h (iff_of_true l r),_,size _ 1 _,ok.1⟩
    exact .inr ⟨by by_contra r; exact h (iff_of_false l r),l,_,size _ 1 _,ok.2⟩

theorem bothLive (a : Plan G) (n : ℕ)
    (l : Live s (path s n a)) (r : Live t (path t n a)) :
    path s n a = path t n a := by
  induction n generalizing a s t with
  | zero => rfl
  | succ n ih =>
    cases a with
    | stop => rfl
    | ask x y yes no =>
      rw [path,Live] at l r
      rw [if_pos l.1] at l
      rw [if_pos r.1] at r
      rw [path,path,if_pos l.1,if_pos r.1,ih _ l.2 r.2]

theorem waste {L : Script G} (loss : ¬Live s L) :
    ∃ M : Script G, M.length < L.length ∧ run s M = run s L := by
  induction L generalizing s with
  | nil => exact (loss trivial).elim
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [Live] at loss
    rw [run]
    by_cases h : enabled s x y
    · obtain ⟨M,m,eq⟩ := ih (fun live => loss ⟨h,live⟩)
      exact ⟨(x,y)::M,Nat.succ_lt_succ m,eq⟩
    exact ⟨L,Nat.lt_succ_self _,by rw [step,if_neg h]⟩

/-- If the target is exactly the same, at least one origin has
a strictly shorter non-adaptive way there once its identity is known. -/
theorem oneIsShorter (ne : s ≠ t) (ok : sameEnd s t z n a) :
    (∃ L : Script G, L.length < n ∧ run s L = z) ∨
    (∃ L : Script G, L.length < n ∧ run t L = z) := by
  by_cases l : Live s (path s n a)
  · have r : ¬ Live t (path t n a) := fun r => differentPaths ne ok (bothLive _ _ l r)
    obtain ⟨L,h,e⟩ := waste r
    exact .inr ⟨L,h.trans_le (size ..),e.trans ok.2⟩
  obtain ⟨L,h,e⟩ := waste l
  exact .inl ⟨L,h.trans_le (size ..),e.trans ok.1⟩

end JointDecision.Attempts
