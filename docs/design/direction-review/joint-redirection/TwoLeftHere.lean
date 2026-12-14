import TwoRepliesHere

/-! If exactly two nonzero amounts remain with opposite signs,
a common local test has to distinguish them. Both opposite
directions lead to an opening, though not to the same new hub. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
  {r : State I K} {m a b : I} {f : ℤ → Bool}

structure TwoLeft (r : State I K) (a b : I) : Prop where
  diff : a ≠ b
  against : r.data a * r.data b < 0
  inactive : ∀ i, i ≠ a → i ≠ b → r.data i = 0

omit [Fintype K] [DecidableEq I] in
theorem TwoLeft.swap (p : TwoLeft r a b) : TwoLeft r b a :=
  ⟨p.diff.symm,by rw [mul_comm];exact p.against,fun i x y => p.inactive i y x⟩

omit [Fintype K] [DecidableEq I] in
theorem TwoLeft.enabled (p : TwoLeft r a b) (left : f (r.data a) = true) (right : f (r.data b) = false) :
    sole f r a ∧ oppositeAt r a b := by
  have nz := p.against.ne
  refine ⟨⟨left_ne_zero_of_mul nz,left,fun i live ok => ?_⟩,p.against,fun i opp => ?_⟩
  · by_contra ia
    have ib : i ≠ b := by rintro rfl;rw [right] at ok;contradiction
    exact live (p.inactive i ia ib)
  · by_contra ib
    have ia : i ≠ a := by rintro rfl;exact (mul_self_nonneg _).not_gt opp
    rw [p.inactive i ia ib,mul_zero] at opp
    exact lt_irrefl _ opp

theorem TwoLeft.iff (p : TwoLeft r a b) (h : Hub r.rows m) (z : r.data m = 0) :
    changesLinks f r ↔ f (r.data a) ≠ f (r.data b) := by
  rw [twoIff h z]
  constructor
  · rintro ⟨i,j,⟨live,yes,only⟩,_⟩ same
    by_cases ia : i = a
    · subst i
      exact p.diff (only b (right_ne_zero_of_mul p.against.ne) (same.symm.trans yes)).symm
    by_cases ib : i = b
    · subst i
      exact p.diff (only a (left_ne_zero_of_mul p.against.ne) (same.trans yes))
    exact live (p.inactive i ia ib)
  · intro ne
    cases l : f (r.data a) <;> cases u : f (r.data b)
    · exact (ne (l.trans u.symm)).elim
    · exact ⟨b,a,p.swap.enabled u l⟩
    · exact ⟨a,b,p.enabled l u⟩
    · exact (ne (l.trans u.symm)).elim

theorem paidOut (h : Hub r.rows m) (z : r.data m = 0) (p : TwoLeft r a b)
    (x : sole f r a) (cancel : r.data a + r.data b = 0) :
    ∀ k, (meet (meet r a m) m b).data k = 0 := by
  let t := meet r a m
  have inOn := ((inbound h z).mpr (show m = m ∧ sole f r a from ⟨rfl,x⟩)).1.2.1
  have prev := fire h inOn
  have before : Hub t.rows m := prev.2.1
  have outOn : OpenContact.effective t m b :=
    (Amount.admissible before t.data m b).mpr
      ⟨(landedHere h z x).2.1.trans_ne x.1,before.forward (fun e =>
        right_ne_zero_of_mul p.against.ne (e ▸ z))⟩
  have on := ((Amount.admissible before _ _ _).mp outOn).2
  have after := fire before outOn
  intro k
  by_cases km : k = m
  · subst k;exact after.2.2.1
  by_cases kb : k = b
  · subst k
    have old := (OpenContact.untouched h inOn p.diff.symm km).2
    have cleared := (passes_unit t.data on.1 on.2.1).2
    change (meet t m b).data b = 0
    rw [after.1]
    exact cleared.trans (by
      change (meet r a m).data b + (meet r a m).data m = 0
      rw [old,(landedHere h z x).2.1,add_comm,cancel])
  rw [(OpenContact.untouched before outOn km kb).2]
  by_cases ka : k = a
  · subst k;exact prev.2.2.1
  exact (OpenContact.untouched h inOn ka km).2.trans (p.inactive k ka kb)

end Division.Return.Replies
