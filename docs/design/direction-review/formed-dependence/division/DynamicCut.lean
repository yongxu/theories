import Changing

/-! A completeness proof that does not freeze the contact relation.
Use only events whose current source and coefficient are nonzero modulo
d. If a place stays dark, every such source is orthogonal to it modulo
d. The updates therefore leave all its incident coefficients unchanged
modulo d. -/
namespace Division
variable {I K : Type} [Fintype K] [DecidableEq I]

inductive Explore (s : Stock I K) (live : I → Prop) (d : ℤ) (a : I) :
    Stock I K → Values I → Prop
  | start : Explore s live d a s (spike a 1)
  | step {u : Stock I K} {v : Values I} {i j : I} :
      Explore s live d a u v → Use u live i j → (¬d ∣ v i) → (¬d ∣ gain (u i) (u j)) →
      Explore s live d a (retain u i j) (send u v i j)

variable {s t : Stock I K} {live : I → Prop} {d : ℤ} {a b i j : I} {w : Values I}

def lit (s : Stock I K) (live : I → Prop) (d : ℤ) (a i : I) :=
  ∃ t w, Explore s live d a t w ∧ ¬d ∣ w i

theorem Explore.real (h : Explore s live d a t w) (L : Plan I) (ok : Active t live L) :
    ∃ M, Active s live M ∧ play s (spike a 1) M = play t w L := by
  induction h generalizing L with
  | start => exact ⟨L,ok,rfl⟩
  | @step u v i j _ on _ _ ih => exact ih ((i,j)::L) ⟨on,ok⟩

theorem Explore.dark (h : Explore s live d a t w) (out : ¬lit s live d a j) :
    d ∣ w j := by
  by_contra ne
  exact out ⟨_,_,h,ne⟩

theorem Explore.confined (h : Explore s live d a t w) (law : SplitsProducts d)
    (out : ¬lit s live d a j) (li : live i) (lj : live j) (src : ¬d ∣ w i) :
    d ∣ gain (t i) (t j) := by
  by_contra nz
  have ne : i ≠ j := by rintro rfl; exact src (h.dark out)
  have on : Use t live i j := ⟨li,lj,ne,by intro z; rw [z] at nz; exact nz (dvd_zero _)⟩
  have z := (h.step on src nz).dark out
  rw [effect,if_pos rfl] at z
  have p := dvd_sub z (h.dark out)
  rw [add_sub_cancel_left] at p
  exact nz ((law _ _ p).resolve_left src)

theorem Explore.invariant (h : Explore s live d a t w) (law : SplitsProducts d)
    (out : ¬lit s live d a j) (lj : live j) (i : I) :
    d ∣ gain (t i) (t j) - gain (s i) (s j) := by
  induction h with
  | start => simp
  | @step u v m b h on src nz ih =>
    have p := h.confined law out on.1 lj src
    have ne : j ≠ b := by rintro rfl; exact nz p
    by_cases e : i = b
    · subst i
      rw [swap (retain _ _ _ b),change u ne,swap (u j) (u b),swap (u j) (u m),
        add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left p _)
    rw [untouched _ e,untouched _ ne]
    exact ih

theorem moving_cut_iff (unit : ¬d ∣ 1) (law : SplitsProducts d) :
    Barrier s live a b d ↔ ∀ L, Active s live L → d ∣ influence s L a b := by
  refine ⟨fun w _ ok => w.changing ok,fun all => ?_⟩
  have left : lit s live d a a := ⟨_,_,.start,by simpa [spike] using unit⟩
  have right : ¬lit s live d a b := by
    rintro ⟨u,v,h,n⟩
    obtain ⟨M,ok,e⟩ := h.real [] trivial
    have bad := all M ok
    rw [influence,e,play] at bad
    exact n bad
  refine ⟨_,left,right,?_⟩
  rintro i j ⟨u,v,h,n⟩ out on
  have p := h.confined law out on.1 on.2.1 n
  have q := h.invariant law out on.2.1 i
  have z := dvd_sub p q
  rwa [sub_sub_cancel] at z

theorem same_divisibility (unit : ¬d ∣ 1) (law : SplitsProducts d) :
    (∀ L, Active s live L → d ∣ influence s L a b) ↔
    (∀ L, Legal s live L → d ∣ response s L a b) :=
  (moving_cut_iff unit law).symm.trans (cut_iff unit law)

theorem moving_affect :
    (∃ L, Active s live L ∧ influence s L a b ≠ 0) ↔ CanAffect s live a b := by
  have law : SplitsProducts 0 := by simp [SplitsProducts,mul_eq_zero]
  rw [affect_iff,moving_cut_iff (by simp : ¬(0:ℤ) ∣ 1) law]
  simp

end Division
