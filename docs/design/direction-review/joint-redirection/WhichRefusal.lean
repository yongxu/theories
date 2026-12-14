import BeforeItStopped

/-! Without a change of rules, a particular opposite quantity can
cause a cancellation only if it is the sole sufficiently large one. -/
set_option autoImplicit false
namespace Division.Return.Replies
open OpenContact

variable {I K : Type} [Fintype K] {m j : I} {r : State I K} {f : ℤ → Bool}

theorem holds (h : Hub r.rows m) (live : r.data m ≠ 0) (i j : I) :
    acceptsHere f r i j ↔
    i = m ∧ r.data m * r.data j < 0 ∧ f (r.data m) = true ∧
      |r.data m| ≤ |r.data j| := by
  have exactSize {x y : ℤ} (neg : x*y < 0) : 0 ≤ y*(y+x) ↔ |x| ≤ |y| := by
    rw [mul_nonneg_iff]
    rcases mul_neg_iff.mp neg with ⟨a,b⟩|⟨a,b⟩
    · rw [abs_of_pos a,abs_of_neg b];omega
    · rw [abs_of_neg a,abs_of_pos b];omega
  constructor
  · intro yes
    obtain ⟨rfl,neg,ok⟩ := (fromFull h live).mp yes.1
    exact ⟨rfl,neg,ok,(exactSize neg).mp ((readAtEnd h yes.1).mp yes)⟩
  rintro ⟨rfl,neg,ok,le⟩
  have a := (fromFull h live).mpr (show i = i ∧ _ from ⟨rfl,neg,ok⟩)
  exact (readAtEnd h a).mpr ((exactSize neg).mpr le)

theorem cancelIff (h : Hub r.rows m) (live : r.data m ≠ 0) (tie : r.data j = -r.data m) :
    partners f r m j ↔ f (r.data m) = true ∧
      ∀ k, k ≠ j → r.data m * r.data k < 0 → |r.data k| < |r.data m| := by
  rw [uniqueHere h]
  constructor
  · rintro ⟨q,only⟩
    have on := ((holds h live _ _).mp q).2.2.1
    refine ⟨on,fun k kj neg => ?_⟩
    exact lt_of_not_ge fun ge => kj (only m k ((holds h live _ _).mpr ⟨rfl,neg,on,ge⟩)).2
  · rintro ⟨on,less⟩
    refine ⟨(holds h live _ _).mpr ⟨rfl,?_,on,by simp [tie]⟩,fun k l yes => ?_⟩
    · rw [tie,mul_neg,neg_lt_zero];exact mul_self_pos.mpr live
    obtain ⟨km,neg,_,ge⟩ := (holds h live _ _).mp yes
    exact ⟨km,Classical.byContradiction fun off => (less _ off neg).not_ge ge⟩

theorem wellDefined [DecidableEq I] (h : Hub r.rows m) (f : ℤ → Bool) :
    ∃! t, advance f r t := by
  by_cases any : ∃ i j, partners f r i j
  · obtain ⟨i,j,ok⟩ := any
    exact ⟨_,(moves h ok _).mpr rfl,fun _ step => (moves h ok _).mp step⟩
  have off (i j : I) : ¬partners f r i j := fun yes => any ⟨i,j,yes⟩
  exact ⟨r,⟨fun i j p => (off i j p).elim,fun _ => rfl⟩,fun _ step => step.2 off⟩

end Division.Return.Replies

namespace Division.Return.Five
open Replies OpenContact

theorem twoWays :
    let f := fun x : ℤ => decide (x%3 = 2)
    let g := fun x : ℤ => decide (0 < x ∧ x%3 = 2)
    New before.rows u.rows c d ∧
      (∀ law, law = f ∨ law = g →
        advance law before r ∧ advance law r t ∧ advance law t u) ∧
      advance f u (meet u c d) ∧ (meet u c d).data d = 0 ∧
      advance g u u ∧ u.data d = 1 ∧
      (∀ v, advance f (meet u c d) v ↔ v = meet u c d) := by
  intro f g
  have left := throughout (f := f) (by decide) (by decide) (by decide) (by decide)
  have right := throughout (f := g) (by decide) (by decide) (by decide) (by decide)
  have link : New before.rows u.rows c d :=
    ⟨fun yes => yes.2 (source.2.2.apart _ _ (by decide : c ≠ m)
      (by decide : d ≠ m) (by decide)),left.2.2.2.1.2⟩
  refine ⟨link,?_,(left.2.2.2.2.2.1 _).mpr rfl,left.2.2.2.2.2.2,
    (right.2.2.2.2.2.1 _).mpr rfl,right.2.2.2.2.1,?_⟩
  · rintro law (e|e)
    · rw [e];exact ⟨(left.1 _).mpr rfl,(left.2.1 _).mpr rfl,(left.2.2.1 _).mpr rfl⟩
    · rw [e];exact ⟨(right.1 _).mpr rfl,(right.2.1 _).mpr rfl,(right.2.2.1 _).mpr rfl⟩
  have h : Hub u.rows c := (afterBoth here.1 here.2.1
    (permits (f := f) (by decide) (by decide) (by decide)).1
    (permits (f := f) (by decide) (by decide) (by decide)).2).1
  have ok := follows (f := f) (by decide) (by decide) (by decide)
  have go : OpenContact.effective u c d :=
    (Amount.admissible h _ _ _).mpr
      ⟨ok.2.2.2.1.trans_ne (by decide),h.forward (by decide)⟩
  have now := (fire h go).2.1
  have p := permits (f := f) (by decide) (by decide) (by decide)
  have take : thirdTarget f r a c d := by
    obtain ⟨_,_,x,y,z,others⟩ := here
    refine ⟨by decide,by decide,by rw [x,y,z];decide,by rw [x,y];decide,?_⟩
    intro l la lc neg
    by_contra ld;exact right_ne_zero_of_mul neg.ne (others l la lc ld)
  have off (i j : Sites) : ¬partners f (meet u c d) i j := by
    intro yes
    have nz := ((onLink now).mp yes.1.1).2.1
    by_cases e : i = d
    · subst i;exact nz left.2.2.2.2.2.2
    exact nz ((afterThird here.1 here.2.1 p.1 p.2 take).1 i e)
  exact fun _ => ⟨fun step => step.2 off,fun e => ⟨fun i j hit => (off i j hit).elim,fun _ => e⟩⟩

end Division.Return.Five
