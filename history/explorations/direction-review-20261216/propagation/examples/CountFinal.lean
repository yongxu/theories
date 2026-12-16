import CountPast

/-! At the chosen third deadline all information required
by the rule has arrived. It is unnecessary to wait for the
larger theoretical bound on the number of neutral returns. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R : X → X → Prop} {Q P B : Set X} {x y z : X}
  {s : ℝ} {N i j p q r : ℕ}

theorem Survey.before (a : Survey R Q P B x s N) (b : Finish R Q P B x j p q r) :
    j ≤ N := le_of_not_gt (fun h => b.2.1 N h a.succeeds)

variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem Finish.only {a b c : ℕ} (f : Finish R Q P B x i a b c)
    (g : Finish R Q P B x j p q r) :
    i = j ∧ a = p ∧ b = q ∧ c = r := by
  have e := le_antisymm (le_of_not_gt (fun h => f.2.1 _ h g.1))
    (le_of_not_gt (fun h => g.2.1 _ h f.1))
  subst j
  exact ⟨rfl,f.2.2.only (R := R) chain g.2.2⟩

theorem Survey.shorten (a : Survey R Q P B x s N) (b : Finish R Q P B x j p q r) :
    Survey R Q P B x s j := by
  refine ⟨b.1.1,fun i h => ?_⟩
  obtain ⟨k,l,m,t,_,g⟩ := a.2 i ⟨h.1,h.2.trans (a.before b)⟩
  refine ⟨k,l,m,t,?_,g⟩
  rintro rfl
  obtain ⟨rfl,rfl,rfl⟩ := t.only (R := R) chain b.2.2
  exact b.margin (R := R) chain

theorem Survey.last (a : Survey R Q P B x s N) (b : Finish R Q P B x j p q r)
    (h : EarliestAt R Q (List.replicate (3*j) B) x z) :
    let C := pastOf R z
    Finish R (C Q) (C P) (C B) x j p q r ∧ Answer R (C Q) (C P) (C B) x s := by
  have u := a.shorten (R := R) chain b
  have v := u.inside (R := R) chain h.2.1 h.1
  have k := b.2.2.inside (R := R) chain h.2.1 h.1
  refine ⟨⟨v.succeeds,?_,k⟩,v.answer (R := R) chain⟩
  rintro i l ⟨w,f,g,y,m,n⟩
  obtain ⟨p,q,r,o,_,_⟩ := u.2 i ⟨w,l.le⟩
  have t := o.inside (R := R) chain
    (forget (R := R) chain (rep_le B (Nat.mul_le_mul_left 3 l.le)) h.2.1) h.1
  have c := t.1.only (R := R) chain y
  have d := t.2.1.only (R := R) chain m
  exact b.2.1 i l ⟨w,p,q,o.1,o.2.1,by omega⟩

end Counting
end
end Radar.Radiation.Signal
