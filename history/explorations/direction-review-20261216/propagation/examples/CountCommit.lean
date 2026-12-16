import CountFinal

/-! By the second block end, both the acceptance
and every previous rejection are in the past. No information
from the third block can affect that choice. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x y z : X}
  {s : ℝ} {N n i j p q r : ℕ}
variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem Survey.commit (a : Survey R Q P B x s N) (b : Finish R Q P B x j p q r)
    (h : EarliestAt R Q (List.replicate (2*j) B) x z) :
    let C := pastOf R z
    Accept R (C Q) (C P) (C B) x j ∧ ∀ i < j, ¬Accept R (C Q) (C P) (C B) x i := by
  have t (i : ℕ) (l : i ≤ 2*j) :=
    forget (R := R) chain (rep_le B l) h.2.1
  have u := b.2.2.1.inside (R := R) chain (t j (by omega)) h.1
  have v := b.2.2.2.1.inside (R := R) chain h.2.1 h.1
  refine ⟨⟨b.1.1,p,q,u,v,b.margin (R := R) chain⟩,?_⟩
  rintro k i ⟨l,m,n,d,e,f⟩
  obtain ⟨p,q,r,g,_,_⟩ := a.2 k ⟨l,i.le.trans (a.before b)⟩
  have y := g.1.inside (R := R) chain (t k (by omega)) h.1
  have w := g.2.1.inside (R := R) chain (t (2*k) (by omega)) h.1
  have j := y.only (R := R) chain d
  have z := w.only (R := R) chain e
  exact b.2.1 k i ⟨l,p,q,g.1,g.2.1,by omega⟩

theorem Survey.decides (a : Survey R Q P B x s N) (b : Finish R Q P B x j p q r) :
    (∀ z, EarliestAt R Q (List.replicate (2*j) B) x z →
      let C := pastOf R z
      Accept R (C Q) (C P) (C B) x j ∧ ∀ i < j, ¬Accept R (C Q) (C P) (C B) x i) ∧
    (∀ z, EarliestAt R Q (List.replicate (3*j) B) x z →
      let C := pastOf R z
      Finish R (C Q) (C P) (C B) x j p q r ∧ Answer R (C Q) (C P) (C B) x s) :=
  ⟨fun _ h => a.commit (R := R) chain b h,fun _ h => a.last (R := R) chain b h⟩

end Counting
end
end Radar.Radiation.Signal
