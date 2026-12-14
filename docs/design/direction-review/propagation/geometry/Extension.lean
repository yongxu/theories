import Magnify

/-! A tick and additive reports on actual stations determine a unique
chart on the real span whenever they respect the measured boundaries.
No spatial extension or regularity is supplied. -/
namespace Relay
noncomputable section
open Set Radar
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : G →+ V} {b : G →+ (ℝ × V)} {u : ℝ × V}

theorem graph_exists (full : Submodule.span ℝ (range a) = ⊤)
    (b : G →+ (ℝ × V)) (x : V) : ∃ y, (x,y) ∈ Graph a b := by
  have m : x ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
  induction m using Submodule.span_induction with
  | mem v h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨b x,Submodule.subset_span ⟨x,rfl⟩⟩
  | zero => exact ⟨0,(Graph a b).zero_mem⟩
  | add x y _ _ p q =>
    obtain ⟨v,z⟩ := p
    obtain ⟨w,t⟩ := q
    exact ⟨v+w,(Graph a b).add_mem z t⟩
  | smul c x _ p =>
    obtain ⟨v,z⟩ := p
    exact ⟨c • v,(Graph a b).smul_mem c z⟩

theorem graph_unique (h : ∀ x, Future (‖a x‖ • u + b x))
    {x : V} {y z : ℝ × V} (m : (x,y) ∈ Graph a b) (n : (x,z) ∈ Graph a b) :
    y = z := by
  have r := graph_bound a b u h ((Graph a b).sub_mem m n)
  have s := graph_bound a b u h ((Graph a b).sub_mem n m)
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,zero_smul,zero_add] at r s
  exact sub_eq_zero.mp (pointed r (by rwa [neg_sub]))

theorem extend_report (full : Submodule.span ℝ (range a) = ⊤) (tick : Future u)
    (h : ∀ x, Future (‖a x‖ • u + b x)) :
    ∃ F : Chart V, F.act (1,0) = u ∧ ∀ x, F.act (0,a x) = b x := by
  choose f k using graph_exists full b
  have z : f 0 = 0 := graph_unique h (k 0) (Graph a b).zero_mem
  have add (x y) : f (x+y) = f x + f y :=
    graph_unique h (k _) ((Graph a b).add_mem (k _) (k _))
  let F : (ℝ × V) →+ (ℝ × V) := {
    toFun := fun t => t.1 • u + f t.2
    map_zero' := by simp [z]
    map_add' := fun x y => by
      simp only [Prod.fst_add,Prod.snd_add,add_smul,add]
      abel
  }
  have safe (w : ℝ × V) (p : Future w) : Future (F w) := by
    have q := graph_bound a b u h (k w.2)
    have t := future_scale tick (sub_nonneg.mpr p : 0 ≤ w.1-‖w.2‖)
    have v := future_sum t q
    simp only [sub_smul,← add_assoc,sub_add_cancel] at v
    exact v
  refine ⟨⟨F,safe⟩,by simp [F,z],fun x => ?_⟩
  have eq : f (a x) = b x := graph_unique h (k _) (Submodule.subset_span ⟨x,rfl⟩)
  simp [F,eq]

theorem chart_unique (full : Submodule.span ℝ (range a) = ⊤) (F H : Chart V)
    (tick : F.act (1,0) = H.act (1,0)) (atSites : ∀ x, F.act (0,a x) = H.act (0,a x))
    (z : ℝ × V) : F.act z = H.act z := by
  have agree (v : V) : F.act (0,v) = H.act (0,v) := by
    have hv : v ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
    induction hv using Submodule.span_induction with
    | mem y m => obtain ⟨x,rfl⟩ := m; exact atSites x
    | zero => exact (map_zero F.act).trans (map_zero H.act).symm
    | add x y _ _ ix iy =>
      rw [show ((0,x+y) : ℝ × V) = (0,x) + (0,y) by simp,map_add,map_add,ix,iy]
    | smul c v _ iv =>
      rw [show ((0,c • v) : ℝ × V) = c • ((0,v):ℝ × V) by simp [Prod.smul_mk],
        F.linear,H.linear,iv]
  have e : z = z.1 • ((1,0) : ℝ × V) + (0,z.2) := by simp [Prod.smul_mk]
  rw [e,map_add,map_add,F.linear,H.linear,tick,agree]

end
end Relay
