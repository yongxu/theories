import Ricci

/-! The trace seen by a transverse pencil on a normalized light
ray. No condition on the shear away from the event is used. -/
namespace Radar
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V} (p : g.Basis3 e a b)

include p in
theorem Metric.Basis3.extend_unit {n : V} (nn : g.dot n n = 1) :
    ∃ l m : V, g.Basis3 n l m := by
  have h := Metric.Three.rank (g := g) ⟨e,a,b,p⟩
  haveI := p.finite
  obtain ⟨s,ns,es⟩ := Metric.missing (g.dot n) (by rw [Module.finrank_self,h]; decide)
  let l := Metric.unit s
  obtain ⟨t,nt,eq⟩ := Metric.missing ((g.dot n).prod (g.dot l))
    (by rw [Module.finrank_prod,Module.finrank_self,h]; decide)
  let m := Metric.unit t
  have q : g.Triad n l m := ⟨nn,g.dot_unit ns,g.dot_unit nt,g.unit_right es,
    g.unit_right (congrArg Prod.fst eq),g.unit_right (congrArg Prod.snd eq)⟩
  have onto : Function.Surjective (g.coords n l m) := fun ⟨r,u,v⟩ => ⟨_,q.onto r u v⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod,h])).mpr onto
  refine ⟨l,m,q.complete ?_⟩
  intro x u v w
  exact inj (by simp [Metric.coords,u,v,w])

include p in
theorem Metric.Basis3.screen (i : Fin 9) :
    ∃ l m, g.Basis3 (Metric.rays e a b i).2 l m := by
  apply p.extend_unit
  have q := (p.lightlike i).2
  rw [Metric.tensor_apply,(p.lightlike i).1] at q
  linarith

namespace LocalFrame
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (F : LocalFrame U (ℝ × V)) {x : U} {k : ℝ × V}

def tide (x : U) (k : ℝ × V) (u v : V) : ℝ :=
  -g.tensor (F.riem p x (0,v) k k) (0,u)

theorem cancel_ray (h : x ∈ F.region) (one : k.1 = 1) :
    g.tensor (F.riem p x (1,0) k k) (1,0) -
      g.tensor (F.riem p x (0,k.2) k k) (0,k.2) = 0 := by
  have split : ((1,0) : ℝ × V) + (0,k.2) = k := by ext <;> simp [one]
  have m := F.first_add p x (1,0) (0,k.2) k k
  rw [split,F.start_zero] at m
  have eq := eq_neg_iff_add_eq_zero.mpr m.symm
  rw [eq,map_neg,LinearMap.neg_apply]
  have d := F.end_zero p h (0,k.2) k k
  have q := map_add (g.tensor (F.riem p x (0,k.2) k k)) ((1,0) : ℝ × V) (0,k.2)
  rw [split,d] at q
  linarith

theorem screen_trace (h : x ∈ F.region) (one : k.1 = 1)
    {l m : V} (q : g.Basis3 k.2 l m) :
    F.ricci p x k k = F.tide p x k l l + F.tide p x k m m := by
  rw [F.ricci_diagonal p q,Metric.diagonal,F.cancel_ray p h one,tide,tide]
  ring

end LocalFrame
end
end Radar
