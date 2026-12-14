import DirectionReadings

/-! Physical concatenation induces composition of the readouts.
In particular, writing Q after P makes sense without restoring
the amplitude or the discarded longitudinal coordinate. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

def reread (F H : Chart V) : Chart V where
  act := F.act.comp H.act
  moves _ h := F.moves _ (H.moves _ h)

theorem keeps_product {F H : Chart V} (p : Keeps F e) (q : Keeps H e) :
    Keeps (reread F H) e := by
  obtain ⟨a,i,u⟩ := p
  obtain ⟨b,j,v⟩ := q
  refine ⟨b*a,mul_pos j i,?_⟩
  change F.act (H.act (1,e)) = _
  rw [v,F.linear,u,smul_smul]

theorem stretches (g : Metric V) {F H : Chart V} (p : F.Reflects) :
    g.stretch (reread F H) = g.stretch F * g.stretch H := by
  unfold stretch
  change Real.sqrt (g.tensor (F.act (H.act (1,0))) (F.act (H.act (1,0)))) = _
  rw [g.change_form F p,Real.sqrt_mul (g.positive_scale F p).le]

include ee in
theorem screens_compose {F H : Chart V} (p : F.Reflects) (q : H.Reflects)
    (a : Keeps F e) (b : Keeps H e) :
    g.induced (reread F H) e = (g.induced F e).comp (g.induced H e) := by
  apply ends_agree ee (induced_axis ee _)
  · rw [LinearMap.comp_apply,induced_axis ee,induced_axis ee]
  intro x u _
  have i : g.dot e x = 0 := (side_iff ee _).mp u
  have s : Beside e (H.act (0,x)) :=
    (beside_iff ee).mpr (same_side q b ((beside_iff ee).mp u))
  rw [LinearMap.comp_apply,induced_side H i,viewed_apply,map_smul,
    induced_screen ee a s,induced_side _ i,viewed_apply,g.stretches p,
    smul_smul,mul_inv,mul_comm]
  rfl

end
end Radar.Metric
