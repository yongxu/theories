import RadialVector

/-! A whole angular record on a short time interval reaches
both stations. Local assumptions suffice, by compactness of the
intervening segment. No alignment is used to compare speeds. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

variable [FiniteDimensional ℝ V]

def Tube (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t T : ℝ) :=
  ∀ u ∈ Icc t T, ∀ᶠ y in 𝓝 (u • ((1,e):W)), Clear g r F y

theorem Tube.near (m : Tube g r F e t T) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ u ∈ Icc t T, Clear g r F (event e s u) := by
  let U := interior {a : ℝ × ℝ | Clear g r F (event e a.1 a.2)}
  have a : {(0:ℝ)} ×ˢ Icc t T ⊆ U := by
    rintro ⟨s,u⟩ ⟨(hs : s = 0),i⟩
    subst s
    have c : ContinuousAt (fun v : ℝ × ℝ => event e v.1 v.2) (0,u) := by
      unfold event
      fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    have j : ∀ᶠ y in 𝓝 (event e 0 u), Clear g r F y := by
      simpa only [event,zero_smul,add_zero] using m u i
    exact c.eventually j
  obtain ⟨l,_,o,_,n,b,d⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior a
  filter_upwards [o.mem_nhds (n (mem_singleton _))] with z j
  intro u i
  have t : (z,u) ∈ U := d ⟨j,b i⟩
  exact (show U ⊆ {a : ℝ × ℝ | Clear g r F (event e a.1 a.2)} from interior_subset) t

def orientation (r : W → ℝ) (F : W → (Op)) (e : V) (u s : ℝ) :=
  unit (raised r F (event e s u) O).2

theorem Clear.angle {s : ℝ} (w : Clear g r F (event e s t)) (h : 0 < t) :
    orientation r F e t s = unit (emitted F e s t).2 := by
  rw [orientation,read_electric w.1.here.1.1,emitted,Prod.smul_snd,normalize _ h,direction]

theorem Tube.trace_direction (w : Tube g r F e t T) (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T) :
    orientation r F e t =ᶠ[𝓝 0] orientation r F e T := by
  filter_upwards [w.near] with s j
  rw [(j _ (left_mem_Icc.mpr le)).angle h,(j _ (right_mem_Icc.mpr le)).angle (h.trans_le le),
    transfer one h le j]

theorem Tube.clear (w : Tube g r F e t T) {s} (i : s ∈ Icc t T) :
    Clear g r F (s • ((1,e):W)) := (w _ i).self_of_nhds

end Cone
end
end Radar.Maxwell
