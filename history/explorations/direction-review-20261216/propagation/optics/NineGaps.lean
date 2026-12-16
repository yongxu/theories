import Reading
import HorizonLaw

/-! Equivalence without a supplied family of observations. There
are local solutions at every point. One may choose any of them,
any positive acceleration scale and any vanishing past schedule. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}
open Horizon

def NineGaps (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (T : Field U V)
    (K : Constants) (α : ℝ) (s : ℕ → ℝ) :=
  ∀ y ∈ F.region, ∀ i : Fin 9, ∀ P : F.Bundle p y (Metric.rays e a b i),
    Tendsto (fun n => P.gap T α K (s n)) atTop (𝓝 0)

variable {T : Field U V} {α : ℝ} {s : ℕ → ℝ} (K : Constants)
  (smooth : (F.patch p).Smooth T) (pos : 0 < α) (past : Tendsto s atTop (𝓝[<] (0:ℝ)))

include smooth pos past

theorem gaps_iff :
    F.NineGaps p T K α s ↔ (F.patch p).Nine e a b (F.ricci p) T K.coupling := by
  constructor
  · intro d y h i
    obtain ⟨P⟩ := F.bundle p h _ (p.lightlike i).1 (p.lightlike i).2
    exact (P.balance h (p.lightlike i).1 smooth pos K past).mp (d y h i P)
  · intro d y h i P
    exact (P.balance h (p.lightlike i).1 smooth pos K past).mpr (d y h i)

theorem nine_gaps_law (live : F.region.Nonempty)
    (sym : ∀ y ∈ F.region, ∀ u v, T y u v = T y v u) :
    (F.patch p).Conserved e a b T ∧ F.NineGaps p T K α s ↔
      ∃! Λ : ℝ, (F.patch p).Einstein e a b (F.ricci p) T K.coupling Λ := by
  rw [gaps_iff K smooth pos past]
  exact F.from_nine_iff p K.positive.ne' live smooth sym

theorem every_ray {Λ : ℝ} (law : (F.patch p).Einstein e a b (F.ricci p) T K.coupling Λ)
    (h : x ∈ F.region) (one : k.1 = 1) (null : g.tensor k k = 0) (P : F.Bundle p x k) :
    Tendsto (fun n => P.gap T α K (s n)) atTop (𝓝 0) := by
  apply (P.balance h one smooth pos K past).mpr
  simpa [null] using LinearMap.congr_fun (LinearMap.congr_fun (law x h) k) k

/- Just one successful experiment per direction suffices, even if
the schedule, acceleration and solution depend on the direction. -/
omit pos past in
theorem exists_gap_iff (h : x ∈ F.region) (one : k.1 = 1) (null : g.tensor k k = 0) :
    (∃ (P : F.Bundle p x k) (c : ℝ) (t : ℕ → ℝ), 0 < c ∧
      Tendsto t atTop (𝓝[<] (0:ℝ)) ∧ Tendsto (fun n => P.gap T c K (t n)) atTop (𝓝 0)) ↔
    F.ricci p x k k = K.coupling * T x k k := by
  constructor
  · rintro ⟨P,c,t,u,v,w⟩
    exact (P.balance h one smooth u K v).mp w
  · intro d
    obtain ⟨P⟩ := F.bundle p h k one null
    obtain ⟨t,z⟩ := (𝓝[<] (0:ℝ)).exists_seq_tendsto
    exact ⟨P,1,t,zero_lt_one,z,(P.balance h one smooth zero_lt_one K z).mpr d⟩

end
end Radar.LocalFrame
