import LocalGates

/-! Both instruments can read at independent times in the dark
gap. No agreement on even one interior event label is needed. -/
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

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

def Gap := Icc (1/3:ℝ) (2/3)

theorem gap_inside (h : s ∈ Gap) : s ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

theorem unlit (h : s ∈ Gap) : ¬ LitTime s :=
  fun p => p.elim (fun i => i.2.not_ge h.1) (fun i => i.1.not_ge h.2)

theorem holds (m : ∀ z ∈ Gap, HasDerivAt M 0 z)
    (i : s ∈ Gap) (j : u ∈ Gap) : M s = M u := by
  rcases le_total s u with p|p
  · exact (flat_on p fun _ h => m _ ⟨i.1.trans h.1,h.2.trans j.2⟩).symm
  exact flat_on p fun _ h => m _ ⟨j.1.trans h.1,h.2.trans i.2⟩

def readGap (M N : ℝ → ℝ) (s u : ℝ) :=
  Late M s * Early N u - Early M s * Late N u

theorem independent_reads (m : ∀ z ∈ Gap, HasDerivAt M 0 z)
    (n : ∀ z ∈ Gap, HasDerivAt N 0 z) (i : s ∈ Gap) (j : u ∈ Gap) (a b c d : ℝ) :
    readGap (units a b M) (units c d N) s u =
      contrast (units a b M) (units c d N) (1/3) (2/3) := by
  have f : 1/3 ∈ Gap := left_mem_Icc.mpr (by norm_num)
  have l : 2/3 ∈ Gap := right_mem_Icc.mpr (by norm_num)
  unfold readGap contrast Late Early units
  rw [← holds m i f,← holds m i l,← holds n j f,← holds n j l]

theorem during (c : Continuous M) (z : ∀ t, M t ≠ 0 ↔ LitTime t) :
    (∀ t ∈ Gap, HasDerivAt (totalTo (atRest M)) 0 t) ∧
    (∀ t ∈ Gap, HasDerivAt (totalTo (aboard M)) 0 t) := by
  have h (t) (i : t ∈ Gap) : M t = 0 := not_ne_iff.mp (fun a => unlit i ((z t).mp a))
  constructor
  · intro t j
    simpa only [atRest,h t j,abs_zero] using total_deriv (smooth_rest c) t
  intro t j
  simpa only [aboard,h t j,abs_zero,zero_div] using total_deriv (smooth_aboard c) t

theorem across_gap (h : Continuous M) (z : ∀ t, M t ≠ 0 ↔ LitTime t)
    (i : s ∈ Gap) (j : u ∈ Gap) {a c : ℝ} (b d : ℝ) (A : 0 < a) (B : 0 < c) :
    0 < readGap (units a b (totalTo (atRest M))) (units c d (totalTo (aboard M))) s u := by
  rw [independent_reads (during h z).1 (during h z).2 i j]
  exact both_flashes h z b d A B

variable [FiniteDimensional ℝ V]

def DarkGap (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (R : ℝ → ℝ) :=
  ∀ z ∈ Gap, ∀ v : W, 0 < v.1 → g.tensor v v = 1 → energy g r F (position e R z) v = 0

omit [FiniteDimensional ℝ V] in
theorem stopped (m : Passage g r F e R C₀ M) (d : DarkGap g r F e R) :
    ∀ z ∈ Gap, HasDerivAt M 0 z := by
  intro z i
  obtain ⟨c,v,_,h,k,_,_,p⟩ := m.measures z (gap_inside i)
  rwa [d z i v h k,Real.sqrt_zero,mul_zero] at p

theorem gap_test (one : ‖e‖ = 1) (p : Passage g r F e R C₀ M)
    (q : Passage g r F e H D N) (w : Between g r F e R H)
    (f : DarkGap g r F e R) (l : DarkGap g r F e H) (i : s ∈ Gap) (j : u ∈ Gap)
    {a b c d : ℝ} (m : readGap (units a b M) (units c d N) s u ≠ 0) :
    Module.finrank ℝ (W) = 4 := by
  rw [independent_reads (stopped p f) (stopped q l) i j] at m
  exact two_gates one p q w (by norm_num : (1/3:ℝ) ∈ Icc 0 1)
    (by norm_num : (2/3:ℝ) ∈ Icc 0 1) m

end Cone
end
end Radar.Maxwell
