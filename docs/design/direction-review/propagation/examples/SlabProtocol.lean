import SlabVerdict

/-! Even allowing the entire reflector trajectory on both
sides of the launch gives exactly the same deadline verdict.
Derive this from the phase order, not a cutoff in the protocol. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V] {P : (scene p d).Probe 0 (1,0) 1}
    {Q : (scene p d).Probe 0 (1,0) 0}

theorem after_send {z : ℝ} (f : (scene p d).Probe 0 O z)
    (i : t ∈ Q.domain) (j : 0 < t) (k : r ∈ f.domain)
    (l : (model g K d).frame.Reaches g (Q.path t) (f.path r)) : t ≤ r := by
  have y := (all_positions p d Q j.le i).2
  have time := phase_order p d l
  have m : 0 ≤ r := by
    by_contra! n
    have a := phase_order p d (stable p d f k f.now n.le)
    rw [f.start,map_zero] at a
    have z := (grows d).monotone (time.trans a)
    rw [y] at z
    exact j.not_ge (by simpa [elapsed] using z)
  have b := (grows d).monotone time
  rwa [y,(all_positions p d f m k).2] at b

theorem uncut (i : t ∈ Q.domain) (j : 0 < t) (n : w ∈ Q.domain) :
    viaProbe g P Q t w ↔ ∃ r ∈ P.domain,
      (model g K d).frame.Reaches g (Q.path t) (P.path r) ∧
      (model g K d).frame.Reaches g (P.path r) (Q.path w) := by
  constructor
  · rintro ⟨_,_,_,⟨r,⟨k,_⟩,rfl⟩,u,v⟩
    exact ⟨r,k,u,v⟩
  rintro ⟨r,k,u,v⟩
  have h := after_send p d P i j k u
  exact ⟨i,n,P.path r,⟨r,⟨k,j.le.trans h⟩,rfl⟩,u,v⟩

theorem finite_test (h : Window t w) (q : w ∈ Q.domain) (m : s = -1 → (1/4:ℝ) ∈ P.domain) :
    (∃ r ∈ P.domain, (model g K d).frame.Reaches g (Q.path t) (P.path r) ∧
      (model g K d).frame.Reaches g (P.path r) (Q.path w)) ↔ s = -1 := by
  obtain ⟨k,l,i,_⟩ := limits h
  rw [← uncut p d (alive p d q (show 0 ≤ t by linarith) (by linarith)) (by linarith) q]
  exact by_deadline p d h q m

end
end Radar.Radiation.Signal
