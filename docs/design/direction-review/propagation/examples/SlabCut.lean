import SlabUnique
import SlabSeparation
import AllReflections

/-! A certified reflection proves a positive answer. A
single separating event on the mirror rules out all other
reflection events by monotonicity. No tick on the mirror is
needed to ask the question. -/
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

variable [FiniteDimensional ℝ V] {P : (scene p d).Probe 0 (1,0) 1} {Q : (scene p d).Probe 0 (1,0) 0}
  {l h : ℝ}

theorem earlier (j : 0 ≤ t) (i : t ∈ Q.domain) (u : t ∈ duration s)
    (m : l ∈ slab) (b : t ≤ elapsed s l) :
    (model g K d).frame.Reaches g (Q.path t) (point e a s 0 l) := by
  rw [Q.same_path (flight p d 0) (ready p d) j i u,← located p d 0 l]
  exact stable p d _ u (clock_inside d m) b

theorem later (j : 0 ≤ w) (i : w ∈ Q.domain) (u : w ∈ duration s)
    (m : h ∈ slab) (b : elapsed s h ≤ w) :
    (model g K d).frame.Reaches g (point e a s 0 h) (Q.path w) := by
  rw [Q.same_path (flight p d 0) (ready p d) j i u,← located p d 0 h]
  exact stable p d _ (clock_inside d m) u b

theorem possible (i : t ∈ Q.domain) (j : w ∈ Q.domain)
    (t₀ : 0 ≤ t) (w₀ : 0 ≤ w) (t' : t ∈ duration s) (w' : w ∈ duration s)
    (k : elapsed s r ∈ P.domain) (n : 0 ≤ elapsed s r)
    (m : r ∈ slab) (a₀ : l ∈ slab) (b₀ : h ∈ slab)
    (u : t ≤ elapsed s l) (v : elapsed s h ≤ w)
    (x : 0 ≤ delay s r l ∧ 0 ≤ square s r l)
    (y : delay s r h ≤ 0 ∧ 0 ≤ square s r h) :
    viaProbe g P Q t w := by
  have f := (earlier p d t₀ i t' a₀ u).join ((out_iff p d m a₀).mpr x)
  have z := ((back_iff p d m b₀).mpr y).join (later p d w₀ j w' b₀ v)
  exact ⟨i,j,_,⟨_,⟨k,n⟩,match_point p d P n k m⟩,f,z⟩

theorem excluded (t₀ : 0 ≤ t) (w₀ : 0 ≤ w) (t' : t ∈ duration s) (w' : w ∈ duration s)
    (n : 0 ≤ elapsed s r) (m : r ∈ slab) (a₀ : l ∈ slab) (b₀ : h ∈ slab)
    (u : elapsed s l ≤ t) (v : w ≤ elapsed s h) (x : square s r l < 0) (y : square s r h < 0) :
    ¬viaProbe g P Q t w := by
  rintro ⟨i,j,_,⟨z,⟨k,o⟩,rfl⟩,path,back⟩
  rcases le_total z (elapsed s r) with early|late
  · have w₁ := (later p d t₀ i t' a₀ u).join path
    have z' : z ∈ duration s :=
      (isPreconnected_iff_ordConnected.mp (isPreconnected_Ioo (a := elapsed s (-1))
        (b := elapsed s 1))).out (at_zero d).2 (clock_inside d m) ⟨o,early⟩
    rw [P.same_path (flight p d 1) (ready p d) o k z'] at w₁
    have h₁ := w₁.join (stable p d (flight p d 1) z' (clock_inside d m) early)
    rw [located] at h₁
    exact x.not_ge ((out_iff p d m a₀).mp h₁).2
  have k' := (isPreconnected_iff_ordConnected.mp P.connected).out P.now k
    (show elapsed s r ∈ Icc 0 z from ⟨n,late⟩)
  have w₂ := ((stable p d P k' k late).join back).join (earlier p d w₀ j w' b₀ v)
  rw [match_point p d P n k' m] at w₂
  exact y.not_ge ((back_iff p d m b₀).mp w₂).2

end
end Radar.Radiation.Signal
