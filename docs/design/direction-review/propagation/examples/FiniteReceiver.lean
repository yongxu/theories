import StateCollision

/-! A local settled answer must survive later receipts.
It suffices to test this requirement at untied blue endpoints.
Such a receiver cannot be both uniform in the boost and finite. -/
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

variable [FiniteDimensional ℝ V] {c : ℝ} (hc : 1 < c) {x y : ℝ × V}
local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)
local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)
local notation "Blue" => (guide e c s '' Ioo 0 1)

namespace Memory
open Counting
variable {N L b₀ T : ℕ} {k : ℕ → ℕ} {Z : Type*}
local notation "Rise" => (one_pow 2 : (1:ℝ)^2 = 1)
local notation "Fall" => (by norm_num : (-1:ℝ)^2 = 1)

def Settles (c : ℝ) (a : Device Z) (b : Bool) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Ioo 0 δ,
    ∀ᶠ t in 𝓝[>] 0, ∀ w ∈ Ioo z δ, ∀ N k,
      History p d c t w N k → a.result (readThrough a k N) = some b

theorem no_receiver [Finite Z] (a : Device Z) :
    ∃ c > (1:ℝ), ¬ (Settles p Rise c a true ∧ Settles p Fall c a false) := by
  obtain ⟨c,i,m⟩ := ambiguity p a
  refine ⟨c,i,?_⟩
  rintro ⟨⟨δ,l,r⟩,⟨ε,n,f⟩⟩
  obtain ⟨z,j,o⟩ := m _ (lt_min l n)
  obtain ⟨u,v⟩ := lt_min_iff.mp j.2
  obtain ⟨w,k,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((r z ⟨j.1,u⟩).and (f z ⟨j.1,v⟩))
  obtain ⟨t,g,y,b,N,p,q,x₁,x₂,e⟩ := o w k
  obtain ⟨j₁,j₂⟩ := lt_min_iff.mp b.2
  have s₁ := (h g).1 y ⟨b.1,j₁⟩ N p x₁
  have s₂ := (h g).2 y ⟨b.1,j₂⟩ N q x₂
  rw [e,s₂] at s₁
  contradiction

end Memory
end
end Radar.Radiation.Signal
