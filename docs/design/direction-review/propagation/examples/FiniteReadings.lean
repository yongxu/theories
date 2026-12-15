import OneSend

/-! There is a single early interval for an entire
finite schedule. Apart from a finite set of dilations, both
experiments give the very same table, including the lack of
any strict comparison of a route with itself. -/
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

open Menu

def table (c : ℝ) (S : Set (List Bool)) :=
  let H := guide e c s '' Ioo 0 1
  ∃ z ∈ Lab, ∀ x ∈ Lab, send x z → ∀ w ∈ S, ∀ v ∈ S,
    Earlier send Lab (plans Red H w) x (plans Red H v) x ↔ sooner (c^2) w v

include hc in
theorem answers {S : Set (List Bool)} (j : S.Finite)
    (o : ∀ w ∈ S, ∀ v ∈ S, off (c^2) w v) :
    table p d c S := by
  unfold table
  dsimp only
  rw [every_early p d]
  obtain ⟨δ,h,k⟩ := common_table p d hc j o
  filter_upwards [Ioo_mem_nhdsGT h] with t i
  exact (k t i).2

theorem finite_blind {S : Set (List Bool)} (j : S.Finite) :
    ∃ T : Set ℝ, T.Finite ∧ ∀ c > (1:ℝ), c^2 ∉ T →
      table p (one_pow 2 : (1:ℝ)^2 = 1) c S ∧
      table p (by norm_num : (-1:ℝ)^2 = 1) c S := by
  obtain ⟨T,g,h⟩ := finite_trial S j
  exact ⟨T,g,fun _ k u => ⟨answers p _ k j (h _ u),answers p _ k j (h _ u)⟩⟩

include hc in
theorem exact_pair :
    reversedPair p c [false,false,true] [true,false] ↔ c^2 = 2 := by
  let D : (-1:ℝ)^2 = 1 := by norm_num
  have k := one_lt_pow₀ hc (by decide : 2 ≠ 0)
  have h := Menu.short (quartic_limit p D)
  constructor
  · rintro ⟨x,y⟩
    rcases (twice p _ hc).mp x with z|z
    · have a := (twice p D hc).mpr (.inl z)
      obtain ⟨_,i,j⟩ := (((order_test p D hc _ _).mp a).and ((order_test p D hc _ _).mp y)).exists
      exact False.elim (lt_asymm i j)
    exact z.1
  intro v
  refine ⟨(twice p _ hc).mpr (.inr ⟨v,rfl⟩),(order_test p D hc _ _).mpr ?_⟩
  refine third_order k h (w := [true,false]) (v := [false,false,true]) rfl ?_ ?_
  · simp only [Menu.weight,Menu.code,map_add,map_one,map_zero,map_mul,Polynomial.aeval_X,v]
    ring
  simp only [Menu.weight,Menu.code,map_add,map_one,map_zero,map_mul,Polynomial.aeval_X,v]
  norm_num

end
end Radar.Radiation.Signal
