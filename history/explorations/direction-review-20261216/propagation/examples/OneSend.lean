import DilationTest
import WordRoutes

/-! Classify strict reversals from one start. The
neutral velocity is fixed across the two models. The route
pair may depend on that velocity but not on the start time. -/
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

def wins (c : ℝ) (w v : List Bool) :=
  startsAhead send Lab Red (guide e c s '' Ioo 0 1) w v

def reversedPair (c : ℝ) (w v : List Bool) :=
  wins p (one_pow 2 : (1:ℝ)^2 = 1) c w v ∧
  wins p (by norm_num : (-1:ℝ)^2 = 1) c v w

include hc

theorem order_test (w v : List Bool) :
    wins p d c w v ↔ leads (arrival p d) (c^2) w v := same_start p d hc w v

theorem one_send : (∃ w v, reversedPair p c w v) ↔ IsAlgebraic ℤ (c^2) := by
  have k := one_lt_pow₀ hc (by decide : 2 ≠ 0)
  rw [← reverse_iff k (Menu.short (quartic_limit p (one_pow 2 : (1:ℝ)^2 = 1)))
    (Menu.short (quartic_limit p (by norm_num : (-1:ℝ)^2 = 1)))]
  exact exists_congr fun w => exists_congr fun v =>
    and_congr (order_test p _ hc w v) (order_test p _ hc v w)

theorem common_table {S : Set (List Bool)} (j : S.Finite)
    (o : ∀ w ∈ S, ∀ v ∈ S, off (c^2) w v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      (∀ w ∈ S, ReturnAt p d (plans Red Blue w) t (arrivalOf (arrival p d) (c^2) w t)) ∧
      ∀ w ∈ S, ∀ v ∈ S,
        Earlier send Lab (plans Red Blue w) ((Qth).path t) (plans Red Blue v) ((Qth).path t)
          ↔ sooner (c^2) w v := by
  have u := one_lt_pow₀ hc (by decide : 2 ≠ 0)
  obtain ⟨δ,l,m⟩ := common_window u (Menu.short (quartic_limit p d)) j o
  have t : ∀ᶠ t in 𝓝[>] 0, ∀ w ∈ S, ReturnAt p d (plans Red Blue w) t
      (arrivalOf (arrival p d) (c^2) w t) :=
    (eventually_all_finite j).mpr fun w _ => each_word p d hc w
  obtain ⟨r,i,a⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp t
  refine ⟨min δ r,lt_min l i,?_⟩
  rintro t ⟨b,f⟩
  have x := a (show t ∈ Ioo 0 r from ⟨b,(lt_min_iff.mp f).2⟩)
  exact ⟨x,fun w k v n => (observed_iff p d (x w k) (x v n)).trans
    (m t ⟨b,(lt_min_iff.mp f).1⟩ w k v n)⟩

theorem twice :
    wins p d c [false,false,true] [true,false] ↔ 2 < c^2 ∨ (c^2 = 2 ∧ s = 1) := by
  let w := [false,false,true]
  let v := [true,false]
  have a : depth w = depth v := rfl
  have j (z : ℝ) : Menu.weight z w = 2 := by
    simp only [w,Menu.weight,Menu.code,map_add,map_zero,map_one,map_mul,Polynomial.aeval_X]
    ring
  have k (z : ℝ) : Menu.weight z v = z := by simp [v,Menu.weight,Menu.code]
  have i : 1 < c^2 := one_lt_pow₀ hc (by decide)
  have h := Menu.short (quartic_limit p d)
  rw [order_test p d hc]
  change leads (arrival p d) (c^2) w v ↔ _
  rcases eq_or_ne (c^2) 2 with z|z
  · have q : Menu.weight (c^2) w = Menu.weight (c^2) v := by rw [j,k,z]
    rcases sq_eq_one_iff.mp d with m|m
    · exact iff_of_true (third_order i h a q (by rw [j,k,m,z];norm_num)) (.inr ⟨z,m⟩)
    have t := third_order i h a.symm q.symm (by rw [j,k,m,z];norm_num)
    apply iff_of_false _ (by norm_num [m,z])
    intro b
    obtain ⟨_,u,v⟩ := (t.and b).exists
    exact lt_asymm u v
  have o : off (c^2) w v := fun _ e => False.elim (z ((k _).symm.trans (e.symm.trans (j _))))
  rw [status i h o,sooner,j,k,a]
  simp [z]

end
end Radar.Radiation.Signal
