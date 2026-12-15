import ConeBounds
import BoundaryCuts
import RoomLimit

/-! Give each positive and negative entry a prescribed absolute
margin. Translate in time so all emitters lie strictly after the origin. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

def Clear (B : ℝ) (u v : W) (yes : Prop) :=
  (yes → B ≤ lead u v) ∧ (¬yes → lead u v ≤ -B)

def proposed (b t : ℝ) (u : W) := b • u + t • ((1,0) : W)

theorem proposed_gap {b : ℝ} (h : 0 < b) (t : ℝ) (u v : W) :
    lead (proposed b t u) (proposed b t v) = b*lead u v := by
  rw [← slack_lead,proposed,proposed,add_sub_add_right_eq_sub,← smul_sub,
    slack_scale _ h.le,slack_lead]

theorem clear_late (b : ℝ) (u : W) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ slack (proposed b t u) := by
  filter_upwards [eventually_ge_atTop (1-slack (b • u))] with t r
  rw [proposed,slack_move]
  linarith

theorem grows (B : ℝ) {u v : ℝ × V} {yes : Prop} (h : lead u v ≠ 0 ∧ (Early u v ↔ yes)) :
    ∀ᶠ b : ℝ in atTop, ∀ t, Clear B (proposed b t u) (proposed b t v) yes := by
  have e : 0 < |lead u v| := abs_pos.mpr h.1
  filter_upwards [eventually_ge_atTop (B / |lead u v|),eventually_gt_atTop (0:ℝ)] with b k p
  have a := (div_le_iff₀ e).mp k
  intro t
  rw [Clear,proposed_gap p]
  constructor
  · intro q
    have d : 0 < lead u v := h.2.mpr q
    rwa [abs_of_pos d] at a
  intro q
  have d : lead u v ≤ 0 := not_lt.mp (h.2.not.mpr q)
  rw [abs_of_nonpos d] at a
  linarith

end
end Radar.LocalFrame

/-! Choose the scale and starting time simultaneously for all
entries, including the two questions for the empty set. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

variable {I : Type*} [Finite I]

def Prepared (B : ℝ) (p : I → W) (y z : Set I → W) :=
  ∀ A i, 1 ≤ slack (p i) ∧ 1 ≤ slack (y A) ∧ 1 ≤ slack (z A) ∧
    Clear B (p i) (y A) (i ∈ A) ∧ Clear B (z A) (p i) (i ∈ A)

theorem set_out (B : ℝ) (h : Allows (Flat (V := V)) I) :
    ∃ (p : I → W) (y z : Set I → W), Prepared B p y z := by
  classical
  obtain ⟨e,r⟩ := h
  choose y z f using from_flat r
  have scale : ∀ᶠ b : ℝ in atTop, ∀ (A : Set I) (i : I),
      (∀ t, Clear B (proposed b t (e i)) (proposed b t (y A)) (i ∈ A)) ∧
      (∀ t, Clear B (proposed b t (z A)) (proposed b t (e i)) (i ∈ A)) := by
    rw [eventually_all]
    intro A
    rw [eventually_all]
    exact fun i => (grows B (f A i).1).and (grows B (f A i).2)
  obtain ⟨b,a⟩ := scale.exists
  have after : ∀ᶠ t : ℝ in atTop, ∀ (A : Set I) (i : I),
      1 ≤ slack (proposed b t (e i)) ∧ 1 ≤ slack (proposed b t (y A)) ∧
      1 ≤ slack (proposed b t (z A)) := by
    simp only [eventually_all]
    exact fun _ _ => (clear_late _ _).and ((clear_late _ _).and (clear_late _ _))
  obtain ⟨t,u⟩ := after.exists
  exact ⟨proposed b t ∘ e,proposed b t ∘ y,proposed b t ∘ z,
    fun A i => ⟨(u A i).1,(u A i).2.1,(u A i).2.2,(a A i).1 t,(a A i).2 t⟩⟩

def Small (F : LocalFrame U (W)) (x : U) (K : ℝ) (p : I → W) (y z : Set I → W) :=
  ∀ A i, ‖F.vec x (p i)‖ < K ∧ ‖F.vec x (y A)‖ < K ∧ ‖F.vec x (z A)‖ < K

theorem pack (F : LocalFrame U (W)) (x : U) (p : I → W) (y z : Set I → W) :
    ∃ K, 0 < K ∧ F.Small x K p y z := by
  classical
  have s : ∀ᶠ K : ℝ in atTop, F.Small x K p y z := by
    simp only [Small,eventually_all]
    exact fun _ _ => (eventually_gt_atTop _).and
      ((eventually_gt_atTop _).and (eventually_gt_atTop _))
  exact ((eventually_gt_atTop _).and s).exists

end
end Radar.LocalFrame

/-! Put a tangent configuration into the chart. Arrival
displacement of size r changes the time margin by at most 2‖back‖r. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts

def place (F : LocalFrame U (W)) (x : U) (r : ℝ) (a : W) := x + r • F.vec x a

variable {r K : ℝ} {a b : ℝ × V}

theorem place_near (p : 0 < r) (h : ‖F.vec x a‖ < K) :
    dist (F.place x r a) x < K*r := by
  rw [place,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg p.le,mul_comm K]
  exact mul_lt_mul_of_pos_left h p

theorem place_read (p : 0 < r) (F : LocalFrame U (W)) (x : U) (a b : W) :
    slack (F.back x (F.place x r b-F.place x r a)) = r * lead a b := by
  rw [place,place,add_sub_add_left_eq_sub,← smul_sub,map_smul,map_sub,
    F.retract,F.retract,slack_scale _ p.le,slack_lead]

theorem place_error (p : 0 < r) (a : W) (l : dist v (F.place x r b) < r) :
    r*lead a b - 2*‖F.back x‖*r ≤ slack (F.back x (v - F.place x r a)) ∧
    slack (F.back x (v - F.place x r a)) ≤ r*lead a b + 2*‖F.back x‖*r := by
  let A := F.back x (v - F.place x r a)
  let B := F.back x (F.place x r b - F.place x r a)
  have e : ‖A-B‖ ≤ ‖F.back x‖*r := by
    unfold A B
    rw [← map_sub,sub_sub_sub_cancel_right]
    rw [dist_eq_norm] at l
    exact ((F.back x).le_opNorm _).trans (mul_le_mul_of_nonneg_left l.le (norm_nonneg _))
  have eq : slack B = r*lead a b := place_read p _ _ _ _
  have h := slack_lower B A
  rw [norm_sub_rev] at h
  change _ ≤ slack A ∧ slack A ≤ _
  constructor <;> linarith [slack_lower A B]

end
end Radar.LocalFrame
