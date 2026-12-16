import OpticalRoutes

/-! Keep the launch and the first send fixed. An interval
of later sends works. The opposite order cannot be witnessed
by any second send from the same marked observer. -/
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

def Signs (t w : ℝ) :=
  0 < s*(c^2*w-arrival p d (c^2*t)) ∧
  0 < s*(arrival p d (c^2*arrival p d t)-c^2*arrival p d w)

def Results (t w : ℝ) :=
  (s = 1 → Tilted send Lab Red Blue ((Qth).path t) ((Qth).path w)) ∧
    (s = -1 → Reversed send Lab Red Blue ((Qth).path t) ((Qth).path w))

theorem directions (k : FourPaths p d (c := c) t w) (i : Signs p d (c := c) t w) :
    Results p d (c := c) t w := by
  obtain ⟨f,g,h,l⟩ := k
  obtain ⟨a,b⟩ := i
  constructor
  · intro e
    subst s
    exact ⟨f.beats g (by linarith),h.beats l (by linarith)⟩
  intro e
  subst s
  exact ⟨g.beats f (by linarith),l.beats h (by linarith)⟩

theorem monotone_red (i : t ∈ openRun s) (j : w ∈ openRun s) (l : t ≤ w)
    (x : ReturnAt p d [Red] t (arrival p d t))
    (y : ReturnAt p d [Red] w (arrival p d w)) :
    arrival p d t ≤ arrival p d w := by
  apply (linearly p d x.1 y.1).mp
  exact x.first.2.2.2 _ y.first.1 (source (R := send) (fun {_ _ _} a b => a.join b)
    ((linearly p d i j).mpr l) y.first.2.2.1)

include hc

theorem band : ∀ᶠ t in 𝓝[>] 0,
    ∃ l h : ℝ, t < l ∧ l < h ∧ ∀ w ∈ Icc l h,
      w ∈ openRun s ∧ FourPaths p d (c := c) t w ∧ Results p d (c := c) t w := by
  have k : 1 < c^2 := one_lt_pow₀ hc (by decide)
  have q := one_pos.trans k
  obtain ⟨u,v,j,i,m⟩ := Expansion.room d k
  let f := Expansion.step (arrival p d) (c^2)
  have h := Expansion.step_limit (quartic_limit p d) v q
  have z := red_soon p d
  have l := blue_soon p d hc
  have a := (small_run d).and (z.and (l.and ((red_small p d).eventually l)))
  obtain ⟨w,o,b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp a
  have r : ∀ᶠ t in 𝓝[>] 0, f v t < w :=
    (h.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds o)
  filter_upwards [all_four p d hc i,all_four p d hc m,r] with t d₁ d₂ a'
  obtain ⟨t₀,_,j₁,y,g₁,h₁⟩ := d₁
  obtain ⟨_,_,_,_,g₂,h₂⟩ := d₂
  have e : f u t < f v t := by
    unfold f Expansion.step
    exact add_lt_add_right (mul_lt_mul_of_pos_right j (pow_pos (show 0 < t from t₀.2) 4)) _
  have n := (show 0 < t from t₀.2).trans j₁
  obtain ⟨l₁,l₂,_,_⟩ := b ⟨n,e.trans a'⟩
  obtain ⟨v₁,v₂,_,_⟩ := b ⟨n.trans e,a'⟩
  refine ⟨f u t,f v t,j₁,e,?_⟩
  rintro r ⟨c₁,c₂⟩
  obtain ⟨r₁,r₂,r₃,r₄⟩ := b ⟨n.trans_le c₁,c₂.trans_lt a'⟩
  have k₁ : FourPaths p d (c := c) t r := ⟨y.1,r₃,r₂.next r₄,y.2.2.2⟩
  refine ⟨r₁,k₁,directions p d k₁ ?_⟩
  have z₁ := mul_le_mul_of_nonneg_left c₁ q.le
  have z₂ := mul_le_mul_of_nonneg_left c₂ q.le
  have z₃ := mul_le_mul_of_nonneg_left (monotone_red p d l₁ r₁ c₁ l₂ r₂) q.le
  have z₄ := mul_le_mul_of_nonneg_left (monotone_red p d r₁ v₁ c₂ r₂ v₂) q.le
  unfold Signs
  unfold f at z₁ z₂ z₃ z₄
  rcases sq_eq_one_iff.mp d with h|h <;>
    subst s <;> constructor <;> linarith

end
end Radar.Radiation.Signal
