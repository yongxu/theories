import OneSend
import CountFinal

/-! One actual list of return events for each pulse.
Successive events are linked by direct rays. Every prefix has
its earliest possible completion at the indicated event. -/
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

namespace Counting

def ReadyRed (v : ℝ) := ∀ t ∈ Ioc 0 v, ReturnAt p d [Red] t (arrival p d t)

theorem red_live : ∀ᶠ v in 𝓝[>] 0, ReadyRed p d v := by
  obtain ⟨z,l,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (red_soon p d)
  filter_upwards [Ioo_mem_nhdsGT l] with v i
  exact fun t j => h ⟨j.1,j.2.trans_lt i.2⟩

def Train {X : Type*} (R D : X → X → Prop) (Q P : Set X)
    (x : X) (v : ℕ → X) (n : ℕ) :=
  v 0 = x ∧ (∀ i < n, Via D P (v i) (v (i+1)) ∧ R (v i) (v (i+1)) ∧ ¬R (v (i+1)) (v i)) ∧
    ∀ i ≤ n, First R D Q (List.replicate i P) x (v i)

theorem Stops.covers {F : ℝ → ℝ} {i n : ℕ} (b : Stops F t w n) (l : i ≤ n) :
    F^[i] t ∈ Ioc 0 w := by
  induction i generalizing n t with
  | zero => exact b.start
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact ih b.2.2 (Nat.le_of_succ_le_succ l)

theorem Stops.after {F : ℝ → ℝ} {n : ℕ} (b : Stops F t w n) :
    w < F^[n+1] t := by
  induction n generalizing t with
  | zero => exact b.2.2
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih b.2.2

theorem train_of_steps (M : Set W) (f : ℕ → ℝ) (n : ℕ) (h : f 0 ∈ openRun s)
    (u : ∀ i < n, f i < f (i+1) ∧ ReturnAt p d [M] (f i) (f (i+1))) :
    Train send (Direct p d) Lab M ((Qth).path (f 0)) ((Qth).path ∘ f) n := by
  have all : ∀ i ≤ n, ReturnAt p d (List.replicate i M) (f 0) (f i) := by
    intro i l
    induction i with
    | zero => exact ⟨h,fun {_ _} v => v⟩
    | succ i ih =>
      have k := (ih (Nat.le_of_succ_le l)).next (u i l).2
      simpa only [← List.replicate_succ'] using k
  refine ⟨rfl,fun i l => ?_,fun i l => (all i l).first⟩
  obtain ⟨a,b⟩ := u i l
  obtain ⟨y,_,m,v⟩ := b.first.2.1
  change y = (Qth).path (f (i+1)) at v
  subst y
  have j := (all i l.le).1
  exact ⟨m,(linearly p d j b.1).mpr a.le,fun h => a.not_ge ((linearly p d b.1 j).mp h)⟩

theorem charged_train {n : ℕ} (i : t ∈ openRun s) (a : ReadyRed p d w)
    (h : Fine (arrival p d) s w) (b : Stops (arrival p d) t w n) :
    Train send (Direct p d) Lab Red ((Qth).path t)
      (fun j => (Qth).path ((arrival p d)^[j] t)) (n+1) := by
  apply train_of_steps p d Red (fun j => (arrival p d)^[j] t) _ i
  intro j l
  have k := b.covers (Nat.le_of_lt_succ l)
  rw [Function.iterate_succ_apply']
  exact ⟨(h.2 _ k).1,a _ k⟩

include hc

theorem neutral_train (n : ℕ) : ∀ᶠ t in 𝓝[>] 0,
    Train send (Direct p d) Lab Blue ((Qth).path t)
      (fun j => (Qth).path ((c^2)^j*t)) n := by
  have o : 1 < c^2 := one_lt_pow₀ hc (by decide)
  have b : ∀ᶠ t in 𝓝[>] 0, ∀ j ∈ Iio n,
      ReturnAt p d [Blue] ((c^2)^j*t) (c^2*((c^2)^j*t)) :=
    (eventually_all_finite (Set.finite_Iio n)).mpr fun j _ =>
      (Expansion.forward (pow_pos (one_pos.trans o) j)).eventually (blue_soon p d hc)
  filter_upwards [small_run d,b] with t i v
  have h : (c^2)^0*t = t := by simp
  have k := train_of_steps p d Blue (fun j => (c^2)^j*t) n (by simpa only [h]) (by
    intro j l
    dsimp only
    rw [pow_succ' (c^2) j,mul_assoc]
    exact ⟨lt_mul_of_one_lt_left (mul_pos (pow_pos (one_pos.trans o) _) i.2) o,v _ l⟩)
  simpa only [h,Function.comp_def] using k

end Counting
end
end Radar.Radiation.Signal
