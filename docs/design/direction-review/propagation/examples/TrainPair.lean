import TrainReadout

/-! Both trains start at the same event. Read a
single finite prefix of each, including every return up to
the final neutral arrival and no later data in the tally. -/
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

def Pair {X : Type*} (R D : X → X → Prop) (Q P B : Set X) (x : X) (n m : ℕ) :=
  ∃ u v, Train R D Q P x u (m+1) ∧ Train R D Q B x v n ∧
    R (u m) (v n) ∧ ¬R (u (m+1)) (v n) ∧
    ∀ i ≤ n, ∀ k, CountAt R Q P B x i k ↔ Tally R u v m i k

theorem Pair.last {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
    {x : X} {n m : ℕ} (h : Pair R D Q P B x n m) : CountAt R Q P B x n m := by
  obtain ⟨u,v,_,_,k,_,g⟩ := h
  exact (g n le_rfl m).mpr ⟨le_rfl,k,fun o => False.elim (lt_irrefl _ o)⟩

include hc

theorem paired_history (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∃ m,
      let y := (c^2)^n*t
      let z := (arrival p d)^[m+1] t
      let u := fun i => (Qth).path ((arrival p d)^[i] t)
      let v := fun i => (Qth).path ((c^2)^i*t)
      Stops (arrival p d) t y m ∧
      Train send (Direct p d) Lab Red ((Qth).path t) u (m+1) ∧
      Train send (Direct p d) Lab Blue ((Qth).path t) v n ∧
      send (u m) (v n) ∧ ¬send (u (m+1)) (v n) ∧
      y ∈ openRun s ∧ z ∈ openRun s ∧ z < 2*y := by
  have i := one_lt_pow₀ hc (by decide : 2 ≠ 0)
  have l : 1 ≤ (c^2)^n := one_le_pow₀ i.le
  have h := Expansion.forward (pow_pos (one_pos.trans i) n)
  filter_upwards [neutral_train p d hc n,small_run d,h.eventually (fine (Menu.short
    (quartic_limit p d))),h.eventually (red_live p d),h.eventually (small_run d)]
      with t b a e v w
  obtain ⟨m,turns⟩ := stop d e ⟨a.2,le_mul_of_one_le_left a.2.le l⟩
  have g := charged_train p d a v e turns
  have k := (turns.covers (le_refl m)).2
  have r : ((arrival p d)^[m] t) ∈ openRun s := by
    cases m with
    | zero => exact a
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact (v _ (turns.covers (Nat.le_succ _))).1
  have u : (arrival p d)^[m+1] t ∈ openRun s := by
    rw [Function.iterate_succ_apply']
    exact (v _ (turns.covers (le_refl m))).1
  have f := (linearly p d r w).mpr k
  have o := fun q => turns.after.not_ge ((linearly p d u w).mp q)
  refine ⟨m,turns,g,b,f,o,w,u,?_⟩
  rw [Function.iterate_succ_apply']
  exact ((e.2 _ (turns.covers (le_refl m))).2.1).trans_le
    (mul_le_mul_of_nonneg_left k zero_le_two)

theorem one_pair (n : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∃ m,
      Stops (arrival p d) t ((c^2)^n*t) m ∧ Pair send (Direct p d) Lab Red Blue ((Qth).path t) n m := by
  filter_upwards [paired_history p d hc n] with t i
  obtain ⟨m,r,g,b,f,o,_⟩ := i
  exact ⟨m,r,_,_,g,b,f,o,fun _ a _ => g.tally (R := send) (fun {_ _ _} h k => h.join k) b o a⟩

end Counting
end
end Radar.Radiation.Signal
