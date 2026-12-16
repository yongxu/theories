import MarkedOrder
import WordLimit

/-! Every fixed word of reflections can be completed
using immediate direct rays for all sufficiently early launches.
The time of this first completion agrees with the scalar recursion. -/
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

def plans {X : Type*} (P B : Set X) (w : List Bool) :=
  w.map (fun k => if k then B else P)

def startsAhead {X : Type*} (R : X → X → Prop) (Q P B : Set X) (w v : List Bool) :=
  ∃ z ∈ Q, ∀ x ∈ Q, R x z → Earlier R Q (plans P B w) x (plans P B v) x

theorem observed_iff {L U : List (Set W)}
    (a : ReturnAt p d L t r) (b : ReturnAt p d U t w) :
    Earlier send Lab L ((Qth).path t) U ((Qth).path t) ↔ r < w := by
  refine ⟨?_,a.beats b⟩
  rintro ⟨y,j,h,k⟩
  by_contra! n
  have m := (linearly p d b.1 a.1).mpr n
  exact k (deadline (R := send) (fun {_ _ _} x y => x.join y) b.first.2.2.1
    (m.join (a.first.2.2.2 _ j h)))

theorem every_early {F : W → Prop} :
    (∃ z ∈ Lab, ∀ x ∈ Lab, send x z → F x) ↔
      ∀ᶠ t in 𝓝[>] 0, F ((Qth).path t) := by
  constructor
  · rintro ⟨_,⟨z,i,rfl⟩,h⟩
    filter_upwards [small_run d,Ioo_mem_nhdsGT (show 0 < z from i.2)] with t j k
    exact h _ (laboratory p d j) ((linearly p d j i).mpr k.2.le)
  intro h
  have m : OftenFirst send Lab (fun x _ => F x) := by
    apply early p d
    filter_upwards [small_run d,h] with t i j
    exact ⟨_,laboratory p d i,j⟩
  obtain ⟨z,i,k⟩ := m
  refine ⟨z,i,fun x j b => ?_⟩
  obtain ⟨_,_,f⟩ := k x j b
  exact f

include hc

theorem each_word (w : List Bool) : ∀ᶠ t in 𝓝[>] 0,
    ReturnAt p d (plans Red Blue w) t (arrivalOf (arrival p d) (c^2) w t) := by
  induction w with
  | nil =>
    filter_upwards [small_run d] with t j
    exact ⟨j,fun {_ _} h => h⟩
  | cons m w ih =>
    cases m with
    | false =>
      filter_upwards [red_soon p d,(red_small p d).eventually ih] with t a b
      exact a.next b
    | true =>
      have u := Expansion.forward (pow_pos (one_pos.trans hc) 2)
      filter_upwards [blue_soon p d hc,u.eventually ih] with t a b
      exact a.next b

theorem same_start (w v : List Bool) :
    startsAhead send Lab Red Blue w v ↔
      ∀ᶠ t in 𝓝[>] 0,
        arrivalOf (arrival p d) (c^2) w t < arrivalOf (arrival p d) (c^2) v t := by
  unfold startsAhead
  rw [every_early p d]
  apply eventually_congr
  filter_upwards [each_word p d hc w,each_word p d hc v] with t i j
  exact observed_iff p d i j

end
end Radar.Radiation.Signal
