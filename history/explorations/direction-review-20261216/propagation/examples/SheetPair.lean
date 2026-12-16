import SheetSignal
import PauseReadings

/-! A self-gravitating signal with exactly the same two proper
clocks and amplitude counters in four and five dimensions. The full
transverse rate condition differs. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

open Maxwell.Cone Relay.Lattice

variable {j : ℝ}

structure Run (j : ℝ) : Prop where
  law : S.Solution (engine j) (S.strength flashes) j 0
  sends : ∀ s ∈ Icc (0:ℝ) 1, S.fromInner (engine j) s s ∧
    ∀ t, t < s → ¬ S.fromInner (engine j) s t
  inside : S.observes j (fun _ => 1) (nearRate j) nearCount
  outside : S.observes j cruise (farRate j) farCount
  lit : ∀ s r, 0 < r → ∀ v : W, g.tensor v v = 1 → 0 < v.1 →
    (0 < Optics.energy g (fun _ => S.k) (S.arm (S.strength flashes)) (S.pointAt s r) v ↔
      LitTime s)
  curved : ∀ s r, 0 < r → LitTime s → 0 < S.ric (engine j) (S.pointAt s r) S.l S.l
  tests : ∀ s ∈ Icc (0:ℝ) 1, S.roundChannel (engine j) (S.strength flashes) s ↔
    Module.finrank ℝ (W) = 4

theorem trip {e A B : V} (t : g.Triad e A B) (pos : 0 < j) :
    (two t).Run j := by
  have n := two_active t
  have a := two_future t
  have l := (two t).coupled n pos
  obtain ⟨v,w⟩ := (two t).stations n a pos
  refine ⟨l,fun s i => (two t).first _ rfl a i,v,w,
    fun s r i _ h f => (two t).measures_light rfl i h f,
    fun _ _ i h => (two t).radiation n pos i h,?_⟩
  intro s i
  exact (l.channel s zero_lt_one (show 1 ≤ cruise s from by unfold cruise; linarith [i.1])).trans
    ((two t).all_four n)

omit [FiniteDimensional ℝ V] in
theorem contrast_during_pause {s u : ℝ} (p : s ∈ Gap) (q : u ∈ Gap)
    {a c : ℝ} (b d : ℝ) (r : 0 < a) (t : 0 < c) :
    0 < readGap (units a b nearCount) (units c d farCount) s u :=
  across_gap smooth_flashes.continuous flashes_on p q b d r t

omit [FiniteDimensional ℝ V] in
theorem same_dials (pos : 0 < j) :
    (∃ S : Sheet (euclidean 3), S.Run j ∧ S.Full) ∧
    (∃ T : Sheet (euclidean 4), T.Run j ∧ ¬ T.Full) := by
  have h : (euclidean 3).Three := Metric.of_rank (by simp [E])
  have p := h.spacetime
  obtain ⟨_,_,_,s⟩ := h
  obtain ⟨_,_,_,t,_⟩ := attained
  exact ⟨⟨_,trip s.toTriad pos,((two s.toTriad).all_four (two_active _)).mpr p⟩,
    ⟨_,trip t pos,by rw [(two t).all_four (two_active _)]; simp [E]⟩⟩

end Sheet
end
end Radar.Optics
