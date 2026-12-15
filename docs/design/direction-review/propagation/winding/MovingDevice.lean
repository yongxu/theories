import CylinderLines

/-! An accelerating pointlike clock in the open flat chart.
Reciprocal null velocities are precisely unit normalization. -/
namespace Radar.Gradiometer.Motion
noncomputable section
open Real Set Filter Topology
open Cylinder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}

structure Change where
  read : ℝ → ℝ
  speed : ℝ → ℝ
  zero : read 0 = 0
  rate : ∀ s, HasDerivAt read (speed s) s
  pos : ∀ s, 0 < speed s
  unit : ∀ s, speed s * speed (-s) = 1

namespace Change

variable (H : Change)

theorem increasing : StrictMono H.read := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(H.rate s).deriv]
  exact H.pos s

def flip : Change where
  read s := -H.read (-s)
  speed s := H.speed (-s)
  zero := by simp [H.zero]
  rate s := by simpa using ((H.rate (-s)).comp s (hasDerivAt_id' s).neg).neg
  pos s := H.pos (-s)
  unit s := H.unit (-s)

def ride (b : ℝ) : Clock (space V).flat.frame p where
  duration := univ
  interval := convex_univ
  pos s := point e (H.read s - b) (b - H.read (-s))
  vel s := point e (H.speed s) (H.speed (-s))
  inside _ _ := mem_univ _
  future s _ := (causal p _ _).mpr ⟨(H.pos _).le,(H.pos _).le⟩
  normalized s _ := (square p _ _).trans (H.unit s)
  time s _ := by
    rw [(space V).flat.vec (mem_univ _)]
    change HasDerivAt _ ((1:ℝ) • point e (H.speed s) (H.speed (-s))) s
    rw [one_smul]
    have a := (H.rate s).sub_const b
    have m : HasDerivAt (fun t => b - H.read (-t)) (H.speed (-s)) s := by
      simpa [flip,sub_eq_add_neg] using (H.flip.rate s).const_add b
    exact ((a.add m).div_const 2).prodMk (((m.sub a).div_const 2).smul_const e)

end Change

variable {p} {C : Clock (space V).flat.frame p} {s u w z : ℝ}

theorem null_hit (cut : C.pos t = point e u w) (i : t ∈ C.duration)
    (same : (s = u ∧ z ≤ w) ∨ (s ≤ u ∧ z = w)) :
    First (point e s z) C t := by
  let x := point e s z
  have f : Future (C.pos t-x) := by
    unfold x
    rw [cut,sub,causal p]
    rcases same with h|h <;> constructor <;> linarith
  have n : g.tensor (C.pos t-x) (C.pos t-x) = 0 := by
    unfold x
    rw [cut,sub,square p]
    rcases same with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp
  obtain ⟨v,a,b⟩ := support (p := p) f n
  rw [map_sub,sub_eq_zero] at b
  refine ⟨i,segment_signal (A := (space V).flat) convex_univ (mem_univ _) (mem_univ _) f g,?_⟩
  intro r j before path
  have k := clock_strict C a j i before
  have m : reading g v x ≤ reading g v (C.pos r) :=
    increases p a (A := (space V).flat) path
  rw [← b] at m
  exact k.not_ge m

end
end Radar.Gradiometer.Motion
