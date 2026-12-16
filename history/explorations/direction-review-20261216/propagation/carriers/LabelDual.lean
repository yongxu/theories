import DarkShift

/-! A weight is future-directed precisely when every
admissible input gives it a nonnegative pairing. This is duality
of the single cone. No duality of a composite is required. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

def joint (g : Metric V) (x y : W) := (x.1*y.1 + g.dot x.2 y.2)/2

theorem joint_add (g : Metric V) (x y z : W) :
    joint g x (y+z) = joint g x y + joint g x z := by
  simp only [joint,Prod.fst_add,Prod.snd_add,map_add]
  ring

theorem joint_sub (g : Metric V) (x y z : W) :
    joint g (x-y) z = joint g x z - joint g y z := by
  simp only [joint,Prod.fst_sub,Prod.snd_sub,map_sub,LinearMap.sub_apply]
  ring

theorem joint_positive (g : Metric V) :
    Future x ↔ ∀ y, Future y → 0 ≤ joint g x y := by
  constructor
  · intro p y q
    letI := g.spaceProduct
    have z : |g.dot x.2 y.2| ≤ ‖x.2‖ * ‖y.2‖ := abs_real_inner_le_norm x.2 y.2
    have b := z.trans (mul_le_mul p q (norm_nonneg _) ((norm_nonneg x.2).trans p))
    unfold joint
    linarith [(abs_le.mp b).1]
  intro p
  by_cases h : x.2 = 0
  · have b := p (1,0) (by simp [Future])
    simp [Future,h]
    simp [joint] at b
    linarith
  let u := Metric.unit x.2
  have b : g.dot u u = 1 := g.dot_unit h
  have n : ‖u‖ = 1 := by rw [g.square] at b;nlinarith [norm_nonneg u]
  have e : g.dot x.2 u = ‖x.2‖ := by
    conv_lhs => rw [← Metric.recover x.2]
    change g.dot (‖x.2‖ • u) u = _
    rw [map_smul,LinearMap.smul_apply,b,smul_eq_mul,mul_one]
  have z := p (1,-u) (by simp [Future,n])
  rw [Future]
  simp only [joint,map_neg,e] at z
  linarith

def topLabel (V : Type*) [Zero V] : ℝ × V := (2,0)

theorem joint_top (g : Metric V) (x : W) : joint g (topLabel V) x = x.1 := by
  simp only [joint,topLabel,map_zero,LinearMap.zero_apply]
  ring

theorem joint_counts (g : Metric V) (x : W) :
    Counts (joint g x) ↔ Future x ∧ Future (topLabel V-x) := by
  rw [joint_positive g,joint_positive g]
  have h (z : W) : joint g (topLabel V-x) z = z.1 - joint g x z := by
    rw [joint_sub,joint_top]
  exact ⟨fun c => ⟨fun _ i => (c.bounds _ i).1,fun z i => by
      rw [h];exact sub_nonneg.mpr (c.bounds z i).2⟩,
    fun ⟨u,v⟩ => ⟨fun z i => ⟨u z i,sub_nonneg.mp ((h z) ▸ v z i)⟩,
      fun y z _ _ => joint_add g x y z⟩⟩

end
end Radar.Carrier
