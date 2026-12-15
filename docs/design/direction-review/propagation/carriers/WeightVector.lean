import LabelDual
import AdditiveEffects

/-! Any admissible count has a unique representing label.
Only additivity on positive inputs and the probability bounds
were used to get the linear extension. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

def dualLabel (e a b : V) (F : W →ₗ[ℝ] ℝ) : W :=
  (2*F (1,0),(2*F (0,e)) • e + (2*F (0,a)) • a + (2*F (0,b)) • b)

theorem represented {e a b : V} (h : g.Basis3 e a b) (F : W →ₗ[ℝ] ℝ) :
    joint g (dualLabel e a b F) = ⇑F := by
  funext z
  have w : z = z.1 • ((1,0) : W) + g.dot e z.2 • (0,e) +
      g.dot a z.2 • (0,a) + g.dot b z.2 • (0,b) := by
    apply Prod.ext
    · simp
    simpa using h.covers z.2
  conv_rhs => rw [w]
  simp only [joint,dualLabel,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem compare_labels {z : W} (h : ∀ w : W, Future w → joint g x w = joint g y w) :
    joint g x z = joint g y z := by
  have e := h _ (Counts.padded z).2
  rw [joint_add,joint_add,h _ (Counts.padded z).1] at e
  exact add_right_cancel e

theorem same_label (h : ∀ w : W, Future w → joint g x w = joint g y w) : x = y := by
  have m (z : W) : joint g (x-y) z = 0 := by rw [joint_sub,compare_labels (z := z) h,sub_self]
  have u : (x-y).1 = 0 := by simpa [joint] using m (1,0)
  have a := m (0,(x-y).2)
  have v : (x-y).2 = 0 := by
    change ( (x-y).1 * 0 + g.dot (x-y).2 (x-y).2)/2 = 0 at a
    rw [g.square] at a
    exact norm_eq_zero.mp (by nlinarith)
  exact sub_eq_zero.mp (Prod.ext u v)

def Gives (g : Metric V) (f : W → ℝ) (x : W) :=
  Future x ∧ Future (topLabel V - x) ∧ ∀ y, Future y → f y = joint g x y

theorem Counts.dual (c : Counts f) (b : g.Three) : ∃! x, Gives g f x := by
  obtain ⟨F,h⟩ := c.linear
  obtain ⟨e,a,v,i⟩ := b
  let r := dualLabel e a v F
  have j (y : W) (p : Future y) : f y = joint g r y := by
    rw [← h y p,represented i]
  have t : Counts (joint g r) := by
    refine ⟨fun y p => ?_,fun y z _ _ => joint_add g r y z⟩
    rw [← j y p]
    exact c.bounds y p
  obtain ⟨p,q⟩ := (joint_counts g r).mp t
  exact ⟨r,⟨p,q,j⟩,fun s l => same_label (fun y e => (l.2.2 y e).symm.trans (j y e))⟩

end
end Radar.Carrier
