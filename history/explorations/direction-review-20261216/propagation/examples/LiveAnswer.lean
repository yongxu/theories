import LiveChoice

/-! The rule selects its block at 2j, waits until 3j,
then keeps returning the same sign. This works also for lists
with simultaneous receptions included at their right endpoints. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Memory
open Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
  {x y : X} {s : ℝ} {N n j p q r : ℕ} {k : ℕ → ℕ}

variable {l : List ℕ} (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem Captured.waiting (h : Captured R Q P B x n l) (b : Finish R Q P B x j p q r)
    (m : n < 2*j) : selected l = none := by
  rw [selected,List.find?_eq_none]
  intro i _ k
  have z := h.accepted (R := R) chain k
  rw [enoughData,decide_eq_true_eq] at k
  exact b.2.1 i (by have := h.1;omega) z

theorem Captured.verdict (h : Captured R Q P B x n l)
    (b : Finish R Q P B x j p q r) :
    answer l = if 3*j ≤ n then some (decide (p*r < q^2)) else none := by
  have v := h.1
  by_cases z : 2*j ≤ n
  · have a := h.picked (R := R) chain b z
    by_cases k : 3*j ≤ n
    · obtain ⟨i,m⟩ := h.ends (R := R) chain b z
      have f := h.2 (3*j) ⟨by have := b.1.1;omega,k⟩
      have t := f.only (R := R) chain b.2.2.2.2
      simp [answer,a,v,k,i,m,t]
    simp [answer,a,v,k]
  have a := h.waiting (R := R) chain b (lt_of_not_ge z)
  have t : ¬3*j ≤ n := by omega
  simp [answer,a,t]

theorem program (h : Trace R D Q P B x y n k)
    (b : Finish R Q P B x j p q r) :
    recorder.result (readThrough recorder k n) =
      if 3*j ≤ n then some (decide (p*r < q^2)) else none :=
  (captured (R := R) chain h).verdict (R := R) chain b

end Memory
end
end Radar.Radiation.Signal
