import CountProgram
import BlockTrace

/-! At an intermediate blue reception the output
can be computed from the finite list of past totals alone. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Memory
open Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
  {x y : X} {s : ℝ} {N n j p q r : ℕ} {k : ℕ → ℕ}

def Captured (R : X → X → Prop) (Q P B : Set X) (x : X) (n : ℕ) (l : List ℕ) :=
  l.length = n+1 ∧ ∀ i ∈ Icc 1 n, CountAt R Q P B x i (totalAt l i)

variable {l : List ℕ} (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem captured (h : Trace R D Q P B x y n k) :
    Captured R Q P B x n (readThrough recorder k n).totals := by
  obtain ⟨_,v,t⟩ := stored k n
  refine ⟨v,fun i l => ?_⟩
  rw [totalAt,t _ l.2]
  exact h.counts chain l

theorem Captured.ends (h : Captured R Q P B x n l) (b : Finish R Q P B x j p q r)
    (m : 2*j ≤ n) : totalAt l j = p ∧ totalAt l (2*j) = p+q := by
  have u := b.1.1
  have o := h.2 j ⟨u,by omega⟩
  have v := h.2 (2*j) ⟨by omega,m⟩
  exact ⟨o.only (R := R) chain b.2.2.1,v.only (R := R) chain b.2.2.2.1⟩

theorem record_order {i : ℕ} (a : CountAt R Q P B x i p)
    (b : CountAt R Q P B x j q) (k : i ≤ j) : p ≤ q := by
  obtain ⟨_,u,g,_⟩ := a
  obtain ⟨_,v,_,l⟩ := b
  have o := before_more (R := R) chain u v (rep_le B k)
  by_contra! h
  exact l (deadline (R := R) chain (forget (R := R) chain (rep_le P h) g) o)

theorem Captured.accepted (h : Captured R Q P B x n l) {i : ℕ} (b : enoughData l i) :
    Accept R Q P B x i := by
  rw [enoughData,decide_eq_true_eq] at b
  obtain ⟨a,z,k⟩ := b
  have m := h.1
  have g := h.2 i ⟨a,by omega⟩
  have y := h.2 (2*i) ⟨by omega,by omega⟩
  have t := record_order (R := R) chain g y (by omega)
  refine ⟨a,_,totalAt l (2*i)-totalAt l i,g,?_,k⟩
  rwa [Nat.add_sub_of_le t]

theorem Captured.picked (h : Captured R Q P B x n l) (b : Finish R Q P B x j p q r)
    (m : 2*j ≤ n) : selected l = some j := by
  have u := b.1.1
  have v := h.1
  obtain ⟨c,d⟩ := h.ends (R := R) chain b m
  rw [selected,List.find?_eq_some_iff_getElem]
  refine ⟨?_,j,by rw [List.length_range];omega,List.getElem_range _,fun i l' => ?_⟩
  · rw [enoughData,decide_eq_true_eq,c,d,Nat.add_sub_cancel_left]
    exact ⟨u,by omega,b.margin (R := R) chain⟩
  rw [List.getElem_range,Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun a => b.2.1 i l' (h.accepted (R := R) chain a))

end Memory
end
end Radar.Radiation.Signal
