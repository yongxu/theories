import TiedPulses
import EveryReceipt

/-! From trains to the symbols passed to a machine.
The input history can stop at its last recorded arrival.
No subsequent pulse is required to exist. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Memory
open Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
  {x y : X} {s : ℝ} {N n j p q r : ℕ} {k : ℕ → ℕ}

variable {tie : ℕ → Bool} {u v : ℕ → X} {m : ℕ}
variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem heard (l : 0 < n) (a : Train R D Q P x u m) (b : Train R D Q B x v n)
    (w : Covered R Q P x u v m n) :
    ∃ k tie, Seen R D Q P B x (v n) n k tie := by
  classical
  obtain ⟨k,g⟩ := totals_exist (R := R) chain a b (in_hand (R := R) chain a b w)
  refine ⟨k,fun j => decide (R (v (j+1)) (u (cumulative k (j+1)))),
    l,m,u,v,a,b,rfl,w,g,fun _ _ => ?_⟩
  exact decide_eq_true_iff

omit chain in
theorem Seen.last (h : Seen R D Q P B x y n k tie) :
    EarliestAt R Q (List.replicate n B) x y := by
  obtain ⟨_,_,_,_,_,b,rfl,_⟩ := h
  exact first_seen (b.2.2 _ le_rfl)

theorem Seen.checkpoint (h : Seen R D Q P B x y n k tie)
    (f : Finish R Q P B x j p q r) (g : Good s p q r) {i : ℕ} (a : i ≤ n) :
    let l := listen recorder k tie i
    selected l.totals = (if 2*j ≤ i then some j else none) ∧
      recorder.result l = (if 3*j ≤ i then some (decide (s = 1)) else none) := by
  have o := h.book (R := R) chain a
  constructor
  · split_ifs with u
    · exact o.picked (R := R) chain f u
    exact o.waiting (R := R) chain f (lt_of_not_ge u)
  change answer (listen recorder k tie i).totals = _
  rw [o.verdict (R := R) chain f]
  simp only [g.1]

theorem Seen.prefix (h : Seen R D Q P B x y n k tie)
    (f : Finish R Q P B x j p q r) (g : Good s p q r)
    (w : List Reception) (l : w <+: events k tie n) :
    recorder.result (w.foldl (react recorder) recorder.init) =
      if 3*j ≤ blues w then some (decide (s = 1)) else none := by
  obtain ⟨i,a,m,rfl⟩ := receipt l
  rw [List.foldl_append,reds,before_blue,add_red,at_blue]
  exact (h.checkpoint (R := R) chain f g a).2

end Memory
end
end Radar.Radiation.Signal
