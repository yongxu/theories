import Directions
import Lattice

/-! Allow all intermediate decodings with a given maximum length
per leg. On the four-generator example a fixed finite leg budget
already suffices to reach every station, though no such budget can
give all the optimal asymptotic times. -/
namespace Relay
noncomputable section
open Set Radar
variable {G W I O : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → Unit → Port S} (M : Medium L P)

namespace Medium
inductive Legs (M : Medium L P) (B : ℕ) : G → ℕ → Prop
  | start : Legs M B 0 0
  | forward {x y n k} : Legs M B x n → k ≤ B →
      Delivers L k (P 0 ()) (P y ()) → Legs M B (x+y) (n+k)

theorem finite_menu (finite : M.clock.LocallyFinite) (B : ℕ) :
    ∃ A : Finset (Service G Unit), ∀ x n, M.Legs B x n → M.Chain A x M.ref n := by
  classical
  let draw (p : G × ℕ) : Service G Unit := ⟨(),(),p.1,p.2⟩
  let E := ((finite B).toFinset ×ˢ Finset.range (B+1)).image draw
  refine ⟨E,fun x n r => ?_⟩
  induction r with
  | start => exact .start
  | @forward x y n k _ h t ih =>
    have b : M.clock.ticks y ≤ B := ((duration_le (M.reach y)).mpr t).trans h
    exact Chain.send (s := draw (y,k)) ih (Finset.mem_image.mpr ⟨(y,k),
      Finset.mem_product.mpr ⟨(finite B).mem_toFinset.mpr b,Finset.mem_range.mpr
        (Nat.lt_succ_of_le h)⟩,rfl⟩) t

theorem need_long_legs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (finite : M.clock.LocallyFinite) (a : G →+ V) (g : Radar.Metric V)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
    {u v : V} (uu : g.dot u u = 1) (vv : g.dot v v = 1) (uv : g.dot u v = 0) (B : ℕ) :
    ∃ z : G, z ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ n k : ℕ, 0 < n → M.Legs B (n • z) k →
      n*(M.clock.rate z+ε) < k := by
  obtain ⟨A,h⟩ := M.finite_menu finite B
  obtain ⟨z,ε,p,gap⟩ := M.slower (E := A) a g full size uu vv uv
  refine ⟨z,?_,ε,p,fun n k hn q => gap n k hn (h _ _ q)⟩
  rintro rfl
  have t := gap 1 0 one_pos (by rw [one_smul]; exact .start)
  simp [M.clock.idle_rate] at t
  linarith

variable {M} {B : ℕ}

theorem Legs.add {x y : G} {n k : ℕ} (p : M.Legs B x n) (q : M.Legs B y k) :
    M.Legs B (x+y) (n+k) := by
  induction q with
  | start => simpa
  | forward _ w t ih => rw [← add_assoc,← add_assoc]; exact .forward ih w t

theorem Legs.repeat_leg {x : G} {n : ℕ} (p : M.Legs B x n) (k : ℕ) :
    ∃ m, M.Legs B (k • x) m := by
  induction k with
  | zero => rw [zero_smul]; exact ⟨0,.start⟩
  | succ k ih =>
    obtain ⟨m,q⟩ := ih
    rw [succ_nsmul]
    exact ⟨_,q.add p⟩

theorem once {x : G} (h : M.clock.ticks x ≤ B) : M.Legs B x (M.clock.ticks x) := by
  simpa using (Legs.forward (M := M) .start h (fastest (M.reach x)))

open Lattice
variable {P4 : Sites → Unit → Port S} (H : Medium L P4)

theorem all_reached : ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ z : Sites, ∃ k, H.Legs B z k := by
  let e := fun i : Fin 4 => (Pi.single i 1 : Sites)
  let maxCost := fun i => max (H.clock.ticks (e i)) (H.clock.ticks (-e i))
  refine ⟨Finset.univ.sup maxCost,fun b h z => ?_⟩
  have part (i : Fin 4) : ∃ k, H.Legs b (z i • e i) k := by
    have le : maxCost i ≤ b := (Finset.le_sup (f := maxCost) (Finset.mem_univ i)).trans h
    obtain ⟨p,q⟩ := max_le_iff.mp le
    rcases Int.eq_nat_or_neg (z i) with ⟨n,hn|hn⟩
    · rw [hn,natCast_zsmul]
      exact (once p).repeat_leg n
    · rw [hn,neg_smul,natCast_zsmul,← smul_neg]
      exact (once q).repeat_leg n
  have sum (s : Finset (Fin 4)) : ∃ k, H.Legs b (∑ i ∈ s, z i • e i) k := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨0,.start⟩
    | @insert i s fresh ih =>
      obtain ⟨n,p⟩ := part i
      obtain ⟨k,q⟩ := ih
      rw [Finset.sum_insert fresh]
      exact ⟨_,p.add q⟩
  have eq : (∑ i, z i • e i) = z := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply]
  rw [← eq]
  exact sum _

end Medium
end
end Relay
