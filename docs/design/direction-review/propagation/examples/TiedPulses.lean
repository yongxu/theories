import ReadEvents

/-! Only the last red arrival included in a block
can coincide with the blue endpoint. This also excludes a
spurious simultaneous receipt in a block with no reds. -/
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

def Seen (R D : X → X → Prop) (Q P B : Set X) (x y : X) (n : ℕ)
    (k : ℕ → ℕ) (tie : ℕ → Bool) :=
  0 < n ∧ ∃ m u v, Train R D Q P x u m ∧ Train R D Q B x v n ∧
    v n = y ∧ Covered R Q P x u v m n ∧ Logged R u v m n k ∧
    ∀ j < n, tie j ↔ R (v (j+1)) (u (cumulative k (j+1)))

theorem ordered_strict (a : Train R D Q P x u n) {i : ℕ} (l : i < j) (o : j ≤ n) :
    ¬R (u j) (u i) := by
  intro h
  have v := a.ordered (R := R) chain (show i+1 ≤ j from l) o
  exact (a.2.1 i (l.trans_le o)).2.2 (chain v h)

theorem tied_once (a : Train R D Q P x u m) (g : Logged R u v m n k)
    (h : j < n) {i : ℕ} (o : i ≤ m)
    (p : R (u i) (v (j+1))) (q : R (v (j+1)) (u i)) :
    i = cumulative k (j+1) := by
  obtain ⟨l,d,t⟩ := g _ ⟨Nat.succ_pos _,h⟩
  rcases lt_trichotomy i (cumulative k (j+1)) with r|r|r
  · exact False.elim (ordered_strict (R := R) chain a r l (chain d q))
  · exact r
  have u' := a.ordered (R := R) chain r o
  exact False.elim (t (r.trans_le o) (chain u' p))

theorem Seen.nonempty (h : Seen R D Q P B x y n k tie) :
    ∀ j < n, tie j → 0 < k j := by
  obtain ⟨_,_,u,v,a,b,_,_,g,e⟩ := h
  intro j l t
  have p : R (u (cumulative k j)) (v j) := by
    cases j with
    | zero =>
      rw [cumulative,a.1,← b.1]
      exact b.ordered (R := R) chain le_rfl (Nat.zero_le _)
    | succ i => exact (g _ ⟨Nat.succ_pos _,l.le⟩).2.1
  have q := (e _ l).mp t
  by_contra! i
  rw [cumulative,Nat.eq_zero_of_le_zero i,Nat.add_zero] at q
  exact (b.2.1 _ l).2.2 (chain q p)

theorem Seen.book (h : Seen R D Q P B x y n k tie) {i : ℕ} (l : i ≤ n) :
    Captured R Q P B x i (listen recorder k tie i).totals := by
  have e := h.nonempty (R := R) chain
  rw [as_counted (n := i) (fun _ z => e _ (z.trans_le l))]
  obtain ⟨_,_,_,_,a,b,_,w,g,_⟩ := h
  exact totals_agree (in_hand (R := R) chain a b w) g l

theorem Seen.untied (h : Trace R D Q P B x y n k) :
    Seen R D Q P B x y n k (fun _ => false) := by
  obtain ⟨i,_,_,a,b,v,g⟩ := h
  have e := g _ ⟨i,le_rfl⟩
  obtain ⟨z,t⟩ := truncate (R := R) chain a b e.1.1 e.2.2
  refine ⟨i,_,_,_,z,b,v,t,fun j l => ?_,fun j l => ?_⟩
  · exact ⟨rising k l.2,(g _ l).1.1,fun _ => (g _ l).2.2⟩
  exact iff_of_false Bool.false_ne_true (g (j+1) ⟨Nat.succ_pos _,l⟩).1.2

end Memory
end
end Radar.Radiation.Signal
