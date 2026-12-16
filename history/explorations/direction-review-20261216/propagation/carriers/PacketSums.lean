import CountingLaw

/-! The recorded deadline and separation are integers and station
labels. Addition is assumed only on pairs of possible transmissions.
There is no postulate of linearity at inaccessible labels. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

def Joins (D : Travel G) (f : ℕ → G → H) :=
  ∀ (k : ℕ) (x : G) (l : ℕ) (y : G), D.ticks x ≤ k → D.ticks y ≤ l →
    f (k+l) (x+y) = f k x + f l y

namespace Joins
variable {f b : ℕ → G → H}

theorem diff (h : D.Joins f) (u : D.Joins b) : D.Joins (fun k x => f k x - b k x) := by
  intro k x l y p q
  dsimp only
  rw [h k x l y p q,u k x l y p q]
  abel

theorem wait (h : D.Joins f) (n : ℕ) : f n 0 = n • f 1 0 := by
  have b := h 0 0 0 0 D.idle.le D.idle.le
  simp only [add_zero] at b
  induction n with
  | zero => rw [zero_smul];exact add_left_cancel (b.symm.trans (add_zero _).symm)
  | succ n ih =>
    simpa only [add_zero,ih,succ_nsmul] using
      (h n 0 1 0 (by simp [D.idle]) (by simp [D.idle]))

theorem fixed (h : D.Joins f) (p : D.ticks x ≤ k) :
    f k x - k • f 1 0 = f (D.ticks x) x - D.ticks x • f 1 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [add_smul,← h.wait l,show f (D.ticks x+l) x = f (D.ticks x) x + f l 0 by
    simpa only [add_zero] using h _ x l 0 le_rfl (by simp [D.idle])]
  abel

def offset (h : D.Joins f) : G →+ H where
  toFun x := f (D.ticks x) x - D.ticks x • f 1 0
  map_zero' := by rw [h.wait,sub_self]
  map_add' x y := by
    rw [← h.fixed (D.join x y),h _ _ _ _ le_rfl le_rfl,add_smul]
    abel

theorem formula (h : D.Joins f) (p : D.ticks x ≤ k) :
    f k x = k • f 1 0 + h.offset x := by
  change _ = _ + (f (D.ticks x) x - D.ticks x • f 1 0)
  rw [← h.fixed p]
  abel

end Joins

end
end Relay.Travel
