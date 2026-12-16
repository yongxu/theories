import Transport

namespace Release
open Matrix
noncomputable section
variable {I V : Type*}

/-- Reachability when one particular row is removed. -/
inductive Around (s : Net I V) (i : I) : V → Prop
  | start : Around s i (s i).1
  | right {j} : j ≠ i → Around s i (s j).1 → Around s i (s j).2
  | left {j} : j ≠ i → Around s i (s j).2 → Around s i (s j).1

def Bypass (s : Net I V) (i : I) := Around s i (s i).2

/-- The sign is a witness, never consulted by the contact rule. -/
def BalancedAt (s : Net I V) (w : V → ℝ) :=
  ∀ k, w (s k).1 + w (s k).2 = 0

variable {s : Net I V} {i : I} {w : V → ℝ}

theorem track (p : BalancedAt s w) (u : V → ℝ)
    (off : ∀ k, k ≠ i → u (s k).1 + u (s k).2 = 0)
    {x : V} (a : Around s i x) : w (s i).1 * u (s i).1 = w x * u x := by
  have eq (k : I) (ne : k ≠ i) : w (s k).1 * u (s k).1 = w (s k).2 * u (s k).2 := by
    rw [eq_neg_of_add_eq_zero_left (p k),eq_neg_of_add_eq_zero_left (off k ne),neg_mul_neg]
  induction a with
  | start => rfl
  | right h _ ih => exact ih.trans (eq _ h)
  | left h _ ih => exact ih.trans (eq _ h).symm

variable [DecidableEq I] [DecidableEq V] [Fintype V]

omit [DecidableEq I] in
theorem dark (v : Valid s) (p : BalancedAt s w) : table s *ᵥ w = 0 := by
  funext k
  exact (read s v w k).trans (p k)

/-- Sharp obstruction. If there is no detour, restrict the old null input
to the side reached from the first endpoint. -/
theorem single_iff (v : Valid s) (p : BalancedAt s w) (unit : w (s i).1 = 1) :
    Single (table s) i ↔ ¬Bypass s i := by
  constructor
  · rintro ⟨u,h⟩ path
    have r (k : I) : u (s k).1 + u (s k).2 = (Pi.single i 1 : I → ℝ) k :=
      (read s v u k).symm.trans (congrFun h k)
    have off : ∀ k, k ≠ i → u (s k).1 + u (s k).2 = 0 := by
      intro k ne
      rw [r,Pi.single_eq_of_ne ne]
    have e := track p u off path
    have q : w (s i).2 = -1 := by linarith [p i]
    have on := r i
    rw [Pi.single_eq_same] at on
    rw [unit,q] at e
    linarith
  · intro no
    classical
    let u : V → ℝ := fun x => if Around s i x then w x else 0
    refine ⟨u,?_⟩
    funext k
    rw [read s v]
    by_cases ne : k = i
    · subst k
      rw [Pi.single_eq_same]
      exact (show u (s i).1 + u (s i).2 = 1 by
        simp only [u,if_pos (Around.start (s := s) (i := i)),if_neg (show ¬Around s i (s i).2 from no),
          unit,add_zero])
    · rw [Pi.single_eq_of_ne ne]
      by_cases l : Around s i (s k).1
      · simp only [u,if_pos l,if_pos (Around.right ne l),p k]
      · have r : ¬Around s i (s k).2 := fun a => l (.left ne a)
        simp [u,l,r]

theorem pulse {j : I} (v : Valid s) (p : BalancedAt s w)
    (b : w (meet s i j i).1 + w (meet s i j i).2 = 2) :
    table (meet s i j) *ᵥ w = Pi.single i 2 ∧ Single (table (meet s i j)) i := by
  have one : table (meet s i j) *ᵥ w = Pi.single i 2 := by
    funext k
    by_cases ne : k = i
    · subst k; rw [read _ (v.meet_valid i j),Pi.single_eq_same]; exact b
    · rw [← only s i j w k ne,dark v p,Pi.single_eq_of_ne ne]; rfl
  refine ⟨one,(1/2:ℝ) • w,?_⟩
  rw [mulVec_smul,one]
  funext k
  by_cases h : k = i
  · subst k; norm_num
  · simp [Pi.single_eq_of_ne,h]

theorem birth {j : I} (v : Valid s) (p : BalancedAt s w)
    (a : w (s i).1 = 1) (b : w (meet s i j i).1 + w (meet s i j i).2 = 2) :
    (∃ y, Can (table (meet s i j)) y ∧ ¬Can (table s) y) ↔ Bypass s i := by
  rw [gain_iff (only s i j) (pulse v p b).2,single_iff v p a,not_not]

end
end Release
