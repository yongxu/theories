import SixRows

/-! Compare the entire action on all test inputs. The choice of a
linear coherent sum, and the restriction to one shared preparation,
are additional assumptions. There is no test for "isolate row i" in it. -/
namespace Release
open Equiv Matrix Finset
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq V]

def send (s : Net I V) (y : I → ℝ) (x z : V) : ℝ :=
  ∑ i, if op s i x = z then y i else 0

def Pure (s : Net I V) (y : I → ℝ) (g : Perm V) :=
  ∀ x z, send s y x z = if g x = z then 1 else 0

theorem unique {s : Net I V} {y : I → ℝ} {g h : Perm V}
    (p : Pure s y g) (q : Pure s y h) : g = h := by
  ext x
  have a := (p x (g x)).symm.trans (q x (g x))
  by_contra n
  rw [if_pos rfl,if_neg (Ne.symm n)] at a
  norm_num at a

theorem absent (s : Net I V) (g : Perm V) (x : V) (off : ∀ i, op s i x ≠ g x)
    (y : I → ℝ) : ¬Pure s y g := by
  intro p
  have a := p x (g x)
  simp [send,off] at a

variable [DecidableEq I]

theorem emits (s : Net I V) (i : I) : Pure s (Pi.single i 1) (op s i) := by
  intro x z
  unfold send
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ ne; simp [Pi.single_eq_of_ne ne]

/-- The next operation is fixed by what the common signal implements
and the same intertwining condition used by Contact. -/
theorem determines {s : Net I V} {y : I → ℝ} {i : I} (e : y = Pi.single i 1)
    {g : Perm V} (p : Pure s y g) (k : I) (z : Perm V) :
    z * g = g * op s k ↔ z = op (meet s k i) k := by
  have h : g = op s i := unique p (e.symm ▸ emits s i)
  rw [h,contact,Contact.update,Function.update_self,Contact.carry_iff]

end
noncomputable section
namespace Example

def carrier : Perm V := swap 0 2
def drive : V → ℝ := (1/2:ℝ) • w

theorem only_after : table openRow *ᵥ drive = Pi.single 0 1 := by
  rw [drive,mulVec_smul,signal]
  funext i
  by_cases h : i = 0
  · subst i; norm_num
  · simp [Pi.single_eq_of_ne h]

theorem emission : Pure openRow (table openRow *ᵥ drive) carrier := by
  rw [only_after]; exact emits openRow 0

theorem no_others (y : I → ℝ) :
    ¬Pure first y carrier ∧ ¬Pure ready y carrier ∧ ¬Pure closed y carrier :=
  ⟨absent first carrier 0 (by decide) y,absent ready carrier 0 (by decide) y,
   absent closed carrier 0 (by decide) y⟩

end Example
end
end Release
