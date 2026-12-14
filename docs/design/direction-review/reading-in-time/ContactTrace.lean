import AfterManyContacts

/-! Keep the response rows as well as the values along the very same
paid exchanges. The length indexes the proof, never the local inputs. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

def level (g : ℤ) : ℕ → ℤ
  | 0 => g
  | n+1 => level g n * (level g n - 1)^2

theorem levelShift (g : ℤ) (n : ℕ) :
    level (g * (g-1)^2) n = level g (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [level, ih, ← level]

theorem growsAt {g : ℤ} (big : 4 ≤ g) : g < g * (g-1)^2 := by
  have h := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) (show 2 ≤ g-1 by omega)
  rw [sq]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
  omega

theorem levelLarge {g : ℤ} (big : 4 ≤ g) (n : ℕ) : 4 ≤ level g n := by
  induction n with
  | zero => exact big
  | succ n ih => exact ih.trans (growsAt ih).le

variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j : I}

def rows (s : Stock I K) : Plan I → Stock I K
  | [] => s
  | (a,b) :: L => rows (pay s a b) L

def internalTo (i j : I) (L : Plan I) := ∀ p ∈ L, p = (i,j) ∨ p = (j,i)

theorem atLast (s : Stock I K) (v : Values I) (L : Plan I) (a b : I) :
    rows s (L ++ [(a,b)]) = pay (rows s L) a b ∧
    exchange s v (L ++ [(a,b)]) = pass (rows s L) (exchange s v L) a b ∧
    (Allowed s (L ++ [(a,b)]) ↔ Allowed s L ∧ Meets (rows s L) a b) := by
  induction L generalizing s v with
  | nil => simp [rows, exchange, Allowed]
  | cons pair L ih =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨r, e, h⟩ := ih (pay s x y) (pass s v x y)
    exact ⟨r, e, by simp only [List.cons_append, Allowed, rows, h, and_assoc]⟩

theorem amount (ne : i ≠ j) (s : Stock I K) (v : Values I) :
    pass s v i j i + pass s v i j j = v i + v j := by
  simp only [pass, if_pos, ne.symm, if_false, effect]
  ring

/-- Which way the encounters went affects the readings but neither the
total nor the size of the next interaction. All these paths are legal. -/
theorem along (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) (v : Values I) (L : Plan I) (inside : internalTo i j L) :
    Allowed s L ∧ (∀ k, rows s L i k + rows s L j k = 0) ∧
    gain (rows s L i) (rows s L j) = level (gain (s i) (s j)) L.length ∧
    exchange s v L i + exchange s v L j = v i + v j := by
  induction L generalizing s v with
  | nil => exact ⟨trivial, opp, rfl, rfl⟩
  | cons p L ih =>
    have tail : internalTo i j L := fun a mem => inside a (List.mem_cons_of_mem _ mem)
    rcases inside p (.head _) with rfl | rfl
    · have g := nextGain ne opp
      obtain ⟨ok, o, eq, sum⟩ := ih (s := pay s i j)
        (fun k => (paid ne k).trans (opp k)) (by rw [g]; exact big.trans (growsAt big).le)
        (pass s v i j) tail
      rw [g, levelShift] at eq
      exact ⟨⟨⟨ne, by omega⟩, ok⟩, o, eq, sum.trans (amount ne s v)⟩
    · have g := nextGain ne.symm (s := s) (fun k => (add_comm ..).trans (opp k))
      rw [swap (s j) (s i), swap (pay s j i j) (pay s j i i)] at g
      obtain ⟨ok, o, eq, sum⟩ := ih (s := pay s j i)
        (fun k => by rw [add_comm, paid ne.symm, add_comm, opp])
        (by rw [g]; exact big.trans (growsAt big).le) (pass s v j i) tail
      rw [g, levelShift] at eq
      rw [add_comm (pass s v j i i), amount ne.symm, add_comm (v j)] at sum
      exact ⟨⟨⟨ne.symm, by rw [swap]; omega⟩, ok⟩, o, eq, sum⟩

end InTime.WhoActs
