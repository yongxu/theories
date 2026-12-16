import Potential

/-!
One overhead per occupied output pair. With the weights from Square the
threshold for two copies of the same input is 4*r+3. A price of 12 is never
a tie for integral r. No lookup by identity, site or time.
-/
namespace Contact.Square
variable {G : Type*} [Group G] [DecidableEq G]

def bill (r : G → Nat) (h v : G) (z : G × G) :=
  cost r h v z + if z = (1,1) then 0 else 12

def nextPair (r : G → Nat) (h v : G) :=
  if h = v ∧ r h ≤ 2 then (1,1) else solve r h v

omit [DecidableEq G] in
theorem self_solve (r : G → Nat) (a : G) : solve r a a = (a,a) := by
  simp [solve, (fixed a a).mpr (Commute.refl a)]

theorem next_fits (r : G → Nat) (h v : G) : Fits h v (nextPair r h v) := by
  unfold nextPair
  split
  next eq => simp [Fits, eq.1]
  · exact compatible _ _ _

theorem optimum (r : G → Nat) (h v : G) {z : G × G} (fit : Fits h v z)
    (ne : z ≠ nextPair r h v) : bill r h v (nextPair r h v) < bill r h v z := by
  have off : ∀ u : G × G, Fits h v u → u = (1,1) → h = v := by
    rintro _ q rfl
    simpa [Fits] using q
  by_cases eq : h = v
  · subst v
    obtain ⟨u,w⟩ := z
    have same : w = u := mul_right_cancel (show w * h = u * h from fit)
    subst w
    simp only [nextPair, self_solve, true_and] at ne ⊢
    by_cases a : h = 1
    · subst h
      have b : u ≠ 1 := by rintro rfl; simp at ne
      simp [bill, cost, b]
    · by_cases b : u = 1
      · subst u
        have high : 2 < r h := by
          by_contra! low
          exact ne (by rw [if_pos low])
        rw [if_neg (Nat.not_le.mpr high)]
        simp [bill, cost, a, Ne.symm a]
        omega
      · by_cases equal : u = h
        · subst u
          have low : r h ≤ 2 := by
            by_contra high
            exact ne (by rw [if_neg high])
          rw [if_pos low]
          simp [bill, cost, a, Ne.symm a]
          omega
        · split
          · simp [bill, cost, Ne.symm a, b, equal]
          · simp [bill, cost, a, b, equal]
  · have nz : z ≠ (1,1) := fun e => eq (off z fit e)
    have ns : solve r h v ≠ (1,1) := fun e => eq (off _ (compatible _ _ _) e)
    have lo := least r h v fit
    simp [nextPair, bill, eq, nz, ns] at ne ⊢
    exact lt_of_le_of_ne lo.1 (fun e => ne (lo.2 e.symm))

theorem charged_flat (r : G → Nat) (s t : Nat → G) :
    Flat (generate (nextPair r) s t) := by
  intro i j
  let w := generate (nextPair r) s t
  exact next_fits r (w.h i j) (w.v i j)

theorem next_h_empty (r : G → Nat) (v : G) : nextPair r 1 v = (1, v) := by
  by_cases e : 1 = v
  · subst v; simp [nextPair, empty_h]
  · simp [nextPair, e, empty_h]

theorem next_v_empty (r : G → Nat) (h : G) : nextPair r h 1 = (h, 1) := by
  by_cases e : h = 1
  · subst h; simp [nextPair, empty_h]
  · simp [nextPair, e, empty_v]

end Contact.Square
