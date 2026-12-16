import Potential

/-!
An alternative local law. Compare the cost of changing an input to the cost
of keeping any output active. No orientation or pair selector enters the price.
-/
namespace Contact.Square.Expense
variable {G : Type*} [Group G] [DecidableEq G]

def fee (e m : Nat) (a u : G) := (if u = a then 0 else e) + (if u = 1 then 0 else m)
def total (e m : Nat) (a b : G) (z : G × G) := fee e m a z.1 + fee e m b z.2
def Best (e m : Nat) (a b : G) (z : G × G) :=
  Fits a b z ∧ ∀ y, Fits a b y → total e m a b z ≤ total e m a b y

variable {e m : Nat} {a b : G} {z : G × G}

/-- One empty input forces straight passage, for either ordering of the costs. -/
theorem alone (he : 0 < e) (empty : a = 1 ∨ b = 1) :
    Best e m a b z ↔ z = (a,b) := by
  have ok : Fits a b (a,b) := by
    rcases empty with rfl | rfl <;> simp [Fits]
  have strict (y : G × G) (fit : Fits a b y) (ne : y ≠ (a,b)) :
      total e m a b (a,b) < total e m a b y := by
    obtain ⟨u,v⟩ := y
    change v * a = u * b at fit
    have changed : u ≠ a ∨ v ≠ b := by
      by_cases h : u = a
      · exact .inr (fun k => ne (Prod.ext h k))
      exact .inl h
    have both : u = 1 → v = 1 → a = b := by
      intro hu hv
      simpa [hu, hv] using fit
    simp only [total, fee]
    split_ifs <;> first | omega | grind
  constructor
  · intro h
    by_contra n
    exact (strict z h.1 n).not_ge (h.2 _ ok)
  · rintro rfl
    refine ⟨ok, fun y fit => ?_⟩
    by_cases eq : y = (a,b)
    · rw [eq]
    · exact (strict y fit eq).le

/-- On equal incoming changes the whole minimization reduces to one value. -/
theorem same (a : G) :
    Best e m a a z ↔ z.2 = z.1 ∧ ∀ u, fee e m a z.1 ≤ fee e m a u := by
  have flat (y : G × G) : Fits a a y ↔ y.2 = y.1 := mul_left_inj _
  constructor
  · intro h
    have eq := (flat z).mp h.1
    refine ⟨eq, fun u => ?_⟩
    have cmp := h.2 (u,u) ((flat _).mpr rfl)
    simp only [total, eq] at cmp
    omega
  · rintro ⟨eq, h⟩
    refine ⟨(flat z).mpr eq, fun y fit => ?_⟩
    simp only [total, eq, (flat _).mp fit]
    exact Nat.add_le_add (h _) (h _)

theorem clear (h : e < m) (a : G) : Best e m a a z ↔ z = (1,1) := by
  rw [same]
  constructor
  · rintro ⟨eq, low⟩
    have zero : z.1 = 1 := by
      by_contra ne
      have cmp := low 1
      simp only [fee] at cmp
      split_ifs at cmp <;> omega
    exact Prod.ext zero (eq.trans zero)
  · rintro rfl
    refine ⟨rfl, fun u => ?_⟩
    simp only [fee]
    split_ifs <;> first | omega | grind

theorem retain (h : m < e) (a : G) : Best e m a a z ↔ z = (a,a) := by
  rw [same]
  constructor
  · rintro ⟨eq, low⟩
    have stay : z.1 = a := by
      by_contra ne
      have cmp := low a
      simp only [fee] at cmp
      split_ifs at cmp <;> omega
    exact Prod.ext stay (eq.trans stay)
  · rintro rfl
    refine ⟨rfl, fun u => ?_⟩
    simp only [fee]
    split_ifs <;> first | omega | grind

theorem tie (he : 0 < e) (a : G) :
    Best e e a a z ↔ z = (1,1) ∨ z = (a,a) := by
  rw [same]
  constructor
  · rintro ⟨eq, low⟩
    by_cases h : z.1 = 1
    · exact Or.inl (Prod.ext h (eq.trans h))
    have stay : z.1 = a := by
      by_contra ne
      have cmp := low a
      simp [fee, h, ne] at cmp
      split_ifs at cmp <;> omega
    exact Or.inr (Prod.ext stay (eq.trans stay))
  · rintro (rfl|rfl) <;> refine ⟨rfl, fun u => ?_⟩ <;>
      simp only [fee] <;> split_ifs <;> first | omega | grind

structure Follows (e m : Nat) (s t : Nat → G) (w : Net G) : Prop where
  bottom : ∀ i, w.h i 0 = s i
  left : ∀ j, w.v 0 j = t j
  localBest : ∀ i j, Best e m (w.h i j) (w.v i j) (w.h i (j+1), w.v (i+1) j)

variable {w : Net G} {s t : Nat → G}

theorem Follows.flat (p : Follows e m s t w) : Flat w :=
  fun i j => (p.localBest i j).1

/-- Even the alternative law cannot create a front on a previously empty ray. -/
theorem no_source (p : Follows e m s t w) (he : 0 < e) (i j : Nat) :
    (s i = 1 → w.h i j = 1) ∧ (t j = 1 → w.v i j = 1) := by
  constructor
  · intro h
    induction j with
    | zero => exact (p.bottom i).trans h
    | succ j ih =>
      have eq := (alone he (.inl ih)).mp (p.localBest i j)
      exact (congrArg Prod.fst eq).trans ih
  · intro h
    induction i with
    | zero => exact (p.left j).trans h
    | succ i ih =>
      have eq := (alone he (.inr ih)).mp (p.localBest i j)
      exact (congrArg Prod.snd eq).trans ih

end Contact.Square.Expense
