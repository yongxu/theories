import ActionValue

/-! Put the one-qubit observation on the same clock as the hearing.
Only positive-probability answers count. No report may be discarded. -/
set_option autoImplicit false
namespace InTime
open JointDecision.Attempts Composite LateRead Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

def tell (d : Two G) (M : Fixed Y) (k : ℝ) (h : Past) (o : Y) : Prop :=
  0 < chances M k o (note d powers (record d) h)

def inTime (d : Two G) (M : Fixed Y) (k : ℝ) (due : Nat) (delay : Y → Nat) :=
  review d powers due (old d) (tell d M k) delay

open Classical in
def possible (M : Fixed Y) (k : ℝ) (o : Y) : Finset (Fin 3) :=
  univ.filter fun i => 0 < chances M k o i

theorem possibleIff (M : Fixed Y) (k : ℝ) (o : Y) (i : Fin 3) :
    i ∈ possible M k o ↔ 0 < chances M k o i := by simp [possible]

private theorem someReading (M : Fixed Y) (k : ℝ) (i : Fin 3) : ∃ o, 0 < chances M k o i := by
  by_contra! all
  have h := sum_nonpos (s := univ) (fun o _ => all o)
  rw [show ∑ o, chances M k o i = 1 from totalProb M k _] at h
  norm_num at h

theorem clock (fr : d.Free) (M : Fixed Y) (k : ℝ) (due : Nat) (delay : Y → Nat) :
    inTime d M k due delay ↔
      ∀ o, (possible M k o).Nonempty → 3 + delay o + (possible M k o).card ≤ due := by
  have card (o : Y) : width (fun h => tell d M k h o) = (possible M k o).card := by
    rw [reindex]
    simp only [tell, recorded fr]
    rfl
  rw [inTime, reviewClock fr spaced due (old d) (tell d M k) delay (fails fr)
    (fun h => someReading M k (note d powers (record d) h))]
  simp only [card]
  constructor
  · rintro h o ⟨i, pos⟩
    apply h (history i) o
    rw [tell, recorded fr]
    exact (possibleIff ..).mp pos
  · intro h i o pos
    exact h o ⟨_, (possibleIff ..).mpr pos⟩

/-- Constant delay and a fixed number of remaining attempts. -/
theorem slack (fr : d.Free) (M : Fixed Y) (k : ℝ) (lag m : Nat) :
    inTime d M k (3 + lag + m) (fun _ => lag) ↔
      ∀ o, (possible M k o).card ≤ m := by
  rw [clock fr]
  constructor
  · intro h o
    rcases (possible M k o).eq_empty_or_nonempty with e | ne
    · simp [e]
    · exact Nat.le_of_add_le_add_left (h o ne)
  · exact fun h o _ => Nat.add_le_add_left (h o) _

/-- The common bath component gives every possible answer full support.
This proof needs no strict positivity for effects that never fire. -/
theorem allThree (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (o : Y) (seen : (possible M k o).Nonempty) : possible M k o = univ := by
  obtain ⟨i, mem⟩ := seen
  have pos := (possibleIff ..).mp mem
  rw [chances, probForm] at pos
  have up := (abs_le.mp (LateRead.support _ (M.psd o) (phase i))).2
  have ha : 0 < a (M.E o) := by
    by_contra! h
    linarith only [pos, h, mul_nonpos_of_nonneg_of_nonpos lo (up.trans h)]
  apply eq_univ_of_forall
  intro j
  rw [possibleIff, chances, probForm]
  have down := (abs_le.mp (LateRead.support _ (M.psd o) (phase j))).1
  linarith only [mul_lt_mul_of_pos_right lt ha, mul_le_mul_of_nonneg_left down lo]

theorem noisy (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (due lag : Nat) : inTime d M k due (fun _ => lag) ↔ 3 + lag + 3 ≤ due := by
  rw [clock fr]
  obtain ⟨o, pos⟩ := someReading M k 0
  have ne : (possible M k o).Nonempty := ⟨0, (possibleIff ..).mpr pos⟩
  constructor
  · intro h
    simpa [allThree M lo lt o ne] using h o ne
  · intro b y hy
    simpa [allThree M lo lt y hy] using b

theorem exclude (o : Fin 3) : possible (meter false) 1 o = univ.erase o := by
  ext i
  rw [possibleIff, chances, excludeTable]
  fin_cases i <;> fin_cases o <;> norm_num [Matrix.cons_val_two, Fin.ext_iff]

theorem clean (fr : d.Free) (due lag : Nat) :
    inTime d (meter false) 1 due (fun _ => lag) ↔ 3 + lag + 2 ≤ due := by
  rw [clock fr]
  have size (o : Fin 3) : (possible (meter false) 1 o).card = 2 := by simp [exclude]
  have ne (o : Fin 3) : (possible (meter false) 1 o).Nonempty :=
    card_pos.mp (by rw [size]; decide)
  simp [size, ne]

/-- For a finite experiment a guarantee makes the actual mean exactly 1.
In particular the upper bound for one attempt rules out a perfect read. -/
theorem fullScore (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    {m : Nat} (ok : ∀ o, (possible M k o).card ≤ m) : ∃ act, score d M k m act = 1 := by
  choose act hit using fun o => implement fr _ _ (ok o)
  have eq (o : Y) : ∑ i ∈ wins d m (act o), chances M k o i = ∑ i, chances M k o i := by
    rw [hit]
    apply sum_subset (subset_univ _)
    intro i _ no
    rw [possibleIff] at no
    exact le_antisymm (le_of_not_gt no) (LateRead.nonneg _ (M.psd o) _ lo hi)
  refine ⟨act, ?_⟩
  simp_rw [score, eq, total]
  norm_num

theorem neverOne (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (hi : k ≤ 1)
    (lag : Nat) : ¬ inTime d M k (3 + lag + 1) (fun _ => lag) := by
  rw [slack fr]
  intro ok
  obtain ⟨act, eq⟩ := fullScore fr M lo hi ok
  have h := knownUpper fr M lo hi true act
  norm_num [slots, eq] at h
  linarith

end
end InTime
