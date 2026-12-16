import MovingTheDifference

/-! K is the product at the sum of the exponents. Its presence
both marks an earlier difference and enables the next change. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ}

def extra (d : Two G) (i j : ℕ) := partner d (i+(j+2))

omit [DecidableEq G] in
theorem symmetric (d : Two G) (i j : ℕ) : extra d i j = extra d j i := by
  unfold extra
  rw [show i+(j+2) = j+(i+2) by omega]

theorem inBoth (d : Two G) (P : Finset ℕ) (i j : ℕ) :
    leftWith d P i ⊆ both d P i j := subset_insert ..

variable (fr : d.Free)
include fr

theorem notAmong (P : Finset ℕ) (i j : ℕ) : extra d i j ∉ both d P i j := by
  have ne : partner d (i+(j+2)) ≠ partner d j := (distinct fr).ne (by omega)
  simp only [extra,both,mem_insert,ne,missingPartner fr P (show i ≠ i+(j+2) by omega),
    or_self,not_false_eq_true]

theorem withoutA (P : Finset ℕ) (i j : ℕ) :
    d.a ∉ insert (extra d i j) (both d P i j) := by
  have ne : d.a ≠ extra d i j := by simpa [extra] using (notF fr (i+(j+2)) 0).symm
  simp [ne,stillAbsent fr]

theorem fromOne (mj : j ∈ P) (i : ℕ) :
    let s := leftWith d P i
    step s (partner d i) (d.mark j) = insert (extra d i j) s := by
  intro s
  have on : enabled s (partner d i) (d.mark j) :=
    ⟨mem_insert_self ..,mem_insert_of_mem (availableMark fr mj),clashMark fr _ _⟩
  rw [step,if_pos on,plusMark,Composite.flip,
    if_neg (missingPartner fr P (show i ≠ i+(j+2) by omega))]
  rfl

theorem fromOther (P : Finset ℕ) (ne : i ≠ j) :
    let t := leftWith d P j
    step t (partner d i) (d.mark j) = t := by
  intro t
  exact if_neg (fun h => missingPartner fr P ne.symm h.1)

theorem useExtra (mi : i ∈ P) (ne : i ≠ j) :
    let u := insert (extra d i j) (leftWith d P i)
    step u (d.mark i) (extra d i j) = insert (extra d i j) (both d P i j) := by
  intro u
  have on : enabled u (d.mark i) (extra d i j) :=
    ⟨mem_insert_of_mem (mem_insert_of_mem (availableMark fr mi)),
      mem_insert_self ..,(clashMark fr _ _).symm⟩
  have makes : d.mark i * extra d i j = partner d j := by
    rw [symmetric];exact minusMark ..
  have diff : partner d j ≠ extra d i j :=
    fun e => notAmong fr P i j (e ▸ show partner d j ∈ both d P i j from mem_insert_self ..)
  have out : partner d j ∉ u := by simp [u,diff,missingPartner fr P ne]
  rw [step,if_pos on,makes,Composite.flip,if_neg out]
  exact insert_comm ..

theorem noExtra (P : Finset ℕ) (i j : ℕ) :
    step (both d P i j) (d.mark i) (extra d i j) = both d P i j ∧
    step (leftWith d P j) (d.mark i) (extra d i j) = leftWith d P j := by
  have absent := notAmong fr P i j
  constructor
  · exact if_neg (fun h => absent h.2.1)
  exact if_neg (fun h => absent (by rw [eitherOrder];exact inBoth _ _ _ _ h.2.1))

theorem consume (mj : j ∈ P) (i : ℕ) :
    step (insert (extra d i j) (both d P i j)) (partner d i) (d.mark j) = both d P i j := by
  have on : enabled (insert (extra d i j) (both d P i j)) (partner d i) (d.mark j) :=
    ⟨mem_insert_of_mem (inBoth _ _ _ _ (mem_insert_self ..)),
      mem_insert_of_mem (inBoth _ _ _ _ (mem_insert_of_mem (availableMark fr mj))),clashMark fr _ _⟩
  rw [step,if_pos on,plusMark,← show extra d i j = partner d (i+(j+2)) from rfl,Composite.flip,
    if_pos (mem_insert_self ..),erase_insert (notAmong fr P i j)]

/-- The same call that made the other partner can immediately
erase it only when the extra product is still present. -/
theorem nowOpen (mi : i ∈ P) (ne : i ≠ j) :
    step (insert (extra d i j) (both d P i j)) (d.mark i) (extra d i j) =
      insert (extra d i j) (leftWith d P i) ∧
    step (both d P i j) (d.mark i) (extra d i j) = both d P i j := by
  exact ⟨by rw [← useExtra fr mi ne,Composite.undo],(noExtra fr ..).1⟩

end JointDecision.Hidden
