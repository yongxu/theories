import HowMuchCanBeShared

/-! All inherited uses at the first time z can be made from the
older stock. At that time no requirement which omits z need be lost.
For exactly two attempts, loss reduces to a membership test. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t goal : State G} {z : G} {n : ℕ} {L : Script G}

theorem canBypass (sub : s ⊆ t) (out : z ∉ t)
    (add : adding s L) (len : L.length ≤ n) (has : goal ⊆ run s L)
    (absent : z ∉ run s L) : common t z goal n := by
  obtain ⟨B,grow,cost,e⟩ := harvest sub L
  rw [addingSeen add] at e
  apply (commonIff out).mpr
  left
  refine ⟨B,cost.trans len,by rw [e];exact has.trans subset_union_right,?_⟩
  rw [addingSeen grow,e,mem_union]
  exact not_or.mpr ⟨out,absent⟩

/-- If z cannot appear before this deadline, a path using it can
only produce it on the last call. If z is not requested that call
can be omitted. -/
theorem lastProduct (late : ¬within s {z} n) (len : L.length ≤ n+1)
    (used : z ∈ run s L) (has : goal ⊆ run s L) (skip : z ∉ goal) :
    within s goal n := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨[],Nat.zero_le _,has⟩
  | append_singleton L c _ =>
    obtain ⟨x,y⟩ := c
    rw [List.length_append,List.length_singleton] at len
    have time := Nat.le_of_succ_le_succ len
    have out : z ∉ run s L := fun h => late ⟨L,time,singleton_subset_iff.mpr h⟩
    rw [Composite.append,run,run] at used has
    have hit : x*y = z := by
      by_contra no
      exact out ((notChanged _ (Ne.symm no)).mp used)
    refine ⟨L,time,?_⟩
    intro w hw
    exact (notChanged _ (show w ≠ x*y from fun e => skip ((e.trans hit) ▸ hw))).mp (has hw)

theorem firstTime (sub : s ⊆ t) (out : z ∉ t) (late : ¬within s {z} n)
    (old : within s goal (n+1)) :
    common t z goal (n+1) ↔ z ∉ goal ∨ within t goal n := by
  constructor
  · intro yes
    rcases forcedChoice out yes with ⟨L,_,g,absent⟩|⟨L,short,g⟩
    · exact .inl (fun h => absent (endSub _ _ (g h)))
    exact .inr ⟨L,Nat.le_of_lt_succ short,g⟩
  rintro (no|early)
  · obtain ⟨L,b,got⟩ := old
    obtain ⟨A,add,k,e⟩ := harvest (Subset.refl s) L
    have has : goal ⊆ run s A := by rw [e];exact (got.trans (endSub ..)).trans subset_union_right
    by_cases used : z ∈ run s A
    · exact atMostOneMore out (more sub (lastProduct late (k.trans b) used has no))
    exact canBypass sub out add (k.trans b) has used
  exact atMostOneMore out early

theorem oneProduct (out : z ∉ t) (wanted : z ∈ goal)
    (h : within t goal 1) : goal ⊆ insert z t := by
  obtain ⟨L,len,got⟩ := h
  have touched := needed out (got wanted)
  match L with
  | [] => exact (out (got wanted)).elim
  | [(x,y)] =>
    simp [products] at touched
    rw [touched]
    exact got.trans (onlyProduct t x y)
  | _::_::_ => simp at len

theorem secondTime (sub : s ⊆ t) (out : z ∉ t) (late : ¬canMake s z)
    (early : canMake t z) (old : within s goal 2) :
    serves (insert z t) t goal 2 ↔ z ∉ goal ∨ goal ⊆ insert z t := by
  have first : ¬within s {z} 1 := by
    rintro ⟨L,len,h⟩
    exact noFirst (fun h => out (sub h)) late len (h (mem_singleton_self _))
  rw [servesComm]
  change common t z goal (1+1) ↔ _
  rw [firstTime sub out first old]
  constructor
  · rintro (no|one)
    · exact .inl no
    by_cases need : z ∈ goal
    · exact .inr (oneProduct out need one)
    exact .inl need
  rintro (no|inside)
  · exact .inl no
  obtain ⟨L,len,all⟩ := inOne early
  exact .inr ⟨L,len,inside.trans all⟩

end JointDecision.Attempts.Futures
