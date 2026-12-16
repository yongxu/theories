import CountsByProduct

/-! Every order of the product changes within the per-product bounds is executable. The witnesses may use different parent pairs. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def allowed (s : Scene H) (r : List H) := ∀ z, r.count z ≤ visits s z

theorem exactOrders (a : Settling s) (r : List H) :
    (∃ l, Local s l ∧ l.map child = r) ↔ allowed s r := by
  constructor
  · rintro ⟨l,h,rfl⟩ z
    have := account a h z
    omega
  induction r generalizing s with
  | nil => exact fun _ => ⟨[],trivial,rfl⟩
  | cons z r ih =>
    intro ok
    have n := ok z
    rw [List.count_cons_self] at n
    obtain ⟨e,go,eq⟩ := (available (s := s) (x := z)).mp (by omega)
    subst z
    have rest : allowed (act s e) r := by
      intro t
      by_cases same : child e = t
      · subst t
        have := sameCall a go
        omega
      rw [allOthers a go same]
      simpa only [List.count_cons_of_ne same] using ok t
    obtain ⟨l,done,w⟩ := ih (a.remains go) rest
    exact ⟨e::l,⟨go,done⟩,by rw [List.map_cons,w]⟩

theorem ending (a : Settling s) (h : Local s l) :
    Complete s l ↔ ∀ x, (l.map child).count x = visits s x := by
  refine ⟨fun fin => completeCount a fin,fun all => ⟨h,?_⟩⟩
  apply eq_empty_of_forall_notMem
  intro f hf
  have more := (available (s := sceneAfter s l) (x := child f)).mpr
    ⟨f,ready_iff.mpr hf,rfl⟩
  have eq := account a h (child f)
  rw [all] at eq
  omega

theorem reordered (a : Settling s) (fin : Complete s l) (p : List.Perm (l.map child) r) :
    ∃ k, Complete s k ∧ k.map child = r := by
  have counts (z : H) : r.count z = visits s z :=
    (p.count z).symm.trans (completeCount a fin z)
  obtain ⟨k,h,eq⟩ := (exactOrders a r).mpr (fun z => (counts z).le)
  exact ⟨k,(ending a h).mpr (by rw [eq];exact counts),eq⟩

/-- For a product that can change, an allowed penultimate state omits it.
No earlier universal deadline for secure presence is possible. -/
theorem lastMissing (a : Settling s) (has : 0 < visits s x) :
    ∃ k, Local s k ∧ k.length + 1 + (harvest s).card = weight s ∧
      x ∉ (sceneAfter s k).here := by
  obtain ⟨l,fin⟩ := a.stop
  have mem : x ∈ l.map child := by
    by_contra no
    rw [← completeCount a fin x,List.count_eq_zero_of_not_mem no] at has
    omega
  have p := List.perm_cons_erase mem
  have counts (z : H) := (p.count z).symm.trans (completeCount a fin z)
  have can : allowed s ((l.map child).erase x) := by
    intro z
    rw [← counts]
    by_cases eq : x = z
    · subst z;rw [List.count_cons_self];omega
    rw [List.count_cons_of_ne eq]
  obtain ⟨k,ok,eq⟩ := (exactOrders a _).mpr can
  refine ⟨k,ok,?_,?_⟩
  · have m := (a.outcome fin).2
    have n := p.length_eq
    have j := congrArg List.length eq
    simp only [List.length_cons,List.length_map] at n j
    omega
  have rem := account a ok x
  rw [eq,← counts,List.count_cons_self] at rem
  intro here
  unfold visits at rem
  rw [if_pos here] at rem
  omega

end Composite.Ties.Returns
