import ExchangeRoles

/-! Exactly when does every symmetry of the rooted step graph
preserve the decision to go without the record? We need no equality
of plan identities and no supplied permutation of the item names. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Intrinsic Intrinsic.System
universe u
variable {E : Type u} {W : Family E} {i : Issue E}

theorem singleStep (W : Family E) (i : Issue E) :
    (order W).step (order W).root (admitOne W i) :=
  ⟨i,id,fun _ => ⟨fun e => .inr e,fun h => h.resolve_left id⟩⟩

theorem firstIsSingle {x : Stage W} (h : (order W).step (order W).root x) :
    ∃ j, x = admitOne W j := by
  obtain ⟨j,_,same⟩ := h
  refine ⟨j,Subtype.ext (funext fun a => propext ?_)⟩
  exact ⟨fun m => ((same a).mp m).resolve_left id,fun m => (same a).mpr (.inr m)⟩

theorem stillReachable {S : Type u} {D : System S} {p : Equiv.Perm S} (h : preserves D p)
    {x y : S} (r : D.Reach x y) : D.Reach (p x) (p y) := by
  induction r with
  | refl => exact .refl _
  | tail _ st ih => exact .tail ih ((h.2 _ _).mp st)

def fixedByStructure (W : Family E) :=
  ∀ p, preserves (order W) p → p (erased W) = erased W

theorem everyImage {p : Equiv.Perm (Stage W)} (h : preserves (order W) p) :
    ∃ i, p (erased W) = admitOne W i ∧ omitOne W i := by
  have first := (h.2 _ _).mp (erasing W)
  rw [h.1] at first
  obtain ⟨i,eq⟩ := firstIsSingle first
  refine ⟨i,eq,?_⟩
  have base := (omitNamed W none).mp (canAlwaysKeepTheRecord W)
  let x : Stage W := ⟨_,base⟩
  apply W.relax (p x).property
  intro j diff
  obtain ⟨y,back⟩ := p.surjective (admitOne W j)
  have pre : (order W).step (order W).root y :=
    (h.2 _ _).mpr (by rw [h.1,back];exact singleStep ..)
  obtain ⟨k,rfl⟩ := firstIsSingle pre
  have ne : k ≠ none := by
    rintro rfl
    have same : admitOne W j = admitOne W i := back.symm.trans eq
    have yes : (admitOne W i).val j := by rw [← same];rfl
    exact diff yes
  have got := stillReachable h ((reach (admitOne W k) x).mpr (fun a m =>
    (show a = k from m) ▸ ne))
  rw [back] at got
  exact (reach _ _).mp got _ rfl

/-- Full orbit, including the converse construction. -/
theorem orbit :
    (∃ p, preserves (order W) p ∧ p (erased W) = admitOne W i) ↔ omitOne W i := by
  constructor
  · rintro ⟨p,h,eq⟩
    obtain ⟨j,g,k⟩ := everyImage h
    have same := eq.symm.trans g
    have e : (admitOne W j).val i := by rw [← same];rfl
    exact (show i = j from e).symm ▸ k
  intro k
  exact ⟨exchange k,sameGraph k,changed k⟩

theorem invariantIff (W : Family E) :
    fixedByStructure W ↔ distinctive W := by
  constructor
  · intro fix x k
    obtain ⟨p,h,e⟩ := orbit.mpr k
    rw [fix p h] at e
    have impossible : (admitOne W (some x)).val none := by rw [← e];rfl
    cases impossible
  intro split p h
  obtain ⟨j,e,k⟩ := everyImage h
  have eq := (recognizable W).mpr split _ ((omitNamed W j).mpr k)
  have same := (view W).event_injective eq
  subst j
  exact e

end JointDecision.Attempts.Futures.Handoff
