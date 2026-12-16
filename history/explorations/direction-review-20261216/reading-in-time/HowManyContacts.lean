import Mathlib.Data.Fintype.Card
import WhoCouldKnow

/-! Exact price of protecting a distinction first present at one
site, when the schedule and pair operations may be chosen. -/
set_option autoImplicit false
namespace InTime.Spread
open Missing Finset

variable {I : Type} [DecidableEq I] {E : Type*}

private theorem remains (v : I → E → Prop) (p : I × I) {i : I} {e : E} (h : v i e) :
    joinAt p v i e := by
  unfold joinAt
  split
  · rename_i touch
    rcases touch with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · exact h

private theorem star (hub : I) (others : List I) (v : I → E → Prop) (e : E)
    (source : v hub e) (i : I) (h : v i e ∨ i ∈ others) :
    toDate (others.map (fun j => (hub,j))) v i e := by
  induction others generalizing v with
  | nil => exact h.resolve_right (by simp)
  | cons j tail ih =>
    apply ih (joinAt (hub,j) v) (remains _ _ source)
    rcases h with old | member
    · exact Or.inl (remains _ _ old)
    · rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl (by simp [joinAt, source])
      · exact Or.inr later

variable [Fintype I]

/-- All original information is at one site. The question may be
arbitrary and nonconstant. The f meetings are chosen before knowing
the input or which f reports may be missing at the end. -/
theorem sharp (hub : I) (issue : (E → Prop) → Prop)
    (varies : ∃ p q, issue p ∧ ¬ issue q) (f n : ℕ) :
    (∃ pairs : List (I × I), pairs.length ≤ n ∧
      achievable (fun i _ => i = hub) pairs (upTo f) issue) ↔
    f < Fintype.card I ∧ f ≤ n := by
  classical
  constructor
  · rintro ⟨_,short,V,input,L,localInput,rfl,win⟩
    obtain ⟨p,q,yes,no⟩ := varies
    have conflict : ∀ a : Prop, (a ↔ issue p) → (a ↔ issue q) → False :=
      fun _ hp hq => no (hq.mp (hp.mpr yes))
    have one : (changed (input p) (input q)).card ≤ 1 := by
      have sub : changed (input p) (input q) ⊆ {hub} := by
        intro i hi
        apply mem_singleton.mpr
        by_contra other
        exact (mem_changed.mp hi) (localInput p q i (fun _ e => (other e).elim))
      exact (card_le_card sub).trans (by simp)
    exact ⟨(cannotHide win conflict).trans_le (card_le_univ _),
      (atLeast L input one conflict win).trans (by simpa [orderOf] using short)⟩
  · rintro ⟨room,budget⟩
    have spare : f ≤ (univ.erase hub).card := by
      rw [card_erase_of_mem (mem_univ hub), card_univ]
      omega
    obtain ⟨s,sub,size⟩ := exists_subset_card_eq spare
    let pairs := s.toList.map (fun j => (hub,j))
    let v := fun (i : I) (_ : Unit) => i = hub
    have enough : survives pairs v (upTo f) := by
      rintro e _ ⟨lost,small,rfl⟩
      have fresh : hub ∉ s := fun h => (mem_erase.mp (sub h)).1 rfl
      have lt : lost.card < (insert hub s).card := by
        rw [card_insert_of_notMem fresh, size]
        omega
      obtain ⟨i,hit,live⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨i,live,star hub s.toList v e rfl i (by simpa [v] using hit)⟩
    refine ⟨pairs, by simpa [pairs,size] using budget, Bool,
      fun q => allHere v (fun _ => issue q), pairs.map compareAt, ?_, ?_, unanimous, ?_⟩
    · intro p q i h
      apply localBit v _ _ i
      intro _ visible
      have eq : p = q := funext fun d => propext (h d visible)
      rw [eq]
    · simp [orderOf, List.map_map, Function.comp_def, compareAt]
    · intro q l valid
      dsimp only
      rw [gathered, certified]
      obtain ⟨i,live,sees⟩ := enough () l valid
      exact ⟨fun all => all i live () sees, fun yes _ _ _ _ => yes⟩

end InTime.Spread
