import WhatTheNextOneNeeds

/-! Two consecutive executions on the very same materials. The second
recipient may see just one bit sent by the first, even if the
original report is no longer available. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

theorem unlike (d : Two s g) (i : Bool) : g (!i) ≠ g i := by
  cases i
  · exact Ne.symm d.distinct
  exact d.distinct

def follow (s : State G) (g : Bool → G) (f : History → B) :=
  ∃ D : B → Bool → Plan G, ∃ send : B → Bool → Bool → Bool,
    ∃ E : Bool → Bool → Plan G, ∀ h i,
      let t := delivered s g h
      let p := D (f h) i
      let mid := finish t 2 p
      let q := E (!i) (send (f h) i (firstRead t p))
      fulfills (own s g i) t (g i) 2 p ∧
      fulfills (own s g (!i)) mid (g (!i)) 2 q ∧
      finish mid 2 q = insert (g (!i)) (insert (g i) t)

theorem enoughToSend (d : Two s g) (knows : tells f telling) :
    follow s g f := by
  obtain ⟨D,ok⟩ := exactUse d knows
  let seen (h : History) (i : Bool) := firstRead (delivered s g h) (D (f h) i)
  classical
  let send (b : B) (i a : Bool) : Bool :=
    decide (∃ h, f h = b ∧ seen h i = a ∧ bit h (!i) = true)
  have tracks (h : History) (i : Bool) : send (f h) i (seen h i) = bit h (!i) := by
    apply Bool.eq_iff_iff.mpr
    unfold send
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨k,same,ans,yes⟩
      have e := readEnough d knows i (D := D) (fun v => (ok v i).1.1)
        (h := k) (k := h) same ans
      exact e ▸ yes
    exact fun h1 => ⟨h,rfl,rfl,h1⟩
  choose produce add using fun i => maker (d.origins.creates _ (member g i))
  let E (j b : Bool) : Plan G := if b then .stop else produce j
  refine ⟨D,send,E,fun h i => ?_⟩
  refine ⟨(ok h i).1,?_⟩
  have ht := (inRange s g h).1.trans (subset_insert (g i) _)
  have test : send (f h) i (firstRead (delivered s g h) (D (f h) i)) = bit h (!i) :=
    tracks h i
  rw [(ok h i).2,test]
  have sub := (ownSub s g (!i)).trans ht
  by_cases there : bit h (!i) = true
  · have yes : g (!i) ∈ insert (g i) (delivered s g h) := mem_insert_of_mem ((atHand d h (!i)).mpr there)
    rw [show E (!i) (bit h (!i)) = .stop from if_pos there,insert_eq_of_mem yes]
    exact ⟨⟨yes,sub⟩,rfl⟩
  have no : g (!i) ∉ insert (g i) (delivered s g h) :=
    fun m => there ((atHand d h (!i)).mp ((mem_insert.mp m).resolve_left (unlike d i)))
  have eq := add (!i) _ ht no
  rw [show E (!i) (bit h (!i)) = produce (!i) from if_neg there]
  refine ⟨⟨by rw [eq 2 (by decide)];exact mem_insert_self ..,throughDeadline ?_⟩,eq 2 (by decide)⟩
  intro n _
  cases n with
  | zero => exact sub
  | succ n =>
    rw [eq _ (by omega)]
    exact sub.trans (subset_insert ..)

theorem consecutive (d : Two s g) : follow s g f ↔ tells f telling := by
  refine ⟨?_,enoughToSend d⟩
  rintro ⟨D,send,E,ok⟩
  exact needsThree d ⟨D,fun h i => ⟨(ok h i).1,(ok h i).2.1.2.initial⟩⟩

theorem minimal (d : Two s g) :
    informed s g (own s g) ∅ parity ∧ ¬follow s g parity ∧
    follow s g telling ∧ ¬informed s g (fun _ => s) ∅ telling ∧
    informed s g (fun _ => s) s (id : History → History) := by
  refine ⟨(parityIff d).mpr (fun _ _ e => e),fun h => ?_,
    (consecutive d).mpr (fun _ _ e => e),fun h => ?_,
    (everyIff d (Subset.refl _)).mpr Function.injective_id⟩
  · exact (by decide : telling (false,true) ≠ telling (true,false))
      ((consecutive d).mp h _ _ rfl)
  exact (by decide : ((false,false) : History) ≠ (true,true))
    ((everyIff d (empty_subset _)).mp h rfl)

end JointDecision.Attempts.Futures.Handoff.Several
