import GeneralInquiry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
A record must support one continuation across all the histories still
behind it. A continuation may itself be a whole contingent plan. The
finite object here is the set of possible histories, not the response
space, except in the optional bound on witness size.
-/

namespace Correction

open Dao.Core.Observation.Response

variable {I H R : Type}

/-- Every single response is ruled out somewhere in this group. -/
def Conflict (ok : I → R → Prop) (u : Finset I) : Prop :=
  ¬ ∃ r, ∀ i ∈ u, ok i r

def Minimal (ok : I → R → Prop) (u : Finset I) : Prop :=
  Conflict ok u ∧ ∀ v, v ⊂ u → ¬ Conflict ok v

theorem containsMinimal (ok : I → R → Prop) (u : Finset I) :
    Conflict ok u ↔ ∃ v ⊆ u, Minimal ok v := by
  constructor
  · induction u using Finset.strongInductionOn with
    | _ s ih =>
      intro bad
      by_cases smaller : ∃ v, v ⊂ s ∧ Conflict ok v
      · obtain ⟨v, lt, h⟩ := smaller
        obtain ⟨w, sub, m⟩ := ih v lt h
        exact ⟨w, sub.trans lt.1, m⟩
      · exact ⟨s, Finset.Subset.refl _, bad, fun v lt h => smaller ⟨v, lt, h⟩⟩
  · rintro ⟨v, sub, h⟩ ⟨a, ok'⟩
    exact h.1 ⟨a, fun i hi => ok' i (sub hi)⟩

/-- In a minimal group, deleting a history frees a response that fails
precisely there among those histories. Hence one distinct response per
member is necessary. Empty singleton menus are included. -/
theorem size [Fintype R] {ok : I → R → Prop} {u : Finset I} (h : Minimal ok u) :
    u.card ≤ Fintype.card R := by
  classical
  have each (i : u) : ∃ a, ¬ok i a ∧ ∀ j ∈ u, j ≠ i.val → ok j a := by
    obtain ⟨a, rest⟩ := not_not.mp (h.2 _ (Finset.erase_ssubset i.property))
    refine ⟨a, fun yes => h.1 ⟨a, ?_⟩, fun j hj ne => rest j (Finset.mem_erase.mpr ⟨ne,hj⟩)⟩
    intro j hj
    by_cases e : j = i.val
    · exact e.symm ▸ yes
    · exact rest j (Finset.mem_erase.mpr ⟨e,hj⟩)
  choose a miss fits using each
  have inj : Function.Injective a := by
    intro i j he
    apply Subtype.ext
    by_contra ne
    exact miss i (he.symm ▸ fits j i i.property ne)
  simpa using Fintype.card_le_of_injective a inj

/-- Truly one rule, including on unused readings. An empty fibre cannot
obstruct selection when at least one response is available. -/
theorem sharedIff (cases : Finset I) (read : I → H) (ok : I → R → Prop) :
    Shared (· ∈ cases) read ok ↔
    ¬ ∃ (z : H) (u : Finset I), u ⊆ cases ∧ (∀ i ∈ u, read i = z) ∧ Minimal ok u := by
  classical
  refine (GeneralInquiry.sharedIff (· ∈ cases) read ok).trans ?_
  constructor
  · rintro rule ⟨z, u, sub, same, bad⟩
    obtain ⟨a, works⟩ := rule z
    exact bad.1 ⟨a, fun i hi => works i (sub hi) (same i hi)⟩
  · intro no z
    by_contra miss
    let v := cases.filter fun i => read i = z
    have bad : Conflict ok v := by
      rintro ⟨r, good⟩
      exact miss ⟨r, fun i hi e => good i (Finset.mem_filter.mpr ⟨hi,e⟩)⟩
    obtain ⟨u, sub, m⟩ := (containsMinimal ..).mp bad
    exact no ⟨z, u, fun i hi => (Finset.mem_filter.mp (sub hi)).1,
      fun i hi => (Finset.mem_filter.mp (sub hi)).2, m⟩

/-- The controller is given z. No world identifier or future response
is part of z unless an actual operation made it available. -/
def Blocked (ok : I → H → R → Prop) (z : H) :=
  ¬ ∃ a, ∀ i, ok i z a

theorem blockedIff [Fintype I] (ok : I → H → R → Prop) (z : H) :
    Blocked ok z ↔ ∃ u, Minimal (fun i => ok i z) u := by
  simpa [Conflict, Blocked] using containsMinimal (fun i => ok i z) Finset.univ

#print axioms containsMinimal
#print axioms size
#print axioms sharedIff
#print axioms blockedIff
end Correction
