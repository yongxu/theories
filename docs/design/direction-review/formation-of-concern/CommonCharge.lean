import WhatARefusalTells

/- How much *common* fluctuation does a fixed ranking need? Distinguish
   the cost of waiting, shared by every good in a row, from a separately
   selected price on every item. No monotonicity over time is given. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X : Type} {r : Log S X}

def independent (S X : Type) : Band S X :=
  ⟨fun _ _ => 0,fun _ _ => 1,fun _ _ => Nat.zero_le _⟩

def flat (S X : Type) : Band S X := exactCost fun _ _ => 0

def common (k : Nat) (u : X → Nat) (r : Log S X) : Prop :=
  ∀ s l a, (s,l,a) ∈ r → ∃ c ≤ k, choose u (fun _ => c) l = a

variable [DecidableEq X]

/-- Assign zero to the price of the realized choice and one to every
    other price. This explicitly uses the data being explained. Its use
    is to falsify the resolving power of this model, not to predict costs. -/
theorem anyRecord (v : valid r) :
    explains (independent S X) (fun _ => 1) r := by
  intro s l a e
  cases a with
  | none =>
    refine ⟨fun _ => 1,fun _ => ⟨Nat.zero_le _,Nat.le_refl _⟩,?_⟩
    exact (leave_iff ..).mpr fun _ _ => Nat.le_refl _
  | some x =>
    refine ⟨favor (independent S X) s x,allowedPrice _ _ _,?_⟩
    apply (take_iff ..).mpr
    refine ⟨v _ _ _ e,by simp [net,favor,independent],?_,?_⟩
    · intro y _
      simp [net,favor,independent]
    · intro y hy
      have ne : y ≠ x := fun ey => not_earlier _ _ (ey ▸ hy)
      simp [net,favor,independent,ne]

private theorem cheaper {u : X → Nat} {c : Nat} {l : List X} {x : X}
    (paid : choose u (fun _ => c) l = some x) :
    choose u (fun _ => 0) l = some x := by
  obtain ⟨here,pos,all,first⟩ := (take_iff ..).mp paid
  simp only [net] at pos all first
  apply (take_iff ..).mpr
  simp only [net,Nat.sub_zero]
  exact ⟨here,by omega,fun z hz => by have := all z hz; omega,
    fun z hz => by have := first z hz; omega⟩

def purchases (r : Log S X) : Log S X := r.filter fun t => t.2.2.isSome

omit [DecidableEq X] in
theorem stillOnce (h : once r) : once (purchases r) := by
  induction r with
  | nil => exact trivial
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    rw [once] at h
    cases a with
    | none => exact ih h.2
    | some x =>
      change once ((s,l,some x)::purchases r)
      rw [once]
      exact ⟨fun z hz _ _ _ e => h.1 z hz _ _ _ (List.mem_filter.mp e).1,ih h.2⟩

def minimum (r : Log S X) := required (flat S X) (purchases r)

/-- The value at the most demanding refused menu, reconstructed from
    choices alone. The same item may occur at several refused menus. -/
def span (r : Log S X) : Nat :=
  evalSet (minimum r) (r.flatMap fun t => if t.2.2.isSome then [] else t.2.1)

theorem span_le (r : Log S X) (k : Nat) : span r ≤ k ↔
    ∀ s l, (s,l,none) ∈ r → ∀ x ∈ l, minimum r x ≤ k := by
  rw [span,belowAll]
  constructor
  · intro h s l e x hx
    exact h x (List.mem_flatMap.mpr ⟨(s,l,none),e,hx⟩)
  · intro h x hx
    obtain ⟨⟨s,l,a⟩,e,hx⟩ := List.mem_flatMap.mp hx
    cases a with
    | none => exact h s l e x hx
    | some => contradiction

theorem lower {u : X → Nat} {k : Nat} (h : common k u r) :
    ∀ z, minimum r z ≤ u z := by
  apply minimal
  apply (exact_iff ..).mpr
  intro s l a e
  obtain ⟨e,yes⟩ := List.mem_filter.mp e
  obtain ⟨c,_,got⟩ := h s l a e
  cases a with
  | none => contradiction
  | some x => exact cheaper got

/-- Shared price bounds. For positive purchases charge zero everywhere.
    Refusals alone have to be supported by a high enough common charge. -/
theorem common_iff (v : valid r) (o : once r) (k : Nat) :
    (∃ u, common k u r) ↔ span r ≤ k := by
  constructor
  · rintro ⟨u,h⟩
    apply (span_le ..).mpr
    intro s l e x hx
    obtain ⟨c,le,waited⟩ := h _ _ _ e
    exact Nat.le_trans (lower h x) (Nat.le_trans ((leave_iff ..).mp waited x hx) le)
  · intro enough
    have ok : valid (purchases r) :=
      fun _ _ _ e => v _ _ _ (List.mem_filter.mp e).1
    have vacuous : clears (flat S X) (purchases r) :=
      fun _ _ e => False.elim (by have := (List.mem_filter.mp e).2; contradiction)
    have take := (exact_iff ..).mp (sufficient ok (stillOnce o) vacuous)
    refine ⟨minimum r,?_⟩
    intro s l a e
    cases a with
    | none => exact ⟨k,Nat.le_refl _,(leave_iff ..).mpr ((span_le ..).mp enough _ _ e)⟩
    | some x => exact ⟨0,Nat.zero_le _,take _ _ _ (List.mem_filter.mpr ⟨e,rfl⟩)⟩

#print axioms anyRecord
#print axioms common_iff
end OrbitAudit.Stock.Inquiry
