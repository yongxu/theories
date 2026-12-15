import WhatSufficesForTwo

/-! Two unknown outcomes in the same stock before a later question
is announced. A record is any function of those earlier answers. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

abbrev History := Bool × Bool
def bit (h : History) (i : Bool) := if i then h.2 else h.1
def options (g : Bool → G) : State G := {g false,g true}
def delivered (s : State G) (g : Bool → G) (h : History) :=
  s ∪ ((options g).filter fun x => (x = g false ∧ h.1) ∨ (x = g true ∧ h.2))

structure Two (s : State G) (g : Bool → G) : Prop where
  origins : Alternatives s (options g)
  distinct : g false ≠ g true
  spare : ∀ i, ∃ r ∈ actsWith s (g (!i)), r ∉ actsWith s (g i)

omit [Group G] in
theorem member (g : Bool → G) (i : Bool) : g i ∈ options g := by
  cases i <;> simp [options]

omit [Group G] in
theorem inRange (s : State G) (g : Bool → G) (h : History) :
    between s (options g) (delivered s g h) :=
  ⟨subset_union_left,union_subset_union (Subset.refl _) (filter_subset ..)⟩

theorem atHand (d : Two s g) (h : History) (i : Bool) :
    g i ∈ delivered s g h ↔ bit h i = true := by
  have absent : g i ∉ s := fun m => disjoint_left.mp d.origins.apart m (member g i)
  rw [delivered,mem_union,or_iff_right absent,mem_filter,and_iff_right (member g i)]
  cases i <;> simp [bit,d.distinct,Ne.symm d.distinct]

def classOf (s : State G) (g : Bool → G) (f : History → B) (b : B) (t : State G) :=
  ∃ h, f h = b ∧ t = delivered s g h

omit [Group G] in
theorem confines (f : History → B) (b : B) (t : State G) (h : classOf s g f b t) :
    between s (options g) t := by
  obtain ⟨i,_,rfl⟩ := h
  exact inRange _ _ i

def informed (s : State G) (g : Bool → G) (P : Bool → State G) (R : State G)
    (f : History → B) :=
  ∃ D : B → Bool → Plan G, ∀ h i, meets (P i) R (delivered s g h) (g i) (D (f h) i)

theorem byClass (d : Two s g) {protect : Bool → State G} (sub : ∀ i, protect i ⊆ s)
    (last : R ⊆ s) :
    informed s g protect R f ↔ ∀ b i,
      criterion s (options g) (protect i) R (classOf s g f b) (g i) := by
  have both := fun (b : B) (i : Bool) =>
    twoAttempts d.origins (member _ i) (sub i) last (confines f b)
  constructor
  · rintro ⟨D,use⟩ b i
    refine (both b i).mp ⟨D b i,?_⟩
    rintro _ ⟨h,rfl,rfl⟩;exact use h i
  intro all
  choose D good using (fun b i => (both b i).mpr (all b i))
  exact ⟨D,fun h i => good _ i _ ⟨h,rfl,rfl⟩⟩

def own (s : State G) (g : Bool → G) (i : Bool) := actsWith s (g i)
theorem ownSub (s : State G) (g : Bool → G) (i : Bool) : own s g i ⊆ s := filter_subset ..

theorem otherBit (i : Bool) {w : G} (hw : w ∈ options g)
    {r : G} (hr : r ∈ actsWith s w) (risk : r ∉ own s g i) : w = g (!i) := by
  have ne : w ≠ g i := fun e => risk (show r ∈ actsWith s (g i) from e ▸ hr)
  rcases mem_insert.mp hw with eq|eq
  · cases i
    · exact (ne eq).elim
    exact eq
  have eq := mem_singleton.mp eq
  cases i
  · exact eq
  exact (ne eq).elim

end JointDecision.Attempts.Futures.Handoff.Several
