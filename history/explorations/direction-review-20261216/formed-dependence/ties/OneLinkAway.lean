import WhereItCameFrom

/-! Composite.step uses global membership to distinguish a birth from
a withdrawal. Check precisely where the same distinction can be read
on the incident links. Absence on the incident list is not in general
evidence of absence from the world. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}

def pair (e : Call H) : State H := {e.1,e.2}
def family (e : Call H) : State H := insert (child e) (pair e)
def ends (t : Later H) : State H := {t.1,t.2.2}

/-- A view includes all incident links, their orientations and their
participants, but no report of the other links at the far ends. -/
def view (s : Scene H) (m : State H) : Scene H where
  here := m ∩ s.here
  parents := s.parents.filter (fun f => f.1 ∈ m ∨ f.2 ∈ m ∨ child f ∈ m)
  cuts := s.cuts.filter (fun f => f.1 ∈ m ∨ f.2 ∈ m)
  calls := s.calls.filter (fun f => f.1 ∈ m ∨ f.2 ∈ m)
  later := s.later.filter (fun f => f.1 ∈ m ∨ f.2.2 ∈ m)

def names (u : Scene H) : State H :=
  u.here ∪ u.parents.biUnion family ∪ u.cuts.biUnion pair ∪
    u.calls.biUnion pair ∪ u.later.biUnion ends

def near (s : Scene H) (m : State H) := names (view s m)
def one (s : Scene H) (e : Call H) := near s (pair e)
def two (s : Scene H) (e : Call H) := near s (one s e)

theorem inside (a : Sound s) (m : State H) : near s m ⊆ s.here := by
  have pair_ok {x : H} {f : Call H} (h : Has s.here f) (b : x ∈ pair f) : x ∈ s.here := by
    rw [pair,mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact h.1
    · exact h.2
  intro x h
  simp only [near,names,view,mem_union,mem_inter,mem_biUnion,mem_filter] at h
  rcases h with (((⟨_,u⟩|⟨f,⟨b,_⟩,c⟩)|⟨f,⟨b,_⟩,c⟩)|⟨f,⟨b,_⟩,c⟩)|⟨f,⟨b,_⟩,c⟩
  · exact u
  · obtain ⟨k,t⟩ := a.1 _ b
    rcases mem_insert.mp c with rfl|z
    · exact t
    · exact pair_ok k z
  · exact pair_ok (a.2.1 _ b) c
  · exact pair_ok (a.2.2.1 _ b) c
  · obtain ⟨k,t⟩ := a.2.2.2 _ b
    rw [ends,mem_insert,mem_singleton] at c
    rcases c with rfl|rfl
    · exact k
    · exact t

/-- Permission to use the first neighborhood for the product test
along a specified history. All other choices of actual external
operands still need to be supplied. -/
def Visible (s : Scene H) (e : Call H) :=
  enabled s.here e.1 e.2 → child e ∈ s.here → child e ∈ one s e

instance (s : Scene H) (e : Call H) : Decidable (Visible s e) := by unfold Visible; infer_instance

def incident (s : Scene H) (e : Call H) : Scene H :=
  if enabled s.here e.1 e.2 then
    if child e ∈ one s e then cut s e else born s e
  else s

theorem local_iff (h : Sound s) (a : enabled s.here e.1 e.2) :
    Visible s e ↔ (child e ∈ one s e ↔ child e ∈ s.here) :=
  ⟨fun k => ⟨fun p => inside h _ p,k a⟩,fun k _ => k.mpr⟩

theorem same_action (h : Sound s) (k : Visible s e) : incident s e = act s e := by
  unfold incident act
  split
  next a => simp only [(local_iff h a).mp k]
  · rfl

def VisiblePath (s : Scene H) : Script H → Prop
  | [] => True
  | p::l => Visible s p ∧ VisiblePath (act s p) l

def throughLinks (s : Scene H) : Script H → Scene H
  | [] => s
  | p::l => throughLinks (incident s p) l

theorem same_path {l : Script H} (h : Sound s) (k : VisiblePath s l) :
    throughLinks s l = sceneAfter s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨v,t⟩ := k
    rw [throughLinks,same_action h v,sceneAfter,ih (live_act h e) t]

theorem visible_append (s : Scene H) (l r : Script H) :
    VisiblePath s (l ++ r) ↔ VisiblePath s l ∧ VisiblePath (sceneAfter s l) r := by
  induction l generalizing s with
  | nil => simp [VisiblePath,sceneAfter]
  | cons e l ih => simp only [List.cons_append,VisiblePath,sceneAfter,ih,and_assoc]

end Composite.Ties
