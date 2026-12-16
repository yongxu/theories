import WhatTheReceiverRemembers

/-! Each current recipient keeps its own parents, without a
persistent name for its occurrence. At the sender, a fresh birth
of that addressee can be detected from the sender's incident links. -/
namespace Composite.Ties.Return.Interval
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

def NewAt (s t : Scene H) (k c : H) :=
  ∃ g ∈ (view t {k}).parents \ (view s {k}).parents, touches k g ∧ child g = c

instance (s t : Scene H) (k c : H) : Decidable (NewAt s t k c) := by
  unfold NewAt
  infer_instance

variable {s t : Scene H} {k c : H} {r : Book H} {e f : Call H}

theorem new_iff : NewAt s t k c ↔
    ∃ g ∈ t.parents, g ∉ s.parents ∧ touches k g ∧ child g = c := by
  simp only [NewAt,view,mem_filter,mem_sdiff,mem_singleton,touches]
  grind

theorem only_by_birthing (a : Sound s) :
    NewAt s (act s e) k c ↔ enabled s.here e.1 e.2 ∧
      child e ∉ s.here ∧ touches k e ∧ child e = c := by
  rw [new_iff]
  constructor
  · rintro ⟨g,t,n,v,y⟩
    rw [act] at t
    split at t
    next b =>
      split at t
      · exact (n (mem_filter.mp t).1).elim
      next d =>
        obtain rfl := (mem_insert.mp t).resolve_right n
        exact ⟨b,d,v,y⟩
    · exact (n t).elim
  · rintro ⟨b,d,v,y⟩
    rw [act,if_pos b,if_neg d]
    exact ⟨_,mem_insert_self ..,fun t => d (a.1 _ t).2,v,y⟩

theorem Accurate.present (a : Accurate c s r) (v : SeenBirth k c r) : c ∈ s.here := by
  by_contra b
  obtain ⟨g,m,_⟩ := v
  rw [a.1 b] at m; exact List.not_mem_nil m

omit [DecidableEq H] in
theorem not_about_me (y : c ≠ child e) (b : Bool) :
    SeenBirth k c ((e,b)::r) ↔ SeenBirth k c r := by
  constructor
  · rintro ⟨g,t,v,d⟩
    rcases List.mem_cons.mp t with u|u
    · exact (y (v.symm.trans (congrArg child (congrArg Prod.fst u)))).elim
    · exact ⟨g,u,v,d⟩
  · exact fun ⟨g,t,v,d⟩ => ⟨_,List.mem_cons.mpr (.inr t),v,d⟩

theorem new_means_new (a : Sound s) (n : NewAt s (act s e) k c) :
    c ∉ s.here ∧ c ∈ (act s e).here := by
  obtain ⟨b,x,_,rfl⟩ := (only_by_birthing a).mp n
  rw [act,if_pos b,if_neg x];exact ⟨x,mem_insert_self ..⟩

theorem Accurate.remembers (a : Accurate c s r) (h : Sound s) (k : H) (e : Call H) :
    SeenBirth k c (write c s e r) ↔
      (SeenBirth k c r ∧ c ∈ (act s e).here) ∨ NewAt s (act s e) k c := by
  rw [only_by_birthing h]
  by_cases b : enabled s.here e.1 e.2
  · rw [act,write,if_pos b,if_pos b,Invitation.enter]
    by_cases n : c = child e
    · subst c
      by_cases u : child e ∈ s.here
      · rw [if_pos u,if_pos (show child e = e.1*e.2 from rfl)]
        simp [SeenBirth,show (cut s e).here = s.here.erase (child e) from rfl,u]
      · rw [if_neg u,if_pos (show child e = e.1*e.2 from rfl)]
        have n : ¬ SeenBirth k (child e) r := fun y => u (a.present y)
        simp [u,n,b]
        rcases e with ⟨x,y⟩
        simp [SeenBirth]
    · rw [if_neg (show c ≠ e.1*e.2 from n)]
      have v : c ∈ (act s e).here ↔ c ∈ s.here := by
        rw [matter,Composite.step,if_pos b];exact other _ n
      rw [act,if_pos b] at v
      rw [v]
      have j := not_about_me (k := k) (r := r) n (decide (child e ∉ s.here))
      split
      · rw [j];exact ⟨fun d => .inl ⟨d,a.present d⟩,fun t =>
          t.elim And.left (fun u => (n u.2.2.2.symm).elim)⟩
      · exact ⟨fun d => .inl ⟨d,a.present d⟩,fun t =>
          t.elim And.left (fun u => (n u.2.2.2.symm).elim)⟩
  · rw [act,write,if_neg b,if_neg b]
    exact ⟨fun d => .inl ⟨d,a.present d⟩,fun t => t.elim And.left (fun u => (b u.1).elim)⟩

end Composite.Ties.Return.Interval
