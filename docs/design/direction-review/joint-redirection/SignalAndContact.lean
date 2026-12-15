import KeepTheContact
import TheThirdWay

/-! A mark and a contact take different routes. The initial comparison now only holds back a mark on an attached waiting port. There is no scheduled reactivation or external assignment. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

structure Net (H : Type*) [Group H] [DecidableEq H] where
  site : Scene H
  lit : Marks H
  silent : Finset (Later H)

namespace Net
variable {z : Net H}

def sending (z : Net H) : Scene H :=
  {z.site with later := z.site.later \ z.silent}

def openSite (z : Net H) : Scene H := active z.sending z.lit

/-- At a birth, marks come only through the unmuted waiting ports.
At a withdrawal, ordinary incident signals from the entire scene apply. -/
def send (z : Net H) (e : Call H) :=
  if child e ∈ z.site.here then respond z.site z.lit e else respond z.sending z.lit e

/-- The same local comparison as in pass, but only ports actually
carrying a signal may count towards the first offer. -/
def withhold (z : Net H) (e : Call H) :=
  if e ∈ z.lit ∧ enabled z.site.here e.1 e.2 ∧ child e ∉ z.site.here then
    z.sending.later.filter (fun t => touches t.1 e ∧ restAt z.lit e t.1 ∧
      ¬ keepFor z.sending z.lit e t)
  else ∅

/-- Retain the underlying contacts by ordinary sharing. Keep the tag
on the same waiting port for as long as that port survives. -/
def advance (z : Net H) (e : Call H) : Net H :=
  let r := sharing z.site z.lit e
  ⟨r,z.send e,(z.silent ∩ r.later) ∪ z.withhold e⟩

def after (z : Net H) : Script H → Net H
  | [] => z
  | f::l => after (z.advance f) l

def running (z : Net H) : Script H → Prop
  | [] => True
  | f::l => Lit z.site z.lit f ∧ running (z.advance f) l

def quiet (z : Net H) := ∀ f, ¬ Lit z.site z.lit f

def finished (z : Net H) (l : Script H) := z.running l ∧ (z.after l).quiet

def consistent (z : Net H) :=
  (Settling z.site ∧ z.lit ⊆ z.site.calls) ∨
  ∃ e t, Pending z.site e t ∧ z.lit = z.site.calls

theorem allowed (good : z.consistent) : z.lit ⊆ z.site.calls := by
  rcases good with h|⟨_,_,_,h⟩
  · exact h.2
  exact h.subset

theorem material (good : z.consistent) (h : Lit z.site z.lit e) :
    (z.advance e).site = act z.site e ∧
    (z.advance e).silent = z.silent ∩ (act z.site e).later := by
  have eq : sharing z.site z.lit e = act z.site e := by
    rcases good with ⟨a,_⟩|⟨f,t,a,r⟩
    · exact unchanged_without_waiting a.1 _ _
    exact a.just_one _ r.subset h.1.1
  have none : z.withhold e = ∅ := by
    rw [withhold]
    split
    · apply eq_empty_of_forall_notMem
      intro u k
      obtain ⟨v,r,⟨f,m,g⟩,_⟩ := mem_filter.mp k
      have before : u ∈ z.site.later := (mem_sdiff.mp v).1
      rcases good with ⟨a,_⟩|⟨p,t,a,all⟩
      · rw [a.1] at before; exact notMem_empty _ before
      by_cases same : e = p
      · subst p
        exact (a.2.2.2.2.1 f (all ▸ (mem_erase.mp m).2) (mem_erase.mp m).1).1 _ before g
      exact (a.2.2.2.2.1 e h.1.1 same).1 _ before r
    · rfl
  simp only [advance,eq,none,union_empty,and_self]

theorem noWaiting (a : Settling z.site) (b : z.lit ⊆ z.site.calls)
    (h : Lit z.site z.lit e) :
    (z.advance e).consistent ∧ (z.advance e).openSite = act z.openSite e := by
  obtain ⟨m,_⟩ := material (.inl ⟨a,b⟩) h
  have sent : z.sending = z.site := by simp [scene_eq,sending,a.1]
  have marks : (z.advance e).lit = respond z.site z.lit e := by simp [advance,send,sent]
  have gone : (z.advance e).sending = act z.site e := by
    simp [scene_eq,sending,m,(a.change h.1).1]
  rw [consistent,openSite,openSite,m,marks,gone,sent]
  exact ⟨.inl ⟨a.remains h.1,remainMarked a b h⟩,sameAsActive a b h⟩

end Net

end Composite.Ties.Returns
