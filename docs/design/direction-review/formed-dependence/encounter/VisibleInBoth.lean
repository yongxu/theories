import TwoLivesOfX

/-! A shared contact (y,q) makes y directly perceptible to q
on both paths. No table of the distant products is needed to
tell that the first contact after the break will remove y. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

structure Pairing (q : H) : Prop where
  meets : w.viable q
  member : w.strike q ∈ w.qs
  fresh : w.strike q*q ∉ (w.many {q}).here

def together (q : H) : Call H := (w.strike q,q)
def onDeck (q : H) (recent : Bool) :=
  w.keepIf (w.strike q) recent (born (w.many {q}) (w.together q))
def common (q : H) (qs : List H) : Script H :=
  [w.first] ++ qs.map (fun z => (w.x,z)) ++ [(w.v,q)] ++ [w.together q]
def before (q : H) (recent : Bool) (qs : List H) :=
  w.whenBorn (w.strike q) recent ++ w.common q qs

variable {w} (h : Valid w) {q : H} (k : Pairing w q) (i : Bool)
include k

theorem Pairing.apart : q ≠ w.strike q :=
  fun t => misses_actors (e := (w.retell q).reply) k.meets.next (.inr t)

theorem Pairing.acts : w.strike q*q ≠ q*w.strike q :=
  fun t => k.meets.next (mul_right_cancel
    (t.trans (mul_assoc q (w.v*q) q).symm))

omit k [DecidableEq H] in
theorem before_perm (w : Trial H) (q : H) (qs : List H) :
    (w.before q false qs).Perm (w.before q true qs) :=
  (w.same_contacts _).append_right _

include h

theorem Valid.on_deck {qs : List H} (n : (w.strike q::qs).Nodup)
    (d : (w.strike q::qs).toFinset = w.qs) :
    Planted (w.liveOrigin (w.strike q)) (w.common q qs) (w.onDeck q true) := by
  obtain ⟨u,t⟩ := List.nodup_cons.mp n
  have a := h.grow (done := {w.strike q}) t (fun r b =>
    ⟨by rw [← d];exact List.mem_toFinset.mpr (List.mem_cons.mpr (.inr b)),
      fun z => u (mem_singleton.mp z ▸ b)⟩)
  have e : ({w.strike q} : State H) ∪ qs.toFinset = w.qs := by
    simpa only [List.toFinset_cons,singleton_union] using d
  rw [e] at a
  have v := k.meets.inserts (p := ∅) (notMem_empty _)
  have y : w.many ∅ = w.seedlings w.qs := by simp [many,items,co,seedlings]
  rw [y,insert_empty_eq] at v
  have b : enabled (w.many {q}).here (w.together q).1 (w.together q).2 :=
    ⟨by simp [together,many,bare,now,pool,initial,k.member],
      by simp [together,many,bare,now,pool,initial,k.meets.1],k.acts⟩
  have z : Planted (w.many {q}) [w.together q] (w.onDeck q true) :=
    ⟨⟨b,k.fresh,trivial⟩,by
      have c : child (w.together q) ∉ (w.many {q}).here := k.fresh
      rw [sceneAfter,sceneAfter,act,if_pos b,if_neg c];rfl⟩
  exact (((h.first_with_y k.member).more a).more v).more z

theorem Valid.not_repeated {qs : List H} (n : (w.strike q::qs).Nodup) :
    (w.x,w.strike q) ∉ w.common q qs := by
  have a : (w.x,w.strike q) ≠ w.first := by
    intro e
    have t : touches w.v (w.x,w.strike q) :=
      e.symm ▸ (show touches w.v w.first from (in_place ..).mpr (.inr rfl))
    exact t.elim h.separate.2.2.1 (h.lies_apart k.member).2.2.2.1
  simp [common,a,(List.nodup_cons.mp n).1,together,h.separate.2.2.1,
    Ne.symm (h.lies_apart k.member).1]

theorem Valid.full_preparation {qs : List H} (n : (w.strike q::qs).Nodup)
    (d : (w.strike q::qs).toFinset = w.qs) (recent : Bool) :
    External i (Ties.start w.initial) (w.before q recent qs) (w.onDeck q recent) := by
  apply (h.across_loss k.member i recent).append
  have a := h.on_deck k n d
  cases recent
  · exact (a.no_new_record (h.not_repeated k n)).external rfl rfl i
  · exact a.external rfl rfl i

end Composite.Ties.Return.Trial
