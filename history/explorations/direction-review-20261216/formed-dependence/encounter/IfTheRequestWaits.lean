import StillHereYetSilent

/-! A waiting request can outlast a different encounter, provided the
old call was already made and both ends remain ready. This is a
different convention, made explicit. A break alone is not stored. -/
namespace Composite.Ties.Return
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

def carry (r : Rule) (b : Window H) (e : Call H) : Window H :=
  let u := go r b.1 e
  (u.1,u.2 ∪ ((b.2.erase e ∩ options b.1) ∩ options u.1))

def holding (r : Rule) : Process (Window H) (Call H) where
  step b e t := e ∈ b.2 ∧ enabled b.1.here e.1 e.2 ∧ t = carry r b e

theorem carry_one {r : Rule} {b : Window H} {e : Call H} (h : b.2 = {e}) :
    carry r b e = go r b.1 e := by simp [carry,h]

theorem Forced.under_holding {r : Rule} {b t : Window H} {l : Script H} (a : Forced r b l t) :
    Trace (holding r) b l t := by
  induction a with
  | quiet h => exact .nil _
  | one g v _ ih => exact .cons ⟨by rw [g]; simp,v,(carry_one g).symm⟩ ih

namespace Trial
variable (w : Trial H)
def shortStart (q : H) := go (full false) ((w.side q).put w.board) w.last
def bothHere (q : H) : Window H :=
  ((w.side q).put w.latched,{w.secondPair q,w.answer})
def stayed (q : H) := (w.more q).put w.latched
def withNew (q : H) := (w.more q).put w.finished

variable {w} {q : H} (h : Valid w) (g : w.Added q) (n : w.x*q*q ∉ w.board.here)
include h g

theorem Valid.two_offers :
    (process (full false)).step (w.shortStart q) w.reply (w.bothHere q) ∧
    (holding (full false)).step (w.shortStart q) w.reply (w.bothHere q) := by
  have k := h.off_to_the_side g
  have z : enabled ((w.side q).put w.waiting).here w.reply.1 w.reply.2 :=
    (w.side q).enabled_still h.at_loss.1
  rw [shortStart,h.same_break _ _ k.1]
  exact ⟨⟨mem_singleton_self _,z,(h.by_presence g).symm⟩,
    ⟨mem_singleton_self _,z,(h.by_presence g).symm.trans (carry_one (r := full false)
      (b := ((w.side q).put w.waiting,{w.reply})) (e := w.reply) rfl).symm⟩⟩

theorem Valid.still_can :
    Trace (process (full false)) (w.shortStart q) w.round ((w.side q).put w.finished,∅) := by
  obtain ⟨_,x,u,_⟩ := h.off_to_the_side g
  have v := (h.rest (w.side q) false x u).runs.1
  refine .cons (h.two_offers g).1 ?_
  cases v with
  | cons a m => exact .cons ⟨by simp [bothHere],a.2⟩ m

include n

theorem Valid.kept :
    carry (full false) (w.bothHere q) (w.secondPair q) = (w.stayed q,{w.answer}) := by
  have e : w.answer ≠ w.secondPair q := by
    intro k
    have y : child w.answer ∈ w.board.here := by rw [h.returns]; simp [in_board]
    rw [k] at y
    exact n y
  have z : Ready ((w.side q).put w.latched) w.answer :=
    ⟨mem_singleton_self _,(w.side q).enabled_still h.removes_u.1⟩
  have t : Ready (w.stayed q) w.answer := (h.idle g n).2.2.2.1
  have b : (w.bothHere q).2.erase (w.secondPair q) = {w.answer} := by
    ext p; simp only [bothHere,mem_erase,mem_insert,mem_singleton]; grind
  have m : (w.bothHere q).1 = (w.side q).put w.latched := rfl
  simp only [carry,b,m,h.cut_short g n,empty_union,stayed]
  exact congrArg (Prod.mk (w.stayed q)) (by
    ext p
    simp only [mem_inter,mem_singleton]
    exact ⟨fun a => a.1.1,by rintro rfl; exact ⟨⟨rfl,ready_iff.mp z⟩,ready_iff.mp t⟩⟩)

theorem Valid.the_same_two_actions :
    let word := [w.reply,w.secondPair q]
    Trace (process (full false)) (w.shortStart q) word (w.stayed q,∅) ∧
    Trace (holding (full false)) (w.shortStart q) word (w.stayed q,{w.answer}) ∧
    Trace (holding (full false)) (w.shortStart q) (word ++ [w.answer,w.answer,w.reply])
      (w.withNew q,∅) ∧
    w.x ∉ (w.stayed q).here ∧ w.x*q*q ∈ (w.stayed q).here ∧
    w.x ∈ (w.withNew q).here ∧ w.x*q*q ∈ (w.withNew q).here := by
  have e : w.secondPair q ∈ (w.bothHere q).2 := mem_insert_self ..
  have z : enabled (w.bothHere q).1.here (w.secondPair q).1 (w.secondPair q).2 :=
    (w.side q).enabled_still (h.can_second g.there)
  have a := h.two_offers g
  have y := h.idle g n
  have k : Trace (holding (full false)) (w.shortStart q) [w.reply,w.secondPair q]
      (w.stayed q,{w.answer}) := .cons a.2 (.cons ⟨e,z,(h.kept g n).symm⟩ (.nil _))
  exact ⟨.cons a.1 (.cons ⟨e,z,(h.cut_short g n).symm⟩ (.nil _)),k,
    trace_append_iff.mpr ⟨_,k,y.2.2.2.2.2.under_holding⟩,y.1,y.2.2.1,
    mem_union_left _ h.at_loss.2.1,mem_union_right _ (mem_insert_self ..)⟩

end Trial
end Composite.Ties.Return
