import OneFewerAction
import CoupledOccurrence

/-! Audit the same events and their actual effects, using
CoupledOccurrence from the archive. This is an observer's record.
It creates no additional information for either participant. -/
namespace Composite.Ties.Return
open Finset Generative Generative.CoupledOccurrence
variable {H : Type*} [Group H] [DecidableEq H]

def changed (s : Window H) (_ : Call H) (t : Window H) :=
  decide (t.1.here ≠ s.1.here)

theorem every_change {r : Rule} {b t : Window H} {l : List (Call H × Bool)}
    (a : Trace (described (process r) changed) b l t) :
    ∀ e ∈ l, e.2 = true := by
  induction a with
  | nil => simp
  | @cons s m t f v u _ ih =>
    intro e k
    rcases List.mem_cons.mp k with rfl|p
    · obtain ⟨⟨_,g,rfl⟩,z⟩ := u
      rw [z,changed,decide_eq_true_iff]
      change (act s.1 e.1).here ≠ _
      rw [matter]
      exact ((forced g).mp rfl).1
    · exact ih _ p

namespace Trial
variable (w : Trial H)
def shorter := [(w.reply,true),(w.answer,false),(w.reply,true)]

variable {w} (h : Valid w) (i : Bool)
include h

theorem Valid.silent_attempt :
    Trace (described (immediate (full i)) changed) (shallow (full i) w.board w.last)
      w.shorter (w.finished,∅) := by
  have x : shallow (full i) w.board w.last = (w.waiting,{w.reply}) := by
    rw [shallow,(h.enough _).1,go,h.one_scene.1,h.start_break]; rfl
  have g : shallow (full i) w.waiting w.reply = (w.latched,{w.answer}) := by
    rw [shallow,(h.enough _).2.1,go,h.transfer,h.after_reply]; rfl
  have n : w.latched.here ≠ w.waiting.here :=
    fun a => h.left_at_x.2.2.2.2.1 (a.symm ▸ h.at_loss.2.1)
  have t : w.finished.here ≠ w.merged.here := Ne.symm n
  rw [x]
  refine .cons (m := (w.latched,{w.answer})) ⟨⟨mem_singleton_self _,h.at_loss.1,g.symm⟩,?_⟩
    (.cons (m := (w.merged,{w.reply}))
      ⟨⟨mem_singleton_self _,h.removes_u.1,(h.local_attempt i).symm⟩,?_⟩
      (.cons ⟨⟨mem_singleton_self _,h.renewal.2.2.1,(h.local_last i).symm⟩,?_⟩ (.nil _)))
  · exact (decide_eq_true n).symm
  · simp [changed,h.here_silent.2.1]
  · exact (decide_eq_true t).symm

theorem Valid.in_the_record :
    Trace (immediate (full i)) (shallow (full i) w.board w.last)
      (w.shorter.map Prod.fst) (w.finished,∅) ∧
    (w.answer,false) ∈ w.shorter ∧
    ¬ Trace (described (process (full i)) changed) (w.beginAt (full i))
      w.shorter (w.finished,∅) := by
  let firstTwo := [(w.reply,true),(w.answer,false)]
  obtain ⟨_,a,c⟩ := (described_append_actual_iff
    (past := firstTwo) (future := [(w.reply,true)])).mp (h.silent_attempt i)
  have b : (w.answer,false) ∈ firstTwo := by simp [firstTwo]
  obtain ⟨u,y⟩ := actual_continuation_retains_occurrence a c b
  exact ⟨erase_described_trace u,y,fun e => Bool.false_ne_true (every_change e _ y)⟩

theorem Valid.four_changes :
    ∃ l, Trace (described (process (full i)) changed) (w.beginAt (full i)) l (w.finished,∅) ∧
      l.map Prod.fst = w.round ∧ ∀ e ∈ l, e.2 = true := by
  obtain ⟨l,k,m⟩ := describe_actual_trace (report := changed) (h.without_a_menu i).1
  exact ⟨l,k,m,every_change k⟩

end Trial
end Composite.Ties.Return
