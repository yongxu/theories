import BeforeAnyRequest
import WhoWillTakeOver

/-! Reuse the exact input script and even the more informative
private book of births/deletions. In the constructed history
v,k meet only after all candidates have been encountered by x. -/
namespace Composite.Ties.Return
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {l : Script H}

theorem Plant.events_eq (a : Plant s l) :
    events s.here l = l.map (fun e => (e,true)) := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rcases f with ⟨x,y⟩
    obtain ⟨m,b,n⟩ := a
    have p : x*y ∉ s.here := b
    have k := ih n
    rw [matter] at k
    simp [events,m,p,k]

namespace Trial
open Composite.Invitation.Rejoin
variable {w : Trial H} (h : Valid w)
def diary (w : Trial H) (qs : List H) : Book H :=
  readAt w.x [] (events w.initial (w.prepare qs ++ [w.last]))

include h

theorem Valid.initial_script (qs : List H) :
    w.front qs ++ [w.last] = sender w.a w.b w.x w.k qs w.d := by
  obtain ⟨_,_,v,z⟩ := derived h.enter h.leave h.later h.parent
  unfold front first last
  rw [v,z]; rfl

theorem Valid.entries {qs : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs) :
    events w.initial (w.prepare qs ++ [w.last]) =
      (w.front qs).map (fun f => (f,true)) ++ [((w.v,w.k),true),(w.last,false)] := by
  have a := h.prepared n d
  have b : run w.initial (w.prepare qs) = w.board.here := by
    rw [← show (Ties.start w.initial).here = w.initial from rfl,← same_matter,a.2]
  have e : events w.board.here [w.last] = [(w.last,false)] := by
    have p : w.last.1 * w.last.2 ∈ w.board.here := h.last_ready.2.1
    have z : ∀ f : Call H, enabled w.board.here f.1 f.2 → f.1*f.2 ∈ w.board.here →
        events w.board.here [f] = [(f,false)] := by
      rintro ⟨x,y⟩ a u
      simp [events,a,u]
    exact z _ h.last_ready.1 p
  have c : events w.initial (w.prepare qs) = (w.prepare qs).map (fun f => (f,true)) :=
    a.1.events_eq
  rw [events_append,b,c,e,prepare,List.map_append]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem Valid.private_record {qs : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs) :
    w.diary qs = readAt w.x [] ((w.front qs).map (fun f => (f,true)) ++ [(w.last,false)]) := by
  have x := Ne.symm h.separate.2.2.1
  have u := Ne.symm h.separate.2.2.2.2.2.2.2.1
  have k := Ne.symm (h.lies_apart h.selected).1
  rw [diary,h.entries n d,read_append,read_append (i := w.x) (r := [])]
  simp [readAt,Composite.Invitation.enter,h.parent,Ne.symm x,u,k]

theorem Valid.verdict (q : H) :
    (output w.d w.x w.z q * q = w.x ↔ q*q = w.k*w.k) ∧
    (output w.d w.x w.z q = w.u ↔ q = w.k) :=
  two_questions h.enter h.leave h.later h.parent q

theorem Valid.incompatible {v : Trial H} (g : Valid v) {qs : List H}
    (n : qs.Nodup) (d : qs.toFinset = w.qs) (m : qs.toFinset = v.qs)
    (x : v.x = w.x) (same : v.front qs = w.front qs)
    (last : v.last = w.last) (k : v.k ≠ w.k)
    (choose : Script H → Book H → H) :
    let result := fun t : Trial H => output t.d t.x t.z
      (choose (t.front qs ++ [t.last]) (t.diary qs))
    ¬ (result w = w.u ∧ result v = v.u) := by
  have a : v.diary qs = w.diary qs := by
    rw [g.private_record n m,h.private_record n d,same,x,last]
  dsimp only
  rw [(h.verdict _).2,(g.verdict _).2,a,same,last]
  exact fun u => k (u.2.symm.trans u.1)

end Trial
end Composite.Ties.Return
