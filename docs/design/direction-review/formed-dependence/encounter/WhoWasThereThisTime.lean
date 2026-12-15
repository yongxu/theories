import AfterTLeaves

/-! The histories converge to the very same scene as t disappears.
What was done at that instant still differs. There is no choice of
order, no silent insertion and no need for a lookup beyond a first
incident view for any product in these two responses. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def gift (q : H) (recent : Bool) : Marks H :=
  if recent then {w.bounce (w.strike q)} else ∅
def restored (q : H) := born (w.apart q) (w.bounce (w.strike q))
def fromHere (q : H) (recent i : Bool) := go (full i) (w.onDeck q recent) w.last

variable {w} (h : Valid w) {q : H} (k : Pairing w q) (recent i : Bool)
include h k

theorem Valid.in_time :
    departing i (w.edge q recent) (w.retell q).reply = w.gift q recent := by
  obtain ⟨a,b,_⟩ := h.still_happens k recent
  have n : child (w.retell q).reply = w.strike q := rfl
  obtain ⟨u,_,_,_,x,y⟩ := h.lies_apart k.member
  have m : otherEnd (w.strike q) (w.x,w.strike q) = w.x := by simp [otherEnd,Ne.symm u]
  have v : substitute (w.strike q) (w.x,w.strike q) = w.bounce (w.strike q) := by
    simp [substitute,m,Ne.symm u,place,bounce,child]
  ext f
  rw [only_at_the_break,h.no_historical_difference k recent]
  constructor
  · rintro ⟨_,_,_,g,c,t,e,rfl⟩
    rw [n] at t e ⊢
    rcases mem_insert.mp c with rfl|c
    · rw [show otherEnd (w.strike q) (w.together q) = q by simp [together,otherEnd]] at e
      exact (e.1 (.inr rfl)).elim
    obtain ⟨d,r⟩ := (w.kept_iff ..).mp c
    rcases (w.residual_iff ..).mp d with rfl|⟨s,_,rfl⟩
    · exact (t.elim (Ne.symm x) (Ne.symm y)).elim
    have l : s = w.strike q := t.resolve_left (Ne.symm u)
    subst s
    have p := r.resolve_right (not_not.mpr rfl)
    simp [gift,p,v]
  · unfold gift
    split
    next p =>
      rw [mem_singleton]
      rintro rfl
      have r : (w.x,w.strike q) ∈ (w.edge q recent).parents :=
        mem_insert_of_mem ((w.kept_iff ..).mpr
          ⟨(w.residual_iff ..).mpr (.inr ⟨_,k.member,rfl⟩),.inl p⟩)
      exact ⟨a,b,(h.could_interact k).1,_,r,.inr rfl,by rw [n,m]; exact h.by_current_x k _ _,v⟩
    · exact fun t => (notMem_empty _ t).elim

theorem Valid.one_difference :
    go (full i) (w.edge q recent) (w.retell q).reply = (w.apart q,w.gift q recent) := by
  have c : options (w.apart q) = ∅ := rfl
  simp [go,wake,full,h.in_time k,h.no_historical_difference k,c,
    no_signal (s := w.edge q recent) (w.retell q).reply rfl]

theorem Valid.restoring :
    go (full i) (w.apart q) (w.bounce (w.strike q)) = (w.restored q,∅) ∧
    (w.restored q).here = (w.edge q recent).here ∧
    w.strike q ∈ (w.restored q).here := by
  have a : enabled (w.apart q).here (w.bounce (w.strike q)).1 (w.bounce (w.strike q)).2 :=
    (h.could_interact k).1
  have z : w.strike q ∈ (w.richness q).erase w.v := (h.still_happens k recent).2.1
  have n := (h.could_interact k).2
  have d : (w.restored q).here = (w.edge q recent).here := by
    rw [restored,born]
    exact (congrArg (fun v => insert v (w.apart q).here) (h.twin k.member).1).trans
      (insert_erase z)
  refine ⟨?_,d,d.symm ▸ (show w.strike q ∈ (w.edge q recent).here from z)⟩
  rw [go,new_birth _ _ _ n,act,if_pos a,if_neg n]
  simp [restored,born,options,show (w.apart q).calls = ∅ from rfl,show (w.apart q).later = ∅ from rfl]

theorem Valid.takes_or_stops :
    let f := (w.retell q).reply
    Forced (full i) (w.fromHere q false i) [f] (w.apart q,∅) ∧
    Forced (full i) (w.fromHere q true i) [f,w.bounce (w.strike q)] (w.restored q,∅) ∧
    w.strike q ∉ (w.apart q).here ∧ w.strike q ∈ (w.restored q).here := by
  dsimp only [fromHere]
  rw [h.common_opening k,h.common_opening k]
  refine ⟨.one rfl (h.still_happens k false).1 ?_,
    .one rfl (h.still_happens k true).1 ?_,notMem_erase _ _,(h.restoring k true i).2.2⟩
  · rw [h.one_difference k];exact .quiet rfl
  · rw [h.one_difference k]
    refine .one rfl (h.could_interact k).1 ?_
    rw [(h.restoring k true i).1]; exact .quiet rfl

end Composite.Ties.Return.Trial
