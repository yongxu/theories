import WhoWasThereThisTime
import JustTheLiveBirths

/-! A closed response with only the inventory, live births, and
the pulse that is arriving. There is no dependence on choosing a
particular order after the supplied contact. -/
namespace Composite.Ties.Return
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Net H} {e f : Call H} {t : Pulse H}

theorem single_pulse (l : Script H) (a : enabled s.1 e.1 e.2) :
    Trace nearProcess (s,{e}) (f::l) t ↔
      f = e ∧ Trace nearProcess (react s e) l t := by
  rw [trace_cons_iff]
  constructor
  · rintro ⟨_,⟨m,_,rfl⟩,k⟩
    obtain rfl := mem_singleton.mp m
    exact ⟨rfl,k⟩
  · rintro ⟨rfl,k⟩
    exact ⟨_,⟨mem_singleton_self _,a,rfl⟩,k⟩

theorem no_pulse (l : Script H) :
    Trace nearProcess (s,∅) l t ↔ l = [] ∧ t = (s,∅) := by
  constructor
  · intro a
    cases a with
    | nil => exact ⟨rfl,rfl⟩
    | cons k _ => exact (notMem_empty _ k.1).elim
  · rintro ⟨rfl,rfl⟩; exact .nil _

namespace Trial
variable {w : Trial H} (h : Valid w) {q : H} (k : Pairing w q) (recent : Bool)
include h k

theorem Valid.local_preparation {qs : List H} (n : (w.strike q::qs).Nodup)
    (d : (w.strike q::qs).toFinset = w.qs) :
    prepareNet (w.initial,∅) (w.before q recent qs) (net (w.onDeck q recent)) ∧
    Made (w.onDeck q recent) :=
  (h.full_preparation k false n d recent).local_path (from_empty _ [])

theorem Valid.throughout :
    Made (w.onDeck q recent) ∧ Made (w.edge q recent) ∧ Made (w.apart q) := by
  let qs := (w.qs.erase (w.strike q)).toList
  have n : (w.strike q::qs).Nodup := by
    rw [List.nodup_cons]; exact ⟨by simp [qs],Finset.nodup_toList _⟩
  have d : (w.strike q::qs).toFinset = w.qs := by simp [qs,insert_erase k.member]
  have u := (h.local_preparation k recent n d).2
  have t : Made (w.edge q recent) := h.deck_clears k recent ▸ u.after w.last
  exact ⟨u,t,h.no_historical_difference k recent ▸ t.after (w.retell q).reply⟩

theorem Valid.local_opening :
    react (net (w.onDeck q recent)) w.last =
      (net (w.edge q recent),{(w.retell q).reply}) := by
  have p : asScene (net (w.onDeck q recent)) = w.onDeck q recent := by
    obtain ⟨a,b,c⟩ := w.empty_deck q recent
    exact (scene_eq ..).mpr ⟨rfl,rfl,a.symm,b.symm,c.symm⟩
  have m : Visible (asScene (net (w.onDeck q recent))) w.last := by
    rw [p]; exact (h.earlier_break k recent).2.2
  have y : wake (full false) (w.onDeck q recent) w.last = {(w.retell q).reply} :=
    congrArg Prod.snd (h.common_opening k recent false)
  obtain ⟨a,b,c⟩ := w.empty_deck q recent
  rw [only_immediate _ _ a b c] at y
  rw [(h.throughout k recent).1.direct m,h.deck_clears k,y]

theorem Valid.local_difference :
    react (net (w.edge q recent)) (w.retell q).reply =
      (net (w.apart q),w.gift q recent) := by
  rw [(h.throughout k recent).2.1.direct (h.still_happens k recent).2.2,
    h.no_historical_difference k,h.in_time k]

theorem Valid.local_final :
    react (net (w.apart q)) (w.bounce (w.strike q)) = (net (w.restored q),∅) := by
  have n := (h.could_interact k).2
  have b : enabled (w.apart q).here (w.bounce (w.strike q)).1 (w.bounce (w.strike q)).2 :=
    (h.could_interact k).1
  have a : Visible (asScene (net (w.apart q))) (w.bounce (w.strike q)) :=
    fun _ t => (n t).elim
  rw [(h.throughout k true).2.2.direct a,no_birth_trigger _ n,act,if_pos b,if_neg n]
  rfl

theorem Valid.local_exact (l : Script H) (t : Pulse H) :
    let f := (w.retell q).reply
    let u := w.bounce (w.strike q)
    let b := react (net (w.onDeck q recent)) w.last
    Trace nearProcess b l t ↔
      (l = [] ∧ t = b) ∨
      (l = [f] ∧ t = (net (w.apart q),w.gift q recent)) ∨
      (recent = true ∧ l = [f,u] ∧ t = (net (w.restored q),∅)) := by
  dsimp only
  rw [h.local_opening k]
  cases l with
  | nil => rw [trace_nil_iff,eq_comm];simp only [reduceCtorEq];tauto
  | cons z l =>
    have a : enabled (net (w.edge q recent)).1 (w.retell q).reply.1 (w.retell q).reply.2 :=
      (h.still_happens k recent).1
    rw [single_pulse _ a,h.local_difference k]
    cases recent
    · rw [show w.gift q false = ∅ from rfl,no_pulse]
      simp only [List.cons.injEq,List.cons_ne_nil,Bool.false_eq_true]; tauto
    rw [show w.gift q true = {w.bounce (w.strike q)} from rfl]
    cases l with
    | nil => simp [trace_nil_iff,eq_comm]
    | cons v l =>
      have k₁ : enabled (net (w.apart q)).1 (w.bounce (w.strike q)).1
          (w.bounce (w.strike q)).2 := (h.could_interact k).1
      rw [single_pulse _ k₁,h.local_final k,no_pulse]
      simp only [List.cons.injEq,List.cons_ne_nil]; tauto

end Trial
end Composite.Ties.Return
