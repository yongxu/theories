import WhenChoiceMatters

/-! No freshOrX premise. The first response can also remove
something other than x. Derive the options at that break. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def opens (q : H) := w.v*q*q = w.x
instance (q : H) : Decidable (w.opens q) := by unfold opens; infer_instance

def freshOrX (p : Finset H) :=
  ∀ q ∈ p, w.opens q ∨ w.v*q*q ∉ (w.left p).here

def beyond (p : Finset H) (q : H) : Script H × Scene H :=
  let z := w.retell q
  if w.opens q then ([z.answer,z.answer,z.reply],w.remade p q)
  else ([],born (w.left p) z.reply)

def branch (p : Finset H) (q : H) : Script H :=
  (w.retell q).reply :: (w.beyond p q).1

def after (p : Finset H) (q : H) : Window H := ((w.beyond p q).2,∅)

def finishes (p : Finset H) (i : Bool) (l : Script H) (t : Window H) :=
  Trace (process (full i)) (go (full i) (w.many p) w.last) l t ∧ Stopped t

end Composite.Ties.Return.Trial

namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

omit [DecidableEq H] in
theorem misses_actors {e : Call H} (n : e.1*e.2 ≠ e.2*e.1) :
    ¬touches (child e) e := by
  rintro (a|b)
  · have y : e.2 = 1 := by
      apply mul_left_cancel (a := e.1)
      exact a.symm.trans (mul_one _).symm
    exact n (by rw [y,one_mul,mul_one])
  · have y : e.1 = 1 := by
      apply mul_right_cancel (b := e.2)
      exact b.symm.trans (one_mul _).symm
    exact n (by rw [y,one_mul,mul_one])

theorem cannot_recognize {s : Scene H} {e : Call H} {k : H} (i : Bool)
    (n : ¬touches (child e) e)
    (a : ∀ f ∈ s.parents, touches k f → touches (child e) f ∧ otherEnd k f = child e) :
    ¬eligible i s k e := by
  rintro ⟨_,v⟩
  split at v
  · obtain ⟨g,b,c,u⟩ := v
    rw [(a g b c).2] at u; exact n u
  · obtain ⟨g,b,c⟩ := v
    obtain ⟨d,t,_⟩ := mem_filter.mp b
    exact t (a g d c).1

namespace Trial
variable (w : Trial H)
def strike (q : H) := w.v*q*q
def bounce (y : H) : Call H := (w.x,w.x*y)
def firstOutcome (p : Finset H) (q : H) := act (w.left p) (w.retell q).reply

variable {w} (h : Valid w) {p : Finset H} {q : H}
  (n : w.strike q ≠ w.x)

include h
theorem Valid.separate_ab : w.a ≠ w.b :=
  fun e => h.firstAct (by rw [e])

theorem Valid.not_the_seed (i : Bool) (e : Call H) (s : Scene H)
    (d : s.parents = w.residual) (y : ¬touches (child e) e)
    (m : touches (child e) (w.a,w.b)) :
    ¬eligible i s (otherEnd (child e) (w.a,w.b)) e := by
  have a : ∀ f ∈ s.parents, touches w.a f ∨ touches w.b f → f = (w.a,w.b) := by
    intro f k b
    rw [d] at k
    rcases (w.residual_iff _).mp k with t|⟨v,g,rfl⟩
    · exact t
    obtain ⟨_,_,_,_,z,u⟩ := h.lies_apart g
    exact (b.elim (fun t => t.elim h.separate.1 z) (fun t => t.elim h.separate.2.1 u)).elim
  apply cannot_recognize i y
  intro f k b
  rcases m with x|x
  · have u : w.a = child e := x
    rw [show otherEnd (child e) (w.a,w.b) = w.b by simp [otherEnd,u]] at b ⊢
    rw [a _ k (.inr b)]
    exact ⟨.inl u,by simp [otherEnd,u,show child e ≠ w.b from u ▸ h.separate_ab]⟩
  · have u : w.b = child e := x
    have t : w.a ≠ child e := u ▸ h.separate_ab
    rw [show otherEnd (child e) (w.a,w.b) = w.a by simp [otherEnd,t]] at b ⊢
    rw [a _ k (.inl b)]
    exact ⟨.inr u,by simp [otherEnd,u]⟩

include n
theorem Valid.no_join_here (p : Finset H) :
    joins (w.left p) (w.retell q).reply = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f k
  obtain ⟨a,b⟩ := mem_product.mp k
  obtain ⟨c,u,_⟩ := mem_filter.mp a
  obtain ⟨d,v⟩ := mem_filter.mp b
  have y : f.2 = w.last := mem_singleton.mp d
  rw [y] at v
  have z : w.z = w.strike q := ((in_place ..).mp v).resolve_left (Ne.symm n)
  change touches (w.strike q) f.1 at u
  rw [← z] at u
  have k := h.separate.2.2.2.2.1
  rcases (w.residual_iff _).mp c with t|⟨s,g,t⟩
  · rw [t] at u
    exact h.freshZ (u.elim (fun p => by simp [initial,← show w.a = w.z from p])
      (fun p => by simp [initial,← show w.b = w.z from p]))
  · rw [t] at u
    exact u.elim (Ne.symm k) (h.lies_apart g).2.2.1

theorem Valid.after_first (p : Finset H) :
    (w.firstOutcome p q).calls = ∅ ∧ (w.firstOutcome p q).later = ∅ := by
  unfold firstOutcome act
  split
  · split <;> simp [cut,born,remove,h.no_join_here n,show (w.left p).calls = ∅ from rfl,
      show (w.left p).later = ∅ from rfl]
  · exact ⟨rfl,rfl⟩

end Trial
end Composite.Ties.Return
