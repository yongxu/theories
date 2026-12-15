import WhenChoiceMatters

/-! Classify every nonempty maximal response. If the new product
would coincide with a third existing item, other outcomes are
possible and are deliberately outside this classification. -/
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

variable {w} (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q)
  (z : w.freshOrX p) {q : H} (b : q ∈ p) (i : Bool)
include h g z b

theorem Valid.what_follows :
    Forced (full i) (go (full i) (w.left p) (w.retell q).reply)
      (w.beyond p q).1 (w.after p q) := by
  rw [after,beyond]
  split
  next a => exact h.matches g b i a
  next a =>
    rw [(h.begins_another g b i ((z q b).resolve_left a)).1]
    exact .quiet rfl

theorem Valid.real_branch : w.finishes p i (w.branch p q) (w.after p q) := by
  have a := (h.what_follows g z b i).runs
  refine ⟨?_,a.2⟩
  rw [h.at_once g]
  exact .cons (h.has_step g b i) a.1

theorem Valid.return_test :
    ((w.after p q).1.here = (w.left p).here ↔ w.opens q) ∧
    ((w.branch p q).length = 4 ↔ w.opens q) ∧
    ((w.branch p q).length = 1 ↔ ¬w.opens q) ∧
    w.x ∈ (w.after p q).1.here := by
  have x : w.x ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  by_cases m : w.opens q
  · simp only [after,beyond,branch,if_pos m]; simp [m,show (w.remade p q).here = (w.left p).here from rfl,x]
  · have v := (h.begins_another g b true ((z q b).resolve_left m)).2
    simp [after,beyond,branch,m,v.1,v.2]

omit b in
theorem Valid.every_end (l : Script H) (t : Window H) :
    w.finishes p i l t ↔
      (p = ∅ ∧ l = [] ∧ t = (w.left p,∅)) ∨
      ∃ q ∈ p, l = w.branch p q ∧ t = w.after p q := by
  constructor
  · rintro ⟨a,u⟩
    rw [h.at_once g] at a
    cases a with
    | nil =>
      have f : p = ∅ := Finset.image_eq_empty.mp u
      exact .inl ⟨f,rfl,by rw [show w.newcomers p = ∅ from u]⟩
    | @cons _ _ _ e k s v =>
      obtain ⟨y,_,rfl⟩ := s
      obtain ⟨q,c,rfl⟩ := mem_image.mp y
      obtain ⟨rfl,rfl⟩ := (h.what_follows g z c i).finished v u
      exact .inr ⟨q,c,rfl,rfl⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨q,c,rfl,rfl⟩)
    · refine ⟨?_,rfl⟩
      rw [h.at_once g,show w.newcomers ∅ = ∅ from image_empty _]
      exact .nil _
    · exact h.real_branch g z c i

omit b in
theorem Valid.same_material_iff :
    (∀ l t, w.finishes p i l t → t.1.here = (w.left p).here) ↔
      ∀ q ∈ p, q*q = w.k*w.k := by
  have k : ∀ q, w.opens q ↔ q*q = w.k*w.k := by
    intro q
    have v : w.v*w.k*w.k = w.x := by rw [h.parent,h.later]
    unfold opens
    rw [← v,mul_assoc,mul_assoc,mul_right_inj]
  constructor
  · exact fun a q c => (k q).mp ((h.return_test g z c).1.mp (a _ _ (h.real_branch g z c i)))
  · intro d l t a
    rcases (h.every_end g z i _ _).mp a with ⟨_,_,rfl⟩|⟨q,c,_,rfl⟩
    · rfl
    · exact (h.return_test g z c).1.mpr ((k q).mpr (d q c))

end Composite.Ties.Return.Trial
