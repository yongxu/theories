import WhenItTurnsAround

/-! All collisions in this family. The identity of the dependency
at the instant of the first loss picks the length of the response.
The family of participating births need not exhaust the candidates. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def restOf (p : Finset H) (q : H) : Script H × Scene H :=
  if w.opens q then w.beyond p q
  else if w.strike q ∈ w.qs then ([w.bounce (w.strike q)],w.flipped p q)
  else ([],w.firstOutcome p q)

def course (p : Finset H) (q : H) := (w.retell q).reply :: (w.restOf p q).1
def endpoint (p : Finset H) (q : H) : Window H := ((w.restOf p q).2,∅)

variable {w} (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q)
  {q : H} (b : q ∈ p) (i : Bool)
include h g b

theorem Valid.which_rest :
    Forced (full i) (go (full i) (w.left p) (w.retell q).reply)
      (w.restOf p q).1 (w.endpoint p q) := by
  simp only [endpoint,restOf]
  split
  next m =>
    rw [beyond,if_pos m]
    exact h.matches g b i m
  next u =>
    split
    next k => exact h.peers_only (g q b) b i k
    next k => exact (h.gain_or_loss (g q b) b i u k).1

theorem Valid.available :
    w.finishes p i (w.course p q) (w.endpoint p q) := by
  have a := (h.which_rest g b i).runs
  refine ⟨?_,a.2⟩
  rw [h.at_once g]
  exact .cons (h.has_step g b i) a.1

omit b in
theorem Valid.complete_range (l : Script H) (t : Window H) :
    w.finishes p i l t ↔
      (p = ∅ ∧ l = [] ∧ t = (w.left p,∅)) ∨
      ∃ q ∈ p, l = w.course p q ∧ t = w.endpoint p q := by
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
      obtain ⟨rfl,rfl⟩ := (h.which_rest g c i).finished v u
      exact .inr ⟨q,c,rfl,rfl⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨q,c,rfl,rfl⟩)
    · refine ⟨?_,rfl⟩
      rw [h.at_once g,show w.newcomers ∅ = ∅ from image_empty _]
      exact .nil _
    · exact h.available g c i

theorem Valid.actual_value :
    let t := (w.endpoint p q).1.here
    let k := (w.course p q).length
    (t = (w.left p).here ↔ w.strike q = w.x ∨ w.strike q ∈ w.qs) ∧
    (k = 4 ↔ w.strike q = w.x) ∧
    (k = 2 ↔ w.strike q ∈ w.qs) ∧
    (k = 1 ↔ t ≠ (w.left p).here) ∧ w.x ∈ t := by
  have x : w.x ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  have z : w.opens q ↔ w.strike q = w.x := Iff.rfl
  by_cases a : w.strike q = w.x
  · have n := h.separate.2.2.2.1
    have k : (w.remade p q).here = (w.left p).here := rfl
    simp [endpoint,restOf,course,beyond,z,a,k,x,n]
  by_cases c : w.strike q ∈ w.qs
  · have y := (h.another_turn (g q b) b true c).2.1
    simp [endpoint,restOf,course,z,a,c,y,x]
  obtain ⟨e,m⟩ := (h.gain_or_loss (g q b) b true a c).2
  have v : w.x ∈ (w.firstOutcome p q).here := e.symm ▸ ((other _ (Ne.symm a)).mpr x)
  simp [endpoint,restOf,course,z,a,c,m,v]

omit b in
theorem Valid.returns_exactly :
    (∀ l t, w.finishes p i l t → t.1.here = (w.left p).here) ↔
      ∀ q ∈ p, w.v*q*q ∈ insert w.x w.qs := by
  constructor
  · intro m q c
    exact mem_insert.mpr ((h.actual_value g c).1.mp (m _ _ (h.available g c i)))
  · intro m l t k
    rcases (h.complete_range g i l t).mp k with ⟨_,_,rfl⟩|⟨q,c,_,rfl⟩
    · rfl
    · exact (h.actual_value g c).1.mpr (mem_insert.mp (m _ c))

omit b in
theorem Valid.all_finite (l : Script H)
    (a : Feasible (process (full i)) (go (full i) (w.many p) w.last) l) :
    l.length ≤ 4 := by
  obtain ⟨t,u⟩ := a
  rw [h.at_once g] at u
  cases u with
  | nil => simp
  | @cons _ _ _ e k s r =>
    obtain ⟨y,_,rfl⟩ := s
    obtain ⟨q,c,rfl⟩ := mem_image.mp y
    have n := ((h.which_rest g c i).exact k).mp ⟨_,r⟩
    have m : (w.restOf p q).1.length ≤ 3 := by
      unfold restOf beyond
      split_ifs <;> simp
    exact Nat.succ_le_succ (n.length_le.trans m)

end Composite.Ties.Return.Trial
