import AtTheSameBreak

/-! A choice is made by the actual encounter. The unchosen pairs
remain materially enabled. Their immediate requests are not queued.
If the chosen product is new, the response stops after that birth. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def aside (p : Finset H) (q : H) : Surround H := ⟨w.items (p.erase q),∅⟩
def remade (p : Finset H) (q : H) : Scene H :=
  ⟨(w.left p).here,{(w.retell q).reply,(w.retell q).answer},∅,∅,∅⟩

variable {w} (h : Valid w) {p : Finset H} (g : ∀ q ∈ p, w.viable q)
  {q : H} (b : q ∈ p) (i : Bool)
include g b

omit b in
theorem held_apart : (w.aside p q).Free w.x ∧ (w.aside p q).Free (w.v*q) := by
  constructor
  · refine ⟨?_,by simp [aside]⟩
    intro t
    obtain ⟨r,k,m⟩ := mem_image.mp t
    exact (g r (mem_erase.mp k).2).outside.1 m
  · refine ⟨?_,by simp [aside]⟩
    intro t
    obtain ⟨r,k,m⟩ := mem_image.mp t
    exact (mem_erase.mp k).1 (mul_left_cancel m)

theorem same_wait :
    w.left p = (w.aside p q).put (w.retell q).waiting := by
  have n : w.v ∉ w.items (p.erase q) := by
    intro k
    obtain ⟨r,m,t⟩ := mem_image.mp k
    exact (g r (mem_erase.mp m).2).outside.2.1 t
  have k : (w.many p).here = (w.retell q).board.here ∪ (w.aside p q).items := by
    change w.now w.qs ∪ w.items p = insert (w.v*q) (w.now w.qs) ∪ w.items (p.erase q)
    have z : w.items p = insert (w.v*q) (w.items (p.erase q)) := by
      unfold items; rw [← image_insert,insert_erase b]
    rw [z,union_insert,insert_union]
  apply (scene_eq ..).mpr
  refine ⟨?_,by simp [left,Surround.put,aside,waiting,residual,retell,shoots],rfl,rfl,rfl⟩
  rw [left]
  simp only [k,erase_union_distrib,erase_eq_of_notMem (show w.v ∉ (w.aside p q).items from n)]
  rfl

theorem same_finish :
    (w.aside p q).put (w.retell q).finished = w.remade p q := by
  apply (scene_eq ..).mpr
  refine ⟨?_,by simp [Surround.put,aside,finished,remade],rfl,rfl,rfl⟩
  rw [remade,same_wait g b]; rfl

include h

theorem Valid.has_step :
    (process (full i)).step (w.left p,w.newcomers p) (w.retell q).reply
      (go (full i) (w.left p) (w.retell q).reply) :=
  ⟨mem_image.mpr ⟨_,b,rfl⟩,h.can_enter (g q b) b,rfl⟩

theorem Valid.matches (m : w.v*q*q = w.x) :
    let z := w.retell q
    Forced (full i) (go (full i) (w.left p) z.reply)
      [z.answer,z.answer,z.reply] (w.remade p q,∅) := by
  obtain ⟨x,u⟩ := held_apart (q := q) g
  have k := (h.retarget (g q b)).mpr m
  rw [same_wait g b,← same_finish g b]
  exact k.after_choice _ _ x u (k.no_added_links _ _ rfl)

theorem Valid.also_returns (m : w.v*q*q = w.x) :
    Trace (process (full i)) (go (full i) (w.many p) w.last)
      (w.retell q).round (w.remade p q,∅) := by
  rw [h.at_once g]
  exact .cons (h.has_step g b i) (h.matches g b i m).runs.1

theorem Valid.begins_another (n : w.v*q*q ∉ (w.left p).here) :
    let f := (w.retell q).reply
    go (full i) (w.left p) f = (born (w.left p) f,∅) ∧
    (born (w.left p) f).here ≠ (w.left p).here ∧
    w.x ∈ (born (w.left p) f).here := by
  have a : enabled (w.left p).here (w.retell q).reply.1 (w.retell q).reply.2 :=
    h.can_enter (g q b) b
  have u : child (w.retell q).reply ∉ (w.left p).here := n
  have k : w.x ∈ (w.left p).here :=
    mem_erase.mpr ⟨h.separate.2.2.1,by simp [many,bare,now,pool]⟩
  dsimp only
  refine ⟨?_,fun t => u (t ▸ (show child (w.retell q).reply ∈
    (born (w.left p) (w.retell q).reply).here from mem_insert_self ..)),mem_insert_of_mem k⟩
  rw [go,new_birth _ _ _ u,act,if_pos a,if_neg u]
  simp [options,born,show (w.left p).calls = ∅ from rfl,show (w.left p).later = ∅ from rfl]

end Composite.Ties.Return.Trial
