import AfterOneChoice

/-! Let any subset of the candidates also meet v. Their products
are fresh. No assumption on which of them could reproduce x. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def viable (q : H) :=
  q ∈ w.qs ∧ w.v*q ∉ w.now w.qs ∧ w.v*q ≠ q*w.v

def retell (q : H) : Trial H := {w with k := q, u := w.v*q}
def items (p : Finset H) := p.image (fun q => w.v*q)
def co (p : Finset H) := p.image (fun q => (w.v,q))
def many (p : Finset H) :=
  bare (w.now w.qs ∪ w.items p) (w.made w.qs ∪ w.co p)
def left (p : Finset H) : Scene H :=
  ⟨(w.many p).here.erase w.v,w.residual,{w.last},∅,∅⟩
def newcomers (p : Finset H) := p.image (fun q => (w.retell q).reply)
def order (qs ps : List H) := w.front qs ++ ps.map (fun q => (w.v,q))

variable {w} (h : Valid w) {p : Finset H} {q : H}

theorem viable.next (a : w.viable q) :
    w.v*q*q ≠ q*(w.v*q) := by
  intro n
  rw [← mul_assoc q] at n
  exact a.2.2 (mul_right_cancel n)

theorem viable.inserts (g : w.viable q) (n : q ∉ p) :
    Planted (w.many p) [(w.v,q)] (w.many (insert q p)) := by
  have e : enabled (w.many p).here w.v q :=
    ⟨by simp [many,bare,now,pool,initial],by simp [many,bare,now,pool,initial,g.1],g.2.2⟩
  have x : w.v*q ∉ (w.many p).here := by
    intro u
    rcases mem_union.mp u with a|a
    · exact g.2.1 a
    obtain ⟨r,b,t⟩ := mem_image.mp a
    exact n (mul_left_cancel t ▸ b)
  have r := add_one (p := (w.many p).parents) (e := (w.v,q)) e rfl x
  simpa only [many,items,co,image_insert,union_insert,bare] using r

theorem next_part {ps : List H} (d : ps.Nodup)
    (m : ∀ q ∈ ps, w.viable q ∧ q ∉ p) :
    Planted (w.many p) (ps.map (fun q => (w.v,q))) (w.many (p ∪ ps.toFinset)) := by
  induction ps generalizing p with
  | nil => simp [Planted,Plant,sceneAfter]
  | cons q ps ih =>
    obtain ⟨a,b⟩ := m q (by simp)
    obtain ⟨n,u⟩ := List.nodup_cons.mp d
    have t : ∀ r ∈ ps, w.viable r ∧ r ∉ insert q p := by
      intro r g
      obtain ⟨j,e⟩ := m r (by simp [g])
      exact ⟨j,fun k => (mem_insert.mp k).elim (fun v => n (v ▸ g)) e⟩
    rw [List.toFinset_cons,union_insert,← insert_union]
    exact (a.inserts b).more (ih u t)

include h

theorem Valid.many_contacts {qs ps : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs)
    (m : ps.Nodup) (r : ps.toFinset = p) (g : ∀ q ∈ p, w.viable q) :
    Planted (Ties.start w.initial) (w.order qs ps) (w.many p) := by
  have k := h.grow (done := ∅) n (fun q b => ⟨by rw [← d]; exact List.mem_toFinset.mpr b,
    notMem_empty _⟩)
  rw [empty_union,d] at k
  have y := next_part (w := w) (p := ∅) m (fun q b =>
    ⟨g q (by rw [← r]; exact List.mem_toFinset.mpr b),notMem_empty _⟩)
  have e : w.many ∅ = w.seedlings w.qs := by simp [many,items,co,seedlings]
  rw [e,empty_union,r] at y
  exact (h.seed.more k).more y

theorem Valid.at_least_one : w.viable w.k := by
  refine ⟨h.selected,?_,h.can_meet⟩
  rw [h.parent]
  intro a
  rcases mem_union.mp a with k|k
  · exact h.freshU k
  obtain ⟨y,m,t⟩ := mem_image.mp k
  exact (h.off m).1 t

theorem Valid.retarget (m : w.viable q) :
    Valid (w.retell q) ↔ w.v*q*q = w.x := by
  refine ⟨fun a => a.later,fun c => ?_⟩
  refine ⟨m.1,h.distinctA,h.distinctB,h.distinctV,h.va,h.vb,h.freshX,h.freshZ,
    fun b => m.2.1 (mem_union_left _ b),?_,h.firstAct,h.curve,h.vary,h.start,h.enter,
    h.leave,rfl,c⟩
  intro y e x
  rcases mem_insert.mp x with k|k
  · exact m.2.1 (mem_union_right _ (mem_image.mpr ⟨y,e,k⟩))
  · exact h.newParent y e (mem_insert_of_mem k)

theorem Valid.before_many (p : Finset H) :
    enabled (w.many p).here w.last.1 w.last.2 ∧ child w.last ∈ (w.many p).here := by
  refine ⟨orient w.d ?_ ?_ h.last_acts,?_⟩
  all_goals simp [many,bare,now,pool,initial,h.leave]

end Composite.Ties.Return.Trial
