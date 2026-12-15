import WhenTheyCanAct
import AnEarlyOpening

/-! Reconstruct the candidate family from actual contacts, in any
permutation. The final parent k need not be singled out until after all
the x,q contacts. Each step in this prefix adds one fresh product. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s r : Scene H} {l : Script H}

def Plant (s : Scene H) : Script H → Prop
  | [] => True
  | e::l => enabled s.here e.1 e.2 ∧ child e ∉ s.here ∧ Plant (act s e) l

def Planted (s : Scene H) (l : Script H) (r : Scene H) := Plant s l ∧ sceneAfter s l = r

theorem Planted.more {t : Scene H} {m : Script H}
    (a : Planted s l r) (b : Planted r m t) : Planted s (l ++ m) t := by
  refine ⟨?_,by rw [after_append,a.2,b.2]⟩
  induction l generalizing s with
  | nil => rw [show s = r from a.2]; exact b.1
  | cons f l ih => exact ⟨a.1.1,a.1.2.1,ih ⟨a.1.2.2,a.2⟩⟩

theorem Planted.quiet (a : Planted s l r) : Ties.Follows s l r := by
  refine ⟨?_,a.2⟩
  have m := a.1
  clear a
  induction l generalizing s with
  | nil => exact ⟨trivial,trivial⟩
  | cons f l ih =>
    obtain ⟨k,g,t⟩ := m
    have q := ih t
    exact ⟨⟨fun _ b => (g b).elim,q.1⟩,⟨by simp [sources,g],q.2⟩⟩

theorem Plant.no_departure (i : Bool) (a : Plant s l) (f : Call H) (m : Script H)
    (b : l = f::m) : departing i s f = ∅ := by
  subst l
  exact no_birth_trigger i a.2.1

def bare (m : State H) (p : Finset (Call H)) : Scene H := ⟨m,p,∅,∅,∅⟩

theorem add_one {m : State H} {p : Finset (Call H)} {e : Call H} {u : H}
    (a : enabled m e.1 e.2) (c : child e = u) (n : u ∉ m) :
    Planted (bare m p) [e] (bare (insert u m) (insert e p)) := by
  subst u
  refine ⟨⟨a,n,trivial⟩,?_⟩
  simp [sceneAfter,act,a,n,born,bare]

namespace Trial
variable (w : Trial H)
def shoots (done : Finset H) := done.image (fun q => (w.x,q))
def children (done : Finset H) := done.image (fun q => w.x*q)
def now (done : Finset H) := w.pool ∪ w.children done
def made (done : Finset H) := insert w.first (insert (w.a,w.b) (w.shoots done))
def seedlings (done : Finset H) := bare (w.now done) (w.made done)
def front (qs : List H) : Script H := [(w.a,w.b),w.first] ++ qs.map (fun q => (w.x,q))
def prepare (qs : List H) := w.front qs ++ [(w.v,w.k)]
def board := bare (insert w.u (w.now w.qs)) (insert (w.v,w.k) (w.made w.qs))

variable {w} (h : Valid w)
include h

theorem Valid.seed : Planted (Ties.start w.initial) [(w.a,w.b),w.first] (w.seedlings ∅) := by
  have a : enabled w.initial w.a w.b := ⟨by simp [initial],by simp [initial],h.firstAct⟩
  have b : enabled (insert w.x w.initial) w.first.1 w.first.2 :=
    orient w.d (mem_insert_self ..) (by simp [initial]) h.curve
  have u := add_one (p := ∅) (e := (w.a,w.b)) a h.start h.freshX
  have v := add_one (p := {(w.a,w.b)}) (e := w.first) b h.enter h.freshZ
  have m : w.seedlings ∅ = bare w.pool {w.first,(w.a,w.b)} := by
    simp [seedlings,now,made,children,shoots]
  rw [m]
  exact u.more v

theorem Valid.shoot {done : Finset H} {q : H} (g : q ∈ w.qs) (k : q ∉ done) :
    Planted (w.seedlings done) [(w.x,q)] (w.seedlings (insert q done)) := by
  have b : enabled (w.now done) w.x q :=
    ⟨by simp [now,pool],mem_union_left _ (by simp [pool,initial,g]),h.vary _ g⟩
  have n : w.x*q ∉ w.now done := by
    rintro m
    rcases mem_union.mp m with a|a
    · exact h.newParent q g (mem_insert_of_mem a)
    obtain ⟨x,r,t⟩ := mem_image.mp a
    exact k (mul_left_cancel t ▸ r)
  have step := add_one (p := w.made done) (e := (w.x,q)) b rfl n
  have y : w.now (insert q done) = insert (w.x*q) (w.now done) := by
    simp [now,children]
  have z : w.made (insert q done) = insert (w.x,q) (w.made done) := by
    simp only [made,shoots,image_insert]
    ext f; simp only [mem_insert]; tauto
  rw [seedlings,seedlings,y,z]
  exact step

theorem Valid.grow {qs : List H} {done : Finset H} (distinct : qs.Nodup)
    (eligible : ∀ q ∈ qs, q ∈ w.qs ∧ q ∉ done) :
    Planted (w.seedlings done) (qs.map (fun q => (w.x,q)))
      (w.seedlings (done ∪ qs.toFinset)) := by
  induction qs generalizing done with
  | nil => simp [Planted,Plant,sceneAfter]
  | cons q qs ih =>
    obtain ⟨a,b⟩ := eligible q (by simp)
    obtain ⟨n,u⟩ := List.nodup_cons.mp distinct
    have t : ∀ r ∈ qs, r ∈ w.qs ∧ r ∉ insert q done := by
      intro r g
      obtain ⟨j,e⟩ := eligible r (by simp [g])
      exact ⟨j,fun m => (mem_insert.mp m).elim (fun p => n (p ▸ g)) e⟩
    rw [List.toFinset_cons,union_insert,← insert_union]
    exact (h.shoot a b).more (ih u t)

theorem Valid.prepared {qs : List H} (n : qs.Nodup) (c : qs.toFinset = w.qs) :
    Planted (Ties.start w.initial) (w.prepare qs) w.board := by
  have k := h.grow (done := ∅) n (fun q d => ⟨by rw [← c]; exact List.mem_toFinset.mpr d,
    notMem_empty _⟩)
  rw [empty_union,c] at k
  have b : enabled (w.now w.qs) w.v w.k :=
    ⟨by simp [now,pool,initial],mem_union_left _ (by simp [pool,initial,h.selected]),h.can_meet⟩
  have v : w.u ∉ w.now w.qs := by
    intro g
    rcases mem_union.mp g with e|e
    · exact h.freshU e
    obtain ⟨q,r,m⟩ := mem_image.mp e
    exact h.newParent q r (mem_insert.mpr (.inl m))
  exact (h.seed.more k).more (add_one (e := (w.v,w.k)) b h.parent v)

end Trial
end Composite.Ties.Return
