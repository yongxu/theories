import ReadingAtEachStep

/-! One observer receives only local changes and its own attempts. No idle ticks or remote event names are transmitted. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net
variable {i : H} {b : Notes H} {t : Scene H} {z : Net H}

def owned (i : H) (b : Notes H) : State H := (b.filter (fun p => p.1 = i)).image Prod.snd

omit [Group H] in
theorem isMine (i : H) (b : Notes H) : x ∈ owned i b ↔ (i,x) ∈ b := by
  simp [owned]

/-- The full contents of one notice. The event itself only appears
as its result when the observer is a participant. -/
abbrev Notice (H : Type*) := Scene H × Option H

def change (i : H) (s : Scene H) (e : Call H) (t : Scene H) : Notice H :=
  (view t {i}, if enabled s.here e.1 e.2 ∧ touches i e then some (child e) else none)

def writeDown (i : H) (prev : Scene H) (a : State H) (n : Notice H) : State H :=
  inferred i prev n.1 ∪ a.filter (fun x => i ∈ n.1.here ∧ n.2 ≠ some x)

theorem noInference (i : H) (t : Scene H) : inferred i t t = ∅ := by
  have p : ∀ f : Call H, ¬breakAt i f.1 t t := fun _ h => h.2.2.2.1 h.2.1
  simp [inferred,p]

theorem notTouched (h : held s b) (i : H) :
    writeDown i (view s {i}) (owned i b) (view s {i},none) = owned i b := by
  ext x
  simp only [writeDown,noInference,empty_union,mem_filter,isMine]
  simp only [view,mem_inter,mem_singleton]
  exact ⟨And.left,fun p => ⟨p,⟨trivial,h _ p⟩,by simp⟩⟩

theorem allLocal (a : held s b) (i : H) (same : ¬enabled s.here e.1 e.2 → t = s) :
    writeDown i (view s {i}) (owned i b) (change i s e t) = owned i (track s b e t) := by
  by_cases h : enabled s.here e.1 e.2
  · ext x
    rw [track,if_pos h,isMine,reviseHere]
    simp only [writeDown,mem_union,mem_filter,isMine]
    by_cases p : touches i e <;> simp [change,h,p,ne_comm,learn]
  have ht := same h
  subst t
  simp only [track,change,h,if_false,false_and]
  exact notTouched a _

def recordChange (i : H) (s : Scene H) (n : Notice H) : List (Notice H) :=
  if n = (view s {i},none) then [] else [n]

def readNotices (i : H) (prev : Scene H) (a : State H) : List (Notice H) → State H
  | [] => a
  | n :: ns => readNotices i n.1 (writeDown i prev a n) ns

theorem canSkip (a : held s b) (i : H) (n : Notice H) (ns : List (Notice H)) :
    readNotices i (view s {i}) (owned i b) (recordChange i s n ++ ns) =
    readNotices i n.1 (writeDown i (view s {i}) (owned i b) n) ns := by
  rw [recordChange]
  split
  next eq => subst n;rw [notTouched a];rfl
  rfl

def notices (i : H) (z : Net H) (b : Notes H) : Script H → List (Notice H)
  | [] => []
  | f::l =>
    let t := z.byReport b f
    recordChange i z.site (change i z.site f t.site) ++
      notices i t (track z.site b f t.site) l

theorem localReading (i : H) (a : held z.site b) (l : Script H) :
    readNotices i (view z.site {i}) (owned i b) (notices i z b l) =
      owned i (z.execute b l).2 := by
  induction l generalizing z b with
  | nil => rfl
  | cons f l ih =>
    have same : ¬enabled z.site.here f.1 f.2 → (z.byReport b f).site = z.site := by
      intro no;rw [byReport,if_neg no]
    have valid : held (z.byReport b f).site (track z.site b f (z.byReport b f).site) := by
      rw [track]
      split
      · exact heldAfter _ _ _ _
      next h => rw [same h];exact a
    rw [notices,canSkip a,allLocal a i same,execute]
    exact ih valid

end Net

end Composite.Ties.Returns
