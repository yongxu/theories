import EvenWithAClock
import Becoming.Gated

/-! A new immediate possibility can arrive silently. In contrast, a
new possibility even after unlimited silent continuation must leave
a detectable transition. This is not a deadline guarantee. -/
namespace Composite.Ties.Return.Interval
open Finset Generative Becoming.Gated
variable {H : Type*} [Group H] [DecidableEq H]
  {s t : Scene H} {f g : Call H} {n : Nat} {l : Script H} {x : H}

def potential (s : Scene H) (f : Call H) (n : Nat) (x : H) :=
  CanForm (reach s f n) (outside s f n) x

omit [DecidableEq H] in
theorem latent_outside {m u : State H} (sub : ∀ p ∈ u, p ∉ m)
    (q : CanForm m u x) : x ∉ m :=
  q (· ∉ m) sub (fun _ _ _ _ _ d => d)

theorem Unnoticed.earlier (a : Made s) (h : enabled s.here f.1 f.2)
    (u : Unnoticed f n s l) (z : potential (sceneAfter s l) f n x) :
    potential s f n x := by
  have d : x ∉ reach (sceneAfter s l) f n :=
    latent_outside (fun _ v => (mem_sdiff.mp v).2) z
  obtain ⟨m,q,y⟩ := (silent_iff (a.path l) (u.available a h) d).mpr z
  rw [same_range a (a.path l) h u.finish] at d
  exact (silent_iff a h d).mp ⟨l++m,u.append q,by rw [after_append];exact y⟩

theorem Grow.same_potential (a : Made s) (h : enabled s.here f.1 f.2) (u : Grow f n s t) :
    potential t f n x ↔ potential s f n x := by
  obtain ⟨l,⟨b,rfl⟩,d⟩ := u
  refine ⟨d.earlier a h,?_⟩
  unfold potential outside
  rw [same_range a (a.path l) h d.finish]
  intro q P base step
  exact q P (fun y k => base y (mem_sdiff.mpr
    ⟨extends_here b (mem_sdiff.mp k).1,(mem_sdiff.mp k).2⟩)) step

def actual : Process (Scene H) (Call H) where
  step s g t := t = act s g

def detectable (f : Call H) (n : Nat) (s : Scene H) (g : Call H) :=
  atRange (act s g) f n ≠ atRange s f n

theorem actual_trace : Trace actual s l t ↔ t = sceneAfter s l := by
  induction l generalizing s with
  | nil => rw [trace_nil_iff];exact eq_comm
  | cons g l ih =>
    rw [trace_cons_iff]
    exact ⟨fun ⟨_,rfl,v⟩ => ih.mp v,fun v => ⟨_,rfl,ih.mpr v⟩⟩

def keptOut (f : Call H) (n : Nat) (x : H) (s : Scene H) :=
  Made s ∧ enabled s.here f.1 f.2 ∧ ¬potential s f n x

theorem not_opened_in_secret (f : Call H) (n : Nat) (x : H) :
    PreservedByAt actual (detectable f n) (keptOut f n x) := by
  rintro s g _ rfl q ⟨a,h,v⟩
  have b := not_not.mp (show ¬atRange (act s g) f n ≠ atRange s f n from q)
  have u : Unnoticed f n s [g] := ⟨b,trivial⟩
  exact ⟨a.after g,u.available a h,fun t => v (u.earlier a h t)⟩

theorem new_potential_was_detectable (a : Made s) (h : enabled s.here f.1 f.2)
    (z : ¬potential s f n x) (w : potential (sceneAfter s l) f n x) :
    ∃ before g after, l = before ++ g::after ∧
      ¬potential (sceneAfter s before) f n x ∧ detectable f n (sceneAfter s before) g := by
  have r := leaving_passes_allowed (fun _ _ => Classical.em _) (not_opened_in_secret f n x)
    ((actual_trace (s := s) (l := l)).mpr rfl) ⟨a,h,z⟩ (fun p => p.2.2 w)
  obtain ⟨p,g,q,u,_,d,t,v,_,k,_⟩ := r
  rw [actual_trace.mp t] at v k
  exact ⟨p,g,q,d,v.2.2,k⟩

end Composite.Ties.Return.Interval
