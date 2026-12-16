import OneReader

/-! Verify every intermediate test on the actual network. When no signals have arisen, check whether an old note could give a false positive. Thereafter correctness of the notebooks themselves suffices. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net
variable {z : Net H} {b d k : Notes H}

/-- Starting with b, agree at every attempt and finish with d. -/
def agrees (z : Net H) (b : Notes H) : Script H → Notes H → Prop
  | [],d => b = d
  | e::l,d => accurate z.site b e ∧
    agrees (z.advance e) (track z.site b e (z.advance e).site) l d

theorem executeAsRead (h : z.agrees b l d) :
    z.execute b l = (z.after l,d) := by
  induction l generalizing z b with
  | nil => exact congrArg (fun u => (z,u)) h
  | cons f l ih => rw [execute,sameStep h.1,after,ih h.2]

theorem combine {p q : Script H} (a : z.agrees b p k) (c : (z.after p).agrees k q d) :
    z.agrees b (p ++ q) d := by
  induction p generalizing z b with
  | nil =>
    have eq : b = k := a
    exact eq.symm ▸ c
  | cons f l ih => exact ⟨a.1,ih a.2 c⟩

theorem atEveryPrefix {p q : Script H} (a : z.agrees b (p ++ q) d) :
    (z.execute b p).1 = z.after p := by
  induction p generalizing z b with
  | nil => rfl
  | cons f p ih =>
    rw [List.cons_append,agrees] at a
    rw [execute,sameStep a.1,after]
    exact ih a.2

def noInterference (s : Scene H) (b : Notes H) : Script H → Bool
  | [] => true
  | f::l =>
    let t := act s f
    let r := revise b s f t
    (if enabled s.here f.1 f.2 then decide (readPair b f → child f ∈ s.here)
     else decide (r = b)) && noInterference t r l

theorem cleanAppend (s : Scene H) (b : Notes H) (p q : Script H) :
    noInterference s b (p ++ q) =
      (noInterference s b p && noInterference (sceneAfter s p) (traceNotes b s p) q) := by
  induction p generalizing s b with
  | nil => simp [noInterference,sceneAfter,traceNotes]
  | cons f p ih => simp only [List.cons_append,noInterference,ih,sceneAfter,traceNotes,Bool.and_assoc]

theorem initialRead (a : Sound s) (v : VisiblePath s l) (cold : Cold s l)
    (good : noInterference s b l) :
    (blank s).agrees b l (traceNotes b s l) := by
  induction l generalizing s b with
  | nil => rfl
  | cons e l ih =>
    rw [noInterference,Bool.and_eq_true] at good
    obtain ⟨here,rest⟩ := good
    have no : respond s ∅ e = ∅ := no_earlier (s := s) (l := [e]) ⟨cold.1,trivial⟩
    refine ⟨?_,?_⟩
    · intro h
      change enabled s.here e.1 e.2 at h
      rw [if_pos h,decide_eq_true_eq] at here
      exact ⟨fun m => m.elim (fun c => inside a _ c) here,fun c => Or.inl (v.1 h c)⟩
    have k : (blank s).advance e = blank (act s e) := by rw [beforeSignal,no];rfl
    rw [k,traceNotes]
    have q : track (blank s).site b e (blank (act s e)).site = revise b s e (act s e) := by
      change track s b e (act s e) = _
      rw [track]
      split
      · rfl
      next n => rw [if_neg n,decide_eq_true_eq] at here;exact here.symm
    rw [q]
    exact ih (live_act a e) v.2 cold.2 rest

theorem laterRead (g : z.consistent) (run : z.running l) (a : Sound z.site)
    (r : readThrough z.site b l) :
    z.agrees b l (traceNotes b z.site l) := by
  induction l generalizing z b with
  | nil => rfl
  | cons f l ih =>
    have h := run.1
    refine ⟨fun _ => ⟨fun m => m.elim (fun c => inside a _ c) r.1.mp,
      fun c => Or.inr (r.1.mpr c)⟩,?_⟩
    have k := (material g h).1
    rw [track,if_pos h.1.2,traceNotes,← k]
    apply ih (onward g h).1 run.2
    · rw [k]; exact live_act a _
    rw [k];exact r.2

end Net

end Composite.Ties.Returns
