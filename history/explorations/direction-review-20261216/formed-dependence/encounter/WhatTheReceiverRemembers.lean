import AcrossAnInterval
import PrivateRecords

/-! Use the previously defined private book. A book is erased at
the owner's loss. The only information needed later is whether
one of the parents of this occurrence was the sending site. -/
namespace Composite.Ties.Return.Interval
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

def SeenBirth (k c : H) (r : Book H) :=
  ∃ g, (g,true) ∈ r ∧ child g = c ∧ touches k g

def Accurate (c : H) (s : Scene H) (r : Book H) :=
  (c ∉ s.here → r = []) ∧ ∀ g ∈ s.parents, child g = c → (g,true) ∈ r

def write (c : H) (s : Scene H) (e : Call H) (r : Book H) :=
  if enabled s.here e.1 e.2 then
    Invitation.enter c e.1 e.2 (decide (child e ∉ s.here)) r
  else r

def bookAfter (c : H) (s : Scene H) (l : Script H) (r : Book H) :=
  readAt c r (events s.here l)

variable {k c : H} {s : Scene H} {e : Call H} {r : Book H} {l : Script H}

theorem book_cons (c : H) (s : Scene H) (e : Call H) (l : Script H) (r : Book H) :
    bookAfter c s (e::l) r = bookAfter c (act s e) l (write c s e r) := by
  rcases e with ⟨a,b⟩
  rw [bookAfter,bookAfter,matter,events,write]
  simp only [child]
  split
  · rfl
  next n => rw [step,if_neg n]

theorem Accurate.step (a : Accurate c s r) (h : Sound s) (e : Call H) :
    Accurate c (act s e) (write c s e r) := by
  by_cases b : enabled s.here e.1 e.2
  · rw [act,write,if_pos b,if_pos b]
    by_cases y : c = child e
    · subst c
      split
      next m =>
        refine ⟨fun _ => ?_,fun g k t => ((mem_filter.mp k).2.2 t).elim⟩
        simp [Invitation.enter,show e.1*e.2 ∈ s.here from m,child]
      next n =>
        refine ⟨fun u => (u (mem_insert_self ..)).elim,?_⟩
        intro g t m
        rcases mem_insert.mp t with rfl|v
        · simp [Invitation.enter,show g.1*g.2 ∉ s.here from n,child]
        · exact (n (m ▸ (h.1 g v).2)).elim
    have w : ∀ g ∈ s.parents, child g = c →
        (g,true) ∈ Invitation.enter c e.1 e.2 (decide (child e ∉ s.here)) r := by
      intro g u v
      rw [Invitation.enter,if_neg (show c ≠ e.1 * e.2 from y)];split
      · exact List.mem_cons.mpr (.inr (a.2 g u v))
      · exact a.2 g u v
    have z : c ∉ s.here →
        Invitation.enter c e.1 e.2 (decide (child e ∉ s.here)) r = [] := by
      intro n
      have p : ¬(c = e.1 ∨ c = e.2) :=
        fun q => q.elim (fun t => n (t.symm ▸ b.1)) (fun t => n (t.symm ▸ b.2.1))
      rw [Invitation.enter,if_neg (show c ≠ e.1 * e.2 from y),if_neg p,a.1 n]
    split
    · exact ⟨fun t => z (fun d => t (mem_erase.mpr ⟨y,d⟩)),
        fun g u => w g (mem_filter.mp u).1⟩
    · refine ⟨fun t => z (fun d => t (mem_insert_of_mem d)),?_⟩
      intro g u v
      exact w g ((mem_insert.mp u).resolve_left (fun t => y (v.symm.trans (congrArg child t)))) v
  · rw [act,write,if_neg b,if_neg b]; exact a

theorem Accurate.path (a : Accurate c s r) (h : Sound s) (l : Script H) :
    Accurate c (sceneAfter s l) (bookAfter c s l r) := by
  induction l generalizing s r with
  | nil => exact a
  | cons e l ih =>
    rw [book_cons,sceneAfter]
    exact ih (a.step h e) (live_act h e)

theorem own_book (c : H) (m : State H) (l : Script H) :
    Accurate c (sceneAfter (Ties.start m) l) (readAt c [] (events m l)) :=
  Accurate.path (s := Ties.start m) (r := []) (c := c)
    ⟨fun _ => rfl,fun _ b => (notMem_empty _ b).elim⟩ (empty_links _) l

end Composite.Ties.Return.Interval
