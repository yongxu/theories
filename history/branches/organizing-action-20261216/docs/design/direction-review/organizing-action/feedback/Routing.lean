import Intervene
import NoClock

/-! Reading continuously. Only an active outlet delivers a pulse. A
single wire selects which of two histories absorbs it. No end of
window signal changes these histories. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
namespace Route

abbrev Lines := H × H

def direct (p : Lines) (b : Bool) : Lines :=
  if via (wire p.2) b then (inject p.1 (single true),p.2)
  else (p.1,inject p.2 (single false))

def run (xs : List (Option Bool)) : Lines := xs.foldl (PulsesOnly.listen direct) ([],[])

/-- An analyst's two bits, the parity of the total and the output route.
The operating rule above does not compute the parity. -/
def code (p : Lines) := (via (wire p.1) (wire p.2),wire p.1)

def next (z : Bool × Bool) (b : Bool) := (!z.1,via z.1 b)

theorem move (p : Lines) (b : Bool) :
    code (direct p b) = next (code p) b := by
  have flip (m : H) (e : Event) : wire (inject m e) = !(wire m) :=
    wire_append (inject m e) m 1 rfl
  unfold direct next code
  split <;> simp only [flip] <;> cases a : wire p.1 <;> cases c : wire p.2 <;>
    cases b <;> first | rfl | (rename_i cond; simp [via,c] at cond)

theorem follows (xs : List (Option Bool)) (p : Lines) :
    code (xs.foldl (PulsesOnly.listen direct) p) =
      xs.foldl (PulsesOnly.listen next) (code p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons o xs ih => cases o <;> simp only [List.foldl_cons,ih,PulsesOnly.listen,move]

theorem ignores (xs : List (Option Bool)) (p : Lines) :
    xs.foldl (PulsesOnly.listen direct) p = (xs.filterMap id).foldl direct p := by
  induction xs generalizing p with
  | nil => rfl
  | cons o xs ih => cases o <;> simp [PulsesOnly.listen,ih]

theorem persists (xs : List (Option Bool)) (k : Nat) :
    run (xs ++ List.replicate k none) = run xs := by
  unfold run
  rw [List.foldl_append]
  generalize xs.foldl _ _ = p
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.foldl_cons]; exact ih

/-- One actual recorded event, on exactly one line, per live pulse.
Unlike the fixed-rate draft, silent time has zero recording cost. -/
theorem bill (xs : List (Option Bool)) :
    (run xs).1.length + (run xs).2.length = (xs.filterMap id).length := by
  rw [run,ignores]
  suffices e : ∀ (ys : List Bool) (p : Lines),
      (ys.foldl direct p).1.length + (ys.foldl direct p).2.length =
        p.1.length + p.2.length + ys.length by simpa using e (xs.filterMap id) ([],[])
  intro ys
  induction ys with
  | nil => intro p; rfl
  | cons b ys ih =>
    intro p
    rw [List.foldl_cons,ih,List.length_cons,direct]
    split <;> simp only [inject,add,List.length_cons] <;> omega

theorem before (h : H) (j : Nat) (le : j ≤ size h) (z : Bool × Bool) :
    ((repairs h j).foldl (PulsesOnly.listen next) z).1 =
      via (decide (j%2 = 1)) z.1 := by
  induction j generalizing h z with
  | zero => rfl
  | succ j ih =>
    obtain ⟨b,e⟩ : ∃ b, port h = some b := by
      cases g : port h with
      | some b => exact ⟨b,rfl⟩
      | none => rw [silent] at g; omega
    rw [repairs,List.foldl_cons,e,PulsesOnly.listen,ih _ (by rw [spend_size]; omega)]
    have eq : decide ((j+1)%2 = 1) = !(decide (j%2 = 1)) := by
      rw [Bool.eq_iff_iff]; simp; omega
    rw [eq]
    cases a : decide (j%2 = 1) <;> simp [next,via]

theorem last (h d : H) (low : size h ≤ 1) (z : Bool × Bool) :
    ((reports h d).foldl (PulsesOnly.listen next) z).2 =
      via (via (decide (size h % 2 = 1)) z.1) (wire d) := by
  rw [short_report _ _ low,size]
  unfold size at low
  obtain ⟨a,b⟩ := z
  rcases show outside h = 0 ∨ outside h = -1 ∨ outside h = 1 by omega with e|e|e <;>
    rw [e] <;> cases a <;> cases wire d <;> rfl

/-- The parity supplied by the earlier work fixes the meaning of the
route. If odd starts are admitted as well, this connection inverts. -/
theorem output (h : H) (j : Nat) (le : j ≤ size h) (low : size h ≤ j+1) (d : H) :
    wire (run (whole h j d)).1 = via (decide (size h % 2 = 1)) (wire d) := by
  change (code (run _)).2 = _
  rw [run,follows,whole,List.foldl_append,
    last _ _ (by rw [drain_size]; omega),before _ _ le,drain_size]
  have e : via (decide ((size h - j)%2 = 1)) (via (decide (j%2 = 1)) false) =
      decide (size h%2 = 1) := by
    rw [Bool.eq_iff_iff]
    unfold via
    split <;> split <;> simp_all <;> omega
  change via (via _ (via _ false)) _ = _
  rw [e]

end Route
end Organizing.Ports.Drafts.Feedback
