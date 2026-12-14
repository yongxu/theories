import WindowTime

/-!
# In the waiting regime the last response always costs exactly one slot
-/
set_option autoImplicit false
namespace LateSignal

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ReleaseWindow WindowTime RemainingTests SpareFlight ShortScript LastRead

variable {d : Nat} {p : Menu R}

def pad : {j : Nat} → Test R j → Test R (j+1)
  | _,.stop => .stop
  | _,.ask a k => .ask a fun e => pad (k e)

theorem samePrefix (T : Test R j) :
    (log N lag o life w f (pad T) s).take j = log N lag o life w f T s := by
  induction T generalizing s with
  | stop => simp [pad,log]
  | ask a k ih => simp only [pad,log,List.take_succ_cons,ih]

theorem later (ok : within R N lag o life w s j) :
    possible R N lag o life w s (j+1) := by
  obtain ⟨T,ok⟩ := ok
  refine ⟨pad T,fun f g h => ok f g ?_⟩
  simpa only [Nat.add_sub_cancel,samePrefix] using h.1

theorem weaker (ok : possible R N lag o life w s j) : within R N lag o life w s j := by
  obtain ⟨T,ok⟩ := ok
  exact ⟨T,fun f g h => ok f g (by rw [h]; exact ⟨rfl,rfl⟩)⟩

theorem earlier (closed : ¬ spare R o life) (wide : ¬ Narrow w (gap x y s.book))
    (above : 0 < level x y w s.book) (cap : capped s.busy)
    (below : (free N lag s.busy : Int) ≤ cut x y w s.book)
    (yes : readyBefore R N lag o life w (j+1) s) : ready R N lag o life w j s := by
  induction j generalizing s with
  | zero => exact (wide yes).elim
  | succ j ih =>
    have one (e : easy x y w s.book (free N lag s.busy)) :
        ready R N lag o life w (j+1) s := by
      cases j with
      | zero => exact e
      | succ k => exact .inl e
    by_cases eq : (free N lag s.busy : Int) = cut x y w s.book
    · exact one (.inr (.inl eq))
    rw [readyBefore] at yes
    rcases yes with quick|skip|many|⟨enough,can⟩
    · exact one quick
    · exact (closed skip).elim
    · rw [low,if_neg (Int.ne_of_gt above)] at many
      omega
    · have remain : capped (Occupied.delay s).busy := by
        intro v h
        rcases List.mem_cons.mp h with rfl|rest
        · decide
        · exact cap _ rest
      have moved := speed cap N lag 1
      have now : (free N lag (Occupied.delay s).busy : Int) ≤ cut x y w s.book := by
        change (free N lag (TestHorizon.after s 1).busy : Int) ≤ _
        omega
      have later := ih (s := Occupied.delay s) wide above remain now can
      cases j with
      | zero => exact False.elim later
      | succ k => exact .inr (.inr (.inr ⟨enough,later⟩))

theorem exact (m : Valid o life p) (closed : ¬ spare R o life) (z : Short x y N lag w s d) :
    possible R N lag o life w s (j+1) ↔ within R N lag o life w s j := by
  refine ⟨fun yes => ?_,later⟩
  apply achievable m.hi m.lo m.both p.i.property p.l.property p.c.property z.pos z.lead
  exact earlier closed z.wide z.above z.cap (by have := z.need; omega)
    (LastRead.necessary m.hi m.lo z.pos z.lead yes)

#print axioms samePrefix
#print axioms later
#print axioms weaker
#print axioms earlier
#print axioms exact

end LateSignal
