import Routing

/-! The ability to act at handoff can disappear while waiting.
One physical alternative keeps it on the actual even-cost domain. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

theorem one_late (h : H) (j : Nat) (le : j ≤ size h) (low : size h ≤ j+1) (d : H) :
    outside (trace (whole h j d ++ [none])) = 1 := by
  rw [trace,List.foldl_append]
  change outside (inscribe (trace (whole h j d)) none) = _
  rw [inscribe,read_outside,inject_outside,stored h j le low]
  cases wire d <;> rfl

theorem waiting_loses (h : H) (j : Nat) (le : j ≤ size h) (low : size h ≤ j+1) (d e : H) :
    Dao.Core.Continuation.Same (Dao.Core.Continuation.extendStep inject react)
      (Dao.Core.Continuation.extendAsk observe observe)
      (trace (whole h j d ++ [none])) (trace (whole h j e ++ [none])) := by
  rw [outside_exact,one_late _ _ le low,one_late _ _ le low]

namespace Route

/-- The learned wire physically carries the last work on first use.
The record includes the corrections *before* the visit as well. -/
def use {w : Work} (q : Window w) (i k : Nat) (d : H) :=
  let m := (run (q.heard i d ++ List.replicate k none)).1
  round 0 (wire d) (wire m) w.u w.v (q.resume i d)

theorem use_time {w : Work} (q : Window w) (i k : Nat) (d : H) :
    size (use q i k d).ear =
      if wire d = wire (run (q.heard i d)).1 then 0 else 2 := by
  dsimp only [use]
  rw [time_needed (q.resumed i d).1 w.positive w.inner w.short,
    Nat.zero_min,ordinary _ w.odd,persists]

theorem guaranteed {w : Work} (q : Window w) (i k : Nat) :
    (∀ d, size (use q i k d).ear = 0) ↔
      size q.desk.ear ≤ i+1 ∧ size q.desk.ear % 2 = 0 := by
  have le : q.early i ≤ size q.desk.ear := Nat.min_le_right ..
  have eq : (∀ d, size (use q i k d).ear = 0) ↔
      ∀ d, wire (run (q.heard i d)).1 = wire d := by
    simp [use_time,eq_comm]
  rw [eq]
  by_cases low : size q.desk.ear ≤ i+1
  · have small : size q.desk.ear ≤ q.early i+1 := by unfold Window.early; omega
    by_cases even : size q.desk.ear % 2 = 0
    · simp [Window.heard,output _ _ le small,low,even,via]
    · have odd : size q.desk.ear % 2 = 1 := by omega
      simp [Window.heard,output _ _ le small,odd,via]
  · have same : q.heard i [] = q.heard i [quiet] :=
      identical _ _ (by unfold Window.early; omega) _ _
    refine ⟨fun ok => ?_,fun e => False.elim (low e.1)⟩
    have a := ok []
    rw [same,ok] at a
    exact False.elim ((by decide : wire [quiet] ≠ wire []) a)

theorem inherited {w : Work} {I : Type} (s : Lab w I) (e : Meeting I) :
    size (s.finish e).ear % 2 = 0 := by
  change s.time e % 2 = 0
  rw [Lab.elapsed]
  exact even_cost ..

theorem delayed (w : Work) (late : Bool) (i k : Nat) :
    (∀ d, size (use (Fork.window w late) i k d).ear = 0) ↔ late = true ∨ 0 < i := by
  have even : size (Fork.window w late).desk.ear % 2 = 0 :=
    inherited (Fork.after w late) (pair Fork.Place.a Fork.Place.c)
  rw [guaranteed,and_iff_left even,
    ← Window.when,← Window.exact,Fork.access]

/-- No pulse-only reader can solve all small odd and even starts.
At +1, a straight visitor with one remaining correction and at +2,
a crossed visitor after both corrections produce the same live word. -/
theorem mixed {S : Type} (step : S → Bool → S) (out : S → Bool) (x : S) :
    ¬ ∀ h j d, j ≤ size h → size h ≤ j+1 →
        out ((whole h j d).foldl (PulsesOnly.listen step) x) = wire d := by
  intro ok
  have a : out (step (step (step x true) false) true) = false :=
    ok [single false] 0 [] (by decide) (by decide)
  have b : out (step (step (step x true) false) true) = true :=
    ok [single true,single true] 2 [quiet] (by decide) (by decide)
  exact Bool.false_ne_true (a.symm.trans b)

end Route
end Organizing.Ports.Drafts.Feedback
