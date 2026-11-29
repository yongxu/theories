import Becoming.Runs
import Becoming.Stock
import Becoming.Continuation
import Becoming.Viability

/-!
# Carrier fit check (row CF, scratch only, not for main)

AI-written (Claude, the session "Theorem management strategy"), 29 November 2026, as a test that
could fail. The ledger states its laws on two carriers that rarely meet: a process with its runs and
traces, and levels over time on a web with a flow. The question is whether a law stated on a process
reaches the web side through a bridge, and how much the bridge costs against the direct proof.

* **Check 1a (balance, through a world read as a run).** `Stock.trace_balance`, a law on any
  process, read on the law of exchange on webs (`exchangeAt`) along a window of a balanced world's
  run (`World.balancedRun`, `Run.window_trace`), gives the web law `Flow.Balances.accumulates` for
  one condition.
* **Check 1b (balance, time as the state).** The same process law gives the stretch law
  `balance_over_stretch_on` itself, read on a process whose states are the steps of time.
* **Check 2 (the kept region).** `Viability.Certificate.kernel`, the process law that a set within a
  guard kept by every step holds the guard along everything reached, gives the web law
  `Flow.held_below`, on a process whose states are the steps of time from `T`.

Each statement is compared with the web law it would replace by an `example` proved by that law.
-/

namespace Becoming
namespace CarrierFit

open Generative

/-! ## Check 1a: balance, through a world read as a run -/

/-- The law of exchange on webs balances each relatum's standing. -/
theorem exchangeAt_balanced (R : Type) (c : R) :
    Stock.Balanced (exchangeAt R) (fun x => x.level c) (fun m => m.taken c) (fun m => m.given c) :=
  fun _ _ _ step => step c

/-- A total over a run's window is the total over the window's steps. -/
theorem total_window {S A : Type} {P : Process S A} (r : Run P) (f : A → Nat) :
    ∀ N T, total (r.window T N) f = total (steps T N) (fun t => f (r.act t))
  | 0, _ => rfl
  | N + 1, T => congrArg (fun k => f (r.act T) + k) (total_window r f N (T + 1))

/-- **The web's balance over a stretch, for one condition, from the process law.** -/
theorem accumulates_via_run (w : World) (bal : w.Balanced) (c : w.Relatum) (T N : Nat) :
    w.web.stock [c] (T + N) + total (steps T N) (w.flow.uptake [c]) =
      w.web.stock [c] T + total (steps T N) (w.flow.replenishment [c]) := by
  have h := Stock.trace_balance (exchangeAt_balanced w.Relatum c)
    ((w.balancedRun bal).window_trace N T)
  rw [total_window, total_window] at h
  exact h

/-- The same statement, by the web law. -/
example (w : World) (bal : w.Balanced) (c : w.Relatum) (T N : Nat) :
    w.web.stock [c] (T + N) + total (steps T N) (w.flow.uptake [c]) =
      w.web.stock [c] T + total (steps T N) (w.flow.replenishment [c]) :=
  Flow.Balances.accumulates bal [c] T N

/-! ## Check 1b: balance, time as the state -/

/-- The steps of time across which a balance holds, read as a process labelled by the step. -/
def stretchProcess (q x y : Nat → Nat) : Process Nat Nat :=
  ⟨fun t a t' => a = t ∧ t' = t + 1 ∧ q (t + 1) + x t = q t + y t⟩

theorem stretchProcess_balanced (q x y : Nat → Nat) :
    Stock.Balanced (stretchProcess q x y) q x y := by
  intro _ _ _ step
  obtain ⟨rfl, rfl, h⟩ := step
  exact h

/-- A stretch on which the balance holds is a trace of that process. -/
theorem stretch_trace {q x y : Nat → Nat} :
    ∀ N T, (∀ t, T ≤ t → t < T + N → q (t + 1) + x t = q t + y t) →
      Trace (stretchProcess q x y) T (steps T N) (T + N)
  | 0, T, _ => .nil T
  | N + 1, T, h =>
    have shift : T + 1 + N = T + (N + 1) := (Nat.succ_add T N).trans (Nat.add_succ T N).symm
    have rest : Trace (stretchProcess q x y) (T + 1) (steps (T + 1) N) (T + 1 + N) :=
      stretch_trace N (T + 1) fun t ht hlt => h t (Nat.le_of_succ_le ht) (shift ▸ hlt)
    have first : T < T + (N + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self T)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le N)) T)
    .cons ⟨rfl, rfl, h T (Nat.le_refl T) first⟩
      (shift ▸ rest : Trace (stretchProcess q x y) (T + 1) (steps (T + 1) N) (T + (N + 1)))

/-- **The stretch law, from the process law.** -/
theorem balance_over_stretch_via_trace {q x y : Nat → Nat} (T N : Nat)
    (h : ∀ t, T ≤ t → t < T + N → q (t + 1) + x t = q t + y t) :
    q (T + N) + total (steps T N) x = q T + total (steps T N) y :=
  Stock.trace_balance (stretchProcess_balanced q x y) (stretch_trace N T h)

/-- The same statement, by the stretch law. -/
example {q x y : Nat → Nat} (T N : Nat)
    (h : ∀ t, T ≤ t → t < T + N → q (t + 1) + x t = q t + y t) :
    q (T + N) + total (steps T N) x = q T + total (steps T N) y :=
  balance_over_stretch_on T N h

/-! ## Check 2: the kept region, time as the state -/

/-- The steps of time from `T`, read as a process. -/
def fromProcess (T : Nat) : Process Nat Unit :=
  ⟨fun t _ t' => T ≤ t ∧ t' = t + 1⟩

theorem reach_from (T : Nat) : ∀ n, Reach (fromProcess T) T (T + n)
  | 0 => Reach.refl _ T
  | n + 1 => Reach.trans (reach_from T n) (Reach.of_step (a := ()) ⟨Nat.le_add_right T n, rfl⟩)

/-- **A level kept below a need, from the process law of the kept region.** -/
theorem held_below_via_kernel {F C : Type} {L : Flow F C} {W : Web F C} {m T : Nat} {c : C}
    (balances : ∀ t, T ≤ t → L.BalancesOn W [c] t)
    (noRaise : ∀ t, T ≤ t → W.level t c < m → L.given t c ≤ L.taken t c)
    (below : W.level T c < m) : ∀ n, W.level (T + n) c ≤ W.level T c :=
  have cert : Viability.Certificate (fromProcess T) (fun t => W.level t c ≤ W.level T c)
      (fun t => W.level t c ≤ W.level T c) :=
    ⟨fun _ h => h, fun t _ t' step before => by
      obtain ⟨from_, rfl⟩ := step
      exact Nat.le_trans
        (le_of_add_le_add_right (L.taken t c)
          (Nat.le_trans (Nat.le_of_eq ((balances t from_) c (.head [])))
            (Nat.add_le_add_left (noRaise t from_ (Nat.lt_of_le_of_lt before below)) _)))
        before⟩
  fun n => cert.kernel (Nat.le_refl _) (T + n) (reach_from T n)

/-- The same statement, by the web law. -/
example {F C : Type} {L : Flow F C} {W : Web F C} {m T : Nat} {c : C}
    (balances : ∀ t, T ≤ t → L.BalancesOn W [c] t)
    (noRaise : ∀ t, T ≤ t → W.level t c < m → L.given t c ≤ L.taken t c)
    (below : W.level T c < m) : ∀ n, W.level (T + n) c ≤ W.level T c :=
  Flow.held_below balances noRaise below

end CarrierFit
end Becoming
