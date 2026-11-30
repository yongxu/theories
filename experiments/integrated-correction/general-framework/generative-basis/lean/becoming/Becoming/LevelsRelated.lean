import Becoming.Flow

/-!
# Two courses kept related: one law of what does not reach

AI-written (Claude, the session "Theorem management strategy", row AU), 29 November 2026.

Several results say that two courses stay alike on what a difference has not reached: through a
region closed under coupling (`Flow.alike_within_closed`), before a deadline off what has spread
(`TimedResponse.levels_alike_before`), off what lies downstream of one condition
(`Observation.apart_only_downstream`), and held at a fixed offset at one condition and alike off it
(`Thresholds.held_while`). Each was proved by its own induction on time. They are one law.

* **On processes (`related_until`).** Two runs stay related up to a horizon where each pair of
  steps keeps the relation, the relation allowed to depend on the step, and the moves at each step
  are related wherever the runs have been related so far. The premise on the moves reads the whole
  history so far.
* **On flows (`Flow.levels_related_until`).** Two flows, each balancing on a set of conditions that
  may shrink with time, keep their levels related on that set where the exchanges on it agree
  wherever the levels have been related so far; the relation at a condition is any that adding the
  same amounts to both levels keeps (`Flow.KeptByExchange`), equality (`keptByExchange_eq`) or a
  fixed offset among them. It is the process law read on a flow's levels, whose move at a step is
  the step.

What differs between the four results is only the set of conditions and why the exchanges agree on
it: the closure under coupling, the spread of a source, the readings downstream of a condition. That
part stays in each module, as the premise on the moves.
-/

namespace Becoming

open Generative

/-- **Two runs stay related up to a horizon** where each pair of steps keeps the relation and the
moves at each step are related wherever the runs have been related up to it. -/
theorem related_until {S S' A A' : Type} {P : Process S A} {P' : Process S' A'}
    (R : Nat → S → S' → Prop) (Act : Nat → A → A' → Prop) {N : Nat}
    (x : Nat → S) (x' : Nat → S') (act : Nat → A) (act' : Nat → A')
    (step : ∀ n, n < N → P.step (x n) (act n) (x (n + 1)))
    (step' : ∀ n, n < N → P'.step (x' n) (act' n) (x' (n + 1)))
    (keep : ∀ n, n < N → ∀ s s' a a' u u', R n s s' → Act n a a' →
      P.step s a u → P'.step s' a' u' → R (n + 1) u u')
    (start : R 0 (x 0) (x' 0))
    (acts : ∀ n, n < N → (∀ k, k ≤ n → R k (x k) (x' k)) → Act n (act n) (act' n)) :
    ∀ n, n ≤ N → R n (x n) (x' n) :=
  have upto : ∀ n, n ≤ N → ∀ k, k ≤ n → R k (x k) (x' k) := by
    intro n
    induction n with
    | zero =>
      intro _ k le
      have zero : k = 0 := Nat.eq_zero_of_le_zero le
      subst zero
      exact start
    | succ n ih =>
      intro le k lek
      have before := ih (Nat.le_of_succ_le le)
      cases Nat.lt_or_eq_of_le lek with
      | inl lt => exact before k (Nat.le_of_lt_succ lt)
      | inr same =>
        subst same
        have lt : n < N := Nat.lt_of_succ_le le
        exact keep n lt _ _ _ _ _ _ (before n (Nat.le_refl n)) (acts n lt before)
          (step n lt) (step' n lt)
  fun n le => upto n le n (Nat.le_refl n)

namespace Flow

variable {F C : Type} {L L' : Flow F C} {W W' : Web F C}

/-- A relation at each condition between two levels that adding the same amounts to both keeps. -/
def KeptByExchange (ρ : C → Nat → Nat → Prop) : Prop :=
  ∀ c x x' u u' k g, ρ c x x' → u + k = x + g → u' + k = x' + g → ρ c u u'

/-- Equality is kept by adding the same amounts. -/
theorem keptByExchange_eq : KeptByExchange (C := C) fun _ x x' => x = x' :=
  fun _ _ _ _ _ k _ same up up' =>
    add_right_cancel k (up.trans ((congrArg (· + _) same).trans up'.symm))

/-- A flow's levels on a set of conditions that may change with the step, as a process whose move
at a step is the step. -/
def onProcess (L : Flow F C) (A : Nat → C → Prop) : Process (C → Nat) Nat :=
  ⟨fun l t l' => ∀ c, A (t + 1) c → l' c + L.taken t c = l c + L.given t c⟩

/-- **Two flows keep their levels related on what has not been reached.** Each balances, up to the
horizon, on a set of conditions that may shrink with the step; the levels start related there; and
at each step the exchanges on the next step's set agree wherever the levels have been related so
far. Then up to the horizon the levels stay related on the set, for any relation adding the same
amounts keeps. -/
theorem levels_related_until {ρ : C → Nat → Nat → Prop} (shift : KeptByExchange ρ)
    {A : Nat → C → Prop} {N : Nat}
    (balanced : ∀ t, t < N → ∀ c, A (t + 1) c →
      W.level (t + 1) c + L.taken t c = W.level t c + L.given t c)
    (balanced' : ∀ t, t < N → ∀ c, A (t + 1) c →
      W'.level (t + 1) c + L'.taken t c = W'.level t c + L'.given t c)
    (shrink : ∀ t, t < N → ∀ c, A (t + 1) c → A t c)
    (start : ∀ c, A 0 c → ρ c (W.level 0 c) (W'.level 0 c))
    (moves : ∀ t, t < N → (∀ s, s ≤ t → ∀ c, A s c → ρ c (W.level s c) (W'.level s c)) →
      ∀ c, A (t + 1) c → L.taken t c = L'.taken t c ∧ L.given t c = L'.given t c) :
    ∀ t, t ≤ N → ∀ c, A t c → ρ c (W.level t c) (W'.level t c) :=
  related_until (P := onProcess L A) (P' := onProcess L' A)
    (fun n l l' => ∀ c, A n c → ρ c (l c) (l' c))
    (fun n a a' => a = n ∧ a' = n ∧ ∀ c, A (n + 1) c →
      L.taken n c = L'.taken n c ∧ L.given n c = L'.given n c)
    W.level W'.level (fun t => t) (fun t => t) balanced balanced'
    (fun n lt s s' a a' u u' rel ⟨here, here', agree⟩ st st' c hc => by
      have up : u c + L.taken n c = s c + L.given n c := by
        rw [← here]; exact st c (here ▸ hc)
      have up' : u' c + L.taken n c = s' c + L.given n c := by
        rw [(agree c hc).1, (agree c hc).2, ← here']; exact st' c (here' ▸ hc)
      exact shift c _ _ _ _ _ _ (rel c (shrink n lt c hc)) up up')
    start (fun n lt hist => ⟨rfl, rfl, moves n lt hist⟩)

end Flow

end Becoming
