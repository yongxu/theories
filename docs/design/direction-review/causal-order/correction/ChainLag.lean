import ReadingAge

/-!
# ChainLag: Causal-Chain Maturity and Concurrency-Invariant Reading Lag

Separates causal-chain depth from global actual-event count without introducing any physical
clock interpretation:
- `Mature H x n e`: event `e` has a strict causal successor chain of length at least `n`
  contained within the cut `x`, ignoring unrelated concurrent changes.
- `mature_seen`, `mature_down`: every `n`-mature event in `x` is already seen in `x`, and
  `Mature H x n` is downward-closed under `H.net.prec`.
- `mature_earlier`: any prefix cut `z` within `n` steps of `x` already contains every
  `n`-mature event of `x`.
- `chainLag`: admissible readings at `(x, d)` taken at a prefix cut `z` (`z = x` or
  `Available H d z`, `D.Reach z x`) that already covers `Mature H x n`.
- `aged_chain`, `chain_total`, `chain_zero`: global event-count lag `aged` implies `chainLag`,
  `chainLag` is total, and `chainLag` at `0` coincides with exact observation at `x`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Event `e` has a strict causal successor chain of length at least `n` within cut `x`,
ignoring unrelated concurrent events (with no physical clock interpretation). -/
def Mature (H : Presentation D E) (x : S) : Nat → E → Prop
  | 0, e => H.seen x e
  | n + 1, e => ∃ f, H.net.prec e f ∧ Mature H x n f

/-- Every `n`-mature event at cut `x` is seen at `x`. -/
theorem mature_seen {x : S} {n : Nat} {e : E} (h : Mature H x n e) : H.seen x e := by
  induction n generalizing e with
  | zero => exact h
  | succ _ ih =>
    rcases h with ⟨f, hef, hmf⟩
    exact H.down x hef (ih hmf)

/-- `Mature H x n` is downward-closed under strict causal precedence. -/
theorem mature_down (H : Presentation D E) (x : S) (n : Nat) : Down H.net (Mature H x n) := by
  intro _ _ hpq hq
  cases n with
  | zero => exact H.down x hpq hq
  | succ _ =>
    rcases hq with ⟨f, hqf, hmf⟩
    exact ⟨f, H.net.precTrans hpq hqf, hmf⟩

/-- Any prefix cut `z` connected to `x` by a path of length at most `n` already sees every
`n`-mature event of `x`. -/
theorem mature_earlier {x z : S} {n : Nat} {e : E} (p : D.Path z x) (len : p.length ≤ n)
    (h : Mature H x n e) : H.seen z e := by
  induction p generalizing n e with
  | nil _ => exact mature_seen h
  | @cons z' y _ hstep _ ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ len)
    | succ _ =>
      rcases h with ⟨f, hef, hmf⟩
      have hyf : H.seen y f := ih (Nat.le_of_succ_le_succ len) hmf
      exact Classical.byContradiction fun hnez =>
        match (H.seen_step_iff hstep hnez (H.down y hef hyf) f).mp hyf with
        | Or.inl hzf => hnez (H.down z' hef hzf)
        | Or.inr hfe => H.net.precIrrefl e (hfe ▸ hef)

/-- Admissible readings at `(x, d)` with causal-chain lag at most `n`: taken at a prefix cut `z`
(`z = x` or an earlier cut where `d` was already available, with `D.Reach z x`) that already sees
every `n`-mature event of `x`. -/
def chainLag (I : Feed H) (C : E → E → Prop) (n : Nat) (x : S) (d : E)
    (o : Report.{u} × (Report.{u} → Prop)) : Prop :=
  ∃ z, (z = x ∨ Available H d z) ∧ D.Reach z x ∧
    (∀ e, Mature H x n e → H.seen z e) ∧ observation I C z d = o

/-- Every reading admissible under global actual-event lag `aged` is also admissible under
causal-chain lag `chainLag`. -/
theorem aged_chain {I : Feed H} {C : E → E → Prop} {n : Nat} {x : S} {d : E}
    {o : Report.{u} × (Report.{u} → Prop)}
    (h : aged I C n x d o) : chainLag I C n x d o := by
  rcases h with ⟨z, hz, ⟨p, hp⟩, hobs⟩
  exact ⟨z, hz, p.reach, fun _ hm => mature_earlier p hp hm, hobs⟩

/-- Every `(x, d)` admits at least its current reading under `chainLag` at any bound `n`. -/
theorem chain_total (I : Feed H) (C : E → E → Prop) (n : Nat) :
    ∀ x d, ∃ o, chainLag I C n x d o :=
  fun x d => ⟨observation I C x d, x, Or.inl rfl, Reach.refl x, fun _ hm => mature_seen hm, rfl⟩

/-- At causal-chain lag `0`, `chainLag` coincides with exact observation at `x`. -/
theorem chain_zero (I : Feed H) (C : E → E → Prop) (x : S) (d : E)
    (o : Report.{u} × (Report.{u} → Prop)) :
    chainLag I C 0 x d o ↔ observation I C x d = o := by
  constructor
  · rintro ⟨z, _, hzx, hcov, hobs⟩
    have hxz : D.Reach x z := (H.reach_iff x z).mpr hcov
    have hEq : z = x := H.laws.antisymm hzx hxz
    exact hEq ▸ hobs
  · intro hobs
    exact ⟨x, Or.inl rfl, Reach.refl x, fun _ hx => hx, hobs⟩

end Intrinsic.Repair
