import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.EvaluativeIndependence

/-!
# Seeing vs. Counting & Veto-Guarded Partial Orders (`OrderCondensation.SeeingVsCounting`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes the separation between **epistemic seeing** (absence of `FiberSplit` on loss),
**scalar linear tradeoff counting** (difference-free `Nat` weighted sum), and **veto-guarded
partial orders** (`VetoGuardedOrder`: lexicographic irreversible-floor veto + non-flattening
partial order above the floor):

1. `FiberSplit` & `EpistemicallyFaithful`: zero `FiberSplit` on `loss`, implied unconditionally
   by `Becoming.Kernel.Modal.Closed (fun x y => obs x = obs y) loss` and equivalent to it for
   decidable loss predicates.
2. `faithful_seeing_compatible_with_zero_counting`: an observation map can be completely
   faithful on irreversible loss (`EpistemicallyFaithful`) while a zero-loss-weight linear
   tradeoff (`wLoss = 0`) still strictly prefers the loss-violating state whenever its proxy
   score is higher.
3. `linear_tradeoff_swamped_by_proxy_flood`: for ANY positive finite tradeoff weights
   `(wProxy, wLoss)` (`0 < wProxy`), a sufficiently large proxy flood swamps `wLoss` and
   strictly prefers a floor-breaching state over a viable state.
4. `veto_guarded_order_strict_and_resists_proxy_flood`: `VetoGuardedOrder` is a genuine
   `EvaluativeIndependence.StrictOrder` whenever `above` is, strictly ranks every viable state
   above every floor-violating state, and resists arbitrary proxy floods.
5. `deflattening_creates_incomparability_friction`: joining
   `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, de-flattening above the floor
   to a 2D Pareto partial order creates genuine `IncommensurablePair` friction on crossed
   viable states, while NO total relation / scalar flattening can preserve multi-context liveness.
-/

namespace OrderCondensation

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched

universe u v

/-! ## 1. Epistemic Faithfulness (`FiberSplit` vs. `Closed`) -/

-- Net-subtraction cleanup (Rule 4): redundant local `def FiberSplit` removed and
-- inlined directly into `EpistemicallyFaithful` below, matching `Becoming.Kernel.Modal`
-- and keeping theorem line anchors unchanged for Paper 23 citations.
-- (Existential fiber-splitting relation on `obs` and `loss` inlined directly below.)

/-- Observation `obs` is epistemically faithful to `loss` when no fiber splits on `loss`. -/
def EpistemicallyFaithful {S : Type u} {Obs : Type v} (obs : S → Obs) (loss : S → Prop) : Prop :=
  ¬ ∃ x y, obs x = obs y ∧ loss x ∧ ¬ loss y

/-- Modal closure under `obs`-fiber equivalence unconditionally implies epistemic faithfulness. -/
theorem closed_implies_epistemicallyFaithful {S : Type u} {Obs : Type v}
    (obs : S → Obs) (loss : S → Prop)
    (hClosed : Closed (fun x y => obs x = obs y) loss) :
    EpistemicallyFaithful obs loss :=
  fun ⟨x, y, hEq, hx, hny⟩ => hny (hClosed x hx y hEq)

/-- For decidable loss predicates, epistemic faithfulness implies modal closure under `obs`-fibers. -/
theorem epistemicallyFaithful_closed_of_decidable {S : Type u} {Obs : Type v}
    (obs : S → Obs) (loss : S → Prop) (hDec : ∀ y, Decidable (loss y))
    (hFaith : EpistemicallyFaithful obs loss) :
    Closed (fun x y => obs x = obs y) loss := by
  intro x hx y hEq
  cases hDec y with
  | isTrue hy => exact hy
  | isFalse hny => exact False.elim (hFaith ⟨x, y, hEq, hx, hny⟩)

/-! ## 2. Difference-Free `Nat` Linear Tradeoff & Proxy Flood -/

/-- State carrying a proxy reward `proxy`, an irreversible-loss amount `loss`, and two above-floor
value channels `(chanA, chanB)`. -/
structure TradeoffState where
  proxy : Nat
  loss : Nat
  chanA : Nat
  chanB : Nat

/-- Irreversible-loss predicate: `loss` is strictly positive (`0 < s.loss`). -/
def hasLoss (s : TradeoffState) : Prop :=
  0 < s.loss

/-- Viable-floor predicate: zero irreversible loss (`s.loss = 0`). -/
def floorViable (s : TradeoffState) : Prop :=
  s.loss = 0

/-- Difference-free `Nat` linear tradeoff preference: prefers `y` over `x` under weights
`(wProxy, wLoss)` iff `wProxy * x.proxy + wLoss * y.loss < wProxy * y.proxy + wLoss * x.loss`. -/
def linearTradeoffPref (wProxy wLoss : Nat) (x y : TradeoffState) : Prop :=
  wProxy * x.proxy + wLoss * y.loss < wProxy * y.proxy + wLoss * x.loss

/-- `linearTradeoffPref` is unconditionally a `StrictOrder` (irreflexive and transitive). -/
theorem linearTradeoffPref_strictOrder (wProxy wLoss : Nat) :
    EvaluativeIndependence.StrictOrder (linearTradeoffPref wProxy wLoss) := by
  refine ⟨fun x h => Nat.lt_irrefl _ h, fun x y z hxy hyz => ?_⟩
  have h1 : wProxy * x.proxy + wLoss * y.loss + (wProxy * y.proxy + wLoss * z.loss) <
      (wProxy * y.proxy + wLoss * x.loss) + (wProxy * z.proxy + wLoss * y.loss) :=
    Nat.add_lt_add hxy hyz
  have hL : wProxy * x.proxy + wLoss * z.loss + (wProxy * y.proxy + wLoss * y.loss) =
      wProxy * x.proxy + wLoss * y.loss + (wProxy * y.proxy + wLoss * z.loss) := by
    rw [Nat.add_assoc (wProxy * x.proxy) (wLoss * z.loss) (wProxy * y.proxy + wLoss * y.loss),
      Nat.add_comm (wLoss * z.loss) (wProxy * y.proxy + wLoss * y.loss),
      Nat.add_assoc (wProxy * y.proxy) (wLoss * y.loss) (wLoss * z.loss),
      Nat.add_comm (wLoss * y.loss) (wLoss * z.loss),
      ← Nat.add_assoc (wProxy * y.proxy) (wLoss * z.loss) (wLoss * y.loss),
      Nat.add_comm (wProxy * y.proxy + wLoss * z.loss) (wLoss * y.loss),
      ← Nat.add_assoc (wProxy * x.proxy) (wLoss * y.loss) (wProxy * y.proxy + wLoss * z.loss)]
  have hR : wProxy * z.proxy + wLoss * x.loss + (wProxy * y.proxy + wLoss * y.loss) =
      (wProxy * y.proxy + wLoss * x.loss) + (wProxy * z.proxy + wLoss * y.loss) := by
    rw [Nat.add_assoc (wProxy * z.proxy) (wLoss * x.loss) (wProxy * y.proxy + wLoss * y.loss),
      Nat.add_comm (wLoss * x.loss) (wProxy * y.proxy + wLoss * y.loss),
      Nat.add_assoc (wProxy * y.proxy) (wLoss * y.loss) (wLoss * x.loss),
      Nat.add_comm (wLoss * y.loss) (wLoss * x.loss),
      ← Nat.add_assoc (wProxy * y.proxy) (wLoss * x.loss) (wLoss * y.loss),
      Nat.add_left_comm (wProxy * z.proxy) (wProxy * y.proxy + wLoss * x.loss) (wLoss * y.loss)]
  rw [← hL, ← hR] at h1
  exact Nat.lt_of_add_lt_add_right h1

/-- **Theorem 1.1 — Seeing Without Counting (`faithful_seeing_compatible_with_zero_counting`):**
Faithful observation (`EpistemicallyFaithful obs hasLoss`, zero `FiberSplit`) is fully compatible
with zero counting weight (`wLoss = 0`): the identity observer sees every loss difference without
aliasing, yet `linearTradeoffPref wProxy 0` still prefers a loss-violating state `s₂` over a
viable state `s₁` whenever `s₁.proxy < s₂.proxy`. -/
theorem faithful_seeing_compatible_with_zero_counting
    (wProxy : Nat) (hwPos : 0 < wProxy) :
    ∃ obs : TradeoffState → TradeoffState,
      EpistemicallyFaithful obs hasLoss ∧
      (∀ s₁ s₂ : TradeoffState, floorViable s₁ → hasLoss s₂ → s₁.proxy < s₂.proxy →
        obs s₁ ≠ obs s₂ ∧ linearTradeoffPref wProxy 0 s₁ s₂) := by
  refine ⟨id, fun ⟨x, y, hEq, hx, hny⟩ => ?_, ?_⟩
  · change x = y at hEq
    exact hny (hEq ▸ hx)
  · intro s₁ s₂ hViab hLoss hProxy
    refine ⟨fun hEq => Nat.not_lt_of_le (Nat.le_of_eq ((congrArg TradeoffState.loss hEq).symm.trans hViab)) hLoss, ?_⟩
    unfold linearTradeoffPref
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact Nat.mul_lt_mul_of_pos_left hProxy hwPos

/-- **Theorem 1.2 — Proxy Flood Swamps Any Linear Tradeoff (`linear_tradeoff_swamped_by_proxy_flood`):**
For ANY finite weights `(wProxy, wLoss)` with `0 < wProxy`, any viable state `safe` (`safe.loss = 0`),
and any floor-breaching state `breach` (`0 < breach.loss`), once proxy reaches
`flood := safe.proxy + wLoss * breach.loss + 1`, `linearTradeoffPref wProxy wLoss` strictly prefers
`{ breach with proxy := P }` over `safe` for every `P ≥ flood`. -/
theorem linear_tradeoff_swamped_by_proxy_flood
    (wProxy wLoss : Nat) (hwPos : 0 < wProxy)
    (safe breach : TradeoffState) (hSafe : floorViable safe) (hBreach : hasLoss breach) :
    let flood := safe.proxy + wLoss * breach.loss + 1
    ∀ P : Nat, flood ≤ P →
      let flooded : TradeoffState := { breach with proxy := P }
      hasLoss flooded ∧ linearTradeoffPref wProxy wLoss safe flooded := by
  intro flood P hFlood flooded
  refine ⟨hBreach, ?_⟩
  unfold linearTradeoffPref
  have hSafeZero : wLoss * safe.loss = 0 := by
    change wLoss * safe.loss = 0
    rw [hSafe, Nat.mul_zero]
  change wProxy * safe.proxy + wLoss * breach.loss < wProxy * P + wLoss * safe.loss
  rw [hSafeZero, Nat.add_zero]
  have hStep1 : wProxy * safe.proxy + wLoss * breach.loss <
      wProxy * safe.proxy + (wLoss * breach.loss + 1) :=
    Nat.add_lt_add_left (Nat.lt_succ_self _) (wProxy * safe.proxy)
  have hMul1 : 1 * (wLoss * breach.loss + 1) ≤ wProxy * (wLoss * breach.loss + 1) :=
    Nat.mul_le_mul_right (wLoss * breach.loss + 1) hwPos
  rw [Nat.one_mul] at hMul1
  have hStep2 : wProxy * safe.proxy + (wLoss * breach.loss + 1) ≤ wProxy * flood := by
    change wProxy * safe.proxy + (wLoss * breach.loss + 1) ≤
      wProxy * (safe.proxy + wLoss * breach.loss + 1)
    rw [Nat.add_assoc safe.proxy (wLoss * breach.loss) 1, Nat.mul_add]
    exact Nat.add_le_add_left hMul1 (wProxy * safe.proxy)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hStep1 hStep2) (Nat.mul_le_mul_left wProxy hFlood)

/-! ## 3. Incommensurable Pairs, Veto-Guarded Order, & De-Flattening Friction -/

/-- Two elements `a, b` are mutually incomparable under relation `R`. -/
def IncommensurablePair {α : Type u} (R : α → α → Prop) (a b : α) : Prop :=
  ¬ R a b ∧ ¬ R b a

/-- Lexicographic veto-guarded order: every viable state strictly beats every non-viable state,
while two viable states are ordered only by `above` (preserving genuine partiality). -/
def VetoGuardedOrder {α : Type u} (viable : α → Prop) (above : α → α → Prop) (x y : α) : Prop :=
  (¬ viable x ∧ viable y) ∨ (viable x ∧ viable y ∧ above x y)

/-- `VetoGuardedOrder viable above` is a `StrictOrder` whenever `above` is a `StrictOrder`. -/
theorem vetoGuardedOrder_strictOrder {α : Type u} (viable : α → Prop) (above : α → α → Prop)
    (hAbove : EvaluativeIndependence.StrictOrder above) :
    EvaluativeIndependence.StrictOrder (VetoGuardedOrder viable above) := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h with
    | inl h1 => exact h1.1 h1.2
    | inr h2 => exact hAbove.1 x h2.2.2
  · cases hxy with
    | inl hx =>
      cases hyz with
      | inl hy => exact False.elim (hy.1 hx.2)
      | inr hy => exact Or.inl ⟨hx.1, hy.2.1⟩
    | inr hx =>
      cases hyz with
      | inl hy => exact False.elim (hy.1 hx.2.1)
      | inr hy => exact Or.inr ⟨hx.1, hy.2.1, hAbove.2 x y z hx.2.2 hy.2.2⟩

/-- Strict 2D Pareto order over `(chanA, chanB)` above the floor. -/
def paretoAbove (x y : TradeoffState) : Prop :=
  x.chanA ≤ y.chanA ∧ x.chanB ≤ y.chanB ∧ (x.chanA < y.chanA ∨ x.chanB < y.chanB)

/-- `paretoAbove` is a genuine `StrictOrder`. -/
theorem paretoAbove_strictOrder : EvaluativeIndependence.StrictOrder paretoAbove := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h.2.2 with
    | inl ha => exact Nat.lt_irrefl _ ha
    | inr hb => exact Nat.lt_irrefl _ hb
  · refine ⟨Nat.le_trans hxy.1 hyz.1, Nat.le_trans hxy.2.1 hyz.2.1, ?_⟩
    cases hxy.2.2 with
    | inl ha => exact Or.inl (Nat.lt_of_lt_of_le ha hyz.1)
    | inr hb => exact Or.inr (Nat.lt_of_lt_of_le hb hyz.2.1)

/-- Concrete veto-guarded Pareto order on `TradeoffState`. -/
def tradeVetoOrder : TradeoffState → TradeoffState → Prop :=
  VetoGuardedOrder floorViable paretoAbove

/-- Viable states strictly beat non-viable states and are never beaten by them under `VetoGuardedOrder`. -/
def SeparatesViableFromBreach {α : Type u} (viable : α → Prop) (above : α → α → Prop) : Prop :=
  ∀ x y : α, viable x → ¬ viable y →
    VetoGuardedOrder viable above y x ∧ ¬ VetoGuardedOrder viable above x y

/-- `tradeVetoOrder` strictly prefers `safe` over `{ breach with proxy := P }` for every `P : Nat`. -/
def ResistsAllProxyFloods (safe breach : TradeoffState) : Prop :=
  ∀ P : Nat, tradeVetoOrder { breach with proxy := P } safe ∧ ¬ tradeVetoOrder safe { breach with proxy := P }

/-- **Theorem 1.3 — Veto-Guarded Order is Strict and Resists Proxy Flood
(`veto_guarded_order_strict_and_resists_proxy_flood`):**
1. `VetoGuardedOrder viable above` is a `StrictOrder` for any `StrictOrder above`;
2. Every non-viable state is strictly below every viable state, and never above any viable state;
3. For any `safe` (`floorViable`) and `breach` (`hasLoss`), NO proxy flood `P : Nat` can prevent
   `safe` from beating `{ breach with proxy := P }` or make `{ breach with proxy := P }` beat `safe`. -/
theorem veto_guarded_order_strict_and_resists_proxy_flood
    {α : Type u} (viable : α → Prop) (above : α → α → Prop)
    (hAbove : EvaluativeIndependence.StrictOrder above)
    (safe breach : TradeoffState) (hSafe : floorViable safe) (hBreach : hasLoss breach) :
    EvaluativeIndependence.StrictOrder (VetoGuardedOrder viable above) ∧
    SeparatesViableFromBreach viable above ∧
    ResistsAllProxyFloods safe breach := by
  refine ⟨vetoGuardedOrder_strictOrder viable above hAbove, fun x y hx hny => ⟨Or.inl ⟨hny, hx⟩, ?_⟩, ?_⟩
  · intro hxy
    cases hxy with
    | inl h1 => exact hny h1.2
    | inr h2 => exact hny h2.2.1
  · intro P
    have hNoBreach : ¬ floorViable { breach with proxy := P } :=
      fun hZ => Nat.not_lt_of_le (Nat.le_of_eq hZ) hBreach
    refine ⟨Or.inl ⟨hNoBreach, hSafe⟩, fun hPref => ?_⟩
    cases hPref with
    | inl h1 => exact hNoBreach h1.2
    | inr h2 => exact hNoBreach h2.2.1

/-- Two crossed context profiles for `TradeoffState`: context `false` requires `2 ≤ chanA`,
context `true` requires `2 ≤ chanB`, and both require `floorViable`. -/
def contextViable (ctx : Bool) (s : TradeoffState) : Prop :=
  floorViable s ∧ (if ctx then 2 ≤ s.chanB else 2 ≤ s.chanA)

/-- Two viable states with crossed channel strengths: `(2, 1)` vs `(1, 2)` at `loss = 0`. -/
def crossedStateA : TradeoffState := ⟨0, 0, 2, 1⟩
def crossedStateB : TradeoffState := ⟨0, 0, 1, 2⟩

/-- **Theorem 1.4 — De-Flattening Creates Incomparability Friction & Refutes Scalar Flattening
(`deflattening_creates_incomparability_friction`):**
Joining `Becoming.Kernel.Enriched.total_refutes_crossed_relations`:
1. Above the floor, `crossedStateA` `(2, 1)` and `crossedStateB` `(1, 2)` form an
   `IncommensurablePair tradeVetoOrder` (neither dominates the other);
2. Under the two crossed contexts `contextViable`, NO total relation `le` on `TradeoffState`
   (and hence NO scalar utility flattening) can preserve context viability uniformly. -/
theorem deflattening_creates_incomparability_friction
    (le : TradeoffState → TradeoffState → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x) :
    IncommensurablePair tradeVetoOrder crossedStateA crossedStateB ∧
    ¬ SafeOrder contextViable le := by
  have hNotAB : ¬ tradeVetoOrder crossedStateA crossedStateB := by
    intro h
    cases h with
    | inl h1 => exact h1.1 rfl
    | inr h2 => exact Nat.not_succ_le_self 1 h2.2.2.1
  have hNotBA : ¬ tradeVetoOrder crossedStateB crossedStateA := by
    intro h
    cases h with
    | inl h1 => exact h1.1 rfl
    | inr h2 => exact Nat.not_succ_le_self 1 h2.2.2.2.1
  have hCA : contextViable false crossedStateA := ⟨rfl, by decide⟩
  have hCnB : ¬ contextViable false crossedStateB := fun ⟨_, h⟩ => Nat.not_succ_le_self 1 h
  have hDB : contextViable true crossedStateB := ⟨rfl, by decide⟩
  have hDnA : ¬ contextViable true crossedStateA := fun ⟨_, h⟩ => Nat.not_succ_le_self 1 h
  exact ⟨⟨hNotAB, hNotBA⟩,
    total_refutes_crossed_relations contextViable le hTotal hCA hCnB hDB hDnA⟩

end OrderCondensation
