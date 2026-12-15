import CyclicPanel
import EffectiveRepair

/-!
# PanelState: Sink-Only Panel Wiring and Summary Invariant on `B.grow.model`

Connects a `Panel V` state machine to the five-signal grown expansion `B.grow.model`:
- `sent` is the sink-only wiring predicate, ensuring that only causal sinks advance the panel state
  (certified by `Background.sent_iff`).
- `watched`, `forward`, and `answer` are the operational panel interface: `forward` pushes the
  emitted `Letter` into the panel state on wired sinks and leaves the state unchanged otherwise,
  while `answer` queries the panel state.
- `marked`, `summary`, and `Fits` are proof-only invariant certificates (not used operationally).
- `Background.advance` shows that any single-event step avoiding `fixup T` advances `summary B P x`
  to `summary B P y` via `forward P v d`.
- `Background.repeat_seen` shows that when `Retries P` holds, re-delivering an already-seen event
  before `fixup T` leaves `summary B P x` unchanged.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T V : Type u}

/-- Sink-only wiring predicate: only the four endpoints and `job T` feed the panel state. -/
def sent : Node (Plus T) → Bool
  | .inr _ => true
  | .inl (.inr .nextTask) => true
  | _ => false

/-- Events whose admission is governed by the panel readout (`first`, `second`, and `fixup T`). -/
def watched (T : Type u) (d : Node (Plus T)) : Prop :=
  EitherAct (.inr first) (.inr second) d ∨ d = fixup T

/-- Operational panel state transition: advances via `P.push (v d)` only on wired sinks. -/
def forward (P : Panel V) (v : Node (Plus T) → Letter.{u}) (d : Node (Plus T)) (m : V) : V :=
  if sent d then P.push (v d) m else m

/-- Operational panel readout at event `d` in panel state `m`. -/
def answer (P : Panel V) (v : Node (Plus T) → Letter.{u}) (d : Node (Plus T)) (m : V) : Prop :=
  P.ask (v d) m = true

private theorem forward_of_sent {P : Panel V} {v : Node (Plus T) → Letter.{u}}
    {d : Node (Plus T)} {m : V} (hs : sent d = true) :
    forward P v d m = P.push (v d) m :=
  if_pos hs

private theorem forward_of_not_sent {P : Panel V} {v : Node (Plus T) → Letter.{u}}
    {d : Node (Plus T)} {m : V} (hs : sent d = false) :
    forward P v d m = m :=
  if_neg (by rw [hs]; intro h; cases h)

variable (B : Background T)

/-- Proof-only invariant certificate: classical Boolean indicator of whether endpoint `e` has been
seen in cut `x`. -/
noncomputable def marked (x : Cut B.grow) (e : EndPoint) : Bool :=
  @decide (B.grow.model.seen x (.inr e)) (Classical.propDecidable _)

/-- Specification of the proof-only endpoint indicator `marked`. -/
theorem marked_iff (x : Cut B.grow) (e : EndPoint) :
    marked B x e = true ↔ B.grow.model.seen x (.inr e) := by
  unfold marked
  cases Classical.propDecidable (B.grow.model.seen x (.inr e)) with
  | isTrue ht => exact ⟨fun _ => ht, fun _ => rfl⟩
  | isFalse hf => exact ⟨fun h => (by cases h), fun ht => False.elim (hf ht)⟩

private theorem marked_eq_false {x : Cut B.grow} {e : EndPoint}
    (h : ¬B.grow.model.seen x (.inr e)) : marked B x e = false := by
  cases hm : marked B x e with
  | false => rfl
  | true => exact False.elim (h ((marked_iff B x e).mp hm))

private theorem marked_eq_of_ne {d : Node (Plus T)} {x y : Cut B.grow}
    (h : AddsOne B.grow.model d x y) (e : EndPoint) (hne : d ≠ .inr e) :
    marked B x e = marked B y e := by
  cases hmx : marked B x e with
  | true =>
    have hseen : B.grow.model.seen y (.inr e) :=
      (h.seen (.inr e)).mpr (Or.inl ((marked_iff B x e).mp hmx))
    exact ((marked_iff B y e).mpr hseen).symm
  | false =>
    have hny : ¬B.grow.model.seen y (.inr e) := fun hy => by
      rcases (h.seen (.inr e)).mp hy with hx | heq
      · have ht := (marked_iff B x e).mpr hx
        rw [hmx] at ht
        cases ht
      · exact hne heq.symm
    exact (marked_eq_false B hny).symm

/-- Proof-only invariant certificate: panel state encoding the four seen-endpoint bits of cut `x`. -/
noncomputable def summary (P : Panel V) (x : Cut B.grow) : V :=
  P.pack (marked B x first) (marked B x second) (marked B x report) (marked B x review)

/-- Proof-only invariant certificate: cut `x` is reachable under `operate B v`, and before `fixup T`
the panel state `m` agrees with `summary B P x`. -/
def Fits (P : Panel V) (v : Node (Plus T) → Letter.{u}) (x : Cut B.grow) (m : V) : Prop :=
  (gated B.grow.model (operate B v)).Reach B.grow.world.root x ∧
    (¬B.grow.model.seen x (fixup T) → m = summary B P x)

/-- Under `Anchored B`, `sent` selects precisely the causal sinks (`outputs B.grow.model`). -/
theorem Background.sent_iff (trim : Anchored B) (d e : Node (Plus T)) :
    sent d = true ↔ outputs B.grow.model d e := by
  rw [B.sinks trim d e]
  cases d with
  | inr t => exact ⟨fun _ => Or.inr ⟨t, rfl⟩, fun _ => rfl⟩
  | inl a =>
    cases a with
    | inl _ =>
      constructor
      · intro h; cases h
      · rintro (h | ⟨_, h⟩)
        · injection h with h'; cases h'
        · cases h
    | inr a =>
      cases a with
      | repair =>
        constructor
        · intro h; cases h
        · rintro (h | ⟨_, h⟩)
          · injection h with h'; injection h' with h''; cases h''
          · cases h
      | nextTask => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

variable {v : Node (Plus T) → Letter.{u}} {P : Panel V}

/-- Every single-event step avoiding `fixup T` advances `summary B P x` to `summary B P y` via
`forward P v d`. -/
theorem Background.advance (hv : Signals (immediate B.grow.model) update5 v)
    {d : Node (Plus T)} {x y : Cut B.grow}
    (h : AddsOne B.grow.model d x y) (hny : ¬B.grow.model.seen y (fixup T)) :
    forward P v d (summary B P x) = summary B P y := by
  cases d with
  | inl a =>
    cases a with
    | inl _ =>
      rw [forward_of_not_sent rfl]
      unfold summary
      rw [marked_eq_of_ne B h first (by intro heq; cases heq),
        marked_eq_of_ne B h second (by intro heq; cases heq),
        marked_eq_of_ne B h report (by intro heq; cases heq),
        marked_eq_of_ne B h review (by intro heq; cases heq)]
    | inr a =>
      cases a with
      | repair => exact False.elim (hny h.2.2)
      | nextTask => exact False.elim (hny (B.grow.model.down y B.reserve.cost h.2.2))
  | inr e =>
    rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
    rw [forward_of_sent rfl]
    unfold summary
    cases e with
    | first =>
      rw [h1, marked_eq_false B h.2.1, (marked_iff B y first).mpr h.2.2,
        marked_eq_of_ne B h second (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h report (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h review (by intro heq; injection heq with h'; cases h')]
      exact (P.first _ _ _).symm
    | second =>
      rw [h2, marked_eq_of_ne B h first (by intro heq; injection heq with h'; cases h'),
        marked_eq_false B h.2.1, (marked_iff B y second).mpr h.2.2,
        marked_eq_of_ne B h report (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h review (by intro heq; injection heq with h'; cases h')]
      exact (P.second _ _ _).symm
    | report =>
      rw [hq, marked_eq_of_ne B h first (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h second (by intro heq; injection heq with h'; cases h'),
        marked_eq_false B h.2.1, (marked_iff B y report).mpr h.2.2,
        marked_eq_of_ne B h review (by intro heq; injection heq with h'; cases h')]
      exact (P.report _ _ _).symm
    | review =>
      rw [hs, marked_eq_of_ne B h first (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h second (by intro heq; injection heq with h'; cases h'),
        marked_eq_of_ne B h report (by intro heq; injection heq with h'; cases h'),
        marked_eq_false B h.2.1, (marked_iff B y review).mpr h.2.2]
      exact (P.review _ _ _).symm

/-- When `Retries P` holds, repeating an already-seen event before `fixup T` leaves `summary B P x`
unchanged. -/
theorem Background.repeat_seen (hv : Signals (immediate B.grow.model) update5 v)
    (hp : Retries P) {x : Cut B.grow} (hnx : ¬B.grow.model.seen x (fixup T))
    {d : Node (Plus T)} (hd : B.grow.model.seen x d) :
    forward P v d (summary B P x) = summary B P x := by
  cases d with
  | inl a =>
    cases a with
    | inl _ => exact forward_of_not_sent rfl
    | inr a =>
      cases a with
      | repair => exact False.elim (hnx hd)
      | nextTask => exact False.elim (hnx (B.grow.model.down x B.reserve.cost hd))
  | inr e =>
    rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
    rcases hp with ⟨hp1, hp2, hpq, hps⟩
    have hm : marked B x e = true := (marked_iff B x e).mpr hd
    rw [forward_of_sent rfl]
    unfold summary
    cases e with
    | first =>
      rw [h1, hm]
      exact hp1 _ _ _
    | second =>
      rw [h2, hm]
      exact hp2 _ _ _
    | report =>
      rw [hq, hm]
      exact hpq _ _ _
    | review =>
      rw [hs, hm]
      exact hps _ _ _

end Intrinsic.Repair.Expansion
