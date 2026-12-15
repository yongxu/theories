import AlignReceipts
import LiveStream

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M O : Type u} {D : System S}

/-- Existence of a repeat-tolerant routed observer that answers every offered query in `O` from its
current summary, without queries mutating memory. Existence only; no computability is claimed. -/
def Knows (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (offered desired : S → O → Prop) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (answer : O → V → Prop) (fits : S → V → Prop),
    Observer H gate route step fits ∧
    Repeats H (pushAt route step) fits ∧
    ∀ x v, fits x v → ∀ q, offered x q → (desired x q ↔ answer q v)

/-- A repeat-tolerant routed observer can answer all offered queries iff every pair of states sharing
a first-receipt list agrees on every query offered at both. -/
theorem knows_iff {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {offered desired : S → O → Prop} :
    Knows H gate route offered desired ↔
      ∀ x y ls q, Firsts H gate route x ls → Firsts H gate route y ls →
        offered x q → offered y q → (desired x q ↔ desired y q) := by
  constructor
  · rintro ⟨V, step, answer, fits, ho, hrep, hans⟩ x y ls q hx hy hox hoy
    rcases Firsts.align hx hy ho hrep with ⟨v, hxv, hyv⟩
    exact (hans x v hxv q hox).trans (hans y v hyv q hoy).symm
  · intro h
    rcases learned H gate route with ⟨ho, hrep⟩
    refine ⟨List M, learn,
      fun q ls => ∃ x, Firsts H gate route x ls ∧ offered x q ∧ desired x q,
      Firsts H gate route, ho, hrep, ?_⟩
    intro x ls hxls q hox
    constructor
    · intro hdx
      exact ⟨x, hxls, hox, hdx⟩
    · rintro ⟨y, hyls, hoy, hdy⟩
      exact (h x y ls q hxls hyls hox hoy).mpr hdy

/-- Existence of a repeat-tolerant routed live executor whose query-only decision rule `answer`
implements `gate` on all controlled available events along `visits` (arbitrary duplicate delivery
allowed, queries do not mutate memory). Existence only; no computability is claimed. -/
def Implements (H : Presentation D E) (gate : S → E → Prop) (controlled : E → Prop)
    (route : E → Option M) (own : E → O) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (answer : O → V → Prop) (initial : V),
    ∀ x v, visits H controlled (fun _ => True) (pushAt route step) (fun e => answer (own e))
      initial x v →
      ∀ d, controlled d → Available H d x → (gate x d ↔ answer (own d) v)

/-- Under `free`, a repeat-tolerant routed live executor implements `gate` on controlled available
events iff states sharing a first-receipt list agree on `gate` for controlled available events with
the same `own` key. -/
theorem implements_iff {H : Presentation D E} {gate : S → E → Prop} {controlled : E → Prop}
    {route : E → Option M} {own : E → O}
    (free : ∀ x d, ¬controlled d → gate x d) :
    Implements H gate controlled route own ↔
      ∀ x y ls d e, Firsts H gate route x ls → Firsts H gate route y ls →
        controlled d → controlled e → Available H d x → Available H e y →
        own d = own e → (gate x d ↔ gate y e) := by
  constructor
  · rintro ⟨V, step, answer, initial, hvis⟩ x y ls d e hx hy hcd hce had hae hown
    rcases (tracks_iff H gate controlled (fun _ => True) (pushAt route step)
      (fun e => answer (own e)) initial free).mp hvis with ⟨fits, _, hr, hrep⟩
    have ho : Observer H gate route step fits := ⟨hr.start, hr.next⟩
    have hrep' : Repeats H (pushAt route step) fits :=
      fun x v hv d hseen => hrep x v hv d trivial hseen
    rcases Firsts.align hx hy ho hrep' with ⟨v, hxv, hyv⟩
    have h1 := hr.answers x v hxv d hcd had
    have h2 := hr.answers y v hyv e hce hae
    rw [hown] at h1
    exact h1.trans h2.symm
  · intro h
    rcases learned H gate route with ⟨ho, hrep⟩
    let answer : O → List M → Prop :=
      fun o ls => ∃ x d, Firsts H gate route x ls ∧ controlled d ∧
        Available H d x ∧ own d = o ∧ gate x d
    refine ⟨List M, learn, answer, [], ?_⟩
    refine (tracks_iff H gate controlled (fun _ => True) (pushAt route learn)
      (fun e => answer (own e)) [] free).mpr ?_
    refine ⟨Firsts H gate route, Firsts.start, ?_,
      fun x ls hls d _ hseen => hrep x ls hls d hseen⟩
    refine ⟨ho.start, ho.next, ?_⟩
    intro x ls hxls d hcd had
    constructor
    · intro hgd
      exact ⟨x, d, hxls, hcd, had, rfl, hgd⟩
    · rintro ⟨y, e, hyls, hce, hae, hown, hge⟩
      exact (h x y ls d e hxls hyls hcd hce had hae hown.symm).mpr hge

end Intrinsic.Repair.Receipt
