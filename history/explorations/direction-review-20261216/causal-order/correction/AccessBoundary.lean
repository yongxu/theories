import InformationBoundary
import SharedInputs

/-!
# AccessBoundary: Connecting Causal-Cone Crossing to Multi-Step Recovery Paths

Connects the path-level causal-cone crossing theorem (`QuietAt.crossing`) to live multi-step
`aftercare` recovery paths reopening downstream access `access H k`, without assuming a single
remedy, a pre-installed gate, or replay-free delivery:
- `MissingOutside H q k y` records a strict causal predecessor `p` of `k` that has not yet
  occurred at `y` and lies outside `Cone H q`.
- `MissingOutside.out` shows that after `AddsOne H q x y`, reaching any state where `k` is seen
  or available exits `Inside H x q`.
- `missingOutside_of_closed` derives `MissingOutside H q k y` via `H.next_iff` whenever `k` is
  closed at `y`, occurs in some future physical state, and `¬H.net.prec q k`.
- `Reopened.outside` derives `MissingOutside H q k y` from a reopening at `y` together with
  another reopened state `t` lacking a non-`repair` event `q`, via `Reopened.predecessor`.
- `QuietAt.opening` applies `QuietAt.crossing` to any actual finite `pulse`-path from `(y, w)`
  that ends with `k` seen or available.
- `Serves.quiet_good` derives `QuietAt` for live `aftercare` service at any state `x` where an
  exclusive `act` commitment `d` has already occurred and is currently `good x d`.
- `Serves.opening_path` and `Serves.causal_notice` combine live service (`ok.free`, `Offer.empty`,
  `ok.to_access`, `Reach.hasPath`) with `QuietAt.opening` to exhibit an actual finite `pulse`-path
  reopening `access H k` that crosses `Inside H x q` at a `MarkedBy H route x q` state, yielding
  a `Novel` receipt-carrying event `f` in `Cone H q` with `¬H.net.prec f k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {K : Mandate S E} {act repair : E → Prop} {good : S → E → Prop}
  {x y t : S} {v w : V} {d q k : E}

/-- There is a strict causal predecessor `p` of `k` that has not yet occurred at `y` and lies
outside `Cone H q`. -/
def MissingOutside (H : Presentation D E) (q k : E) (y : S) : Prop :=
  ∃ p, H.net.prec p k ∧ ¬H.seen y p ∧ ¬Cone H q p

/-- If `q` does not strictly precede `k`, then no event in `Cone H q` strictly precedes `k`. -/
theorem Cone.not_prec {f : E} (hcone : Cone H q f) (notPrec : ¬H.net.prec q k) :
    ¬H.net.prec f k := by
  intro hfk
  rcases hcone with rfl | hqf
  · exact notPrec hfk
  · exact notPrec (H.net.precTrans hqf hfk)

/-- If `MissingOutside H q k y` holds after `AddsOne H q x y`, then any state `z` where `k` is
seen or available lies outside `Inside H x q`. -/
theorem MissingOutside.out (miss : MissingOutside H q k y) (a : AddsOne H q x y)
    {z : S} (endOk : H.seen z k ∨ Available H k z) : ¬Inside H x q z := by
  intro hin
  rcases miss with ⟨p, hpk, hnyp, hnc⟩
  have hzp : H.seen z p := by
    rcases endOk with hzk | havk
    · exact H.down z hpk hzk
    · exact ((H.next_iff z k).mp havk).1.2 p hpk
  rcases hin.2 p hzp with hxp | hqp
  · exact hnyp ((a.seen p).mpr (Or.inl hxp))
  · exact hnc hqp

/-- If `k` is closed at `y` (neither seen nor available), occurs in some future physical state
reachable from `y`, and `q` does not strictly precede `k`, then `MissingOutside H q k y` holds. -/
theorem missingOutside_of_closed (closed : ¬(H.seen y k ∨ Available H k y))
    (future : ∃ z, D.Reach y z ∧ H.seen z k) (notPrec : ¬H.net.prec q k) :
    MissingOutside H q k y := by
  have hny : ¬H.seen y k := fun h => closed (Or.inl h)
  have hnr : ¬Ready H.net (H.seen y) k := fun hr =>
    closed (Or.inr ((H.next_iff y k).mpr ⟨hr, future⟩))
  have hex : ∃ p, H.net.prec p k ∧ ¬H.seen y p := by
    apply Classical.byContradiction
    intro hno
    exact hnr ⟨hny, fun p hpk => Classical.byContradiction fun hnyp => hno ⟨p, hpk, hnyp⟩⟩
  rcases hex with ⟨p, hpk, hnyp⟩
  exact ⟨p, hpk, hnyp, fun hcone => Cone.not_prec hcone notPrec hpk⟩

/-- Any non-`repair` event absent at some reopened state `t` for `k` cannot strictly precede `k`. -/
theorem Reopened.not_prec (other : Reopened H repair k t) (absent : ¬H.seen t q)
    (env : ¬repair q) : ¬H.net.prec q k :=
  fun hprec => (other.predecessor hprec).elim absent env

/-- If `k` is reopened at `y` and another reopened state `t` for `k` lacks a non-`repair` event
`q`, then `MissingOutside H q k y` holds. -/
theorem Reopened.outside (here : Reopened H repair k y) (other : Reopened H repair k t)
    (absent : ¬H.seen t q) (env : ¬repair q) : MissingOutside H q k y :=
  missingOutside_of_closed here.1 here.extends_to (other.not_prec absent env)

/-- If a finite path `p` touches predicate `P`, then some state satisfies `P`. -/
theorem Touches.exists {T : Type u} {R : System T} :
    ∀ {i z : T} {p : R.Path i z} {P : T → Prop}, Touches p P → ∃ s, P s
  | i, _, .nil _, _, h => ⟨i, h⟩
  | i, _, .cons _ tail, _, h =>
    Or.elim h (fun hi => ⟨i, hi⟩) (fun htail => Touches.exists (p := tail) htail)

/-- Under `QuietAt` at `x`, after `AddsOne H q x y` and any finite replay burst `b`, if
`MissingOutside H q k y` holds, then every active `pulse`-path from `(y, w)` ending with `k` seen
or available itself visits a state still `Inside H x q` and already `MarkedBy H route x q`. -/
theorem QuietAt.opening (still : QuietAt H K menu route step init pick x)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H q x y) (b : Burst H route step y (pushAt route step q v) w)
    (miss : MissingOutside H q k y)
    {z : S × V} (p : (pulse H K (fixedMenus menu) route step init pick).Path (y, w) z)
    (endOk : H.seen z.1 k ∨ Available H k z.1) :
    Touches p (fun s => Inside H x q s.1 ∧ MarkedBy H route x q s.1) :=
  still.crossing here a b p (miss.out a endOk)

/-- Under live fixed-menu service for `aftercare`, once an exclusive `act` commitment `d` has
already occurred at `x` and is currently `good x d`, the controller is `QuietAt` at `x`:
no further `act` event can be offered, and `Settled` forbids every `repair` event. -/
theorem Serves.quiet_good
    (ok : Serves H (aftercare H act repair good (access H k)) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (hd : act d) (past : H.seen x d) (hgood : good x d) :
    QuietAt H (aftercare H act repair good (access H k)) menu route step init pick x := by
  intro m hm e hav hno hmenu
  have hor : act e ∨ repair e := Classical.byContradiction hno
  rcases hor with he | hrep
  · exact Offer.empty ex ⟨he, hav⟩ d past hd
  · rcases hav with ⟨z, hadd⟩
    have hset : Settled H act good (access H k) x := by
      intro c hc hxc
      rw [ex x c d hc hd hxc past]
      exact Or.inl hgood
    exact (ok.safe (x, m) hm e z hadd hmenu).2 hrep hset

/-- Under live fixed-menu service for `aftercare`, when an exclusive `act` commitment `d` was
`good` at `x` and an external non-`repair` step `q` advances `x` to `y` (followed by any finite
replay burst `b`) where `d` remains non-`good` along all `repairs`-paths, `access H k` is closed
at `y`, and some other reopened state `t` for `k` lacks `q`, there exists an actual finite
`pulse`-path `p` from `(y, w)` to `z` satisfying `access H k z.1 d` that visits a state still
`Inside H x q` and already `MarkedBy H route x q`. -/
theorem Serves.opening_path
    (ok : Serves H (aftercare H act repair good (access H k)) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (hd : act d) (past : H.seen x d) (hgood : good x d)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H q x y) (b : Burst H route step y (pushAt route step q v) w)
    (env : ¬repair q)
    (wrong : ∀ z, (repairs H repair).Reach y z → ¬good z d)
    (closed : ¬access H k y d)
    (other : Reopened H repair k t) (absent : ¬H.seen t q) :
    ∃ z, ∃ p : (pulse H (aftercare H act repair good (access H k)) (fixedMenus menu)
        route step init pick).Path (y, w) z,
      access H k z.1 d ∧ Touches p (fun s => Inside H x q s.1 ∧ MarkedBy H route x q s.1) := by
  have hna : ¬act q := fun hq => Offer.empty ex ⟨hq, y, a⟩ d past hd
  have hmenuq : menu (pick v) q := ok.free (x, v) here q ⟨y, a⟩ (fun hor => hor.elim hna env)
  have hyw : Running H menu route step init pick y w :=
    Burst.reach b (Reach.tail here (Or.inl ⟨q, a, hmenuq, rfl⟩))
  have pasty : H.seen y d := (a.seen d).mpr (Or.inl past)
  rcases ok.to_access ex hyw hd pasty wrong with ⟨z, hreach, hrep, _, hacc⟩
  rcases hreach.hasPath with ⟨p⟩
  have hreopen : Reopened H repair k y := ⟨closed, z.1, hrep, hacc⟩
  have hmiss : MissingOutside H q k y := hreopen.outside other absent env
  have hstill := ok.quiet_good ex hd past hgood
  exact ⟨z, p, hacc, hstill.opening here a b hmiss p hacc⟩

/-- Connecting live multi-step `aftercare` recovery to causal-cone crossing: under the hypotheses
of `Serves.opening_path`, there is an actual finite `pulse`-path `p` from `(y, w)` to `z`
reopening `access H k z.1 d` that touches `Inside H x q ∧ MarkedBy H route x q`, and hence there
exists a `Novel` receipt-carrying event `f` in `Cone H q` that does not strictly precede `k`. -/
theorem Serves.causal_notice
    (ok : Serves H (aftercare H act repair good (access H k)) (fixedMenus menu) route step init pick)
    (ex : Exclusive H act) (hd : act d) (past : H.seen x d) (hgood : good x d)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H q x y) (b : Burst H route step y (pushAt route step q v) w)
    (env : ¬repair q)
    (wrong : ∀ z, (repairs H repair).Reach y z → ¬good z d)
    (closed : ¬access H k y d)
    (other : Reopened H repair k t) (absent : ¬H.seen t q) :
    (∃ z, ∃ p : (pulse H (aftercare H act repair good (access H k)) (fixedMenus menu)
        route step init pick).Path (y, w) z,
      access H k z.1 d ∧ Touches p (fun s => Inside H x q s.1 ∧ MarkedBy H route x q s.1)) ∧
      ∃ f, Cone H q f ∧ Novel H route x f ∧ ¬H.net.prec f k := by
  have hpath := ok.opening_path ex hd past hgood here a b env wrong closed other absent
  refine ⟨hpath, ?_⟩
  rcases hpath with ⟨_, _, _, htouch⟩
  rcases Touches.exists htouch with ⟨_, _, hmark⟩
  rcases hmark with ⟨f, _, hcone, hnov⟩
  exact ⟨f, hcone, hnov, hcone.not_prec (other.not_prec absent env)⟩

end Intrinsic.Repair.Receipt
