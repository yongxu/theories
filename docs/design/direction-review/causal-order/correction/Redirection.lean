import RoutedStep
import ServedWindow

/-!
# Redirection: Forced Reversal, Premature Commitment, Genuine Repair, and Reopened Access

From live fixed-menu service (`Serves`) for `dueFor H a b q s r k` alone—without pre-supplying a
correct gate or observation table—this module extracts a full routed `Redirection` witness across
every reachable memory under arbitrary finite replay (extendable at any step via `Passes.after`),
while noting that premature commitment is not forced on every schedule (`timely` shows the `s`-first
branch restores `a` without committing `b`):
- `Redirection` bundles the initial reachable cut `x`, authorization reversal at `y` (`a` denied,
  `b` passing to `i`), timely review (`y →(s) z` restoring `a`), premature commitment (`y →(b) i`
  holding `r` denied, then late `i →(s) w` where `access H k w b` fails), genuine repair
  (`w →(r) j`), reopened executable follow-up (`j →(k) l` with `(immediate H).input r k`), and
  permanent trace (`b`, `s` seen at `l` with `a` permanently excluded in every future of `l`).
- `Serves.redirects` derives `Redirection` directly from `Serves.window`, `Reserve.reopens`, and
  `BeforeRepair`.
- `Redirection.information` extracts the three `Novel` receipt obligations (`q` at `x`, `s` at `y`,
  `s` at `i`), distinct routing `route q ≠ route s`, and menu separation between reachable memories
  at `i` and `w`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {a b q s r k : E}

/-- Full routed witness of authorization reversal, premature commitment, post-hoc repair, and
reopened downstream execution `k`, valid at every `driven`-reachable memory under arbitrary finite
replay (composable with `Passes.after`). -/
structure Redirection (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B)
    (a b q s r k : E) (x y z i w j l : S) : Prop where
  start : ∃ v, Running H menu route step init pick x v
  original : Permitted H menu route step init pick x a ∧ Denied H menu route step init pick x b
  report : Passes H menu route step init pick x q y
  reverse : Denied H menu route step init pick y a ∧ Passes H menu route step init pick y b i
  timely : Passes H menu route step init pick y s z
  restore : Permitted H menu route step init pick z a ∧ Denied H menu route step init pick z b
  held : Denied H menu route step init pick i r
  late : Passes H menu route step init pick i s w
  closed : ¬ access H k w b
  repair : Passes H menu route step init pick w r j
  follow : Passes H menu route step init pick j k l
  direct : (immediate H).input r k
  trace : H.seen l b ∧ H.seen l s ∧ ∀ t, D.Reach l t → ¬H.seen t a

/-- Any live fixed-menu service for `dueFor H a b q s r k` over a `Reserve` and `OpenPair` under
`BeforeRepair` realizes a complete `Redirection` witness. -/
theorem Serves.redirects
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (res : Reserve H a b q s r k) (o : OpenPair H a b q s)
    (before : BeforeRepair H a b q s r) :
    ∃ x y z i w j l, Redirection H menu route step init pick a b q s r k x y z i w j l := by
  rcases ok.window res o before with
    ⟨gate, x, y, z, _, _, i, w, _, _, ex, free, win, race, unspent⟩
  rcases res.readyR w (fun hs => unspent r hs rfl) with ⟨j, hfix⟩
  rcases res.reopens race.possible.2.2 hfix with ⟨hclosed, l, hkl⟩
  have hgk : gate j k := free j k fun hk => by
    rcases hk with (rfl | rfl) | rfl
    · exact before.1 res.cost
    · exact before.2.1 res.cost
    · exact H.net.precIrrefl _ res.cost
  have hwl : D.Reach w l := (Reach.ofStep hfix.1).trans (Reach.ofStep hkl.1)
  refine ⟨x, y, z, i, w, j, l,
    { start := (ex.reach_iff x).mp win.turn.initial
      original := ⟨ex.permitted win.turn.forward.start.1 win.turn.original.1,
        ex.denied win.turn.forward.start.2 win.turn.original.2⟩
      report := ex.passes win.turn.forward.first win.turn.path.1
      reverse := ⟨ex.denied win.turn.forward.middle.1 win.turn.changed.1,
        ex.passes race.actFirst race.pass.1⟩
      timely := ex.passes race.review race.pass.2.1
      restore := ⟨ex.permitted win.turn.forward.finish.1 win.turn.restored.1,
        ex.denied win.turn.forward.finish.2 win.turn.restored.2⟩
      held := ex.denied win.offers.2.2.2.2.2.1 win.base.off.2.2.2
      late := ex.passes race.late race.pass.2.2.1
      closed := hclosed
      repair := ex.passes hfix win.base.on.2
      follow := ex.passes hkl hgk
      direct := (new_offer_iff hfix ⟨l, hkl⟩).mp fun hav => hclosed (Or.inr hav)
      trace := ⟨(H.reach_iff w l).mp hwl b race.possible.2.2,
        (H.reach_iff w l).mp hwl s race.late.2.2,
        fun t hlt => race.irreversible t (hwl.trans hlt)⟩ }⟩

/-- Every `Redirection` witness forces `Novel` receipts for `q` at `x`, `s` at `y`, and `s` at `i`,
distinct routes `route q ≠ route s`, and disjoint menu selections between reachable memories at `i`
and `w`. -/
theorem Redirection.information {x y z i w j l : S}
    (h : Redirection H menu route step init pick a b q s r k x y z i w j l) :
    Novel H route x q ∧ Novel H route y s ∧ Novel H route i s ∧
    route q ≠ route s ∧
    (∀ v₁ v₂, Running H menu route step init pick i v₁ →
      Running H menu route step init pick w v₂ → pick v₁ ≠ pick v₂) := by
  rcases h.start with ⟨v, hv⟩
  have hq : Novel H route x q := (h.report.opens hv h.original.2 h.reverse.2.2).1
  have hy : Running H menu route step init pick y (pushAt route step q v) := h.report.next hv
  have hys : Novel H route y s := (h.timely.opens hy h.reverse.1 h.restore.1).1
  have hi : Running H menu route step init pick i (pushAt route step b (pushAt route step q v)) :=
    h.reverse.2.next hy
  rcases h.late.opens hi h.held h.repair.2 with ⟨his, hdiff⟩
  have hneq : route q ≠ route s := by
    intro heq
    rcases his with ⟨m, hsm, hfresh⟩
    exact hfresh q ((h.reverse.2.1.seen q).mpr (Or.inl h.report.1.2.2)) (heq.trans hsm)
  exact ⟨hq, hys, his, hneq, hdiff⟩

end Intrinsic.Repair.Receipt
