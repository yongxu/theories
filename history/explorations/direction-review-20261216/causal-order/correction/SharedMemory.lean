import LiveLoss
import ResponseTests

/-!
# SharedMemory: Reachable Memory Lower Bounds at Shared Live Loss

Derives 5/6/7-state lower bounds on reachable controller memories (`UsedMemory`) for a live
fixed-menu controller realizing `dueFor H a b q s r k` without assuming `Reserve` or global
liveness:
- `UsedMemory`: memories actually reached along some `Running` execution.
- `Shared.distinct_memories`: over any `Shared` witness with exact `Executes` realization,
  replaying `q` and `s` along the fork states separates at least 5 reachable memories
  unconditionally, 6 when either `¬H.net.prec q r` or `D.Bounded t (H.origin r)`, and 7 when
  both hold.
- `Serves.memory_at_loss`: lifts these 5/6/7-state bounds directly to any live fixed-menu
  service `Serves` incurring `Missed`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {a b q s r k : E} {gate : S → E → Prop} {x y z j h i w v t : S}

/-- Memory state `m` is reached at some physical cut along a live `Running` execution. -/
abbrev UsedMemory (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (m : V) : Prop :=
  ∃ p, Running H menu route step init pick p m

/-- Replaying an already-seen event `d` at `p` keeps `(p, pushAt route step d m)` reachable. -/
private theorem replay_of {p : S} {m : V} {d : E}
    (hx : Running H menu route step init pick p m) (seen : H.seen p d) :
    Running H menu route step init pick p (pushAt route step d m) :=
  Reach.tail hx (Or.inr ⟨d, seen, rfl, rfl⟩)

/-- At a reached cut `p` where `a` has already occurred and `p` is not disputed, `Settled` holds
under exclusive `{a, b}`, so reactive `dueFor` forbids `r` whenever `r` is physically available. -/
private theorem not_menu_r_of_settled {p : S} {m : V}
    (run : Reacts H (dueFor H a b q s r k) gate) (ex : Exclusive H (EitherAct a b))
    (exec : Executes H gate (fixedMenus menu) route step init pick)
    (hp : Running H menu route step init pick p m)
    (ha : H.seen p a) (hnd : ¬disputed H q s p) (hav : Available H r p) :
    ¬menu (pick m) r := by
  have hreach : (gated H gate).Reach D.root p := (exec.reach_iff p).mpr ⟨m, hp⟩
  have hset : Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) p := by
    intro d hd hpd
    have hda : d = a := ex p d a hd (Or.inl rfl) hpd ha
    exact Or.inl (Or.inl ⟨hda, hnd⟩)
  have hngr : ¬gate p r := by
    intro hgr
    rcases hav with ⟨p', hadd⟩
    exact (run.safe p hreach r p' hadd hgr).2 rfl hset
  exact (exec.denied hav hngr).2 m hp

/-- Over any `Shared` witness executed by a fixed-menu routed controller, at least 5 reachable
memories are pairwise distinct unconditionally, 6 when `¬H.net.prec q r` or
`D.Bounded t (H.origin r)`, and 7 when both hold. -/
theorem Shared.distinct_memories
    (u : Shared H gate a b q s r k x y z j h i w v t)
    (run : Reacts H (dueFor H a b q s r k) gate) (ex : Exclusive H (EitherAct a b))
    (exec : Executes H gate (fixedMenus menu) route step init pick) :
    let enough := ReachedCount (UsedMemory H menu route step init pick)
    enough 5 ∧ ((¬H.net.prec q r ∨ D.Bounded t (H.origin r)) → enough 6) ∧
      (¬H.net.prec q r → D.Bounded t (H.origin r) → enough 7) := by
  have f := u.fork
  let A : V → Prop := fun m => menu (pick m) a
  let R : V → Prop := fun m => menu (pick m) r
  let pushQ : V → V := pushAt route step q
  let pushS : V → V := pushAt route step s
  rcases (exec.reach_iff x).mp f.turn.initial with ⟨X, hX⟩
  let Y : V := pushQ X
  let Z : V := pushS Y
  let J : V := pushAt route step a X
  let H' : V := pushQ J
  let I : V := pushAt route step b Y
  let W : V := pushS I
  have hp_ys : Passes H menu route step init pick y s z :=
    exec.passes f.race.review f.race.pass.2.1
  have hp_is : Passes H menu route step init pick i s w :=
    exec.passes f.race.late f.race.pass.2.2.1
  have hY : Running H menu route step init pick y Y :=
    (exec.passes f.turn.forward.first f.turn.path.1).next hX
  have hZ : Running H menu route step init pick z Z := hp_ys.next hY
  have hJ : Running H menu route step init pick j J :=
    (exec.passes f.choose f.turn.original.1).next hX
  have hH : Running H menu route step init pick h H' :=
    (exec.passes f.first f.pass.1).next hJ
  have hI : Running H menu route step init pick i I :=
    (exec.passes f.race.actFirst f.race.pass.1).next hY
  have hW : Running H menu route step init pick w W := hp_is.next hI
  have hT : Running H menu route step init pick t (pushS H') :=
    (exec.passes f.last f.pass.2).next hH
  have dya : Denied H menu route step init pick y a :=
    exec.denied f.turn.forward.middle.1 f.turn.changed.1
  have dyr : Denied H menu route step init pick y r :=
    exec.denied u.early.2.2 u.hold.2.2
  have pza : Permitted H menu route step init pick z a :=
    exec.permitted f.turn.forward.finish.1 f.turn.restored.1
  have dzr : Denied H menu route step init pick z r :=
    exec.denied u.early.2.1 u.hold.2.1
  have dir : Denied H menu route step init pick i r :=
    exec.denied u.early.1 u.hold.1
  rcases u.left.2.2 with ⟨ph, hadd_h, _⟩
  have phr : Permitted H menu route step init pick h r :=
    exec.permitted ⟨ph, hadd_h⟩ u.left.2.1
  rcases u.right.2.2 with ⟨pw, hadd_w, _⟩
  have pwr : Permitted H menu route step init pick w r :=
    exec.permitted ⟨pw, hadd_w⟩ u.right.2.1
  have hyq : H.seen y q := f.turn.forward.first.2.2
  have hYq : Running H menu route step init pick y (pushQ Y) := replay_of hY hyq
  have hYqS : Running H menu route step init pick z (pushS (pushQ Y)) := hp_ys.next hYq
  have hzq : H.seen z q := (f.race.review.seen q).mpr (Or.inl hyq)
  have hZq : Running H menu route step init pick z (pushQ Z) := replay_of hZ hzq
  have hZqS : Running H menu route step init pick z (pushS (pushQ Z)) :=
    replay_of hZq f.race.review.2.2
  have hiq : H.seen i q := (f.race.actFirst.seen q).mpr (Or.inl hyq)
  have hIq : Running H menu route step init pick i (pushQ I) := replay_of hI hiq
  have hIqS : Running H menu route step init pick w (pushS (pushQ I)) := hp_is.next hIq
  have hHq : Running H menu route step init pick h (pushQ H') := replay_of hH f.first.2.2
  have hwq : H.seen w q := (f.race.late.seen q).mpr (Or.inl hiq)
  have hWq : Running H menu route step init pick w (pushQ W) := replay_of hW hwq
  have hWs : Running H menu route step init pick w (pushS W) := replay_of hW f.race.late.2.2
  have hdist := distinguish A R pushQ pushS X Y Z I J H' W
    ⟨(exec.permitted f.turn.forward.start.1 f.turn.original.1).2 X hX,
      dya.2 Y hY, dyr.2 Y hY, dzr.2 Z hZ⟩
    ⟨dya.2 Y hY, dyr.2 (pushQ Y) hYq, dzr.2 (pushS (pushQ Y)) hYqS⟩
    ⟨pza.2 Z hZ, pza.2 (pushQ Z) hZq, dzr.2 (pushQ Z) hZq, dzr.2 (pushS (pushQ Z)) hZqS⟩
    ⟨dir.2 (pushQ I) hIq, pwr.2 (pushS (pushQ I)) hIqS⟩
    (phr.2 H' hH)
    ⟨phr.2 H' hH, phr.2 (pushQ H') hHq⟩
    ⟨pwr.2 W hW, pwr.2 (pushQ W) hWq, pwr.2 (pushS W) hWs⟩
    (used := UsedMemory H menu route step init pick)
    ⟨⟨x, hX⟩, ⟨y, hY⟩, ⟨z, hZ⟩, ⟨i, hI⟩, ⟨j, hJ⟩, ⟨h, hH⟩, ⟨w, hW⟩⟩
  have hJ_off : ¬H.net.prec q r → ¬R J := fun hnqr =>
    not_menu_r_of_settled run ex exec hJ f.choose.2.2
      (fun hd => f.first.2.1 hd.1) (u.early_iff.2.1.mpr hnqr)
  have hT_off : D.Bounded t (H.origin r) → ¬R (pushS H') := fun hbnd =>
    not_menu_r_of_settled run ex exec hT f.race.different.2.2
      (fun hd => hd.2 f.last.2.2) (u.late_iff.mpr hbnd)
  exact ⟨hdist.1,
    fun h6 => hdist.2.1 (h6.elim (fun hnqr => Or.inl (hJ_off hnqr))
      (fun hbnd => Or.inr (hT_off hbnd))),
    fun hnqr hbnd => hdist.2.2 (hJ_off hnqr) (hT_off hbnd)⟩

/-- Whenever live fixed-menu service for `dueFor H a b q s r k` incurs `Missed`, at least 5
reachable memories are pairwise distinct unconditionally, 6 when `¬H.net.prec q r`, and 7 when
in addition `r` remains continuation-compatible at every `r`-unspent state. -/
theorem Serves.memory_at_loss
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r) (before : BeforeRepair H a b q s r)
    (loss : Missed H menu route step init pick a b q s k) :
    let enough := ReachedCount (UsedMemory H menu route step init pick)
    enough 5 ∧ (¬H.net.prec q r → enough 6) ∧
      (¬H.net.prec q r → (∀ p, ¬H.seen p r → D.Bounded p (H.origin r)) → enough 7) := by
  rcases ok.shared ex ne o sep before loss with
    ⟨_, _, _, _, _, _, _, _, _, t', hr, exec, _, u⟩
  have hmem :
      ReachedCount (UsedMemory H menu route step init pick) 5 ∧
      ((¬H.net.prec q r ∨ D.Bounded t' (H.origin r)) →
        ReachedCount (UsedMemory H menu route step init pick) 6) ∧
      (¬H.net.prec q r → D.Bounded t' (H.origin r) →
        ReachedCount (UsedMemory H menu route step init pick) 7) :=
    u.distinct_memories hr ex exec
  have hntr : ¬H.seen t' r := fun htr =>
    ((u.fork.last.seen r).mp htr).elim u.fork.leftFresh (fun hrs => before.2.2.2.2.1 hrs.symm)
  exact ⟨hmem.1, fun hnqr => hmem.2.1 (Or.inl hnqr),
    fun hnqr hcompat => hmem.2.2 hnqr (hcompat t' hntr)⟩

end Intrinsic.Repair.Receipt
