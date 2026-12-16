import TwoSided
import RoutedStep

/-!
# LiveLoss: Live Fixed-Menu Uncovered Loss, Causal Input Equivalence, and Three-Menu Necessity

Lifts the `Fork` / `Loss` / `Shared` characterization from gated reactivity to live fixed-menu
service `Serves` for `dueFor H a b q s r k`, without assuming `Reserve` or `readyR`:
- `Missed`: some reachable `(state, memory)` pair under `Running` has a committed action in
  `{a, b}` that is currently unwanted under `disputed H q s` and currently lacks `access H k`.
- `Serves.fork`: extracts the canonically forced gate (`requiredGate`), exact `Executes`
  realization, pass-through of non-`{a, b, r}` events, a two-branch `Fork`, and the exact
  equivalence `Missed ↔ Loss` via `Executes.reach_iff`.
- `Serves.missed_iff`: establishes the exact equivalences `Missed ↔ H.net.prec r k` and
  `H.net.prec r k ↔ (immediate H).input r k`.
- `Serves.shared`: upgrades `Missed` to a full two-sided `Shared` witness for the canonically
  forced gate.
- `Serves.three_at_loss`: whenever `Missed` occurs under live fixed-menu service, at least three
  pairwise distinct fixed menu indices in `B` are necessary (witnessed by reachable memories at
  `y`, `z`, and `w` via admission of `a` and `r`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {a b q s r k : E}

/-- Reachability of a live fixed-menu `(state, memory)` pair where a committed action `d ∈ {a, b}`
is currently unwanted under `disputed H q s` and currently lacks `access H k`. -/
def Missed (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (a b q s k : E) : Prop :=
  ∃ x v d, Running H menu route step init pick x v ∧ EitherAct a b d ∧ H.seen x d ∧
    ¬wanted a b (disputed H q s) x d ∧ ¬access H k x d

/-- Any live fixed-menu service for `dueFor H a b q s r k` under exclusive `a ≠ b`, `OpenPair`,
separation of `{a, b}` from `r`, and `BeforeRepair` canonically induces a reactive gate realizing
a `Fork` and equating live `Missed` with gated `Loss`, without `Reserve`. -/
theorem Serves.fork
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r) (before : BeforeRepair H a b q s r) :
    ∃ gate x y z j h i w v t,
      Reacts H (dueFor H a b q s r k) gate ∧
      Executes H gate (fixedMenus menu) route step init pick ∧
      (∀ p d, ¬(EitherAct a b d ∨ d = r) → gate p d) ∧
      Fork H gate a b q s r x y z j h i w v t ∧
      (Missed H menu route step init pick a b q s k ↔ Loss H gate a b q s k) := by
  have sole : ForcedService H (dueFor H a b q s r k) :=
    aftercare_forced (r := r) (good := wanted a b (disputed H q s)) (fixed := access H k)
      ex (fun _ _ _ => wanted_unique)
  rcases (serves_forced_iff sole).mp ok with ⟨hr, exec⟩
  let gate : S → E → Prop := requiredGate H (dueFor H a b q s r k)
  have free : ∀ p d, ¬(EitherAct a b d ∨ d = r) → gate p d := fun _ _ hd => Or.inl hd
  rcases fork_of_reacts hr free ex ne o sep before with ⟨x, y, z, j, h, i, w, v, t, hfork⟩
  have hiff : Missed H menu route step init pick a b q s k ↔ Loss H gate a b q s k :=
    ⟨fun ⟨p, m, d, hrun, hd, seen, bad, shut⟩ =>
       ⟨p, d, (exec.reach_iff p).mpr ⟨m, hrun⟩, hd, seen, bad, shut⟩,
     fun ⟨p, d, hreach, hd, seen, bad, shut⟩ => by
       rcases (exec.reach_iff p).mp hreach with ⟨m, hrun⟩
       exact ⟨p, m, d, hrun, hd, seen, bad, shut⟩⟩
  exact ⟨gate, x, y, z, j, h, i, w, v, t, hr, exec, free, hfork, hiff⟩

/-- Under live fixed-menu service for `dueFor H a b q s r k` without `Reserve`, live uncovered
loss `Missed` occurs iff `r` strictly precedes `k`, which in turn holds iff `r` is an immediate
causal input to `k`. -/
theorem Serves.missed_iff
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r) (before : BeforeRepair H a b q s r) :
    (Missed H menu route step init pick a b q s k ↔ H.net.prec r k) ∧
      (H.net.prec r k ↔ (immediate H).input r k) := by
  rcases ok.fork ex ne o sep before with
    ⟨_, _, _, _, _, _, _, _, _, _, hr, _, _, hfork, hiff⟩
  have hloss := hfork.loss_iff hr ex before
  exact ⟨hiff.trans hloss,
    ⟨fun hprec => (hloss.mpr hprec).direct hr ex before, fun hdir => hdir.1⟩⟩

/-- Any live fixed-menu service for `dueFor H a b q s r k` incurring `Missed` realizes a full
two-sided `Shared` witness for the canonically forced gate, without `Reserve`. -/
theorem Serves.shared
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r) (before : BeforeRepair H a b q s r)
    (loss : Missed H menu route step init pick a b q s k) :
    ∃ gate x y z j h i w v t,
      Reacts H (dueFor H a b q s r k) gate ∧
      Executes H gate (fixedMenus menu) route step init pick ∧
      (∀ p d, ¬(EitherAct a b d ∨ d = r) → gate p d) ∧
      Shared H gate a b q s r k x y z j h i w v t := by
  rcases ok.fork ex ne o sep before with
    ⟨gate, x, y, z, j, h, i, w, v, t, hr, exec, free, hfork, hiff⟩
  exact ⟨gate, x, y, z, j, h, i, w, v, t, hr, exec, free,
    hfork.shared hr ex before (hiff.mp loss)⟩

/-- Whenever live fixed-menu service for `dueFor H a b q s r k` incurs `Missed`, at least three
pairwise distinct fixed menu indices in `B` are required, witnessed by reachable memories at
`y`, `z`, and `w` via admission of `a` and `r`. -/
theorem Serves.three_at_loss
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r) (before : BeforeRepair H a b q s r)
    (loss : Missed H menu route step init pick a b q s k) :
    ∃ c d f : B, c ≠ d ∧ c ≠ f ∧ d ≠ f := by
  rcases ok.shared ex ne o sep before loss with
    ⟨gate, _, y, z, _, h, _, w, _, _, _, exec, _, u⟩
  have hy : (gated H gate).Reach D.root y := u.fork.race.reached
  have hz : (gated H gate).Reach D.root z :=
    Reach.tail hy ⟨s, u.fork.race.review, u.fork.race.pass.2.1⟩
  have hw : (gated H gate).Reach D.root w := u.fork.race.firstOutcome
  have hgza : gate z a := u.fork.turn.restored.1
  rcases (exec.reach_iff y).mp hy with ⟨vy, hvy⟩
  rcases (exec.reach_iff z).mp hz with ⟨vz, hvz⟩
  rcases (exec.reach_iff w).mp hw with ⟨vw, hvw⟩
  have hya : ¬menu (pick vy) a := (exec.denied ⟨h, u.fork.alternative⟩ u.fork.turn.changed.1).2 vy hvy
  have hyr : ¬menu (pick vy) r := (exec.denied u.early.2.2 u.hold.2.2).2 vy hvy
  have hza : menu (pick vz) a := (exec.permitted u.fork.turn.forward.finish.1 hgza).2 vz hvz
  have hzr : ¬menu (pick vz) r := (exec.denied u.early.2.1 u.hold.2.1).2 vz hvz
  rcases u.right.2.2 with ⟨p, hp, _⟩
  have hwr : menu (pick vw) r := (exec.permitted ⟨p, hp⟩ u.right.2.1).2 vw hvw
  refine ⟨pick vy, pick vz, pick vw, ?_, ?_, ?_⟩
  · intro heq
    rw [heq] at hya
    exact hya hza
  · intro heq
    rw [heq] at hyr
    exact hyr hwr
  · intro heq
    rw [heq] at hzr
    exact hzr hwr

end Intrinsic.Repair.Receipt
