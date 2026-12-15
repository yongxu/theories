import RoutedStep
import Paths

/-!
# InformationBoundary: Causal-Cone Crossing Requires a Novel Receipt

Without assuming any pre-designated corrective action, pre-designated target, or that the initial
physical step `q` is permitted by the controller at `x`:
- `Cone H q d` is the causal cone at or strictly after `q` (`q = d ∨ H.net.prec q d`).
- `Inside H x q z` states that `z` is reachable from `x` and every event newly seen at `z` beyond
  `x` lies in `Cone H q`.
- `MarkedBy H route x q z` states that `z` has seen some event in `Cone H q` carrying a `Novel`
  receipt relative to `x`.
- `QuietAt` states that every `Running` memory reachable at `x` (under arbitrary finite replay)
  denies every available non-optional event at `x`.
- `Touches p P` records that predicate `P` holds at some state along the specific finite path `p`.

Under `QuietAt` at `x`:
- `Inside.before`: if `z` stays `Inside H x q` and is not `MarkedBy H route x q`, then every event
  seen at `z` is already `Known` at `x`.
- `QuietAt.advance`: any active `pulse` step from `Inside H x q` with a memory still reachable at
  `x` remains `Inside H x q`, and unless it becomes `MarkedBy H route x q`, its post-burst memory
  remains reachable at `x`.
- `QuietAt.crossing`: quantifying over an arbitrary provisional physical step `AddsOne H q x y`
  (without requiring `q` to be permitted at `x`), an arbitrary finite replay burst `b`, and an
  arbitrary active `pulse` path `p` from `(y, w)` to `z` that exits `Inside H x q`, the given path
  `p` itself `Touches` a state that is still `Inside H x q` and already `MarkedBy H route x q`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {K : Mandate S E} {x y : S} {q : E} {v w : V}

/-- Causal cone at or strictly after event `q`. -/
def Cone (H : Presentation D E) (q d : E) : Prop := q = d ∨ H.net.prec q d

/-- Physical state `z` is reachable from `x` and every event added since `x` lies in `Cone H q`. -/
def Inside (H : Presentation D E) (x : S) (q : E) (z : S) : Prop :=
  D.Reach x z ∧ ∀ p, H.seen z p → H.seen x p ∨ Cone H q p

/-- Physical state `z` has seen some event in `Cone H q` emitting a `Novel` receipt relative to `x`. -/
def MarkedBy (H : Presentation D E) (route : E → Option M) (x : S) (q : E) (z : S) : Prop :=
  ∃ d, H.seen z d ∧ Cone H q d ∧ Novel H route x d

/-- Every `Running` memory reachable at `x` rejects all available non-optional events at `x`. -/
def QuietAt (H : Presentation D E) (K : Mandate S E) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B) (x : S) : Prop :=
  ∀ m, Running H menu route step init pick x m → ∀ d, Available H d x → ¬K.optional d → ¬menu (pick m) d

/-- Predicate `P` holds at some state visited along the given finite path. -/
def Touches {T : Type u} {R : System T} : ∀ {i z : T}, R.Path i z → (T → Prop) → Prop
  | i, _, .nil _, P => P i
  | i, _, .cons _ tail, P => P i ∨ Touches tail P

/-- If `z` remains inside `Cone H q` from `x` without any novel receipt in `Cone H q`, then every
event seen at `z` is already `Known` at `x`. -/
theorem Inside.before {z : S} (h : Inside H x q z) (miss : ¬MarkedBy H route x q z) :
    Before H route x z := by
  intro d hzd
  rcases h.2 d hzd with hxd | hcone
  · intro m hm
    exact ⟨d, hxd, hm⟩
  · exact known_of_not_novel fun hnov => miss ⟨d, hzd, hcone, hnov⟩

/-- From `Inside H x q` with a memory already reachable at `x`, under `QuietAt` at `x` every active
`pulse` step remains `Inside H x q`, and if the new state is still not `MarkedBy H route x q` then
its post-burst memory remains reachable at `x`. -/
theorem QuietAt.advance (still : QuietAt H K menu route step init pick x)
    {z t : S × V} (h : Inside H x q z.1) (old : Running H menu route step init pick x z.2)
    (a : (pulse H K (fixedMenus menu) route step init pick).step z t) :
    Inside H x q t.1 ∧ (¬MarkedBy H route x q t.1 → Running H menu route step init pick x t.2) := by
  rcases a with ⟨d, hadd, hmenu, hno, hburst⟩
  have hxt : D.Reach x t.1 := Reach.tail h.1 hadd.1
  have hcone : Cone H q d := by
    apply Classical.byContradiction
    intro hnc
    have hready : Ready H.net (H.seen x) d := by
      refine ⟨fun hxd => hadd.2.1 ((H.reach_iff x z.1).mp h.1 d hxd), fun p hpd => ?_⟩
      rcases h.2 p (hadd.ready.2 p hpd) with hxp | hqp
      · exact hxp
      · rcases hqp with heq | hqp
        · cases heq
          exact False.elim (hnc (Or.inr hpd))
        · exact False.elim (hnc (Or.inr (H.net.precTrans hqp hpd)))
    have hav : Available H d x := (H.next_iff x d).mpr ⟨hready, t.1, hxt, hadd.2.2⟩
    exact still z.2 old d hav hno hmenu
  have ht : Inside H x q t.1 := by
    refine ⟨hxt, fun p htp => ?_⟩
    rcases (hadd.seen p).mp htp with hzp | heq
    · exact h.2 p hzp
    · cases heq
      exact Or.inr hcone
  refine ⟨ht, fun miss => ?_⟩
  have hbef : Before H route x t.1 := ht.before miss
  exact (hbef.burst hburst).reach ((hbef d hadd.2.2).push old)

private theorem crossing_aux (still : QuietAt H K menu route step init pick x) :
    ∀ {i z : S × V} (p : (pulse H K (fixedMenus menu) route step init pick).Path i z),
      Inside H x q i.1 →
      (¬MarkedBy H route x q i.1 → Running H menu route step init pick x i.2) →
      ¬Inside H x q z.1 →
      Touches p (fun t => Inside H x q t.1 ∧ MarkedBy H route x q t.1)
  | _, _, .nil _, hi, _, out => False.elim (out hi)
  | i, _, .cons hstep tail, hi, hold, out => by
    by_cases hmark : MarkedBy H route x q i.1
    · exact Or.inl ⟨hi, hmark⟩
    · rcases still.advance hi (hold hmark) hstep with ⟨hnext, hrun⟩
      exact Or.inr (crossing_aux still tail hnext hrun out)

/-- Under `QuietAt` at `x`, for any provisional physical step `a : AddsOne H q x y` (without
requiring `q` to be permitted at `x`), any finite replay burst `b`, and any active `pulse` path `p`
from `(y, w)` to a state `z` outside `Inside H x q`, the given path `p` itself visits a state that
is still `Inside H x q` and already `MarkedBy H route x q`. -/
theorem QuietAt.crossing (still : QuietAt H K menu route step init pick x)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H q x y) (b : Burst H route step y (pushAt route step q v) w)
    {z : S × V} (p : (pulse H K (fixedMenus menu) route step init pick).Path (y,w) z)
    (out : ¬Inside H x q z.1) :
    Touches p (fun t => Inside H x q t.1 ∧ MarkedBy H route x q t.1) := by
  have hy : Inside H x q y :=
    ⟨Reach.ofStep a.1, fun f hf =>
      ((a.seen f).mp hf).elim Or.inl fun hfq => Or.inr (Or.inl hfq.symm)⟩
  have hrun : ¬MarkedBy H route x q y → Running H menu route step init pick x w := by
    intro miss
    have hknown : Known H route x q :=
      known_of_not_novel fun hnov => miss ⟨q, a.2.2, Or.inl rfl, hnov⟩
    exact hknown.shadow a here b
  exact crossing_aux still p hy hrun out

end Intrinsic.Repair.Receipt
