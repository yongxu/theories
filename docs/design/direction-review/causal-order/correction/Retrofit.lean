import RetainedRecord
import DistinctionInUse

/-!
# Retrofit: Static Screening Under an Exogenous Feed Switch at a Low-Layer Cut

Studies static screening / separation between equal-height events `e` and `f` under the
exogenously switched feed `switchAt I J x`, which replaces an old anonymous feed `I` with a new
feed `J` past a concrete reachable history `x` satisfying `LowCut H e x` (the state where all
events strictly below `height H e` have occurred). Here `switchAt I J x` is a structural feed
specification rather than an actor-initiated mechanism, and `Screens` tests static separation
with all lower-layer events free, `g` a strict predecessor state of `q`, trivial `True` safety
predicates, `e` strictly following `q`, and `f` potentially unrelated and excluded from the root
(no previously granted permission is revoked).

`LowCut H e x` witnesses one concrete possible history at which all strictly lower layers have
converged; it does not assume that all histories evolve synchronously, nor that actors know
their causal round or height.

- `lowCut_exists`: under `H.Full` and `FiniteLayers H`, such a cut `x` exists.
- `LowCut.both`: at `x`, any event `f` with `height H e = height H f` can occur in one step.
- `LowCut.reached`: every old machine running on `I` with `Lower H e` free operationally reaches
  `(x, record H v x)` from the root.
- `LowCut.ask`: any rule admitting `Lower H e` keeps `g` pending before `q` and reaches `x`
  from `H.origin q`.
- `late_iff`: `Screens (switchAt I J x) q g e f ↔ ¬ Blind I J x e f`. On the positive side,
  `¬ Blind I J x e f` yields a suitable old machine under the same old wiring `I` (it does not
  guarantee that every arbitrary old record suffices); on the negative side, `Blind I J x e f`
  blocks every old machine under `I`.
- `retrofit_gap_iff`: characterizes the exact static-screening gap between running `J` from the
  start and using `switchAt (allEarlier H) J x`: `J.view e ≠ J.view f ∧ sameInputHeights J e f`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- A concrete history `x` realizing precisely all events strictly below `height H e`.
This witnesses one possible convergence state, without assuming synchronous execution or
that actors know their causal height. -/
def LowCut (H : Presentation D E) (e : E) (x : S) : Prop :=
  ∀ d, H.seen x d ↔ height H d < height H e

variable {I J : Feed H} {x g : S} {q e f : E}

/-- Under conflict-freedom (`H.Full`) and finite height layers, the strict lower-layer cut
for any event `e` is realized by some state `x`. -/
theorem lowCut_exists (hf : H.Full) (fin : FiniteLayers H) (e : E) :
    ∃ x, LowCut H e x := by
  refine hf (fun d => height H d < height H e) ?_ ?_
  · exact (fin (height H e)).subset fun _ hd => Nat.le_of_lt hd
  · intro a b hab hb
    exact Nat.lt_trans (height_lt hab) hb

/-- From a `LowCut H e x` state in a full presentation, any event `f` of the same causal height
as `e` is immediately available in one step. -/
theorem LowCut.both (hx : LowCut H e x) (hf : H.Full) (eq : height H e = height H f) :
    ∃ y, AddsOne H f x y := by
  have hr : Ready H.net (H.seen x) f := by
    refine ⟨?_, fun d hdf => ?_⟩
    · intro hxf
      have hlt : height H f < height H e := (hx f).mp hxf
      rw [eq] at hlt
      exact Nat.lt_irrefl (height H f) hlt
    · refine (hx d).mpr ?_
      rw [eq]
      exact height_lt hdf
  exact (available_iff hr).mpr (H.full_iff_directed.mp hf x (H.origin f))

/-- Any old anonymous message machine running on `I` with `Lower H e` free operationally reaches
`(x, record H v x)` from the root. -/
theorem LowCut.reached {update : (M → Prop) → M} {v : E → M}
    (hx : LowCut H e x) (hv : Signals I update v) (grant : M → Prop) :
    (live I update grant (Lower H e)).Reach
      (live I update grant (Lower H e)).root (x, record H v x) := by
  let b : E → Prop := fun d => Lower H e d ∨ grant (v d)
  have hroot : (live I update grant (Lower H e)).root = (D.root, record H v D.root) := by
    change (D.root, fun _ _ => False) = (D.root, record H v D.root)
    rw [root_record H v]
  rw [hroot]
  refine (live_reach_iff hv (b := b) (fun _ => Iff.rfl) D.root x (record H v x)).mpr ⟨?_, rfl⟩
  refine (reach_iff H D.root b x).mpr ⟨H.laws.rooted x, fun d hxd _ => ?_⟩
  exact Or.inl ((hx d).mp hxd)

/-- Under any local rule `b` permitting all events in `Lower H e`, `g` is pending before `q`
and `x` is reachable from `H.origin q` under `restrict H b`. -/
theorem LowCut.ask {b : E → Prop} (hx : LowCut H e x) (hp : H.net.prec q e)
    (a : AddsOne H q g (H.origin q)) (hb : ∀ d, Lower H e d → b d) :
    Pending H q b g ∧ (restrict H b).Reach (H.origin q) x := by
  constructor
  · refine ⟨H.laws.rooted g, fun d hgd _ => ?_⟩
    have hnq : d ≠ q := fun hEq => a.2.1 (hEq ▸ hgd)
    have hqd : H.seen (H.origin q) d := (a.seen d).mpr (Or.inl hgd)
    rcases (H.seen_origin_iff q d).mp hqd with rfl | hdq
    · exact False.elim (hnq rfl)
    · exact ⟨hb d (height_lt (H.net.precTrans hdq hp)), hnq⟩
  · refine (reach_iff H (H.origin q) b x).mpr ⟨?_, fun d hxd _ => hb d ((hx d).mp hxd)⟩
    exact (H.seen_iff_reach_origin x q).mp ((hx q).mpr (height_lt hp))

/-- The exogenously switched feed `switchAt I J x` supports static equal-height screening
(`Screens`) between `e` and `f` iff `I`-records are not `Blind` between `e` and `f` under `J`.
Positive side (`←`): there exists a suitable old machine under the same old wiring `I` (not
every arbitrary old record is guaranteed to work).
Negative side (`→` contrapositive): if `Blind I J x e f`, no old machine under `I` can
distinguish `e` from `f` under `switchAt I J x`. -/
theorem late_iff (hx : LowCut H e x) (hi : IncludesCovers I) (hj : IncludesCovers J)
    (hf : H.Full) (fin : FiniteLayers H) (a : AddsOne H q g (H.origin q))
    (hp : H.net.prec q e) (eq : height H e = height H f) :
    Screens (switchAt I J x) q g e f ↔ ¬ Blind I J x e f := by
  rcases hx.both (f := e) hf rfl with ⟨_, ae⟩
  rcases hx.both hf eq with ⟨_, af⟩
  have hcorr := screens_of_full_iff (switch_covers hi hj x) hf fin a hp eq
  have hblind := blind_switch_iff (I := I) (J := J) ae af
  exact hcorr.trans ⟨fun hne hb => hne (hblind.mp hb), fun hnb heq => hnb (hblind.mpr heq)⟩

/-- Exact static-screening gap between running `J` from the start and using the exogenously
switched feed `switchAt (allEarlier H) J x`: static screening succeeds under `J` yet fails under
`switchAt (allEarlier H) J x` iff `e` and `f` have distinct `J`-views while receiving direct
`J`-inputs from the exact same set of causal heights. -/
theorem retrofit_gap_iff (hx : LowCut H e x) (hj : IncludesCovers J)
    (hf : H.Full) (fin : FiniteLayers H) (a : AddsOne H q g (H.origin q))
    (hp : H.net.prec q e) (eq : height H e = height H f) :
    (Screens J q g e f ∧ ¬ Screens (switchAt (allEarlier H) J x) q g e f) ↔
      J.view e ≠ J.view f ∧ sameInputHeights J e f := by
  have hall : IncludesCovers (allEarlier H) := fun _ _ h => h.1
  have hJ := screens_of_full_iff hj hf fin a hp eq
  have hlate := late_iff hx hall hj hf fin a hp eq
  rcases hx.both (f := e) hf rfl with ⟨_, ae⟩
  rcases hx.both hf eq with ⟨_, af⟩
  have hbh := blind_heights_iff (J := J) ae af
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hJ.mp h1, hbh.mp (Classical.byContradiction fun hnb => h2 (hlate.mpr hnb))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hJ.mpr h1, fun hc => (hlate.mp hc) (hbh.mpr h2)⟩

end Intrinsic.Repair
