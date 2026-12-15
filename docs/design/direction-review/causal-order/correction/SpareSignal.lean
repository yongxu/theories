import EchoTest
import Retrofit

/-!
# SpareSignal: Post-`x` Rescue from a Spare Message and Blindness Characterization

Combines the static echo test (`EchoTest`) with the low-layer cut (`Retrofit`):
- `spare_iff`: at a `LowCut H e x` in a full presentation with finite height layers and a
  cover-including feed `I`, if the message alphabet `M` contains a spare value `m` absent from
  `inbox I old e` together with a distinct value `n`, then post-`x` local rescue `Rescue I x old e f`
  for equal-height events `e` and `f` holds iff `inbox I old e ≠ inbox I old f`.
- `blind_rescue_iff`: for equal-height events `e` and `f` at a `LowCut H e x`, `¬ Blind I J x e f`
  holds iff there exists an old `I`-machine whose retained messages support `Rescue J x v e f`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E} {I : Feed H} {x : S} {e f : E} {old : E → M}

/-- At a low-layer cut `x`, if `m` does not appear in `inbox I old e` and `m ≠ n`, then post-`x`
local rescue of `e` against an equal-height event `f` is equivalent to `inbox I old e ≠ inbox I old f`. -/
theorem spare_iff (hx : LowCut H e x) (hs : IncludesCovers I) (hf : H.Full)
    (fin : FiniteLayers H) (he : height H e = height H f)
    {m n : M} (spare : ¬ inbox I old e m) (ne : m ≠ n) :
    Rescue I x old e f ↔ inbox I old e ≠ inbox I old f := by
  rcases hx.both (f := e) hf rfl with ⟨_, ae⟩
  rcases hx.both hf he with ⟨_, af⟩
  constructor
  · intro hres
    exact hres.distinguishes ae af
  · intro hne
    refine (rescue_iff ae af).mpr ⟨m, n, ne, ?_, ?_⟩
    · intro y hy
      refine ⟨?_, H.full_iff_directed.mp hf y (H.origin e)⟩
      intro hyf
      exact hne ((echo_at af I old e m).mp (hy.2 f hyf af.2.1)).symm
    · refine no_endless_small (H := H) (fin (height H e)) fun y hy d hyd => ?_
      refine Nat.le_of_not_gt fun hgt => ?_
      rcases height_cases H d with h0 | ⟨c, hcd, hhc⟩
      · rw [h0] at hgt
        exact Nat.not_lt_zero (height H e) hgt
      · rw [← hhc] at hgt
        have hle : height H e ≤ height H c := Nat.le_of_lt_succ hgt
        have hnxc : ¬ H.seen x c := fun hxc =>
          Nat.lt_irrefl (height H c) (Nat.lt_of_lt_of_le ((hx c).mp hxc) hle)
        have hnxd : ¬ H.seen x d := fun hxd => hnxc (H.down x hcd hxd)
        have hicd : I.input c d := hs c d ⟨hcd, height_cover hcd hhc⟩
        have hmem : inbox I (frozen H x old m) d m := ⟨c, hicd, frozen_new hnxc old m⟩
        have hecho : inbox I (frozen H x old m) d = inbox I old e := hy.1.2 d hyd hnxd
        rw [hecho] at hmem
        exact spare hmem

/-- Non-blindness at a low-layer cut `x` is equivalent to the existence of an old `I`-machine
whose retained record supports post-`x` local rescue of `e` against an equal-height event `f`
under `J`. -/
theorem blind_rescue_iff (hx : LowCut H e x) (J : Feed H) (hj : IncludesCovers J)
    (hf : H.Full) (fin : FiniteLayers H) (he : height H e = height H f) :
    ¬ Blind I J x e f ↔
      ∃ (V : Type u) (up : (V → Prop) → V) (v : E → V),
        Signals I up v ∧ Rescue J x v e f := by
  rcases hx.both (f := e) hf rfl with ⟨_, ae⟩
  rcases hx.both hf he with ⟨_, af⟩
  constructor
  · intro hnb
    let V : Type u := Option Report.{u}
    let up : (V → Prop) → V := fun A => some (collect (fun t => A (some t)))
    let v : E → V := fun d => some (I.view d)
    have hv : Signals I up v := by
      intro d
      change some (I.view d) = some (collect (fun t => inbox I v d (some t)))
      apply congrArg some
      have hin : (fun t => inbox I v d (some t)) = inbox I I.view d := by
        funext t
        apply propext
        constructor
        · rintro ⟨a, had, ha⟩
          exact ⟨a, had, Option.some.inj ha⟩
        · rintro ⟨a, had, rfl⟩
          exact ⟨a, had, rfl⟩
      rw [hin]
      exact I.view_signals d
    have hspare : ¬ inbox J v e none := by
      rintro ⟨_, _, hd⟩
      cases hd
    have hne_mn : (none : V) ≠ some (I.view e) := by intro h; cases h
    have hne_v : inbox J v e ≠ inbox J v f := by
      intro hveq
      apply hnb
      refine (blind_iff ae af).mpr ?_
      funext t
      apply propext
      have hsome : inbox J v e (some t) ↔ inbox J v f (some t) := by
        rw [hveq]
      constructor
      · rintro ⟨d, hde, rfl⟩
        rcases hsome.mp ⟨d, hde, rfl⟩ with ⟨c, hcf, hc⟩
        exact ⟨c, hcf, Option.some.inj hc⟩
      · rintro ⟨c, hcf, rfl⟩
        rcases hsome.mpr ⟨c, hcf, rfl⟩ with ⟨d, hde, hd⟩
        exact ⟨d, hde, Option.some.inj hd⟩
    exact ⟨V, up, v, hv, (spare_iff hx hj hf fin he hspare hne_mn).mpr hne_v⟩
  · rintro ⟨V, up, v, hv, hres⟩ hblind
    have hheard : heard J (record H v x) e = heard J (record H v x) f :=
      hblind V up v hv
    rw [heard_at J v ae, heard_at J v af] at hheard
    exact hres.distinguishes ae af hheard

end Intrinsic.Repair
