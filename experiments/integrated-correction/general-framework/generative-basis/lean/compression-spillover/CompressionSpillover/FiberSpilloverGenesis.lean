import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import ScopeOrderFormation.WideningAndFirewall
import CompressionSpillover.PrefixAndCapacityObstruction

/-!
# Fiber Spillover Genesis & Carrying-Margin Threshold (`CompressionSpillover.FiberSpilloverGenesis`)

Row `CS1`, Module 2. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings).

Formalizes the constructive mechanism by which bounded compression generates non-endogenous care
("compression spillover"):
1. **`viable_compressed_policy_carries_oneWay_bearer`:** via `Becoming.Kernel.Modal.merged_reads_alike`,
   any compressed policy factoring through `q` that merges a load-bearing latent sustainer `x_lat`
   with a strictly one-way bearer `x_ow` (`q x_lat = q x_ow`) MUST admit `x_ow`.
2. **`spillover_strictly_widens_beyond_endogenous_scope`:** bridges
   `ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope` and
   `Becoming.EvaluativeIndependence.ScopeLt` to prove that spillover strictly widens care scope
   beyond `EndoRelevantAt` at every horizon `H`.
3. **`carrying_margin_necessary_and_sufficient_for_spillover`:** sharp quantitative two-way
   threshold (`netSurplus ≥ spilloverCost ↔ ∃ policy, CourseViable (policy ∘ q)`): sufficient
   surplus sustains viable spillover eternally (`floored_sustainable_viable`), while deficit
   refutes every `q`-factored policy in finite steps.
4. **`shared_latent_induces_standpoint_invariant_care`:** connects a shared latent vulnerability
   encoder (`enc (center p) = enc (center q)`) and latent-only valuation to
   `Becoming.Boundaries.{StandpointInvariant, BoundaryInvariant, unrestricted_iff_presupposed_along}`.
5. **`dual_truncation_vs_spillover`:** exact duality on a single `FiberSplit` pair: downward
   collapse induces scope truncation, upward collapse induces fiber spillover, and no `q`-factored
   Boolean policy can simultaneously preserve `x_lat` and exclude `x_ow`.
-/

set_option genInjectivity false

namespace CompressionSpillover.FiberSpilloverGenesis

open Becoming
open Becoming.Kernel.Modal
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall
open CompressionSpillover.PrefixAndCapacityObstruction

universe u v w

/-! ## 1. Core Fiber Spillover Theorem (`merged_reads_alike`) -/

/-- **Theorem 2.1A (`viable_compressed_policy_carries_oneWay_bearer`, `0` axioms):**
Abstract form via `Becoming.Kernel.Modal.merged_reads_alike`: whenever a readout `judge : Code → W`
with unambiguous Boolean decoding `reads : W → Bool → Prop` (`hOne`) is required to admit a
load-bearing latent sustainer `x_lat` (`reads (judge (q x_lat)) true`), and `q` merges `x_lat` with
a one-way bearer `x_ow` (`q x_lat = q x_ow`), then `judge` MUST also read `true` on `q x_ow`. -/
theorem viable_compressed_policy_carries_oneWay_bearer
    {X : Type u} {Code : Type v} {W : Type w}
    {reads : W → Bool → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (q : X → Code) (judge : Code → W) {x_lat x_ow : X}
    (hMerge : q x_lat = q x_ow)
    (hLatentTrue : reads (judge (q x_lat)) true)
    (hOneWayDecided : ∃ b : Bool, reads (judge (q x_ow)) b) :
    reads (judge (q x_ow)) true := by
  obtain ⟨b, hb⟩ := hOneWayDecided
  have hEq : true = b :=
    merged_reads_alike (reads := reads) (same := Eq) hOne hMerge hLatentTrue hb
  exact hEq ▸ hb

/-- **Theorem 2.1B (`viable_compressed_formation_policy_carries_oneWay_bearer`, `0` axioms):**
`ReserveFormation` specialization of `viable_compressed_policy_carries_oneWay_bearer`: any
compressed policy `policy : Code → Bool` that keeps formation `F` eternally `CourseViable` while
`x_lat` is load-bearing (`∀ c, F.CourseViable c → c x_lat = true`) and `q x_lat = q x_ow` MUST
admit `x_ow` (`policy (q x_ow) = true`), even when `ZeroReturnAtAllHorizons F x_ow` holds. -/
theorem viable_compressed_formation_policy_carries_oneWay_bearer
    {X : Type} {Code : Type}
    (F : ReserveFormation X) (q : X → Code) (policy : Code → Bool)
    {x_lat x_ow : X}
    (hLoadBearing : ∀ c : X → Bool, F.CourseViable c → c x_lat = true)
    (hMerge : q x_lat = q x_ow)
    (hViable : F.CourseViable (fun x => policy (q x))) :
    policy (q x_lat) = true ∧ policy (q x_ow) = true := by
  have hLat : policy (q x_lat) = true := hLoadBearing (fun x => policy (q x)) hViable
  have hOw : policy (q x_ow) = true :=
    viable_compressed_policy_carries_oneWay_bearer
      (reads := fun w b => w = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      q policy hMerge hLat ⟨policy (q x_ow), rfl⟩
  exact ⟨hLat, hOw⟩

/-! ## 2. Strict Scope Widening Beyond Endogenous Scope -/

/-- **Theorem 2.2 (`spillover_strictly_widens_beyond_endogenous_scope`, `0` axioms):**
Whenever `x_ow` has `ZeroReturnAtAllHorizons F x_ow` and a spillover care predicate `careScope`
covers every endogenously relevant process (`∀ x, F.EndoRelevantAt H x → careScope x`) while also
admitting `x_ow`, `careScope` strictly widens `F.EndoRelevantAt H` in `EvaluativeIndependence.ScopeLt`,
bridging `ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope`. -/
theorem spillover_strictly_widens_beyond_endogenous_scope
    {X : Type} (F : ReserveFormation X) (H : Nat) {x_ow : X}
    (hZero : ZeroReturnAtAllHorizons F x_ow)
    (careScope : X → Prop)
    (hExtends : ∀ x, F.EndoRelevantAt H x → careScope x)
    (hCarries : careScope x_ow) :
    (∀ t : Nat, ¬ F.EndoRelevantAt t x_ow) ∧
    EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : X) => F.EndoRelevantAt H x)
      (fun (_ : Unit) (_ : Nat) (x : X) => careScope x) := by
  have hNever := (one_way_bearer_never_in_endogenous_scope F hZero).1
  refine ⟨hNever, ⟨fun _ _ x hx => hExtends x hx, ⟨(), 0, x_ow, hCarries, hNever H⟩⟩⟩

/-! ## 3. Quantitative Carrying-Margin Threshold for Viable Spillover -/

/-- Under `flooredReserveStep floor renew draw` with constant `renewVal < drawVal` and `0 < floor`,
each step above `floor` strictly decreases reserve (`step ≤ r - 1`), and once below `floor` reserve
is `0 < floor`. -/
theorem floored_deficit_step_drops {X : Type} (floor renewVal drawVal : Nat)
    (hFloorPos : 0 < floor) (hDeficit : renewVal < drawVal) (c : X → Bool) :
    ∀ r, (floor ≤ r → flooredReserveStep floor (fun _ => renewVal) (fun _ => drawVal) c r + 1 ≤ r) ∧
      (r < floor → flooredReserveStep floor (fun _ => renewVal) (fun _ => drawVal) c r = 0) := by
  intro r
  constructor
  · intro hr
    unfold flooredReserveStep
    rw [(CoreHelpers.natBle_true_iff floor r).mpr hr]
    have hBound : r + renewVal + 1 ≤ r + drawVal :=
      Nat.add_assoc r renewVal 1 ▸ Nat.add_le_add_left hDeficit r
    have hSub : (r + renewVal) - drawVal + 1 ≤ r := by
      cases Nat.lt_or_ge (r + renewVal) drawVal with
      | inl hZero =>
        have hEq0 : (r + renewVal) - drawVal = 0 := Becoming.sub_eq_zero_of_le (Nat.le_of_lt hZero)
        rw [hEq0, Nat.zero_add]
        exact Nat.lt_of_lt_of_le hFloorPos hr
      | inr hGe =>
        have hAdd : (r + renewVal) - drawVal + 1 + drawVal ≤ r + drawVal := by
          rw [Nat.add_right_comm ((r + renewVal) - drawVal) 1 drawVal,
            Naturals.sub_add_cancel hGe]
          exact hBound
        exact Becoming.le_of_add_le_add_right drawVal hAdd
    exact hSub
  · intro hlt
    unfold flooredReserveStep
    have hNotLe : ¬ floor ≤ r := Nat.not_le_of_gt hlt
    cases hb : Nat.ble floor r with
    | false => rfl
    | true => exact False.elim (hNotLe ((CoreHelpers.natBle_true_iff floor r).mp hb))

/-- Iterated deficit reserve trajectory either falls below `floor` by step `t` or has dropped by
at least `t` from `initRes`. -/
theorem floored_deficit_orbit_bound {X : Type} (F : ReserveFormation X)
    (renewVal drawVal : Nat) (c : X → Bool)
    (hFloorPos : 0 < F.floor)
    (hDeficit : renewVal < drawVal)
    (hStep : ∀ r, F.step c r = flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c r) :
    ∀ t : Nat, F.orbit c t < F.floor ∨ F.orbit c t + t ≤ F.initRes := by
  intro t
  induction t with
  | zero => exact Or.inr (Nat.le_refl F.initRes)
  | succ k ih =>
    cases ih with
    | inl hBelow =>
      left
      show F.step c (F.orbit c k) < F.floor
      rw [hStep (F.orbit c k),
        (floored_deficit_step_drops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).2 hBelow]
      exact hFloorPos
    | inr hBound =>
      cases Nat.lt_or_ge (F.orbit c k) F.floor with
      | inl hBelow =>
        left
        show F.step c (F.orbit c k) < F.floor
        rw [hStep (F.orbit c k),
          (floored_deficit_step_drops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).2 hBelow]
        exact hFloorPos
      | inr hGe =>
        right
        show F.step c (F.orbit c k) + (k + 1) ≤ F.initRes
        rw [hStep (F.orbit c k)]
        have hDrop := (floored_deficit_step_drops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).1 hGe
        have hStepK : flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c (F.orbit c k) + (k + 1) ≤
            F.orbit c k + k := by
          rw [Nat.add_comm k 1, ← Nat.add_assoc]
          exact Nat.add_le_add_right hDrop k
        exact Nat.le_trans hStepK hBound

/-- Any formation locked into constant deficit `renewVal < drawVal` with `0 < F.floor` violates
`F.CourseViable c`. -/
theorem floored_deficit_not_viable {X : Type} (F : ReserveFormation X)
    (renewVal drawVal : Nat) (c : X → Bool)
    (hFloorPos : 0 < F.floor)
    (hDeficit : renewVal < drawVal)
    (hStep : ∀ r, F.step c r = flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c r) :
    ¬ F.CourseViable c := by
  intro hViable
  have hAt := (F.courseViable_iff_all_orbit c).mp hViable (F.initRes + 1)
  cases floored_deficit_orbit_bound F renewVal drawVal c hFloorPos hDeficit hStep (F.initRes + 1) with
  | inl hBelow => exact Nat.not_lt_of_ge hAt hBelow
  | inr hBound =>
    have hTooBig : F.initRes + 1 ≤ F.orbit c (F.initRes + 1) + (F.initRes + 1) :=
      Nat.le_add_left (F.initRes + 1) (F.orbit c (F.initRes + 1))
    exact Nat.not_succ_le_self F.initRes (Nat.le_trans hTooBig hBound)

/-- **Theorem 2.3 (`carrying_margin_necessary_and_sufficient_for_spillover`, `0` axioms):**
Sharp quantitative threshold for viable compression spillover when `q` merges load-bearing `x_lat`
and one-way `x_ow` (`q x_lat = q x_ow`) with `netSurplus := baseRenew - baseDraw` and one-way
upkeep `spilloverCost`:
- **Sufficiency (`spilloverCost ≤ netSurplus`):** admitting the merged code stays eternally
  `CourseViable` (via `floored_sustainable_viable`);
- **Necessity (`netSurplus < spilloverCost`):** NO `q`-factored policy `policy : Code → Bool` can
  be `CourseViable` (dropping `x_lat` fails `hFailNoLat`; admitting `x_lat` forces admitting `x_ow`
  via `merged_reads_alike` and drains reserve below `floor` in finite steps). -/
theorem carrying_margin_necessary_and_sufficient_for_spillover
    {X Code : Type} (F : ReserveFormation X) (q : X → Code)
    {x_lat x_ow : X} (hMerge : q x_lat = q x_ow)
    (baseRenew baseDraw spilloverCost : Nat)
    (hFloorPos : 0 < F.floor) (hInit : F.floor ≤ F.initRes)
    (hBaseSurplus : baseDraw ≤ baseRenew)
    (hFailNoLat : ∀ c : X → Bool, c x_lat = false → ¬ F.CourseViable c)
    (hStepBoth : ∀ c : X → Bool, c x_lat = true → c x_ow = true →
      ∀ r, F.step c r = flooredReserveStep F.floor (fun _ => baseRenew)
        (fun _ => baseDraw + spilloverCost) c r)
    (hAllSafeStep : ∀ c : X → Bool, c x_lat = true → c x_ow = true →
      ∀ c' r, F.step c' r = flooredReserveStep F.floor (fun _ => baseRenew)
        (fun _ => baseDraw + spilloverCost) c' r) :
    (∃ policy : Code → Bool, F.CourseViable (fun x => policy (q x))) ↔
      spilloverCost ≤ baseRenew - baseDraw := by
  constructor
  · intro ⟨policy, hViable⟩
    cases Nat.lt_or_ge (baseRenew - baseDraw) spilloverCost with
    | inl hShort =>
      have hLat : policy (q x_lat) = true := by
        cases hB : policy (q x_lat) with
        | true => rfl
        | false => exact False.elim (hFailNoLat (fun x => policy (q x)) hB hViable)
      have hOw : policy (q x_ow) = true :=
        viable_compressed_policy_carries_oneWay_bearer
          (reads := fun w b => w = b)
          (fun _ _ _ ha hb => ha.symm.trans hb)
          q policy hMerge hLat ⟨policy (q x_ow), rfl⟩
      have hDeficit : baseRenew < baseDraw + spilloverCost := by
        have hAdd := Nat.add_lt_add_left hShort baseDraw
        rw [Becoming.add_sub_of_le hBaseSurplus] at hAdd
        exact hAdd
      exact False.elim (floored_deficit_not_viable F baseRenew (baseDraw + spilloverCost)
        (fun x => policy (q x)) hFloorPos hDeficit (hStepBoth (fun x => policy (q x)) hLat hOw) hViable)
    | inr hGe => exact hGe
  · intro hMargin
    refine ⟨fun _ => true, ?_⟩
    have hSust : baseDraw + spilloverCost ≤ baseRenew := by
      have hAdd := Nat.add_le_add_left hMargin baseDraw
      rw [Becoming.add_sub_of_le hBaseSurplus] at hAdd
      exact hAdd
    exact (floored_sustainable_viable F.floor (fun _ => baseRenew)
      (fun _ => baseDraw + spilloverCost) F
      (hAllSafeStep (fun _ => true) rfl rfl) rfl hInit hSust).2

/-- Concrete cleaner version of the quantitative threshold when `F.step` is uniformly defined by
`flooredReserveStep` over `renew` and `draw` without needing an existential step quantifier. -/
theorem carrying_margin_threshold_of_floored
    {X Code : Type} (F : ReserveFormation X) (q : X → Code)
    {x_lat x_ow : X} (hMerge : q x_lat = q x_ow)
    (baseRenew baseDraw spilloverCost : Nat)
    (renew draw : (X → Bool) → Nat)
    (hStep : ∀ c r, F.step c r = flooredReserveStep F.floor renew draw c r)
    (hFloorPos : 0 < F.floor) (hInit : F.floor ≤ F.initRes)
    (hBaseSurplus : baseDraw ≤ baseRenew)
    (hFailNoLat : ∀ c : X → Bool, c x_lat = false → ¬ F.CourseViable c)
    (hBothRenew : ∀ c : X → Bool, c x_lat = true → c x_ow = true → renew c = baseRenew)
    (hBothDraw : ∀ c : X → Bool, c x_lat = true → c x_ow = true → draw c = baseDraw + spilloverCost) :
    (spilloverCost ≤ baseRenew - baseDraw →
      F.CourseViable (fun x => (fun _ : Code => true) (q x))) ∧
    (baseRenew - baseDraw < spilloverCost →
      ∀ policy : Code → Bool, ¬ F.CourseViable (fun x => policy (q x))) := by
  constructor
  · intro hMargin
    have hSust : draw (fun _ => true) ≤ renew (fun _ => true) := by
      rw [hBothRenew _ rfl rfl, hBothDraw _ rfl rfl]
      have hAdd := Nat.add_le_add_left hMargin baseDraw
      rw [Becoming.add_sub_of_le hBaseSurplus] at hAdd
      exact hAdd
    exact (floored_sustainable_viable F.floor renew draw F hStep rfl hInit hSust).2
  · intro hShort policy hViable
    have hLat : policy (q x_lat) = true := by
      cases hB : policy (q x_lat) with
      | true => rfl
      | false => exact False.elim (hFailNoLat (fun x => policy (q x)) hB hViable)
    have hOw : policy (q x_ow) = true :=
      viable_compressed_policy_carries_oneWay_bearer
        (reads := fun w b => w = b)
        (fun _ _ _ ha hb => ha.symm.trans hb)
        q policy hMerge hLat ⟨policy (q x_ow), rfl⟩
    have hDeficit : baseRenew < baseDraw + spilloverCost := by
      have hAdd := Nat.add_lt_add_left hShort baseDraw
      rw [Becoming.add_sub_of_le hBaseSurplus] at hAdd
      exact hAdd
    have hStepEq : ∀ r, F.step (fun x => policy (q x)) r =
        flooredReserveStep F.floor (fun _ => baseRenew) (fun _ => baseDraw + spilloverCost)
          (fun x => policy (q x)) r := by
      intro r
      rw [hStep (fun x => policy (q x)) r]
      unfold flooredReserveStep
      rw [hBothRenew _ hLat hOw, hBothDraw _ hLat hOw]
    exact floored_deficit_not_viable F baseRenew (baseDraw + spilloverCost)
      (fun x => policy (q x)) hFloorPos hDeficit hStepEq hViable

/-! ## 4. Shared Latent Vulnerability Encoder & `StandpointInvariant` Care -/

/-- **Theorem 2.4 (`shared_latent_induces_standpoint_invariant_care`, `0` axioms):**
Connects a shared latent vulnerability encoder `enc : F → Latent` and latent-only valuation
`val : Latent → Latent → Nat → Prop` (`sig p t g := val (enc (center p)) (enc g) t`) to
`Becoming.Boundaries.{StandpointInvariant, BoundaryInvariant, unrestricted_iff_presupposed_along}`:
1. Whenever standpoints share the same latent encoding (`∀ p q, enc (center p) = enc (center q)`),
   `StandpointInvariant sig` holds automatically;
2. Whenever `enc self = enc other`, care transfers across the shared latent fiber
   (`sig p t self ↔ sig p t other`);
3. Whenever centers cover (`∀ g, ∃ q, WithinClosure recRel (center q) g`) and each standpoint's
   presupposition `SubTrue (Boundary recRel (center p)) (SignificantWithin sig p)` holds,
   `BoundaryInvariant` across all standpoints AND `Unrestricted sig` follow directly from
   `Becoming.Boundaries.boundaryInvariant_iff_standpointInvariant` and
   `Becoming.Boundaries.unrestricted_iff_presupposed_along`. -/
theorem shared_latent_induces_standpoint_invariant_care
    {Pos F Latent : Type} (recRel : F → F → Prop) (center : Pos → F)
    (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    (hCovers : ∀ g : F, ∃ q : Pos, WithinClosure recRel (center q) g)
    (hPresup : ∀ p : Pos,
      SubTrue (Boundary recRel (center p))
        (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p)) :
    StandpointInvariant (fun p t g => val (enc (center p)) (enc g) t) ∧
    (∀ p t g₁ g₂, enc g₁ = enc g₂ →
      (val (enc (center p)) (enc g₁) t ↔ val (enc (center p)) (enc g₂) t)) ∧
    (∀ p : Pos,
      BoundaryInvariant (Boundary recRel (center p))
        (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p)) ∧
    Unrestricted (fun p t g => val (enc (center p)) (enc g) t) := by
  let sig : Pos → Nat → F → Prop := fun p t g => val (enc (center p)) (enc g) t
  have hStd : StandpointInvariant sig := by
    intro p q t g hp
    dsimp only [sig] at hp ⊢
    rw [← hSharedEnc p q]
    exact hp
  have hTransfer : ∀ p t g₁ g₂, enc g₁ = enc g₂ → (sig p t g₁ ↔ sig p t g₂) := by
    intro p t g₁ g₂ hEq
    dsimp only [sig]
    rw [hEq]
  have hBndInv : ∀ p : Pos, BoundaryInvariant (Boundary recRel (center p)) (SignificantWithin sig p) :=
    (boundaryInvariant_iff_standpointInvariant hCovers hPresup).mpr hStd
  have hUnr : Unrestricted sig :=
    (unrestricted_iff_presupposed_along recRel center).mpr fun p => ⟨hPresup p, hBndInv p⟩
  exact ⟨hStd, hTransfer, hBndInv, hUnr⟩

/-! ## 5. Exact Duality: Scope Truncation vs. Fiber Spillover on a `FiberSplit` Pair -/

/-- **Theorem 2.5 (`dual_truncation_vs_spillover`, `0` axioms):**
On a single `FiberSplit` pair `(x_lat, x_ow)` (`q x_lat = q x_ow`, `LoadBearing x_lat`,
`¬ LoadBearing x_ow`), EVERY compressed Boolean policy `policy : Code → Bool` acting via
`act x := policy (q x)` faces an unavoidable downward/upward collapse duality:
1. **Downward collapse (`policy (q x_lat) = false`):** drops `x_ow` at the cost of dropping
   load-bearing `x_lat` (**scope truncation**);
2. **Upward collapse (`policy (q x_lat) = true`):** preserves `x_lat` at the cost of admitting
   non-load-bearing `x_ow` (**fiber spillover**, via `Kernel.Modal.merged_reads_alike`);
3. **No exact separation:** `act x_lat = false ∨ act x_ow = true`, and
   `¬ (act x_lat = true ∧ act x_ow = false)`. -/
theorem dual_truncation_vs_spillover
    {X : Type u} {Code : Type v}
    (q : X → Code) (LoadBearing : X → Prop)
    {x_lat x_ow : X} (hMerge : q x_lat = q x_ow)
    (hLat : LoadBearing x_lat) (hNotOw : ¬ LoadBearing x_ow)
    (policy : Code → Bool) :
    FiberSplit q LoadBearing ∧
    (policy (q x_lat) = false → policy (q x_ow) = false ∧ policy (q x_lat) = false) ∧
    (policy (q x_lat) = true → policy (q x_ow) = true) ∧
    ((policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧
      ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false)) := by
  have hFib : FiberSplit q LoadBearing := ⟨x_lat, x_ow, hMerge, hLat, hNotOw⟩
  have hDown : policy (q x_lat) = false → policy (q x_ow) = false ∧ policy (q x_lat) = false := by
    intro hFalse
    have hOw : policy (q x_ow) = false :=
      (merged_reads_alike (reads := fun w b => w = b) (same := Eq)
        (fun _ _ _ ha hb => ha.symm.trans hb) hMerge hFalse rfl).symm
    exact ⟨hOw, hFalse⟩
  have hUp : policy (q x_lat) = true → policy (q x_ow) = true := fun hTrue =>
    viable_compressed_policy_carries_oneWay_bearer
      (reads := fun w b => w = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      q policy hMerge hTrue ⟨policy (q x_ow), rfl⟩
  have hDich : (policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧
      ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false) := by
    cases hB : policy (q x_lat) with
    | false =>
      exact ⟨Or.inl rfl, fun ⟨hT, _⟩ => Bool.noConfusion hT⟩
    | true =>
      have hOw := hUp hB
      exact ⟨Or.inr hOw, fun ⟨_, hF⟩ => Bool.noConfusion (hOw.symm.trans hF)⟩
  exact ⟨hFib, hDown, hUp, hDich⟩

end CompressionSpillover.FiberSpilloverGenesis
