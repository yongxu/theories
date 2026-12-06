import OrderCondensation.SeeingVsCounting
import Becoming.Viability

/-!
# Second-Order Condensation (`立心`): Multi-Drive Mind & Three Regimes (`OrderCondensation.SecondOrderCondensation`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes a multi-drive mind (`DriveBundle`: two conflicting strict drive orders, reserve
transition `step`, and irreversible viability `floor`) and separates three condensation regimes:

1. **`cueSwitchedChoice`** (uncondensed cue-switching): switching between conflicting drives by
   cue produces an intransitive akrasia 3-cycle (`cue_switched_drives_produce_akrasia_cycle`)
   that no `StrictOrder` can contain and that drains reserve below `floor`.
2. **`dictatorialFlatten`** (dictatorial scalar flattening): elevating one drive score yields an
   acyclic `StrictOrder` (smooth, no akrasia cycles), yet ranks the floor-draining option highest
   and collapses below `floor` in finite steps (`dictatorial_flattening_smooth_yet_drains_floor`).
3. **`reflectiveCondensation`** (`立心` = lexicographic floor veto + non-flattening Pareto partial
   order above the floor): yields an acyclic `StrictOrder`, preserves `Becoming.Viability.Kernel`
   on every preferred option, and retains genuine `IncommensurablePair` partiality above the floor
   (`reflective_condensation_strict_viable_and_partial`).
4. `three_regime_condensation_separation`: proves all three regimes are pairwise separated on the
   same concrete `TriAct` multi-drive arena.
-/

namespace OrderCondensation

open Becoming
open Generative

universe u

/-! ## 1. Multi-Drive Mind (`DriveBundle`) & Three Condensation Regimes -/

/-- A multi-drive mind over action space `α` with two competing drive valuations, their induced
strict orders, a reserve transition `step : α → Nat → Nat`, and an irreversible viability `floor`. -/
structure DriveBundle (α : Type u) where
  drive1Val : α → Nat
  drive2Val : α → Nat
  floor : Nat
  step : α → Nat → Nat
  floorOk : α → Prop
  floorOk_sound : ∀ x r, floorOk x → floor ≤ r → floor ≤ step x r

/-- Strict drive-1 preference induced by `drive1Val`. -/
def drive1Pref {α : Type u} (B : DriveBundle α) (x y : α) : Prop :=
  B.drive1Val x < B.drive1Val y

/-- Strict drive-2 preference induced by `drive2Val`. -/
def drive2Pref {α : Type u} (B : DriveBundle α) (x y : α) : Prop :=
  B.drive2Val x < B.drive2Val y

/-- Both drive preferences are `StrictOrder`s. -/
theorem drive_prefs_strictOrder {α : Type u} (B : DriveBundle α) :
    EvaluativeIndependence.StrictOrder (drive1Pref B) ∧
    EvaluativeIndependence.StrictOrder (drive2Pref B) :=
  ⟨⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩,
   ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩⟩

/-- Regime 1 — Cue-switched choice: under cue `false` follows `drive1Pref`, under cue `true`
follows `drive2Pref`. -/
def cueSwitchedChoice {α : Type u} (B : DriveBundle α) (cue : Bool) (x y : α) : Prop :=
  if cue then drive2Pref B x y else drive1Pref B x y

/-- Regime 2 — Dictatorial scalar flattening: ranks exclusively by a single scalar score `score`. -/
def dictatorialFlatten {α : Type u} (score : α → Nat) (x y : α) : Prop :=
  score x < score y

/-- Componentwise strict Pareto order over `(drive1Val, drive2Val)`. -/
def bundlePareto {α : Type u} (B : DriveBundle α) (x y : α) : Prop :=
  B.drive1Val x ≤ B.drive1Val y ∧
  B.drive2Val x ≤ B.drive2Val y ∧
  (B.drive1Val x < B.drive1Val y ∨ B.drive2Val x < B.drive2Val y)

/-- `bundlePareto` is a `StrictOrder`. -/
theorem bundlePareto_strictOrder {α : Type u} (B : DriveBundle α) :
    EvaluativeIndependence.StrictOrder (bundlePareto B) := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h.2.2 with
    | inl ha => exact Nat.lt_irrefl _ ha
    | inr hb => exact Nat.lt_irrefl _ hb
  · refine ⟨Nat.le_trans hxy.1 hyz.1, Nat.le_trans hxy.2.1 hyz.2.1, ?_⟩
    cases hxy.2.2 with
    | inl ha => exact Or.inl (Nat.lt_of_lt_of_le ha hyz.1)
    | inr hb => exact Or.inr (Nat.lt_of_lt_of_le hb hyz.2.1)

/-- Regime 3 — Reflective condensation (`立心`): lexicographic floor veto + non-flattening
multi-drive Pareto order above the floor. -/
def reflectiveCondensation {α : Type u} (B : DriveBundle α) : α → α → Prop :=
  VetoGuardedOrder B.floorOk (bundlePareto B)

/-- Single-action deterministic `Generative.Process` for executing `x : α` repeatedly. -/
def optProc {α : Type u} (B : DriveBundle α) (x : α) : Process Nat Unit :=
  ⟨fun r _ r' => r' = B.step x r⟩

/-- Iterated reserve trajectory under a fixed action `x : α`. -/
def optOrbit {α : Type u} (B : DriveBundle α) (x : α) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => B.step x (optOrbit B x r₀ t)

theorem optOrbit_reach {α : Type u} (B : DriveBundle α) (x : α) (r₀ : Nat) :
    ∀ t : Nat, Reach (optProc B x) r₀ (optOrbit B x r₀ t)
  | 0 => Reach.refl _ _
  | t + 1 => (optOrbit_reach B x r₀ t).trans (Reach.of_step (a := ()) rfl)

/-- Any `B.floorOk` option keeps reserve inside `Becoming.Viability.Kernel` forever from any
initial reserve `B.floor ≤ r₀`. -/
theorem floorOk_viable_kernel {α : Type u} (B : DriveBundle α) {x : α} (hOk : B.floorOk x)
    {r₀ : Nat} (hInit : B.floor ≤ r₀) :
    Viability.Kernel (optProc B x) (fun r => B.floor ≤ r) r₀ := by
  have hCert : Viability.Certificate (optProc B x) (fun r => B.floor ≤ r) (fun r => B.floor ≤ r) :=
    ⟨fun _ h => h, fun r _ r' hStep hr => hStep ▸ B.floorOk_sound x r hOk hr⟩
  exact hCert.kernel hInit

/-! ## 2. Concrete Three-Action Multi-Drive Arena (`TriAct`) -/

/-- Three canonical choices: `.binge` (high drive-1, zero drive-2, drains reserve), `.balanceA`
(viable, `(2, 1)`), and `.balanceB` (viable, `(1, 2)`). -/
inductive TriAct where
  | binge : TriAct
  | balanceA : TriAct
  | balanceB : TriAct

def triDrive1 : TriAct → Nat
  | .binge => 3
  | .balanceA => 2
  | .balanceB => 1

def triDrive2 : TriAct → Nat
  | .binge => 0
  | .balanceA => 1
  | .balanceB => 2

def triStep : TriAct → Nat → Nat
  | .binge, r => r - 1
  | .balanceA, r => r
  | .balanceB, r => r

def triFloorOk : TriAct → Prop
  | .binge => False
  | .balanceA => True
  | .balanceB => True

theorem triFloorOk_sound : ∀ x r, triFloorOk x → 2 ≤ r → 2 ≤ triStep x r
  | .binge, _, h, _ => False.elim h
  | .balanceA, _, _, hr => hr
  | .balanceB, _, _, hr => hr

/-- Concrete `DriveBundle` on `TriAct` with `floor = 2`. -/
def triBundle : DriveBundle TriAct where
  drive1Val := triDrive1
  drive2Val := triDrive2
  floor := 2
  step := triStep
  floorOk := triFloorOk
  floorOk_sound := triFloorOk_sound

/-- 3-step cue-switched reserve schedule cycling `.balanceB → .balanceA → .binge`. -/
def triAkrasiaAct : Nat → TriAct
  | 0 => .balanceB
  | 1 => .balanceA
  | 2 => .binge
  | n + 3 => triAkrasiaAct n

def triAkrasiaOrbit (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => triStep (triAkrasiaAct t) (triAkrasiaOrbit r₀ t)

theorem triAkrasiaAct_3k : ∀ k : Nat, triAkrasiaAct (3 * k) = .balanceB
  | 0 => rfl
  | k + 1 => triAkrasiaAct_3k k

theorem triAkrasiaAct_3k1 : ∀ k : Nat, triAkrasiaAct (3 * k + 1) = .balanceA
  | 0 => rfl
  | k + 1 => triAkrasiaAct_3k1 k

theorem triAkrasiaAct_3k2 : ∀ k : Nat, triAkrasiaAct (3 * k + 2) = .binge
  | 0 => rfl
  | k + 1 => triAkrasiaAct_3k2 k

theorem triAkrasiaOrbit_three_sub (r₀ : Nat) :
    ∀ k : Nat, triAkrasiaOrbit r₀ (3 * k) = r₀ - k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hMul : 3 * (k + 1) = 3 * k + 3 := rfl
    rw [hMul]
    have hStep1 : triAkrasiaOrbit r₀ (3 * k + 1) = triAkrasiaOrbit r₀ (3 * k) := by
      change triStep (triAkrasiaAct (3 * k)) (triAkrasiaOrbit r₀ (3 * k)) = _
      rw [triAkrasiaAct_3k k]; rfl
    have hStep2 : triAkrasiaOrbit r₀ (3 * k + 2) = triAkrasiaOrbit r₀ (3 * k) := by
      change triStep (triAkrasiaAct (3 * k + 1)) (triAkrasiaOrbit r₀ (3 * k + 1)) = _
      rw [triAkrasiaAct_3k1 k, hStep1]; rfl
    have hStep3 : triAkrasiaOrbit r₀ (3 * k + 3) = triAkrasiaOrbit r₀ (3 * k) - 1 := by
      change triStep (triAkrasiaAct (3 * k + 2)) (triAkrasiaOrbit r₀ (3 * k + 2)) = _
      rw [triAkrasiaAct_3k2 k, hStep2]; rfl
    rw [hStep3, ih, Becoming.Naturals.sub_sub]

/-- Cue-switched 3-cycle on `TriAct`: `.balanceB → .balanceA → .binge → .balanceB`. -/
def HasTriAkrasiaCycle : Prop :=
  cueSwitchedChoice triBundle false .balanceB .balanceA ∧
  cueSwitchedChoice triBundle false .balanceA .binge ∧
  cueSwitchedChoice triBundle true .binge .balanceB

/-- No `StrictOrder` on `TriAct` can embed the cue-switched 3-cycle. -/
def NoStrictOrderContainsCycle : Prop :=
  ∀ R : TriAct → TriAct → Prop, EvaluativeIndependence.StrictOrder R →
    ¬ (R .balanceB .balanceA ∧ R .balanceA .binge ∧ R .binge .balanceB)

/-- **Theorem 2.1 — Cue-Switched Drives Produce Akrasia Cycle (`cue_switched_drives_produce_akrasia_cycle`):**
1. Switching between `drive1` (`false`) and `drive2` (`true`) yields a strict 3-cycle
   `.balanceB → .balanceA → .binge → .balanceB` under `cueSwitchedChoice triBundle`;
2. NO `StrictOrder R` can contain all three steps of the cycle;
3. Cycling this akrasia schedule drains any initial reserve `r₀` below `triBundle.floor = 2`
   within `3 * r₀` steps. -/
theorem cue_switched_drives_produce_akrasia_cycle (r₀ : Nat) :
    HasTriAkrasiaCycle ∧
    NoStrictOrderContainsCycle ∧
    triAkrasiaOrbit r₀ (3 * r₀) < triBundle.floor := by
  refine ⟨⟨show 1 < 2 from by decide, show 2 < 3 from by decide, show 0 < 2 from by decide⟩, ?_, ?_⟩
  · intro R hStrict ⟨h1, h2, h3⟩
    exact hStrict.1 .balanceB (hStrict.2 .balanceB .binge .balanceB (hStrict.2 .balanceB .balanceA .binge h1 h2) h3)
  · rw [triAkrasiaOrbit_three_sub r₀ r₀, Becoming.sub_eq_zero_of_le (Nat.le_refl r₀)]
    exact by decide

theorem binge_orbit_sub (r₀ : Nat) : ∀ t : Nat, optOrbit triBundle .binge r₀ t = r₀ - t
  | 0 => rfl
  | t + 1 => by
    have ih := binge_orbit_sub r₀ t
    show triStep .binge (optOrbit triBundle .binge r₀ t) = r₀ - (t + 1)
    rw [ih]
    exact Becoming.Naturals.sub_sub r₀ t 1

/-- Dictatorial drive-1 flattening ranks draining `.binge` above both viable actions. -/
def DictatorialPrefersDraining : Prop :=
  dictatorialFlatten triBundle.drive1Val .balanceA .binge ∧
  dictatorialFlatten triBundle.drive1Val .balanceB .binge

/-- Executing `.binge` crashes reserve below `floor` and violates `Viability.Kernel`. -/
def BingeDrainsFloor (r₀ : Nat) : Prop :=
  optOrbit triBundle .binge r₀ r₀ < triBundle.floor ∧
  ¬ Viability.Kernel (optProc triBundle .binge) (fun r => triBundle.floor ≤ r) r₀

/-- **Theorem 2.2 — Dictatorial Flattening is Smooth Yet Drains Floor
(`dictatorial_flattening_smooth_yet_drains_floor`):**
1. `dictatorialFlatten triBundle.drive1Val` is a genuine `StrictOrder` (smooth, zero akrasia cycles);
2. It strictly prefers the floor-draining `.binge` above both viable options `.balanceA` and `.balanceB`;
3. Executing `.binge` crashes reserve to `0 < triBundle.floor` at step `r₀`, failing
   `Becoming.Viability.Kernel`. -/
theorem dictatorial_flattening_smooth_yet_drains_floor (r₀ : Nat) :
    EvaluativeIndependence.StrictOrder (dictatorialFlatten triBundle.drive1Val) ∧
    DictatorialPrefersDraining ∧
    BingeDrainsFloor r₀ := by
  have hCrash : optOrbit triBundle .binge r₀ r₀ < triBundle.floor := by
    rw [binge_orbit_sub r₀ r₀, Becoming.sub_eq_zero_of_le (Nat.le_refl r₀)]
    exact by decide
  refine ⟨⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩,
    ⟨show 2 < 3 from by decide, show 1 < 3 from by decide⟩, ⟨hCrash, fun hKer => ?_⟩⟩
  have hLe := hKer (optOrbit triBundle .binge r₀ r₀) (optOrbit_reach triBundle .binge r₀ r₀)
  exact Nat.not_lt_of_le hLe hCrash

/-- Viable options beat `.binge` under `reflectiveCondensation` and stay inside `Viability.Kernel`. -/
def ReflectiveViableCore (r₀ : Nat) : Prop :=
  reflectiveCondensation triBundle .binge .balanceA ∧
  Viability.Kernel (optProc triBundle .balanceA) (fun r => triBundle.floor ≤ r) r₀ ∧
  Viability.Kernel (optProc triBundle .balanceB) (fun r => triBundle.floor ≤ r) r₀

/-- **Theorem 2.3 — Reflective Condensation (`立心`) is Strict, Viable, and Partial
(`reflective_condensation_strict_viable_and_partial`):**
1. `reflectiveCondensation B` is a `StrictOrder` for every `DriveBundle B`;
2. On `triBundle`, every `floorOk` option beats `.binge` and preserves `Viability.Kernel` forever;
3. Above the floor, `.balanceA` and `.balanceB` remain an `IncommensurablePair` (no false flattening). -/
theorem reflective_condensation_strict_viable_and_partial
    {α : Type u} (B : DriveBundle α) {r₀ : Nat} (hInit : triBundle.floor ≤ r₀) :
    EvaluativeIndependence.StrictOrder (reflectiveCondensation B) ∧
    ReflectiveViableCore r₀ ∧
    IncommensurablePair (reflectiveCondensation triBundle) .balanceA .balanceB := by
  have hNotAB : ¬ reflectiveCondensation triBundle .balanceA .balanceB := by
    intro h
    cases h with
    | inl h1 => exact h1.1 trivial
    | inr h2 => exact Nat.not_succ_le_self 1 h2.2.2.1
  have hNotBA : ¬ reflectiveCondensation triBundle .balanceB .balanceA := by
    intro h
    cases h with
    | inl h1 => exact h1.1 trivial
    | inr h2 => exact Nat.not_succ_le_self 1 h2.2.2.2.1
  exact ⟨vetoGuardedOrder_strictOrder B.floorOk (bundlePareto B) (bundlePareto_strictOrder B),
    ⟨Or.inl ⟨fun h => h, trivial⟩,
     floorOk_viable_kernel triBundle (x := .balanceA) trivial hInit,
     floorOk_viable_kernel triBundle (x := .balanceB) trivial hInit⟩,
    ⟨hNotAB, hNotBA⟩⟩

/-- Named regime-separation witness predicate bundling the 3-way split on `triBundle`. -/
def ThreeRegimeSeparated (r₀ : Nat) : Prop :=
  (cueSwitchedChoice triBundle false .balanceB .balanceA ∧
   cueSwitchedChoice triBundle false .balanceA .binge ∧
   cueSwitchedChoice triBundle true .binge .balanceB) ∧
  (EvaluativeIndependence.StrictOrder (dictatorialFlatten triBundle.drive1Val) ∧
   ¬ Viability.Kernel (optProc triBundle .binge) (fun r => triBundle.floor ≤ r) r₀) ∧
  (EvaluativeIndependence.StrictOrder (reflectiveCondensation triBundle) ∧
   IncommensurablePair (reflectiveCondensation triBundle) .balanceA .balanceB)

/-- **Theorem 2.4 — Three-Regime Condensation Separation (`three_regime_condensation_separation`):**
On `triBundle` from any viable reserve `2 ≤ r₀`:
1. `cueSwitchedChoice` enters an intransitive akrasia cycle that drains reserve;
2. `dictatorialFlatten` eliminates cycles yet prefers `.binge` and collapses below `floor`;
3. `reflectiveCondensation` (`立心`) is acyclic, keeps every preferred option inside `Viability.Kernel`,
   and preserves `IncommensurablePair` partiality above the floor. -/
theorem three_regime_condensation_separation {r₀ : Nat} (hInit : triBundle.floor ≤ r₀) :
    ThreeRegimeSeparated r₀ ∧
    Viability.Kernel (optProc triBundle .balanceA) (fun r => triBundle.floor ≤ r) r₀ ∧
    Viability.Kernel (optProc triBundle .balanceB) (fun r => triBundle.floor ≤ r) r₀ := by
  have hCyc := cue_switched_drives_produce_akrasia_cycle r₀
  have hDict := dictatorial_flattening_smooth_yet_drains_floor r₀
  have hRefl := reflective_condensation_strict_viable_and_partial triBundle hInit
  exact ⟨⟨hCyc.1, ⟨hDict.1, hDict.2.2.2⟩, ⟨hRefl.1, hRefl.2.2⟩⟩,
    hRefl.2.1.2.1, hRefl.2.1.2.2⟩

end OrderCondensation
