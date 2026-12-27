import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Finite-Prefix Falsifiability Boundary, Hull–Remainder Split, and Anti-Insulation

**Main theorem.** `insulatesIffDense`: a prefix-determined practice insulating verdicts within `K`
on an admitted stream class `D` exists if and only if `K` is dense in `D`.
**Main theorem.** `splitHullRemainder`: on every admitted stream in `D`, a property `K` splits
into its finite-prefix closure `Adheres` met with its irrefutable `Remainder`.
**Main theorem.** `coShiftCalibrationBlindness`: when two admitted world trajectories agree on
the internal sensor stream at all times while `Safe` flips, no prefix-based sound alarm reading
only that sensor stream can detect the failure.

Constructive formalization on infinite streams `Nat → O` with finite-prefix agreement `AgreeTo`
and an admissible class `D`, built on top of `Dao.Core.Kernel.FiniteLog`:

1. **Finite-prefix verifiability, refutability, closure, and interior:**
   `Verifiable`, `Refutable`, `Adheres`, `Interior`, their equivalence
   `refutableIffComplVerifiable`, interior laws (`interiorHolds`, `interiorVerifiable`,
   `interiorLargest`, `adheresNotInteriorCompl`, `interiorNotAdheresCompl`), and stability closure
   (`refutableAdheresNotNot`, `refutableOfClosedStable`).
2. **Hull–remainder (safety–liveness) decomposition and constructive calibrations:**
   `Remainder`, `splitHullRemainder`, `remainderLargest`, `remainderNotRefuted`,
   `remainderIffOfAdheres`, `remainderMeetsNotNot`, `remainderMeetsOfDecided`,
   `refutesIffRefutesHull`, `sameHullSameRefutations`, `OrNotAdheres`, and
   `orNotAdheresDenseIffEM`. On finite-observation preorders (`ObsOrder`, `Ideal`),
   `verifiableComplRefutableIffDNE` shows that universal complement-refutability of verifiable
   classes is equivalent to double-negation elimination. On `Nat → Bool` streams,
   `streamVerifiableComplRefutableImpliesMarkov` proves that the universal stream statement implies
   Markov's principle (without claiming full double-negation elimination on streams).
3. **Anti-insulation demarcation and non-Popperian honesty witness:**
   `Dense`, `Practice`, `ByPrefix`, `Insulates`, `insulatesIffDense`,
   `insulatedRefutableExcludesNothing`, and `recurrenceDenseNeitherVerifiableNorRefutable` on
   `Nat → Bool` (`Recurs` is dense yet neither verifiable nor refutable, so density alone does not
   equate to pseudoscience).
4. **Bridge to `FiniteLog`, conflict witnesses, and co-shift calibration blindness:**
   `ConflictWitness`, `conflictWitnessRefutesDensity`, `conflictWitnessRefutesInsulates`,
   `denseRevisionSilencesSoundAlarm`, `coShiftCalibrationBlindness`, `coShiftConcreteWitness`, and
   `externalRefBreaksCoShift`.

## Honest Scope: Assumed vs. Derived

- **Assumed premises** (passed explicitly to each theorem): the admissible stream class `D`, the
  target property `K` (or `Safe`), the observation map `obs`, and any witness hypotheses such as
  `Dense`, `ConflictWitness`, or co-shifting pairs.
- **Not established here:** whether a particular empirical system satisfies `D`, whether an internal
  revision policy in practice achieves `Dense`, or whether a concrete sensor actually co-shifts with
  its target. Those require separate identification against observations outside this file.
- **Calibration honesty:** `verifiableComplRefutableIffDNE` is proved for general observation
  preorders (`ObsOrder` / `Ideal`) using the two-element chain `boolChain`, where a refuting
  element directly witnesses the proposition. On `Nat → Bool` streams, the weaker statement
  `streamVerifiableComplRefutableImpliesMarkov` calibrates to Markov's principle.
-/

namespace Dao.Core.Structure.FalsifiabilityBoundary

open Dao.Core.Kernel.FiniteLog

universe u v

/-! ## 1. Finite-Prefix Agreement, Verifiability, Refutability, Closure & Interior -/

section Core

variable {O : Type u}

/-- Two streams agree through horizon `T` (inclusive of time `0` and time `T`). -/
def AgreeTo (T : Nat) (x y : Nat → O) : Prop :=
  ∀ t, t ≤ T → x t = y t

theorem agreeToRefl (T : Nat) (x : Nat → O) : AgreeTo T x x :=
  fun _ _ => rfl

theorem agreeToSymm {T : Nat} {x y : Nat → O} (h : AgreeTo T x y) : AgreeTo T y x :=
  fun t ht => (h t ht).symm

theorem agreeToTrans {T : Nat} {x y z : Nat → O}
    (hxy : AgreeTo T x y) (hyz : AgreeTo T y z) : AgreeTo T x z :=
  fun t ht => (hxy t ht).trans (hyz t ht)

theorem agreeToMono {T₁ T₂ : Nat} (hle : T₁ ≤ T₂) {x y : Nat → O}
    (h : AgreeTo T₂ x y) : AgreeTo T₁ x y :=
  fun t ht => h t (Nat.le_trans ht hle)

/-- `K` is verifiable on `D` when every admitted stream satisfying `K` has a finite prefix horizon
whose admitted extensions all satisfy `K`. -/
def Verifiable (D K : (Nat → O) → Prop) : Prop :=
  ∀ x, D x → K x → ∃ T, ∀ y, D y → AgreeTo T x y → K y

/-- `K` is refutable on `D` when every admitted stream failing `K` has a finite prefix horizon
whose admitted extensions all fail `K`. -/
def Refutable (D K : (Nat → O) → Prop) : Prop :=
  ∀ x, D x → ¬ K x → ∃ T, ∀ y, D y → AgreeTo T x y → ¬ K y

/-- `x` adheres to `K` in `D` (lies in the finite-prefix closure / hull of `K`) when every finite
prefix of `x` extends to an admitted stream satisfying `K`. -/
def Adheres (D K : (Nat → O) → Prop) (x : Nat → O) : Prop :=
  ∀ T, ∃ y, D y ∧ K y ∧ AgreeTo T x y

/-- `x` lies in the finite-prefix interior of `K` in `D` when some finite prefix of `x` has only
`K`-satisfying extensions in `D`. -/
def Interior (D K : (Nat → O) → Prop) (x : Nat → O) : Prop :=
  ∃ T, ∀ y, D y → AgreeTo T x y → K y

theorem adheresOf {D K : (Nat → O) → Prop} {x : Nat → O} (hx : D x) (hK : K x) :
    Adheres D K x :=
  fun T => ⟨x, hx, hK, agreeToRefl T x⟩

theorem adheresMono {D K L : (Nat → O) → Prop} {x : Nat → O}
    (hSub : ∀ y, D y → K y → L y) (hAdh : Adheres D K x) : Adheres D L x :=
  fun T => match hAdh T with
    | ⟨y, hy, hKy, hAg⟩ => ⟨y, hy, hSub y hy hKy, hAg⟩

theorem adheresClosed {D K : (Nat → O) → Prop} {x : Nat → O} {T : Nat}
    (hBlocked : ∀ y, D y → AgreeTo T x y → ¬ K y) :
    ∀ z, AgreeTo T x z → ¬ Adheres D K z :=
  fun _ hxz hAdh => match hAdh T with
    | ⟨y, hy, hKy, hzy⟩ => hBlocked y hy (agreeToTrans hxz hzy) hKy

theorem adheresIdempotent {D K : (Nat → O) → Prop} {x : Nat → O}
    (hAdh : Adheres D (Adheres D K) x) : Adheres D K x :=
  fun T => match hAdh T with
    | ⟨_, _, hAdhY, hxy⟩ => match hAdhY T with
      | ⟨z, hz, hKz, hyz⟩ => ⟨z, hz, hKz, agreeToTrans hxy hyz⟩

/-- **Refuting is verifying the complement.** -/
theorem refutableIffComplVerifiable (D K : (Nat → O) → Prop) :
    Refutable D K ↔ Verifiable D (fun x => ¬ K x) :=
  ⟨fun hRef x hx hOut => match hRef x hx hOut with
     | ⟨T, hBlocked⟩ => ⟨T, fun y hy hAg hK => hBlocked y hy hAg hK⟩,
   fun hVer x hx hOut => match hVer x hx hOut with
     | ⟨T, hAll⟩ => ⟨T, fun y hy hAg hK => hAll y hy hAg hK⟩⟩

/-- **Every admitted stream in the interior of `K` satisfies `K`.** -/
theorem interiorHolds {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (hInt : Interior D K x) : K x :=
  match hInt with
  | ⟨T, hAll⟩ => hAll x hx (agreeToRefl T x)

/-- **The interior of `K` is verifiable on `D`.** -/
theorem interiorVerifiable (D K : (Nat → O) → Prop) :
    Verifiable D (Interior D K) :=
  fun _ _ ⟨T, hAll⟩ => ⟨T, fun _ _ hxz => ⟨T, fun y hy hzy => hAll y hy (agreeToTrans hxz hzy)⟩⟩

/-- **The interior contains every verifiable subclass of `K` on `D`.** -/
theorem interiorLargest {D K L : (Nat → O) → Prop} {x : Nat → O}
    (hVer : Verifiable D L) (hSub : ∀ y, D y → L y → K y)
    (hx : D x) (hLx : L x) : Interior D K x :=
  match hVer x hx hLx with
  | ⟨T, hAll⟩ => ⟨T, fun y hy hAg => hSub y hy (hAll y hy hAg)⟩

/-- **A stream adhering to `K` lies outside the interior of its complement.** -/
theorem adheresNotInteriorCompl {D K : (Nat → O) → Prop} {x : Nat → O}
    (hAdh : Adheres D K x) : ¬ Interior D (fun y => ¬ K y) x :=
  fun ⟨T, hAll⟩ => match hAdh T with
    | ⟨y, hy, hKy, hAg⟩ => hAll y hy hAg hKy

/-- **A stream in the interior of `K` does not adhere to its complement.** -/
theorem interiorNotAdheresCompl {D K : (Nat → O) → Prop} {x : Nat → O}
    (hInt : Interior D K x) : ¬ Adheres D (fun y => ¬ K y) x :=
  fun hAdh => match hInt with
    | ⟨T, hAll⟩ => match hAdh T with
      | ⟨y, hy, hNotK, hAg⟩ => hNotK (hAll y hy hAg)

/-- **A refutable property holds up to double negation at every admitted stream adhering to it.** -/
theorem refutableAdheresNotNot {D K : (Nat → O) → Prop} {x : Nat → O}
    (hRef : Refutable D K) (hx : D x) (hAdh : Adheres D K x) : ¬¬ K x :=
  fun hOut => match hRef x hx hOut with
    | ⟨T, hBlocked⟩ => match hAdh T with
      | ⟨y, hy, hKy, hAg⟩ => hBlocked y hy hAg hKy

/-- **For a double-negation-stable refutable property, adhering entails holding.** -/
theorem refutableOfClosedStable {D K : (Nat → O) → Prop} {x : Nat → O}
    (hRef : Refutable D K) (hStable : ∀ y, D y → ¬¬ K y → K y)
    (hx : D x) (hAdh : Adheres D K x) : K x :=
  hStable x hx (refutableAdheresNotNot hRef hx hAdh)

/-- For a double-negation-stable refutable property, adhering is equivalent to holding on `D`. -/
theorem refutableAdheresIffOfStable {D K : (Nat → O) → Prop} {x : Nat → O}
    (hRef : Refutable D K) (hStable : ∀ y, D y → ¬¬ K y → K y)
    (hx : D x) : Adheres D K x ↔ K x :=
  ⟨refutableOfClosedStable hRef hStable hx, adheresOf hx⟩

/-- A stream adhering to `K` while lying outside `K` witnesses that `K` is not refutable on `D`. -/
theorem notRefutableOfAdheres {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (hAdh : Adheres D K x) (hOut : ¬ K x) : ¬ Refutable D K :=
  fun hRef => refutableAdheresNotNot hRef hx hAdh hOut

/-- A stream satisfying `K` while adhering to `¬ K` witnesses that `K` is not verifiable on `D`. -/
theorem notVerifiableOfAdheres {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (hAdhCompl : Adheres D (fun y => ¬ K y) x) (hIn : K x) : ¬ Verifiable D K :=
  fun hVer => interiorNotAdheresCompl (interiorLargest hVer (fun _ _ h => h) hx hIn) hAdhCompl

/-! ## 2. Hull–Remainder (Safety–Liveness) Decomposition -/

/-- The irrefutable remainder of `K` on `D`: where a stream adheres to `K`, `K` holds. -/
def Remainder (D K : (Nat → O) → Prop) (x : Nat → O) : Prop :=
  Adheres D K x → K x

/-- **Hull–remainder split.** On every admitted stream, `K` holds if and only if both its
finite-prefix closure (`Adheres`) and its `Remainder` hold. -/
theorem splitHullRemainder {D K : (Nat → O) → Prop} {x : Nat → O} (hx : D x) :
    K x ↔ Adheres D K x ∧ Remainder D K x :=
  ⟨fun hK => ⟨adheresOf hx hK, fun _ => hK⟩, fun ⟨hAdh, hRem⟩ => hRem hAdh⟩

/-- **The remainder is the largest part splitting `K` against a closed safety component.** -/
theorem remainderLargest {D K C L : (Nat → O) → Prop} {x : Nat → O}
    (hClosed : ∀ y, D y → Adheres D C y → C y)
    (hSplit : ∀ y, D y → (K y ↔ C y ∧ L y))
    (hx : D x) (hLx : L x) : Remainder D K x :=
  fun hAdh => (hSplit x hx).mpr
    ⟨hClosed x hx (adheresMono (fun y hy hKy => ((hSplit y hy).mp hKy).1) hAdh), hLx⟩

/-- On any stream adhering to `K`, the remainder agrees with `K`. -/
theorem remainderIffOfAdheres {D K : (Nat → O) → Prop} {x : Nat → O}
    (hAdh : Adheres D K x) : Remainder D K x ↔ K x :=
  ⟨fun hRem => hRem hAdh, fun hK _ => hK⟩

/-- **No finite prefix refutes the remainder.** -/
theorem remainderNotRefuted {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (T : Nat) : ¬ ∀ y, D y → AgreeTo T x y → ¬ Remainder D K y :=
  fun hNone =>
    have hNoK : ¬ ∃ y, D y ∧ K y ∧ AgreeTo T x y :=
      fun ⟨y, hy, hKy, hAg⟩ => hNone y hy hAg (fun _ => hKy)
    have hNotAdh : ¬ Adheres D K x := fun hAdh => hNoK (hAdh T)
    hNone x hx (agreeToRefl T x) (fun hAdh => absurd hAdh hNotAdh)

/-- The remainder is met through every realized finite prefix up to double negation. -/
theorem remainderMeetsNotNot {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (T : Nat) : ¬¬ ∃ y, D y ∧ Remainder D K y ∧ AgreeTo T x y :=
  fun hNone => remainderNotRefuted hx T fun y hy hAg hRem => hNone ⟨y, hy, hRem, hAg⟩

/-- The remainder is met through any realized prefix where existence of a `K`-extension is
decided. -/
theorem remainderMeetsOfDecided {D K : (Nat → O) → Prop} {x : Nat → O}
    (hx : D x) (T : Nat)
    (hDec : (∃ y, D y ∧ K y ∧ AgreeTo T x y) ∨ ¬ ∃ y, D y ∧ K y ∧ AgreeTo T x y) :
    ∃ y, D y ∧ Remainder D K y ∧ AgreeTo T x y :=
  match hDec with
  | .inl ⟨y, hy, hKy, hAg⟩ => ⟨y, hy, fun _ => hKy, hAg⟩
  | .inr hNoK => ⟨x, hx, fun hAdh => absurd (hAdh T) hNoK, agreeToRefl T x⟩

/-- What a finite prefix refutes in `K` is exactly what it refutes in the hull `Adheres D K`. -/
theorem refutesIffRefutesHull {D K : (Nat → O) → Prop} {x : Nat → O} {T : Nat} :
    (∀ y, D y → AgreeTo T x y → ¬ K y) ↔ (∀ y, D y → AgreeTo T x y → ¬ Adheres D K y) :=
  ⟨fun hNone y _ hAg => adheresClosed hNone y hAg,
   fun hNone y hy hAg hKy => hNone y hy hAg (adheresOf hy hKy)⟩

/-- Two properties with the same hull on `D` are refuted by the exact same finite prefixes. -/
theorem sameHullSameRefutations {D K K' : (Nat → O) → Prop}
    (hSame : ∀ y, D y → (Adheres D K y ↔ Adheres D K' y))
    {x : Nat → O} {T : Nat} :
    (∀ y, D y → AgreeTo T x y → ¬ K y) ↔ (∀ y, D y → AgreeTo T x y → ¬ K' y) :=
  refutesIffRefutesHull.trans
    (Iff.trans
      ⟨fun h y hy hAg hA => h y hy hAg ((hSame y hy).mpr hA),
       fun h y hy hAg hA => h y hy hAg ((hSame y hy).mp hA)⟩
      refutesIffRefutesHull.symm)

/-- The disjunctive remainder: `K` holds, or the stream does not adhere to `K` in `D`. -/
def OrNotAdheres (D K : (Nat → O) → Prop) (x : Nat → O) : Prop :=
  K x ∨ ¬ Adheres D K x

theorem splitOrNotAdheres {D K : (Nat → O) → Prop} {x : Nat → O} (hx : D x) :
    K x ↔ Adheres D K x ∧ OrNotAdheres D K x :=
  ⟨fun hK => ⟨adheresOf hx hK, Or.inl hK⟩,
   fun ⟨hAdh, hOr⟩ => match hOr with
     | .inl hK => hK
     | .inr hNot => absurd hAdh hNot⟩

/-! ## 3. Density, Anti-Insulation Demarcation & Honesty Witness -/

/-- `K` is dense in `D` when every admitted stream adheres to `K`: every realized finite prefix
extends to an admitted stream satisfying `K`. -/
def Dense (D K : (Nat → O) → Prop) : Prop :=
  ∀ x, D x → Adheres D K x

/-- A prefix-indexed practice returning a verdict class over streams at each horizon. -/
abbrev Practice (O : Type u) := Nat → (Nat → O) → (Nat → O) → Prop

/-- A practice is fixed by the finite prefix observed so far. -/
def ByPrefix (V : Practice O) : Prop :=
  ∀ T x x', AgreeTo T x x' → ∀ y, V T x y ↔ V T x' y

/-- A practice insulates `K` on `D` when every verdict stays inside `D ∧ K` and every realized
finite prefix has a witness inside that verdict. -/
def Insulates (D : (Nat → O) → Prop) (V : Practice O) (K : (Nat → O) → Prop) : Prop :=
  ∀ x, D x → ∀ T, (∀ y, V T x y → D y ∧ K y) ∧ ∃ y, V T x y ∧ AgreeTo T x y

/-- **Anti-insulation demarcation theorem.** A prefix-determined practice insulating verdicts
within `K` on `D` exists if and only if `K` is dense in `D`. -/
theorem insulatesIffDense (D K : (Nat → O) → Prop) :
    (∃ V : Practice O, ByPrefix V ∧ Insulates D V K) ↔ Dense D K :=
  ⟨fun ⟨_, _, hIns⟩ x hx T => match (hIns x hx T).2 with
     | ⟨y, hV, hAg⟩ => match (hIns x hx T).1 y hV with
       | ⟨hy, hK⟩ => ⟨y, hy, hK, hAg⟩,
   fun hDense =>
     ⟨fun _ _ y => D y ∧ K y,
      fun _ _ _ _ _ => Iff.rfl,
      fun x hx T => ⟨fun _ h => h,
        match hDense x hx T with
        | ⟨y, hy, hK, hAg⟩ => ⟨y, ⟨hy, hK⟩, hAg⟩⟩⟩⟩

/-- No finite prefix realized in `D` refutes `K`. -/
def NoPrefixRefutes (D K : (Nat → O) → Prop) : Prop :=
  ∀ x, D x → ∀ T, ¬ ∀ y, D y → AgreeTo T x y → ¬ K y

theorem denseNoPrefixRefutes {D K : (Nat → O) → Prop} (hDense : Dense D K) :
    NoPrefixRefutes D K :=
  fun x hx T hNone => match hDense x hx T with
    | ⟨y, hy, hK, hAg⟩ => hNone y hy hAg hK

/-- **A refutable property that is dense in `D` excludes no admitted stream (up to double
negation).** -/
theorem insulatedRefutableExcludesNothing {D K : (Nat → O) → Prop}
    (hRef : Refutable D K) (hDense : Dense D K) :
    ∀ x, D x → ¬¬ K x :=
  fun x hx hOut => match hRef x hx hOut with
    | ⟨T, hBlocked⟩ => denseNoPrefixRefutes hDense x hx T hBlocked

theorem insulatesRefutableExcludesNothing {D K : (Nat → O) → Prop} {V : Practice O}
    (hIns : Insulates D V K) (hRef : Refutable D K) :
    ∀ x, D x → ¬¬ K x :=
  insulatedRefutableExcludesNothing hRef fun x hx T =>
    match (hIns x hx T).2 with
    | ⟨y, hV, hAg⟩ => match (hIns x hx T).1 y hV with
      | ⟨hy, hK⟩ => ⟨y, hy, hK, hAg⟩

/-- Splice a stream after horizon `T` with a constant tail value `v`. -/
def splice (x : Nat → O) (T : Nat) (v : O) (n : Nat) : O :=
  if n ≤ T then x n else v

theorem spliceAgreeTo (x : Nat → O) (T : Nat) (v : O) : AgreeTo T x (splice x T v) :=
  fun _ ht => (if_pos ht).symm

theorem spliceAfter (x : Nat → O) (T : Nat) (v : O) {n : Nat} (h : T < n) :
    splice x T v n = v :=
  if_neg (Nat.not_le_of_gt h)

end Core

/-! ## 2b. Constructive Calibrations -/

/-- **Excluded middle calibration.** Universal density of the disjunctive remainder
`OrNotAdheres D K` across all stream types and classes is equivalent to excluded middle. -/
theorem orNotAdheresDenseIffEM :
    (∀ (O : Type) (D K : (Nat → O) → Prop), Dense D (OrNotAdheres D K)) ↔
      ∀ P : Prop, P ∨ ¬ P :=
  ⟨fun hLaw P =>
     match hLaw Unit (fun _ => True) (fun _ => P) (fun _ => ()) trivial 0 with
     | ⟨_, _, .inl hP, _⟩ => Or.inl hP
     | ⟨_, _, .inr hNotAdh, _⟩ =>
       Or.inr (fun hP => hNotAdh (adheresOf (D := fun _ => True) (K := fun _ => P) trivial hP)),
   fun hEM _ D K x hx T =>
     match hEM (∃ y, D y ∧ K y ∧ AgreeTo T x y) with
     | .inl ⟨y, hy, hKy, hAg⟩ => ⟨y, hy, Or.inl hKy, hAg⟩
     | .inr hNone => ⟨x, hx, Or.inr (fun hAdh => hNone (hAdh T)), agreeToRefl T x⟩⟩

/-- Minimal preorder for the ideal-level double-negation calibration. -/
structure ObsOrder (α : Type u) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- An ideal of finite observations: nonempty, downward-closed, and directed. -/
structure Ideal {α : Type u} (P : ObsOrder α) where
  mem : α → Prop
  nonempty : ∃ a, mem a
  down : ∀ {a b}, P.le a b → mem b → mem a
  directed : ∀ {a b}, mem a → mem b → ∃ c, mem c ∧ P.le a c ∧ P.le b c

/-- Principal ideal generated by a single observation `a`. -/
def principal {α : Type u} (P : ObsOrder α) (a : α) : Ideal P where
  mem b := P.le b a
  nonempty := ⟨a, P.refl a⟩
  down hab hba := P.trans hab hba
  directed ha hb := ⟨a, P.refl a, ha, hb⟩

/-- An ideal meets a set of observations `U`. -/
def Meets {α : Type u} {P : ObsOrder α} (U : α → Prop) (I : Ideal P) : Prop :=
  ∃ a, I.mem a ∧ U a

/-- A class of ideals is verifiable when each member holds an observation forcing membership. -/
def VerifiableOn {α : Type u} {P : ObsOrder α} (C : Ideal P → Prop) : Prop :=
  ∀ I, C I → ∃ a, I.mem a ∧ ∀ J, J.mem a → C J

/-- A class of ideals is refutable when each non-member holds an observation excluding membership. -/
def RefutableOn {α : Type u} {P : ObsOrder α} (C : Ideal P → Prop) : Prop :=
  ∀ I, ¬ C I → ∃ a, I.mem a ∧ ∀ J, J.mem a → ¬ C J

/-- The two-element observation chain `false ≤ true`. -/
def boolChain : ObsOrder Bool where
  le a b := a = false ∨ b = true
  refl a := by cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  trans hab hbc := by
    cases hab with
    | inl ha => exact Or.inl ha
    | inr hb =>
      cases hbc with
      | inl hbf => exact Bool.noConfusion (hb.symm.trans hbf)
      | inr hc => exact Or.inr hc

/-- The cut ideal holding `false` unconditionally and `true` exactly when `P` holds. -/
def chainCut (P : Prop) : Ideal boolChain where
  mem b := b = false ∨ P
  nonempty := ⟨false, Or.inl rfl⟩
  down {a b} hab hb := by
    cases hab with
    | inl ha => exact Or.inl ha
    | inr hbt =>
      cases hb with
      | inl hbf => exact Bool.noConfusion (hbt.symm.trans hbf)
      | inr hP => exact Or.inr hP
  directed {a b} ha hb := by
    cases a with
    | false =>
      cases b with
      | false => exact ⟨false, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
      | true => exact ⟨true, hb, Or.inl rfl, Or.inr rfl⟩
    | true =>
      exact ⟨true, ha, Or.inr rfl, Or.inr rfl⟩

/-- **Double-negation elimination calibration.** Asked universally across all observation preorders
and ideal classes, complement-refutability of verifiable classes is equivalent to double-negation
elimination. -/
theorem verifiableComplRefutableIffDNE :
    (∀ (α : Type) (P : ObsOrder α) (C : Ideal P → Prop),
      VerifiableOn C → RefutableOn (fun I => ¬ C I)) ↔
    ∀ P : Prop, ¬¬ P → P :=
  ⟨fun hLaw P hnn =>
     have hVer : VerifiableOn (Meets (P := boolChain) (fun b => b = true)) :=
       fun _ ⟨b, hb, hbt⟩ =>
         ⟨true, Eq.subst (motive := fun z => _) hbt hb, fun _ hJt => ⟨true, hJt, rfl⟩⟩
     have hNotOut : ¬ ¬ Meets (P := boolChain) (fun b => b = true) (chainCut P) :=
       fun hOut => hnn (fun hP => hOut ⟨true, Or.inr hP, rfl⟩)
     match hLaw Bool boolChain (Meets (fun b => b = true)) hVer (chainCut P) hNotOut with
     | ⟨true, hp, _⟩ =>
       match hp with
       | .inl htf => Bool.noConfusion htf
       | .inr hP => hP
     | ⟨false, _, hBlocked⟩ =>
       False.elim (hBlocked (principal boolChain false) (Or.inl rfl) fun ⟨b, hb, hbt⟩ => by
         cases hb with
         | inl hbf => exact Bool.noConfusion (hbt.symm.trans hbf)
         | inr hft => exact Bool.noConfusion hft),
   fun hDNE _ _ C hVer I hNotOut =>
     match hVer I (hDNE (C I) hNotOut) with
     | ⟨a, ha, hAll⟩ => ⟨a, ha, fun J hJa hNotC => hNotC (hAll J hJa)⟩⟩

private theorem boundedExistsOfNotNot (x : Nat → Bool) :
    ∀ T : Nat, ¬¬ (∃ n, n ≤ T ∧ x n = true) → ∃ n, n ≤ T ∧ x n = true
  | 0, hnn =>
    match h0 : x 0 with
    | true => ⟨0, Nat.le_refl 0, h0⟩
    | false => False.elim (hnn fun ⟨n, hn, hnt⟩ => by
        cases Nat.eq_zero_of_le_zero hn
        exact Bool.noConfusion (h0.symm.trans hnt))
  | T + 1, hnn =>
    match hLast : x (T + 1) with
    | true => ⟨T + 1, Nat.le_refl (T + 1), hLast⟩
    | false =>
      match boundedExistsOfNotNot x T (fun hNone => hnn fun ⟨n, hn, hnt⟩ =>
          match Nat.eq_or_lt_of_le hn with
          | .inl hEq => Bool.noConfusion ((hEq ▸ hLast).symm.trans hnt)
          | .inr hLt => hNone ⟨n, Nat.le_of_lt_succ hLt, hnt⟩) with
      | ⟨n, hn, hnt⟩ => ⟨n, Nat.le_trans hn (Nat.le_succ T), hnt⟩

/-- **Stream-level calibration (honest weakening).** On `Nat → Bool` streams, universal
complement-refutability of verifiable properties implies Markov's principle. -/
theorem streamVerifiableComplRefutableImpliesMarkov :
    (∀ (D K : (Nat → Bool) → Prop),
      Verifiable D K → Refutable D (fun x => ¬ K x)) →
    ∀ x : Nat → Bool, ¬¬ (∃ n, x n = true) → ∃ n, x n = true := by
  intro hLaw x hnn
  let D : (Nat → Bool) → Prop := fun _ => True
  let K : (Nat → Bool) → Prop := fun s => ∃ n, s n = true
  have hVer : Verifiable D K := fun s _ ⟨m, hm⟩ =>
    ⟨m, fun y _ hAg => ⟨m, (hAg m (Nat.le_refl m)).symm.trans hm⟩⟩
  match hLaw D K hVer x trivial hnn with
  | ⟨T, hBlocked⟩ =>
    have hSpliceNotNot : ¬¬ K (splice x T false) :=
      hBlocked (splice x T false) trivial (spliceAgreeTo x T false)
    have hBoundNotNot : ¬¬ ∃ n, n ≤ T ∧ x n = true :=
      fun hNone => hSpliceNotNot fun ⟨n, hn⟩ =>
        match Nat.lt_or_ge T n with
        | .inl hGt => Bool.noConfusion ((spliceAfter x T false hGt).symm.trans hn)
        | .inr hLe => hNone ⟨n, hLe, (if_pos hLe).symm.trans hn⟩
    exact match boundedExistsOfNotNot x T hBoundNotNot with
      | ⟨n, _, hnt⟩ => ⟨n, hnt⟩

/-! ## 3b. Anti-Popperian Honesty Witness: Recurrence on `Nat → Bool` -/

/-- A Boolean stream recurs when it takes value `true` at arbitrarily late times. -/
def Recurs (x : Nat → Bool) : Prop :=
  ∀ n, ∃ k, n ≤ k ∧ x k = true

theorem recurrenceDense : Dense (fun _ : Nat → Bool => True) Recurs :=
  fun x _ T =>
    ⟨splice x T true, trivial,
     fun n => ⟨n + T + 1,
       Nat.le_trans (Nat.le_add_right n T) (Nat.le_succ (n + T)),
       spliceAfter x T true (Nat.lt_succ_of_le (Nat.le_add_left T n))⟩,
     spliceAgreeTo x T true⟩

theorem recurrenceNotVerifiable : ¬ Verifiable (fun _ : Nat → Bool => True) Recurs :=
  notVerifiableOfAdheres (x := fun _ => true) trivial
    (fun T => ⟨splice (fun _ => true) T false, trivial,
      fun hRec => match hRec (T + 1) with
        | ⟨_, hk, hkt⟩ =>
          Bool.noConfusion ((spliceAfter (fun _ => true) T false
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self T) hk)).symm.trans hkt),
      spliceAgreeTo (fun _ => true) T false⟩)
    (fun n => ⟨n, Nat.le_refl n, rfl⟩)

theorem recurrenceNotRefutable : ¬ Refutable (fun _ : Nat → Bool => True) Recurs :=
  notRefutableOfAdheres (x := fun _ => false) trivial
    (recurrenceDense (fun _ => false) trivial)
    (fun hRec => match hRec 0 with
      | ⟨_, _, hft⟩ => Bool.noConfusion hft)

/-- **Recurrence is dense yet neither verifiable nor refutable:** density (and hence existence of
an insulating practice) alone does not equate to pseudoscience. -/
theorem recurrenceDenseNeitherVerifiableNorRefutable :
    Dense (fun _ : Nat → Bool => True) Recurs ∧
    ¬ Verifiable (fun _ : Nat → Bool => True) Recurs ∧
    ¬ Refutable (fun _ : Nat → Bool => True) Recurs :=
  ⟨recurrenceDense, recurrenceNotVerifiable, recurrenceNotRefutable⟩

/-! ## 4. Bridge to `FiniteLog`, Conflict Witnesses & Co-Shift Calibration -/

section Bridge

variable {O : Type}

/-- A finite prefix `p` at horizon `T` is a conflict witness against `K` in `D` when it is
realized by an admitted stream yet admits no `K`-satisfying admitted extension. -/
def ConflictWitness (D K : (Nat → O) → Prop) (T : Nat) (p : List O) : Prop :=
  (∃ x, D x ∧ streamPrefix T x = p) ∧ ¬ ∃ y, D y ∧ K y ∧ streamPrefix T y = p

/-- **A genuine conflict witness refutes density.** -/
theorem conflictWitnessRefutesDensity {D K : (Nat → O) → Prop} {T : Nat} {p : List O}
    (hConf : ConflictWitness D K T p) : ¬ Dense D K :=
  fun hDense => match hConf with
    | ⟨⟨x, hx, hpx⟩, hNoExt⟩ => match hDense x hx T with
      | ⟨y, hy, hKy, hAg⟩ =>
        hNoExt ⟨y, hy, hKy, (streamPrefixEqOfAgree (agreeToSymm hAg)).trans hpx⟩

/-- **A genuine conflict witness breaks every prefix-based insulating practice.** -/
theorem conflictWitnessRefutesInsulates {D K : (Nat → O) → Prop} {T : Nat} {p : List O}
    (hConf : ConflictWitness D K T p) :
    ¬ ∃ V : Practice O, ByPrefix V ∧ Insulates D V K :=
  fun hIns => conflictWitnessRefutesDensity hConf ((insulatesIffDense D K).mp hIns)

/-- If `K` is dense in `D` and some admitted stream fails `K`, then `D` splits `K` at every
horizon `T`. -/
theorem denseImpliesPrefixSplitOfBad {D K : (Nat → O) → Prop}
    (hDense : Dense D K) (hBad : ∃ b, D b ∧ ¬ K b) (T : Nat) :
    PrefixSplit streamPrefix D K T :=
  match hBad with
  | ⟨b, hb, hnb⟩ => match hDense b hb T with
    | ⟨g, hg, hKg, hAg⟩ =>
      ⟨g, b, hg, hb, streamPrefixEqOfAgree (agreeToSymm hAg), hKg, hnb⟩

/-- **Dense revision silences every sound finite-log alarm.** When a revision policy renders `K`
dense on `D`, every `SoundAlarm` on `(D, K)` returns `false` on every admitted trajectory, and
wherever `¬ K` still occurs in `D`, `splitPassesBad` yields an admitted failing trajectory passed
silently by the alarm. -/
theorem denseRevisionSilencesSoundAlarm {D K : (Nat → O) → Prop}
    (hDense : Dense D K) (T : Nat)
    (alarm : List O → Bool) (hSound : SoundAlarm streamPrefix D K T alarm) :
    (∀ x, D x → alarm (streamPrefix T x) = false) ∧
    (∀ b, D b → ¬ K b →
      ∃ b', D b' ∧ ¬ K b' ∧ alarm (streamPrefix T b') = false) :=
  ⟨fun x hx => match hDense x hx T with
     | ⟨_, hg, hKg, hAg⟩ =>
       soundAlarmPassesMate hg hKg (streamPrefixEqOfAgree (agreeToSymm hAg)) alarm hSound,
   fun b hb hnb =>
     splitPassesBad (denseImpliesPrefixSplitOfBad hDense ⟨b, hb, hnb⟩ T) alarm hSound⟩

end Bridge

section CoShift

variable {TVal SVal RVal : Type}

/-- **Co-shift calibration blindness ("correction is not calibration").** When two admitted world
trajectories `w₁` (safe) and `w₂` (unsafe) produce identical internal sensor readings at every time
`t`, at every horizon `T`: (1) the internal sensor projection admits a `PrefixSplit`; (2) every
sound Boolean alarm reading only the internal sensor prefix stays silent on some unsafe admitted
trajectory (in particular on `w₂` itself); and (3) no exact prefix certificate exists on the
internal sensor stream. -/
theorem coShiftCalibrationBlindness
    (D Safe : (Nat → TVal × SVal) → Prop)
    {w₁ w₂ : Nat → TVal × SVal}
    (hw₁ : D w₁) (hw₂ : D w₂)
    (hSafe₁ : Safe w₁) (hUnsafe₂ : ¬ Safe w₂)
    (hCoShift : ∀ t, (w₁ t).2 = (w₂ t).2)
    (T : Nat) :
    let obsPrefix : Nat → (Nat → TVal × SVal) → List SVal :=
      fun t w => streamPrefix t (fun i => (w i).2)
    PrefixSplit obsPrefix D Safe T ∧
    (∀ alarm : List SVal → Bool,
      SoundAlarm obsPrefix D Safe T alarm →
      alarm (obsPrefix T w₂) = false ∧
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (obsPrefix T b) = false) ∧
    ¬ ExactPrefixCert obsPrefix D Safe T :=
  let obsPrefix : Nat → (Nat → TVal × SVal) → List SVal :=
    fun t w => streamPrefix t (fun i => (w i).2)
  have hEq : obsPrefix T w₁ = obsPrefix T w₂ :=
    streamPrefixEqOfAgree (fun t _ => hCoShift t)
  have hSplit : PrefixSplit obsPrefix D Safe T :=
    ⟨w₁, w₂, hw₁, hw₂, hEq, hSafe₁, hUnsafe₂⟩
  ⟨hSplit,
   fun alarm hSound =>
     ⟨soundAlarmPassesMate hw₁ hSafe₁ hEq alarm hSound,
      splitPassesBad hSplit alarm hSound⟩,
   splitRefutesExactCert hSplit⟩

/-- Concrete inhabited witness of co-shift calibration blindness: target drifts to `true` while the
internal residual sensor stays identically `false` on both trajectories. -/
theorem coShiftConcreteWitness (T : Nat) :
    let D : (Nat → Bool × Bool) → Prop := fun _ => True
    let Safe : (Nat → Bool × Bool) → Prop := fun w => ∀ t, (w t).1 = false
    let obsPrefix : Nat → (Nat → Bool × Bool) → List Bool :=
      fun t w => streamPrefix t (fun i => (w i).2)
    (∀ alarm : List Bool → Bool,
      SoundAlarm obsPrefix D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (obsPrefix T b) = false) ∧
    ¬ ExactPrefixCert obsPrefix D Safe T :=
  let D : (Nat → Bool × Bool) → Prop := fun _ => True
  let Safe : (Nat → Bool × Bool) → Prop := fun w => ∀ t, (w t).1 = false
  have h := coShiftCalibrationBlindness D Safe
    (w₁ := fun _ => (false, false))
    (w₂ := fun _ => (true, false))
    trivial trivial (fun _ => rfl)
    (fun hS => Bool.noConfusion (hS 0))
    (fun _ => rfl) T
  ⟨fun alarm hSound => (h.2.1 alarm hSound).2, h.2.2⟩

/-- Adding an independent reference channel `ref` that disagrees on `w₁` and `w₂` at some time
`t₀ ≤ T` breaks prefix equality on the combined `(obs, ref)` stream. -/
theorem externalRefBreaksCoShift
    (ref : (Nat → TVal × SVal) → Nat → RVal)
    {w₁ w₂ : Nat → TVal × SVal} {T t₀ : Nat}
    (ht₀ : t₀ ≤ T) (hSep : ref w₁ t₀ ≠ ref w₂ t₀) :
    streamPrefix T (fun i => ((w₁ i).2, ref w₁ i)) ≠
    streamPrefix T (fun i => ((w₂ i).2, ref w₂ i)) :=
  fun hEq =>
    hSep (congrArg Prod.snd (agreeOfStreamPrefix hEq t₀ ht₀))

end CoShift

end Dao.Core.Structure.FalsifiabilityBoundary
