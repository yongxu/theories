import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability

/-!
# Dynamic Causal Sets, Horizon Prefix Walls, and State-Geometry Backreaction (`CFP9DiscreteGaugeGravity.DynamicCausalSets`)

AI-written (CFP9a Wave 1, Layer `L1`, 6 December 2026). Pure `0`-axiom `[]`, `Init`-only module
extending `Becoming.Kernel.Modal`, `Becoming.FinitePrefixFirewall`, and `Becoming.Viability`
without `Mathlib`, `Std`, `Lean`, `UniversalKernel`, `QuantumOperatorLayer`, `propext`,
`Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes four interconnected dynamical invariants and obstructions for discrete causal sets:
1. **Rideout–Sorkin sequential growth (`CausalPoset`, `SeqGrowthStep`, `past_cone_invariant_under_future_growth`):**
   Models finite labeled causal sets `(size, rel)` and past-closed birth steps `SeqGrowthStep`
   that adjoin a maximal newborn element while leaving all causal relations among earlier
   elements unchanged; proves that both single birth steps and arbitrary finite sequential growth
   paths (`Becoming.Reach seqGrowthProcess`) leave every existing element's past cone invariant.
2. **Discrete Alexandrov intervals & Benincasa–Dowker curvature (`alexandrovInterval`, `discreteCurvature`, `alexandrov_curvature_order_invariant`):**
   Defines decidable Alexandrov intervals `A(x, y) = {z | x ≺ z ∧ z ≺ y}`, interval counts
   `intervalCount C k` (`N_k`), and the 2D Benincasa–Dowker discrete causal-set action
   `discreteCurvature C = (size + 4 N_1) - (2 N_0 + 2 N_2)` via `Int.subNatNat`; proves
   constructively (by bijection induction `sumUpTo_bij`, zero `Finset`/`Quot`) that interval
   membership, interval cardinalities, and `discreteCurvature` are invariant under every
   order-preserving causal isomorphism `CausalIso`.
3. **Causal horizon & finite-prefix non-certification (`CausalHorizon`, `beyond_horizon_invisible_to_local_observer`, `causal_growth_prefix_never_certifies_eternal`):**
   Characterizes an observer's causal horizon `CausalHorizon` (`J⁻(obs)`), proves via
   `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and `Becoming.Kernel.Modal.Closed`
   that no horizon-closed local observer certificate can be both sound and complete for global
   spacetime viability, and constructs matching sequential-growth runs (`antichainTrajectory` vs.
   `spikeTrajectory`) proving via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`
   and `Modal.Closed` that no finite growth prefix certifies eternal non-negative curvature.
4. **Bidirectional state↔geometry backreaction & blind fixed-background countermodel (`CoupledMatterGeom`, `coupledBackreactionStep`, `coupled_backreaction_preserves_viability`, `blind_fixed_background_breaks_under_backreaction`):**
   Couples causal growth, matter reserve, and geometric headroom bidirectionally (`matter → geomMargin`
   stress drain and `geomMargin → matter` geometric drag); proves that backreaction-guarded
   dynamics preserves viability (`Modal.Closed` and `Becoming.Viability.Kernel` invariance) while
   a controller freezing background geometry passes its frozen-background step yet breaches both
   geometric and matter viability floors under true bidirectional backreaction.

Limitations and failure walls (Rule 2): theorems hold strictly inside discrete `Init`-only
causal-poset and coupled-margin models; they do not establish continuum manifold emergence,
empirical correspondence to physical quantum gravity (`验`), eternal safety from finite passing
growth logs (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), or normative choice from dynamics (`独 ⊭`).
-/

namespace CFP9DiscreteGaugeGravity

open Becoming
open Generative
open Becoming.Kernel.Modal

/-! ## 1. Rideout–Sorkin Sequential Growth and Past-Cone Invariance -/

/-- Finite labeled causal set (causal poset) on elements `{0, ..., size - 1}` with decidable
strict precedence `rel x y = true`. -/
structure CausalPoset where
  size : Nat
  rel : Nat → Nat → Bool
  bounded : ∀ x y, rel x y = true → x < size ∧ y < size
  irrefl : ∀ x, x < size → rel x x = false
  trans : ∀ x y z, x < size → y < size → z < size →
    rel x y = true → rel y z = true → rel x z = true

/-- Strict causal precedence relation `x ≺ y` on `C`. -/
def CausalPoset.prec (C : CausalPoset) (x y : Nat) : Prop :=
  C.rel x y = true

/-- Strict past cone of `x` in `C`: `{y | y ≺ x}`. -/
def pastCone (C : CausalPoset) (x y : Nat) : Prop :=
  C.prec y x

/-- Inclusive causal past `J⁻(x)` of `x` in `C`: `{y < C.size | y = x ∨ y ≺ x}`. -/
def causalPast (C : CausalPoset) (x y : Nat) : Prop :=
  (y < C.size ∧ y = x) ∨ C.prec y x

/-- **Rideout–Sorkin Sequential Growth Birth Step (`SeqGrowthStep`):**
Transition from `C` (size `n`) to `C'` (size `n + 1`) by birthing a single maximal element at
index `C.size` whose past inside `{0, ..., C.size - 1}` is downward-closed and which leaves all
causal relations among earlier elements `{0, ..., C.size - 1}` unchanged. -/
structure SeqGrowthStep (C C' : CausalPoset) : Prop where
  size_eq : C'.size = C.size + 1
  old_equiv : ∀ x y, x < C.size → y < C.size → C'.rel x y = C.rel x y
  no_future_to_old : ∀ x, x < C.size → C'.rel C.size x = false
  past_closed : ∀ x y, x < C.size → y < C.size →
    C.prec x y → C'.prec y C.size → C'.prec x C.size

/-- Unlabeled single-step process of Rideout–Sorkin sequential growth transitions. -/
def seqGrowthProcess : Process CausalPoset Unit :=
  ⟨fun C _ C' => SeqGrowthStep C C'⟩

/-- Precedence relation after birthing element `C.size` with past mask `pastRel`. -/
def birthRel (C : CausalPoset) (pastRel : Nat → Bool) (x y : Nat) : Bool :=
  match Nat.blt x C.size, Nat.blt y C.size with
  | true, true => C.rel x y
  | true, false =>
    match Nat.beq y C.size with
    | true => pastRel x
    | false => false
  | false, _ => false

/-- Constructive Rideout–Sorkin birth poset extending `C` by a maximal element `C.size` with
downward-closed past `pastRel`. -/
def birthPoset (C : CausalPoset) (pastRel : Nat → Bool)
    (hPastClosed : ∀ x y, x < C.size → y < C.size →
      C.prec x y → pastRel y = true → pastRel x = true) : CausalPoset where
  size := C.size + 1
  rel := birthRel C pastRel
  bounded := by
    intro x y hRel
    cases hx : Nat.blt x C.size with
    | false =>
      change (match Nat.blt x C.size, Nat.blt y C.size with
        | true, true => C.rel x y
        | true, false => match Nat.beq y C.size with | true => pastRel x | false => false
        | false, _ => false) = true at hRel
      rw [hx] at hRel
      exact Bool.noConfusion hRel
    | true =>
      have hxLt : x < C.size := CoreHelpers.natBlt_true_iff.mp hx
      cases hy : Nat.blt y C.size with
      | true =>
        have hyLt : y < C.size := CoreHelpers.natBlt_true_iff.mp hy
        exact ⟨Nat.lt_succ_of_lt hxLt, Nat.lt_succ_of_lt hyLt⟩
      | false =>
        change (match Nat.blt x C.size, Nat.blt y C.size with
          | true, true => C.rel x y
          | true, false => match Nat.beq y C.size with | true => pastRel x | false => false
          | false, _ => false) = true at hRel
        rw [hx, hy] at hRel
        cases hyEq : Nat.beq y C.size with
        | false =>
          rw [hyEq] at hRel
          exact Bool.noConfusion hRel
        | true =>
          have hyVal : y = C.size := CoreHelpers.natBeq_true_iff.mp hyEq
          exact ⟨Nat.lt_succ_of_lt hxLt, hyVal ▸ Nat.lt_succ_self C.size⟩
  irrefl := by
    intro x hx
    cases hxOld : Nat.blt x C.size with
    | true =>
      have hxLt : x < C.size := CoreHelpers.natBlt_true_iff.mp hxOld
      change (match Nat.blt x C.size, Nat.blt x C.size with
        | true, true => C.rel x x
        | true, false => match Nat.beq x C.size with | true => pastRel x | false => false
        | false, _ => false) = false
      rw [hxOld]
      exact C.irrefl x hxLt
    | false =>
      change (match Nat.blt x C.size, Nat.blt x C.size with
        | true, true => C.rel x x
        | true, false => match Nat.beq x C.size with | true => pastRel x | false => false
        | false, _ => false) = false
      rw [hxOld]
  trans := by
    intro x y z hx hy hz hxy hyz
    cases hxOld : Nat.blt x C.size with
    | false =>
      change (match Nat.blt x C.size, Nat.blt y C.size with
        | true, true => C.rel x y
        | true, false => match Nat.beq y C.size with | true => pastRel x | false => false
        | false, _ => false) = true at hxy
      rw [hxOld] at hxy
      exact Bool.noConfusion hxy
    | true =>
      have hxLt : x < C.size := CoreHelpers.natBlt_true_iff.mp hxOld
      cases hyOld : Nat.blt y C.size with
      | false =>
        change (match Nat.blt y C.size, Nat.blt z C.size with
          | true, true => C.rel y z
          | true, false => match Nat.beq z C.size with | true => pastRel y | false => false
          | false, _ => false) = true at hyz
        rw [hyOld] at hyz
        exact Bool.noConfusion hyz
      | true =>
        have hyLt : y < C.size := CoreHelpers.natBlt_true_iff.mp hyOld
        have hxyOld : C.rel x y = true := by
          change (match Nat.blt x C.size, Nat.blt y C.size with
            | true, true => C.rel x y
            | true, false => match Nat.beq y C.size with | true => pastRel x | false => false
            | false, _ => false) = true at hxy
          rw [hxOld, hyOld] at hxy
          exact hxy
        cases hzOld : Nat.blt z C.size with
        | true =>
          have hzLt : z < C.size := CoreHelpers.natBlt_true_iff.mp hzOld
          have hyzOld : C.rel y z = true := by
            change (match Nat.blt y C.size, Nat.blt z C.size with
              | true, true => C.rel y z
              | true, false => match Nat.beq z C.size with | true => pastRel y | false => false
              | false, _ => false) = true at hyz
            rw [hyOld, hzOld] at hyz
            exact hyz
          change (match Nat.blt x C.size, Nat.blt z C.size with
            | true, true => C.rel x z
            | true, false => match Nat.beq z C.size with | true => pastRel x | false => false
            | false, _ => false) = true
          rw [hxOld, hzOld]
          exact C.trans x y z hxLt hyLt hzLt hxyOld hyzOld
        | false =>
          have hyzNew : (match Nat.beq z C.size with | true => pastRel y | false => false) = true := by
            change (match Nat.blt y C.size, Nat.blt z C.size with
              | true, true => C.rel y z
              | true, false => match Nat.beq z C.size with | true => pastRel y | false => false
              | false, _ => false) = true at hyz
            rw [hyOld, hzOld] at hyz
            exact hyz
          cases hzEq : Nat.beq z C.size with
          | false =>
            rw [hzEq] at hyzNew
            exact Bool.noConfusion hyzNew
          | true =>
            rw [hzEq] at hyzNew
            change (match Nat.blt x C.size, Nat.blt z C.size with
              | true, true => C.rel x z
              | true, false => match Nat.beq z C.size with | true => pastRel x | false => false
              | false, _ => false) = true
            rw [hxOld, hzOld, hzEq]
            exact hPastClosed x y hxLt hyLt hxyOld hyzNew

/-- Every `birthPoset` transition satisfies `SeqGrowthStep`. -/
theorem birthPoset_step (C : CausalPoset) (pastRel : Nat → Bool)
    (hPastClosed : ∀ x y, x < C.size → y < C.size →
      C.prec x y → pastRel y = true → pastRel x = true) :
    SeqGrowthStep C (birthPoset C pastRel hPastClosed) where
  size_eq := rfl
  old_equiv := fun x y hx hy => by
    have hxB : Nat.blt x C.size = true := CoreHelpers.natBlt_true_iff.mpr hx
    have hyB : Nat.blt y C.size = true := CoreHelpers.natBlt_true_iff.mpr hy
    change (match Nat.blt x C.size, Nat.blt y C.size with
      | true, true => C.rel x y
      | true, false => match Nat.beq y C.size with | true => pastRel x | false => false
      | false, _ => false) = C.rel x y
    rw [hxB, hyB]
  no_future_to_old := fun x hx => by
    have hGe : Nat.blt C.size C.size = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl C.size)
    change (match Nat.blt C.size C.size, Nat.blt x C.size with
      | true, true => C.rel C.size x
      | true, false => match Nat.beq x C.size with | true => pastRel C.size | false => false
      | false, _ => false) = false
    rw [hGe]
  past_closed := fun x y hx hy hxy hyNew => by
    have hxB : Nat.blt x C.size = true := CoreHelpers.natBlt_true_iff.mpr hx
    have hyB : Nat.blt y C.size = true := CoreHelpers.natBlt_true_iff.mpr hy
    have hNewB : Nat.blt C.size C.size = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl C.size)
    have hEqS : Nat.beq C.size C.size = true := CoreHelpers.natBeq_true_iff.mpr rfl
    have hPastY : pastRel y = true := by
      change (match Nat.blt y C.size, Nat.blt C.size C.size with
        | true, true => C.rel y C.size
        | true, false => match Nat.beq C.size C.size with | true => pastRel y | false => false
        | false, _ => false) = true at hyNew
      rw [hyB, hNewB, hEqS] at hyNew
      exact hyNew
    change (match Nat.blt x C.size, Nat.blt C.size C.size with
      | true, true => C.rel x C.size
      | true, false => match Nat.beq C.size C.size with | true => pastRel x | false => false
      | false, _ => false) = true
    rw [hxB, hNewB, hEqS]
    exact hPastClosed x y hx hy hxy hPastY

/-- A single Rideout–Sorkin birth step preserves the past cone of every existing element `x < C.size`. -/
theorem past_cone_invariant_under_future_growth_step {C C' : CausalPoset}
    (hStep : SeqGrowthStep C C') {x : Nat} (hx : x < C.size) :
    ∀ y, pastCone C' x y ↔ pastCone C x y := by
  intro y
  constructor
  · intro hyx
    match Nat.lt_or_ge y C.size with
    | .inl hyLt =>
      have hEq := hStep.old_equiv y x hyLt hx
      exact hEq.symm.trans hyx
    | .inr hyGe =>
      have hyLt' : y < C.size + 1 := hStep.size_eq ▸ (C'.bounded y x hyx).1
      have hyEq : y = C.size := Nat.le_antisymm (Nat.le_of_lt_succ hyLt') hyGe
      have hBad : C'.rel C.size x = true := hyEq ▸ hyx
      exact Bool.noConfusion (hBad.symm.trans (hStep.no_future_to_old x hx))
  · intro hyx
    have hyLt : y < C.size := (C.bounded y x hyx).1
    exact (hStep.old_equiv y x hyLt hx).trans hyx

theorem past_cone_invariant_trace {C C' : CausalPoset} {as : List Unit} :
    Trace seqGrowthProcess C as C' → ∀ {x : Nat}, x < C.size →
      x < C'.size ∧ ∀ y, pastCone C' x y ↔ pastCone C x y
  | .nil _, _, hx => ⟨hx, fun _ => Iff.rfl⟩
  | .cons hStep hRest, x, hx =>
    have hMidLt : x < _ := Eq.subst (motive := fun n => x < n) hStep.size_eq.symm (Nat.lt_succ_of_lt hx)
    have hMidCone := past_cone_invariant_under_future_growth_step hStep hx
    have hEnd := past_cone_invariant_trace hRest hMidLt
    ⟨hEnd.1, fun y => (hEnd.2 y).trans (hMidCone y)⟩

/-- **Past-Cone Invariance Under Arbitrary Finite Sequential Growth (`past_cone_invariant_under_future_growth`):**
Along any finite Rideout–Sorkin sequential growth path `Becoming.Reach seqGrowthProcess C C'`, every
existing event `x < C.size` persists in `C'` and has the exact same strict past cone in `C'` as in `C`. -/
theorem past_cone_invariant_under_future_growth {C C' : CausalPoset}
    (hReach : Reach seqGrowthProcess C C') {x : Nat} (hx : x < C.size) :
    x < C'.size ∧ ∀ y, pastCone C' x y ↔ pastCone C x y :=
  match hReach with
  | ⟨_, hTrace⟩ => past_cone_invariant_trace hTrace hx

/-- Inclusive causal past `J⁻(x)` is likewise invariant under every finite sequential growth path. -/
theorem causal_past_invariant_under_future_growth {C C' : CausalPoset}
    (hReach : Reach seqGrowthProcess C C') {x : Nat} (hx : x < C.size) :
    ∀ y, causalPast C' x y ↔ causalPast C x y := by
  intro y
  have hInv := past_cone_invariant_under_future_growth hReach hx
  constructor
  · intro h
    match h with
    | .inl ⟨_, hyx⟩ => exact .inl ⟨hyx ▸ hx, hyx⟩
    | .inr hPrec => exact .inr ((hInv.2 y).mp hPrec)
  · intro h
    match h with
    | .inl ⟨_, hyx⟩ => exact .inl ⟨hyx ▸ hInv.1, hyx⟩
    | .inr hPrec => exact .inr ((hInv.2 y).mpr hPrec)

/-! ## 2. Discrete Alexandrov Intervals and Benincasa–Dowker Curvature Invariants -/

/-- Discrete Alexandrov interval (causal diamond) `A(x, y) = {z | x ≺ z ∧ z ≺ y}` in `C`. -/
def alexandrovInterval (C : CausalPoset) (x y z : Nat) : Prop :=
  C.prec x z ∧ C.prec z y

/-- Boolean indicator for membership in the discrete Alexandrov interval `A(x, y)`. -/
def alexandrovIntervalBool (C : CausalPoset) (x y z : Nat) : Bool :=
  C.rel x z && C.rel z y

/-- Equivalence between `alexandrovIntervalBool` and `alexandrovInterval`. -/
theorem alexandrovIntervalBool_true_iff (C : CausalPoset) (x y z : Nat) :
    alexandrovIntervalBool C x y z = true ↔ alexandrovInterval C x y z := by
  constructor
  · intro h
    cases hx : C.rel x z with
    | false =>
      change (C.rel x z && C.rel z y) = true at h
      rw [hx] at h
      exact Bool.noConfusion h
    | true =>
      cases hy : C.rel z y with
      | false =>
        change (C.rel x z && C.rel z y) = true at h
        rw [hx, hy] at h
        exact Bool.noConfusion h
      | true =>
        exact ⟨hx, hy⟩
  · intro ⟨hx, hy⟩
    change (C.rel x z && C.rel z y) = true
    rw [hx, hy]
    rfl

/-- Constructive `Nat` sum of `f i` over `i < n` filtered by Boolean mask `p i`. -/
def sumUpTo (p : Nat → Bool) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo p f n + match p n with | true => f n | false => 0

/-- Congruence for `sumUpTo` below `n`. -/
theorem sumUpTo_congr (p p' : Nat → Bool) (f f' : Nat → Nat) :
    ∀ n : Nat, (∀ i, i < n → p i = p' i ∧ (p i = true → f i = f' i)) →
      sumUpTo p f n = sumUpTo p' f' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumUpTo_congr p p' f f' n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn := h n (Nat.lt_succ_self n)
    have hTerm : (match p n with | true => f n | false => 0) =
                 (match p' n with | true => f' n | false => 0) := by
      cases hp : p n with
      | true =>
        have hp' : p' n = true := hn.1.symm.trans hp
        rw [hp', hn.2 hp]
      | false =>
        have hp' : p' n = false := hn.1.symm.trans hp
        rw [hp']
    change sumUpTo p f n + (match p n with | true => f n | false => 0) =
           sumUpTo p' f' n + (match p' n with | true => f' n | false => 0)
    rw [ih, hTerm]

/-- A mask identically `false` below `n` yields sum `0`. -/
theorem sumUpTo_zero_of_false (p : Nat → Bool) (f : Nat → Nat) :
    ∀ n : Nat, (∀ i, i < n → p i = false) → sumUpTo p f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumUpTo_zero_of_false p f n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn : p n = false := h n (Nat.lt_succ_self n)
    change sumUpTo p f n + (match p n with | true => f n | false => 0) = 0
    rw [ih, hn]
    rfl

/-- Removing a single active index `y₀ < n` decreases `sumUpTo` by `f y₀`. -/
theorem sumUpTo_toggle (p : Nat → Bool) (f : Nat → Nat) (y₀ : Nat) :
    ∀ n : Nat, y₀ < n → p y₀ = true →
      sumUpTo p f n =
        sumUpTo (fun y => match Nat.beq y y₀ with | true => false | false => p y) f n + f y₀
  | 0, hy, _ => absurd hy (Nat.not_lt_zero y₀)
  | m + 1, hy, hp => by
    let p' : Nat → Bool := fun y => match Nat.beq y y₀ with | true => false | false => p y
    cases hEq : Nat.beq m y₀ with
    | true =>
      have hm : m = y₀ := CoreHelpers.natBeq_true_iff.mp hEq
      have hPrefix : sumUpTo p f m = sumUpTo p' f m := by
        apply sumUpTo_congr
        intro i hi
        have hiNe : i ≠ y₀ := fun heq =>
          Nat.lt_irrefl y₀ (Eq.subst (motive := fun z => z < y₀) heq
            (Eq.subst (motive := fun z => i < z) hm hi))
        have hBeqFalse : Nat.beq i y₀ = false :=
          match hb : Nat.beq i y₀ with
          | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hiNe
          | false => rfl
        refine ⟨?_, fun _ => rfl⟩
        change p i = match Nat.beq i y₀ with | true => false | false => p i
        rw [hBeqFalse]
      have hpm : p m = true := hm ▸ hp
      have hp'm : p' m = false := by
        change (match Nat.beq m y₀ with | true => false | false => p m) = false
        rw [hEq]
      change sumUpTo p f m + (match p m with | true => f m | false => 0) =
             sumUpTo p' f m + (match p' m with | true => f m | false => 0) + f y₀
      rw [hPrefix, hpm, hp'm, hm, Nat.add_zero]
    | false =>
      have hNe : m ≠ y₀ := fun h =>
        Bool.noConfusion ((CoreHelpers.natBeq_true_iff.mpr h).symm.trans hEq)
      have hyLt : y₀ < m :=
        match Nat.lt_or_ge y₀ m with
        | .inl hlt => hlt
        | .inr hge => absurd (Nat.le_antisymm hge (Nat.le_of_lt_succ hy)) hNe
      have ih := sumUpTo_toggle p f y₀ m hyLt hp
      have hp'm : p' m = p m := by
        change (match Nat.beq m y₀ with | true => false | false => p m) = p m
        rw [hEq]
      change sumUpTo p f m + (match p m with | true => f m | false => 0) =
             sumUpTo p' f m + (match p' m with | true => f m | false => 0) + f y₀
      rw [ih, hp'm, Nat.add_right_comm]

/-- **Constructive Bijection Invariance of `sumUpTo` (`sumUpTo_bij`, `0` axioms):**
Any explicit bijection `(fwd, bwd)` between active indices `{x < n₁ | p₁ x = true}` and
`{y < n₂ | p₂ y = true}` preserving `f₁ x = f₂ (fwd x)` preserves `sumUpTo` without `Finset` or
`Quot`. -/
theorem sumUpTo_bij :
    ∀ (n₁ n₂ : Nat) (p₁ p₂ : Nat → Bool) (f₁ f₂ : Nat → Nat) (fwd bwd : Nat → Nat),
      (∀ x, x < n₁ → p₁ x = true →
        fwd x < n₂ ∧ p₂ (fwd x) = true ∧ bwd (fwd x) = x ∧ f₁ x = f₂ (fwd x)) →
      (∀ y, y < n₂ → p₂ y = true →
        bwd y < n₁ ∧ p₁ (bwd y) = true ∧ fwd (bwd y) = y) →
      sumUpTo p₁ f₁ n₁ = sumUpTo p₂ f₂ n₂
  | 0, n₂, p₁, p₂, f₁, f₂, _, bwd, _, hBwd => by
    have hFalse : ∀ y, y < n₂ → p₂ y = false := fun y hy =>
      match hp2 : p₂ y with
      | false => rfl
      | true => absurd (hBwd y hy hp2).1 (Nat.not_lt_zero (bwd y))
    exact (sumUpTo_zero_of_false p₂ f₂ n₂ hFalse).symm
  | k + 1, n₂, p₁, p₂, f₁, f₂, fwd, bwd, hFwd, hBwd => by
    cases hk : p₁ k with
    | false =>
      have ih := sumUpTo_bij k n₂ p₁ p₂ f₁ f₂ fwd bwd
        (fun x hx => hFwd x (Nat.lt_succ_of_lt hx))
        (fun y hy hp2 =>
          let h := hBwd y hy hp2
          have hNe : bwd y ≠ k := fun heq =>
            Bool.noConfusion ((heq ▸ h.2.1).symm.trans hk)
          have hLt : bwd y < k :=
            match Nat.lt_or_ge (bwd y) k with
            | .inl hlt => hlt
            | .inr hge => absurd (Nat.le_antisymm hge (Nat.le_of_lt_succ h.1)) hNe.symm
          ⟨hLt, h.2.1, h.2.2⟩)
      change sumUpTo p₁ f₁ k + (match p₁ k with | true => f₁ k | false => 0) = sumUpTo p₂ f₂ n₂
      rw [hk, Nat.add_zero, ih]
    | true =>
      have hkFwd := hFwd k (Nat.lt_succ_self k) hk
      let y₀ := fwd k
      let p₂' : Nat → Bool := fun y => match Nat.beq y y₀ with | true => false | false => p₂ y
      have hTog := sumUpTo_toggle p₂ f₂ y₀ n₂ hkFwd.1 hkFwd.2.1
      have ih := sumUpTo_bij k n₂ p₁ p₂' f₁ f₂ fwd bwd
        (fun x hx hpx =>
          let h := hFwd x (Nat.lt_succ_of_lt hx) hpx
          have hNe : fwd x ≠ y₀ := fun heq =>
            Nat.lt_irrefl k (by
              have hEq' : bwd (fwd x) = bwd y₀ := congrArg bwd heq
              rw [h.2.2.1, hkFwd.2.2.1] at hEq'
              exact hEq' ▸ hx)
          have hBeqFalse : Nat.beq (fwd x) y₀ = false :=
            match hb : Nat.beq (fwd x) y₀ with
            | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) hNe
            | false => rfl
          have hp₂' : p₂' (fwd x) = true := by
            change (match Nat.beq (fwd x) y₀ with | true => false | false => p₂ (fwd x)) = true
            rw [hBeqFalse, h.2.1]
          ⟨h.1, hp₂', h.2.2.1, h.2.2.2⟩)
        (fun y hy hp₂'y =>
          have hBeqFalse : Nat.beq y y₀ = false :=
            match hb : Nat.beq y y₀ with
            | true => by
              have hAbs : p₂' y = false := by
                change (match Nat.beq y y₀ with | true => false | false => p₂ y) = false
                rw [hb]
              exact Bool.noConfusion (hAbs.symm.trans hp₂'y)
            | false => rfl
          have hyNe : y ≠ y₀ := fun heq =>
            Bool.noConfusion ((CoreHelpers.natBeq_true_iff.mpr heq).symm.trans hBeqFalse)
          have hp2y : p₂ y = true := by
            change (match Nat.beq y y₀ with | true => false | false => p₂ y) = true at hp₂'y
            rw [hBeqFalse] at hp₂'y
            exact hp₂'y
          let h := hBwd y hy hp2y
          have hbNe : bwd y ≠ k := fun heq =>
            hyNe (by
              have h1 := h.2.2
              rw [heq] at h1
              exact h1.symm)
          have hLt : bwd y < k :=
            match Nat.lt_or_ge (bwd y) k with
            | .inl hlt => hlt
            | .inr hge => absurd (Nat.le_antisymm hge (Nat.le_of_lt_succ h.1)) hbNe.symm
          ⟨hLt, h.2.1, h.2.2⟩)
      change sumUpTo p₁ f₁ k + (match p₁ k with | true => f₁ k | false => 0) = sumUpTo p₂ f₂ n₂
      rw [hk, ih, hkFwd.2.2.2, ← hTog]

/-- Cardinality `|A(x, y)|` of the discrete Alexandrov interval between `x` and `y`. -/
def alexandrovIntervalCard (C : CausalPoset) (x y : Nat) : Nat :=
  sumUpTo (alexandrovIntervalBool C x y) (fun _ => 1) C.size

/-- Number of elements `y < C.size` with `x ≺ y` and Alexandrov interval cardinality `k`. -/
def intervalCountForX (C : CausalPoset) (k x : Nat) : Nat :=
  sumUpTo (fun y => C.rel x y && Nat.beq (alexandrovIntervalCard C x y) k) (fun _ => 1) C.size

/-- Total number `N_k(C)` of causal pairs `(x, y)` in `C` with `|A(x, y)| = k` (`N_0` = links). -/
def intervalCount (C : CausalPoset) (k : Nat) : Nat :=
  sumUpTo (fun _ => true) (intervalCountForX C k) C.size

/-- **2D Benincasa–Dowker Discrete Causal-Set Curvature Action (`discreteCurvature`):**
`S_BD^(2)(C) = N - 2 N_0 + 4 N_1 - 2 N_2`, represented constructively as
`Int.subNatNat (N + 4 N_1) (2 N_0 + 2 N_2)`. -/
def discreteCurvature (C : CausalPoset) : Int :=
  Int.subNatNat (C.size + 4 * intervalCount C 1) (2 * intervalCount C 0 + 2 * intervalCount C 2)

/-- Order-preserving causal isomorphism between finite causal posets `C₁` and `C₂`. -/
structure CausalIso (C₁ C₂ : CausalPoset) where
  fwd : Nat → Nat
  bwd : Nat → Nat
  fwd_lt : ∀ x, x < C₁.size → fwd x < C₂.size
  bwd_lt : ∀ y, y < C₂.size → bwd y < C₁.size
  bwd_fwd : ∀ x, x < C₁.size → bwd (fwd x) = x
  fwd_bwd : ∀ y, y < C₂.size → fwd (bwd y) = y
  preserves_rel : ∀ x y, x < C₁.size → y < C₁.size → C₂.rel (fwd x) (fwd y) = C₁.rel x y

/-- Backward reflection of causal relations under `CausalIso`. -/
theorem CausalIso.reflects_rel {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x' y' : Nat} (hx' : x' < C₂.size) (hy' : y' < C₂.size) :
    C₁.rel (iso.bwd x') (iso.bwd y') = C₂.rel x' y' := by
  have hx1 : iso.bwd x' < C₁.size := iso.bwd_lt x' hx'
  have hy1 : iso.bwd y' < C₁.size := iso.bwd_lt y' hy'
  have hPres := iso.preserves_rel (iso.bwd x') (iso.bwd y') hx1 hy1
  rw [iso.fwd_bwd x' hx', iso.fwd_bwd y' hy'] at hPres
  exact hPres.symm

/-- Order-preserving causal isomorphisms preserve Alexandrov interval membership pointwise. -/
theorem alexandrov_interval_order_invariant {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y z : Nat} (hx : x < C₁.size) (hy : y < C₁.size) (hz : z < C₁.size) :
    alexandrovInterval C₁ x y z ↔
      alexandrovInterval C₂ (iso.fwd x) (iso.fwd y) (iso.fwd z) := by
  have h1 := iso.preserves_rel x z hx hz
  have h2 := iso.preserves_rel z y hz hy
  exact ⟨fun ⟨hxz, hzy⟩ => ⟨h1.trans hxz, h2.trans hzy⟩,
         fun ⟨hxz, hzy⟩ => ⟨h1.symm.trans hxz, h2.symm.trans hzy⟩⟩

theorem sumUpTo_ones : ∀ n : Nat, sumUpTo (fun _ => true) (fun _ => 1) n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (sumUpTo_ones n)

/-- Order-preserving causal isomorphisms preserve causal poset cardinality (`C₁.size = C₂.size`). -/
theorem causalIso_size_eq {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) :
    C₁.size = C₂.size :=
  (sumUpTo_ones C₁.size).symm.trans
    ((sumUpTo_bij C₁.size C₂.size (fun _ => true) (fun _ => true) (fun _ => 1) (fun _ => 1)
      iso.fwd iso.bwd
      (fun x hx _ => ⟨iso.fwd_lt x hx, rfl, iso.bwd_fwd x hx, rfl⟩)
      (fun y hy _ => ⟨iso.bwd_lt y hy, rfl, iso.fwd_bwd y hy⟩)).trans
      (sumUpTo_ones C₂.size))

/-- Order-preserving causal isomorphisms preserve Alexandrov interval cardinalities `|A(x, y)|`. -/
theorem alexandrovIntervalCard_invariant {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y : Nat} (hx : x < C₁.size) (hy : y < C₁.size) :
    alexandrovIntervalCard C₁ x y = alexandrovIntervalCard C₂ (iso.fwd x) (iso.fwd y) :=
  sumUpTo_bij C₁.size C₂.size
    (alexandrovIntervalBool C₁ x y) (alexandrovIntervalBool C₂ (iso.fwd x) (iso.fwd y))
    (fun _ => 1) (fun _ => 1) iso.fwd iso.bwd
    (fun z hz hMem =>
      have hInt : alexandrovInterval C₁ x y z :=
        (alexandrovIntervalBool_true_iff C₁ x y z).mp hMem
      have hInt' := (alexandrov_interval_order_invariant iso hx hy hz).mp hInt
      have hMem' := (alexandrovIntervalBool_true_iff C₂ (iso.fwd x) (iso.fwd y) (iso.fwd z)).mpr hInt'
      ⟨iso.fwd_lt z hz, hMem', iso.bwd_fwd z hz, rfl⟩)
    (fun z' hz' hMem' =>
      have hInt' : alexandrovInterval C₂ (iso.fwd x) (iso.fwd y) z' :=
        (alexandrovIntervalBool_true_iff C₂ (iso.fwd x) (iso.fwd y) z').mp hMem'
      have hz1 : iso.bwd z' < C₁.size := iso.bwd_lt z' hz'
      have hBwdMem : alexandrovInterval C₂ (iso.fwd x) (iso.fwd y) (iso.fwd (iso.bwd z')) :=
        (iso.fwd_bwd z' hz').symm ▸ hInt'
      have hInt1 := (alexandrov_interval_order_invariant iso hx hy hz1).mpr hBwdMem
      have hMem1 := (alexandrovIntervalBool_true_iff C₁ x y (iso.bwd z')).mpr hInt1
      ⟨hz1, hMem1, iso.fwd_bwd z' hz'⟩)

/-- Order-preserving causal isomorphisms preserve per-source `k`-interval counts. -/
theorem intervalCountForX_invariant {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    (k : Nat) {x : Nat} (hx : x < C₁.size) :
    intervalCountForX C₁ k x = intervalCountForX C₂ k (iso.fwd x) :=
  sumUpTo_bij C₁.size C₂.size
    (fun y => C₁.rel x y && Nat.beq (alexandrovIntervalCard C₁ x y) k)
    (fun y' => C₂.rel (iso.fwd x) y' && Nat.beq (alexandrovIntervalCard C₂ (iso.fwd x) y') k)
    (fun _ => 1) (fun _ => 1) iso.fwd iso.bwd
    (fun y hy hBool => by
      cases hRel : C₁.rel x y with
      | false =>
        change (C₁.rel x y && Nat.beq (alexandrovIntervalCard C₁ x y) k) = true at hBool
        rw [hRel] at hBool
        exact Bool.noConfusion hBool
      | true =>
        have hCard : Nat.beq (alexandrovIntervalCard C₁ x y) k = true := by
          change (C₁.rel x y && Nat.beq (alexandrovIntervalCard C₁ x y) k) = true at hBool
          rw [hRel] at hBool
          exact hBool
        have hRel' : C₂.rel (iso.fwd x) (iso.fwd y) = true := (iso.preserves_rel x y hx hy).trans hRel
        have hCardEq := alexandrovIntervalCard_invariant iso hx hy
        have hOut : (C₂.rel (iso.fwd x) (iso.fwd y) &&
            Nat.beq (alexandrovIntervalCard C₂ (iso.fwd x) (iso.fwd y)) k) = true := by
          rw [hRel', ← hCardEq, hCard]
          rfl
        exact ⟨iso.fwd_lt y hy, hOut, iso.bwd_fwd y hy, rfl⟩)
    (fun y' hy' hBool' => by
      have hx' : iso.fwd x < C₂.size := iso.fwd_lt x hx
      cases hRel' : C₂.rel (iso.fwd x) y' with
      | false =>
        change (C₂.rel (iso.fwd x) y' && Nat.beq (alexandrovIntervalCard C₂ (iso.fwd x) y') k) = true at hBool'
        rw [hRel'] at hBool'
        exact Bool.noConfusion hBool'
      | true =>
        have hCard' : Nat.beq (alexandrovIntervalCard C₂ (iso.fwd x) y') k = true := by
          change (C₂.rel (iso.fwd x) y' && Nat.beq (alexandrovIntervalCard C₂ (iso.fwd x) y') k) = true at hBool'
          rw [hRel'] at hBool'
          exact hBool'
        have hy1 : iso.bwd y' < C₁.size := iso.bwd_lt y' hy'
        have hRel1 : C₁.rel x (iso.bwd y') = true := by
          have hRef := iso.reflects_rel hx' hy'
          rw [iso.bwd_fwd x hx] at hRef
          exact hRef.trans hRel'
        have hCardEq := alexandrovIntervalCard_invariant iso hx hy1
        rw [iso.fwd_bwd y' hy'] at hCardEq
        have hOut : (C₁.rel x (iso.bwd y') &&
            Nat.beq (alexandrovIntervalCard C₁ x (iso.bwd y')) k) = true := by
          rw [hRel1, hCardEq, hCard']
          rfl
        exact ⟨hy1, hOut, iso.fwd_bwd y' hy'⟩)

/-- Order-preserving causal isomorphisms preserve every `k`-interval count `intervalCount C k`. -/
theorem intervalCount_invariant {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂) (k : Nat) :
    intervalCount C₁ k = intervalCount C₂ k :=
  sumUpTo_bij C₁.size C₂.size (fun _ => true) (fun _ => true)
    (intervalCountForX C₁ k) (intervalCountForX C₂ k) iso.fwd iso.bwd
    (fun x hx _ => ⟨iso.fwd_lt x hx, rfl, iso.bwd_fwd x hx, intervalCountForX_invariant iso k hx⟩)
    (fun y hy _ => ⟨iso.bwd_lt y hy, rfl, iso.fwd_bwd y hy⟩)

/-- **Alexandrov & Benincasa–Dowker Order Invariance (`alexandrov_curvature_order_invariant`):**
Under any order-preserving causal isomorphism `iso : CausalIso C₁ C₂`, every Alexandrov interval
cardinality `|A(x, y)|` and the discrete Benincasa–Dowker curvature action `discreteCurvature`
are invariant. -/
theorem alexandrov_curvature_order_invariant {C₁ C₂ : CausalPoset} (iso : CausalIso C₁ C₂)
    {x y : Nat} (hx : x < C₁.size) (hy : y < C₁.size) :
    alexandrovIntervalCard C₁ x y = alexandrovIntervalCard C₂ (iso.fwd x) (iso.fwd y) ∧
    discreteCurvature C₁ = discreteCurvature C₂ := by
  refine ⟨alexandrovIntervalCard_invariant iso hx hy, ?_⟩
  change Int.subNatNat (C₁.size + 4 * intervalCount C₁ 1)
      (2 * intervalCount C₁ 0 + 2 * intervalCount C₁ 2) =
    Int.subNatNat (C₂.size + 4 * intervalCount C₂ 1)
      (2 * intervalCount C₂ 0 + 2 * intervalCount C₂ 2)
  rw [causalIso_size_eq iso, intervalCount_invariant iso 0,
    intervalCount_invariant iso 1, intervalCount_invariant iso 2]

/-! ## 3. Causal Horizon and Finite-Prefix Non-Certification Wall -/

/-- A local observer's causal horizon anchored at event `obs`. -/
structure CausalHorizon where
  obs : Nat

/-- Visibility predicate of a `CausalHorizon`: events lying in the observer's inclusive causal
past `J⁻(H.obs)` inside `C`. -/
def CausalHorizon.visible (H : CausalHorizon) (C : CausalPoset) (x : Nat) : Prop :=
  causalPast C H.obs x

/-- A causal poset paired with an on-site Boolean viability/matter reading `viableSite`. -/
structure ObservedSpacetime where
  poset : CausalPoset
  viableSite : Nat → Bool

/-- Global viability across all active sites of an `ObservedSpacetime`. -/
def ObservedSpacetime.globallyViable (S : ObservedSpacetime) : Prop :=
  ∀ x, x < S.poset.size → S.viableSite x = true

/-- Horizon indistinguishability: `S₁` and `S₂` agree identically on the observer's past causal
cone `H.visible` and on every on-site reading inside `H.visible`. -/
def HorizonAgree (H : CausalHorizon) (S₁ S₂ : ObservedSpacetime) : Prop :=
  (∀ x, H.visible S₁.poset x ↔ H.visible S₂.poset x) ∧
  (∀ x, H.visible S₁.poset x → S₁.viableSite x = S₂.viableSite x)

/-- **Causal Horizon Local-Observer Blindness (`beyond_horizon_invisible_to_local_observer`):**
Whenever `S₁` and `S₂` agree inside `H` (`HorizonAgree H S₁ S₂`) while `S₁` is globally viable
and `S₂` fails viability beyond the horizon, any `HorizonAgree H`-closed local-observer
certificate `cert` (`Becoming.Kernel.Modal.Closed`) fails soundness or completeness via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem beyond_horizon_invisible_to_local_observer
    (H : CausalHorizon) {S₁ S₂ : ObservedSpacetime}
    (hAgree : HorizonAgree H S₁ S₂)
    (hYes : S₁.globallyViable) (hNo : ¬ S₂.globallyViable)
    (cert : ObservedSpacetime → Prop)
    (hClosed : Closed (HorizonAgree H) cert) :
    ((∀ s, cert s → s.globallyViable) → ¬ cert S₁) ∧
    ¬ ((∀ s, s.globallyViable → cert s) ∧ (∀ s, cert s → s.globallyViable)) := by
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := HorizonAgree H) (TailProp := ObservedSpacetime.globallyViable)
    hAgree hYes hNo cert hClosed
  exact ⟨hRef.1, hRef.2.2⟩

/-- Pure antichain causal poset of size `n` (zero causal links). -/
def antichainPoset (n : Nat) : CausalPoset where
  size := n
  rel := fun _ _ => false
  bounded := fun _ _ h => Bool.noConfusion h
  irrefl := fun _ _ => rfl
  trans := fun _ _ _ _ _ _ h => Bool.noConfusion h

/-- Concrete 2-event spacelike-separation countermodel for `beyond_horizon_invisible_to_local_observer`:
observer at `0` cannot see site `1` (spacelike to `0`), so `HorizonAgree ⟨0⟩` holds between a
globally viable spacetime and one breaching viability at `1`. -/
theorem spacelike_beyond_horizon_witness
    (cert : ObservedSpacetime → Prop)
    (hClosed : Closed (HorizonAgree ⟨0⟩) cert) :
    HorizonAgree ⟨0⟩
      ⟨antichainPoset 2, fun _ => true⟩
      ⟨antichainPoset 2, fun x => match Nat.beq x 0 with | true => true | false => false⟩ ∧
    ¬ ((∀ s, s.globallyViable → cert s) ∧ (∀ s, cert s → s.globallyViable)) := by
  let S₁ : ObservedSpacetime := ⟨antichainPoset 2, fun _ => true⟩
  let S₂ : ObservedSpacetime :=
    ⟨antichainPoset 2, fun x => match Nat.beq x 0 with | true => true | false => false⟩
  have hVis₁ : ∀ x, CausalHorizon.visible ⟨0⟩ S₁.poset x → x = 0 := by
    intro x hx
    match hx with
    | .inl ⟨_, hx0⟩ => exact hx0
    | .inr hPrec => exact Bool.noConfusion hPrec
  have hAgree : HorizonAgree ⟨0⟩ S₁ S₂ := by
    refine ⟨fun x => Iff.rfl, fun x hx => ?_⟩
    have hx0 : x = 0 := hVis₁ x hx
    rw [hx0]
  have hYes : S₁.globallyViable := fun _ _ => rfl
  have hNo : ¬ S₂.globallyViable := fun hAll =>
    Bool.noConfusion (hAll 1 (Nat.lt_succ_self 1))
  have hWall := beyond_horizon_invisible_to_local_observer ⟨0⟩ hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hWall.2⟩

/-- An infinite Rideout–Sorkin sequential growth trajectory. -/
structure GrowthTrajectory where
  step : Nat → CausalPoset
  valid : ∀ t, SeqGrowthStep (step t) (step (t + 1))

/-- Finite prefix of a `GrowthTrajectory` up to step `T`. -/
def growthPrefix : Nat → GrowthTrajectory → List CausalPoset
  | 0, tr => [tr.step 0]
  | T + 1, tr => growthPrefix T tr ++ [tr.step (T + 1)]

/-- Agreement on `growthPrefix T` holds whenever two trajectories agree at all steps `t ≤ T`. -/
theorem growthPrefix_eq_of_le (tr₁ tr₂ : GrowthTrajectory) :
    ∀ T : Nat, (∀ t, t ≤ T → tr₁.step t = tr₂.step t) →
      growthPrefix T tr₁ = growthPrefix T tr₂
  | 0, h => congrArg (fun c => [c]) (h 0 (Nat.le_refl 0))
  | T + 1, h => by
    have ih := growthPrefix_eq_of_le tr₁ tr₂ T fun t ht => h t (Nat.le_succ_of_le ht)
    have hLast := h (T + 1) (Nat.le_refl (T + 1))
    change growthPrefix T tr₁ ++ [tr₁.step (T + 1)] = growthPrefix T tr₂ ++ [tr₂.step (T + 1)]
    rw [ih, hLast]

/-- Eternal non-negative discrete curvature along an entire sequential growth trajectory. -/
def EternalCurvatureViable (tr : GrowthTrajectory) : Prop :=
  ∀ t, (0 : Int) ≤ discreteCurvature (tr.step t)

/-- `antichainPoset` grows validly by `SeqGrowthStep` at every step. -/
theorem antichain_seqGrowthStep (t : Nat) :
    SeqGrowthStep (antichainPoset t) (antichainPoset (t + 1)) where
  size_eq := rfl
  old_equiv := fun _ _ _ _ => rfl
  no_future_to_old := fun _ _ => rfl
  past_closed := fun _ _ _ _ h => Bool.noConfusion h

/-- Eternal antichain sequential growth trajectory. -/
def antichainTrajectory : GrowthTrajectory where
  step := antichainPoset
  valid := antichain_seqGrowthStep

/-- A summand identically `0` below `n` yields `sumUpTo` equal to `0`. -/
theorem sumUpTo_const_zero (p : Nat → Bool) (f : Nat → Nat) :
    ∀ n : Nat, (∀ i, i < n → f i = 0) → sumUpTo p f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumUpTo_const_zero p f n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn : f n = 0 := h n (Nat.lt_succ_self n)
    change sumUpTo p f n + (match p n with | true => f n | false => 0) = 0
    rw [ih, hn]
    cases p n with
    | true => rfl
    | false => rfl

/-- Every `intervalCount` of `antichainPoset n` vanishes. -/
theorem antichainPoset_intervalCount_zero (n k : Nat) :
    intervalCount (antichainPoset n) k = 0 := by
  apply sumUpTo_const_zero
  intro x _
  apply sumUpTo_zero_of_false
  intro y _
  rfl

/-- `antichainPoset n` has discrete Benincasa–Dowker curvature `Int.ofNat n ≥ 0`. -/
theorem antichainPoset_curvature_nonneg (n : Nat) :
    (0 : Int) ≤ discreteCurvature (antichainPoset n) := by
  have h0 := antichainPoset_intervalCount_zero n 0
  have h1 := antichainPoset_intervalCount_zero n 1
  have h2 := antichainPoset_intervalCount_zero n 2
  have hCurv : discreteCurvature (antichainPoset n) = Int.ofNat n := by
    change Int.subNatNat ((antichainPoset n).size + 4 * intervalCount (antichainPoset n) 1)
        (2 * intervalCount (antichainPoset n) 0 + 2 * intervalCount (antichainPoset n) 2) =
      Int.ofNat n
    rw [h0, h1, h2]
    exact Int.subNatNat_of_sub_eq_zero (Nat.zero_sub n)
  rw [hCurv]
  exact ⟨n⟩

/-- `antichainTrajectory` is eternally curvature-viable. -/
theorem antichainTrajectory_eternal_viable : EternalCurvatureViable antichainTrajectory :=
  fun t => antichainPoset_curvature_nonneg t

/-- Fan causal relation: every element `< K` precedes every element in `[K, n)`. -/
def fanRel (K n x y : Nat) : Bool :=
  Nat.blt x K && Nat.ble K y && Nat.blt y n

/-- Fan causal poset of size `n` linking all pairs `(x, y)` with `x < K ≤ y < n`. -/
def fanPoset (K n : Nat) : CausalPoset where
  size := n
  rel := fanRel K n
  bounded := by
    intro x y hRel
    cases hx : Nat.blt x K with
    | false =>
      change (Nat.blt x K && Nat.ble K y && Nat.blt y n) = true at hRel
      rw [hx] at hRel
      exact Bool.noConfusion hRel
    | true =>
      cases hKy : Nat.ble K y with
      | false =>
        change (Nat.blt x K && Nat.ble K y && Nat.blt y n) = true at hRel
        rw [hx, hKy] at hRel
        exact Bool.noConfusion hRel
      | true =>
        cases hyn : Nat.blt y n with
        | false =>
          change (Nat.blt x K && Nat.ble K y && Nat.blt y n) = true at hRel
          rw [hx, hKy, hyn] at hRel
          exact Bool.noConfusion hRel
        | true =>
          have hxK : x < K := CoreHelpers.natBlt_true_iff.mp hx
          have hKyLe : K ≤ y := (CoreHelpers.natBle_true_iff K y).mp hKy
          have hynLt : y < n := CoreHelpers.natBlt_true_iff.mp hyn
          exact ⟨Nat.lt_of_lt_of_le hxK (Nat.le_trans hKyLe (Nat.le_of_lt hynLt)), hynLt⟩
  irrefl := by
    intro x _
    cases h : fanRel K n x x with
    | false => rfl
    | true =>
      cases hx : Nat.blt x K with
      | false =>
        change (Nat.blt x K && Nat.ble K x && Nat.blt x n) = true at h
        rw [hx] at h
        exact Bool.noConfusion h
      | true =>
        cases hKx : Nat.ble K x with
        | false =>
          change (Nat.blt x K && Nat.ble K x && Nat.blt x n) = true at h
          rw [hx, hKx] at h
          exact Bool.noConfusion h
        | true =>
          exact absurd
            (Nat.lt_of_lt_of_le (CoreHelpers.natBlt_true_iff.mp hx)
              ((CoreHelpers.natBle_true_iff K x).mp hKx))
            (Nat.lt_irrefl x)
  trans := by
    intro x y z _ _ _ hxy hyz
    cases hyK : Nat.ble K y with
    | false =>
      cases hx : Nat.blt x K with
      | false =>
        change (Nat.blt x K && Nat.ble K y && Nat.blt y n) = true at hxy
        rw [hx] at hxy
        exact Bool.noConfusion hxy
      | true =>
        change (Nat.blt x K && Nat.ble K y && Nat.blt y n) = true at hxy
        rw [hx, hyK] at hxy
        exact Bool.noConfusion hxy
    | true =>
      cases hyLt : Nat.blt y K with
      | false =>
        change (Nat.blt y K && Nat.ble K z && Nat.blt z n) = true at hyz
        rw [hyLt] at hyz
        exact Bool.noConfusion hyz
      | true =>
        exact absurd
          (Nat.lt_of_lt_of_le (CoreHelpers.natBlt_true_iff.mp hyLt)
            ((CoreHelpers.natBle_true_iff K y).mp hyK))
          (Nat.lt_irrefl y)

/-- Poset sequence switching from `antichainPoset t` (`t ≤ K`) to `fanPoset K t` (`K < t`). -/
def spikeStep (K t : Nat) : CausalPoset :=
  match Nat.ble t K with
  | true => antichainPoset t
  | false => fanPoset K t

/-- Every transition `spikeStep K t → spikeStep K (t + 1)` is a valid `SeqGrowthStep`. -/
theorem spike_seqGrowthStep (K t : Nat) :
    SeqGrowthStep (spikeStep K t) (spikeStep K (t + 1)) := by
  cases ht : Nat.ble t K with
  | true =>
    cases ht1 : Nat.ble (t + 1) K with
    | true =>
      change SeqGrowthStep (match Nat.ble t K with | true => antichainPoset t | false => fanPoset K t)
        (match Nat.ble (t + 1) K with | true => antichainPoset (t + 1) | false => fanPoset K (t + 1))
      rw [ht, ht1]
      exact antichain_seqGrowthStep t
    | false =>
      have htLe : t ≤ K := (CoreHelpers.natBle_true_iff t K).mp ht
      have hKLt : K < t + 1 := (CoreHelpers.natBle_false_iff (t + 1) K).mp ht1
      have htEq : t = K := Nat.le_antisymm htLe (Nat.le_of_lt_succ hKLt)
      change SeqGrowthStep (match Nat.ble t K with | true => antichainPoset t | false => fanPoset K t)
        (match Nat.ble (t + 1) K with | true => antichainPoset (t + 1) | false => fanPoset K (t + 1))
      rw [ht, ht1, htEq]
      refine ⟨rfl, fun x y _ hy => ?_, fun x _ => ?_, fun x y _ _ h => Bool.noConfusion h⟩
      · have hyB : Nat.ble K y = false := (CoreHelpers.natBle_false_iff K y).mpr hy
        change (Nat.blt x K && Nat.ble K y && Nat.blt y (K + 1)) = false
        rw [hyB]
        cases Nat.blt x K <;> rfl
      · have hKK : Nat.blt K K = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl K)
        change (Nat.blt K K && Nat.ble K x && Nat.blt x (K + 1)) = false
        rw [hKK]
        rfl
  | false =>
    have hKLt : K < t := (CoreHelpers.natBle_false_iff t K).mp ht
    have ht1 : Nat.ble (t + 1) K = false :=
      (CoreHelpers.natBle_false_iff (t + 1) K).mpr (Nat.lt_succ_of_lt hKLt)
    change SeqGrowthStep (match Nat.ble t K with | true => antichainPoset t | false => fanPoset K t)
      (match Nat.ble (t + 1) K with | true => antichainPoset (t + 1) | false => fanPoset K (t + 1))
    rw [ht, ht1]
    refine ⟨rfl, fun x y _ hy => ?_, fun x _ => ?_, fun x y _ _ hxy hyNew => ?_⟩
    · have hyT : Nat.blt y t = true := CoreHelpers.natBlt_true_iff.mpr hy
      have hyT1 : Nat.blt y (t + 1) = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_of_lt hy)
      change (Nat.blt x K && Nat.ble K y && Nat.blt y (t + 1)) =
             (Nat.blt x K && Nat.ble K y && Nat.blt y t)
      rw [hyT, hyT1]
    · have htK : Nat.blt t K = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_of_lt hKLt)
      change (Nat.blt t K && Nat.ble K x && Nat.blt x (t + 1)) = false
      rw [htK]
      rfl
    · have hKy : Nat.ble K y = true := by
        cases hxB : Nat.blt x K with
        | false =>
          change (Nat.blt x K && Nat.ble K y && Nat.blt y t) = true at hxy
          rw [hxB] at hxy
          exact Bool.noConfusion hxy
        | true =>
          cases hKyB : Nat.ble K y with
          | true => rfl
          | false =>
            change (Nat.blt x K && Nat.ble K y && Nat.blt y t) = true at hxy
            rw [hxB, hKyB] at hxy
            exact Bool.noConfusion hxy
      have hyKFalse : Nat.blt y K = false :=
        CoreHelpers.natBlt_false_iff.mpr ((CoreHelpers.natBle_true_iff K y).mp hKy)
      change (Nat.blt y K && Nat.ble K t && Nat.blt t (t + 1)) = true at hyNew
      rw [hyKFalse] at hyNew
      exact Bool.noConfusion hyNew

/-- Rival sequential-growth trajectory matching `antichainTrajectory` up to `T + 2` and then
collapsing curvature via a dense fan burst. -/
def spikeTrajectory (T : Nat) : GrowthTrajectory where
  step := spikeStep (T + 2)
  valid := spike_seqGrowthStep (T + 2)

/-- Every Alexandrov interval inside `fanPoset K n` is empty (`|A(x, y)| = 0`). -/
theorem fanPoset_alexandrovCard_zero (K n x y : Nat) :
    alexandrovIntervalCard (fanPoset K n) x y = 0 := by
  apply sumUpTo_zero_of_false
  intro z _
  cases hxz : (fanPoset K n).rel x z with
  | false =>
    change ((fanPoset K n).rel x z && (fanPoset K n).rel z y) = false
    rw [hxz]
    rfl
  | true =>
    have hKz : Nat.ble K z = true := by
      cases hxK : Nat.blt x K with
      | false =>
        change (Nat.blt x K && Nat.ble K z && Nat.blt z n) = true at hxz
        rw [hxK] at hxz
        exact Bool.noConfusion hxz
      | true =>
        cases hKzB : Nat.ble K z with
        | true => rfl
        | false =>
          change (Nat.blt x K && Nat.ble K z && Nat.blt z n) = true at hxz
          rw [hxK, hKzB] at hxz
          exact Bool.noConfusion hxz
    have hzKFalse : Nat.blt z K = false :=
      CoreHelpers.natBlt_false_iff.mpr ((CoreHelpers.natBle_true_iff K z).mp hKz)
    have hzyFalse : (fanPoset K n).rel z y = false := by
      change (Nat.blt z K && Nat.ble K y && Nat.blt y n) = false
      rw [hzKFalse]
      rfl
    change ((fanPoset K n).rel x z && (fanPoset K n).rel z y) = false
    rw [hzyFalse]
    cases (fanPoset K n).rel x z <;> rfl

/-- `fanPoset K n` has zero `k`-intervals whenever `k ≠ 0` (`k = m + 1`). -/
theorem fanPoset_intervalCount_succ_zero (K n m : Nat) :
    intervalCount (fanPoset K n) (m + 1) = 0 := by
  apply sumUpTo_const_zero
  intro x _
  apply sumUpTo_zero_of_false
  intro y _
  rw [fanPoset_alexandrovCard_zero K n x y]
  change ((fanPoset K n).rel x y && Nat.beq 0 (m + 1)) = false
  have hNe : Nat.beq 0 (m + 1) = false :=
    match hb : Nat.beq 0 (m + 1) with
    | true => absurd (CoreHelpers.natBeq_true_iff.mp hb) (fun h => Nat.noConfusion h)
    | false => rfl
  rw [hNe]
  cases (fanPoset K n).rel x y <;> rfl

/-- Link count for `fanPoset K (K + 1)`: `intervalCountForX` is `1` for `x < K` and `0` for `x = K`. -/
theorem fanPoset_linkCount_for_x (K x : Nat) (hx : x < K) :
    intervalCountForX (fanPoset K (K + 1)) 0 x = 1 := by
  have hPrefix :
      sumUpTo (fun y => (fanPoset K (K + 1)).rel x y &&
          Nat.beq (alexandrovIntervalCard (fanPoset K (K + 1)) x y) 0)
        (fun _ => 1) K = 0 := by
    apply sumUpTo_zero_of_false
    intro y hy
    have hKy : Nat.ble K y = false := (CoreHelpers.natBle_false_iff K y).mpr hy
    have hRelFalse : (fanPoset K (K + 1)).rel x y = false := by
      change (Nat.blt x K && Nat.ble K y && Nat.blt y (K + 1)) = false
      rw [hKy]
      cases Nat.blt x K <;> rfl
    change ((fanPoset K (K + 1)).rel x y &&
        Nat.beq (alexandrovIntervalCard (fanPoset K (K + 1)) x y) 0) = false
    rw [hRelFalse]
    rfl
  have hxK : Nat.blt x K = true := CoreHelpers.natBlt_true_iff.mpr hx
  have hKK : Nat.ble K K = true := (CoreHelpers.natBle_true_iff K K).mpr (Nat.le_refl K)
  have hKK1 : Nat.blt K (K + 1) = true := CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self K)
  have hRelTrue : (fanPoset K (K + 1)).rel x K = true := by
    change (Nat.blt x K && Nat.ble K K && Nat.blt K (K + 1)) = true
    rw [hxK, hKK, hKK1]
    rfl
  have hCard0 : alexandrovIntervalCard (fanPoset K (K + 1)) x K = 0 :=
    fanPoset_alexandrovCard_zero K (K + 1) x K
  change sumUpTo (fun y => (fanPoset K (K + 1)).rel x y &&
      Nat.beq (alexandrovIntervalCard (fanPoset K (K + 1)) x y) 0) (fun _ => 1) K +
    (match (fanPoset K (K + 1)).rel x K &&
        Nat.beq (alexandrovIntervalCard (fanPoset K (K + 1)) x K) 0 with
      | true => 1
      | false => 0) = 1
  rw [hPrefix, hRelTrue, hCard0]
  rfl

/-- Total link count of `fanPoset K (K + 1)` equals `K`. -/
theorem fanPoset_linkCount (K : Nat) :
    intervalCount (fanPoset K (K + 1)) 0 = K := by
  have hPrefix : ∀ m, m ≤ K →
      sumUpTo (fun _ => true) (intervalCountForX (fanPoset K (K + 1)) 0) m = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have ihM := ih (Nat.le_trans (Nat.le_succ m) hm)
      have hTerm := fanPoset_linkCount_for_x K m hm
      change sumUpTo (fun _ => true) (intervalCountForX (fanPoset K (K + 1)) 0) m +
          intervalCountForX (fanPoset K (K + 1)) 0 m = m + 1
      rw [ihM, hTerm]
  have hLastZero : intervalCountForX (fanPoset K (K + 1)) 0 K = 0 := by
    apply sumUpTo_zero_of_false
    intro y _
    have hKKFalse : Nat.blt K K = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl K)
    have hRelFalse : (fanPoset K (K + 1)).rel K y = false := by
      change (Nat.blt K K && Nat.ble K y && Nat.blt y (K + 1)) = false
      rw [hKKFalse]
      rfl
    change ((fanPoset K (K + 1)).rel K y &&
        Nat.beq (alexandrovIntervalCard (fanPoset K (K + 1)) K y) 0) = false
    rw [hRelFalse]
    rfl
  change sumUpTo (fun _ => true) (intervalCountForX (fanPoset K (K + 1)) 0) K +
      intervalCountForX (fanPoset K (K + 1)) 0 K = K
  rw [hPrefix K (Nat.le_refl K), hLastZero]
  rfl

/-- At stage `T + 3`, `spikeTrajectory T` attains negative discrete curvature `Int.negSucc T < 0`. -/
theorem spikeTrajectory_breaks_at_T_add_3 (T : Nat) :
    ¬ ((0 : Int) ≤ discreteCurvature ((spikeTrajectory T).step (T + 3))) := by
  have hBleFalse : Nat.ble (T + 3) (T + 2) = false :=
    (CoreHelpers.natBle_false_iff (T + 3) (T + 2)).mpr (Nat.lt_succ_self (T + 2))
  have hStep : (spikeTrajectory T).step (T + 3) = fanPoset (T + 2) (T + 3) := by
    change (match Nat.ble (T + 3) (T + 2) with
      | true => antichainPoset (T + 3)
      | false => fanPoset (T + 2) (T + 3)) = fanPoset (T + 2) (T + 3)
    rw [hBleFalse]
  have h0 : intervalCount (fanPoset (T + 2) (T + 3)) 0 = T + 2 := fanPoset_linkCount (T + 2)
  have h1 : intervalCount (fanPoset (T + 2) (T + 3)) 1 = 0 := fanPoset_intervalCount_succ_zero (T + 2) (T + 3) 0
  have h2 : intervalCount (fanPoset (T + 2) (T + 3)) 2 = 0 := fanPoset_intervalCount_succ_zero (T + 2) (T + 3) 1
  have hDiff : 2 * (T + 2) - (T + 3) = T + 1 := by
    have hMul : 2 * (T + 2) = (T + 1) + (T + 3) := by
      rw [Nat.two_mul (T + 2)]
      change ((T + 1) + 1) + (T + 2) = (T + 1) + (T + 3)
      rw [Nat.add_assoc (T + 1) 1 (T + 2), Nat.add_comm 1 (T + 2)]
    rw [hMul]
    exact Naturals.add_sub_cancel (T + 1) (T + 3)
  have hNeg : discreteCurvature (fanPoset (T + 2) (T + 3)) = Int.negSucc T := by
    change Int.subNatNat ((fanPoset (T + 2) (T + 3)).size + 4 * intervalCount (fanPoset (T + 2) (T + 3)) 1)
        (2 * intervalCount (fanPoset (T + 2) (T + 3)) 0 + 2 * intervalCount (fanPoset (T + 2) (T + 3)) 2) =
      Int.negSucc T
    rw [h0, h1, h2]
    change Int.subNatNat (T + 3) (2 * (T + 2)) = Int.negSucc T
    exact Int.subNatNat_of_sub_eq_succ hDiff
  rw [hStep, hNeg]
  exact fun hLe => nomatch hLe

/-- **Finite Sequential Growth Prefix Wall (`causal_growth_prefix_never_certifies_eternal`):**
For every finite prefix horizon `T : Nat`:
(1) any sound Boolean prefix refuter `refutes : List CausalPoset → Bool` returns `false` on the
    collapsing continuation `spikeTrajectory T` (via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`), and
(2) any prefix-factored certificate `cert : GrowthTrajectory → Prop` (`Becoming.Kernel.Modal.Closed`
    under `growthPrefix T` equality) cannot be both complete and sound for `EternalCurvatureViable`. -/
theorem causal_growth_prefix_never_certifies_eternal (T : Nat)
    (refutes : List CausalPoset → Bool)
    (hSound : ∀ tr, EternalCurvatureViable tr → refutes (growthPrefix T tr) = false)
    (cert : GrowthTrajectory → Prop)
    (hClosed : Closed (fun a b => growthPrefix T a = growthPrefix T b) cert) :
    refutes (growthPrefix T (spikeTrajectory T)) = false ∧
    ¬ ((∀ tr, EternalCurvatureViable tr → cert tr) ∧
       (∀ tr, cert tr → EternalCurvatureViable tr)) := by
  have hPrefixEq : growthPrefix T antichainTrajectory = growthPrefix T (spikeTrajectory T) := by
    apply growthPrefix_eq_of_le
    intro t ht
    have htLe : t ≤ T + 2 := Nat.le_trans ht (Nat.le_add_right T 2)
    have hBle : Nat.ble t (T + 2) = true := (CoreHelpers.natBle_true_iff t (T + 2)).mpr htLe
    change antichainPoset t = match Nat.ble t (T + 2) with
      | true => antichainPoset t
      | false => fanPoset (T + 2) t
    rw [hBle]
  have hYes : EternalCurvatureViable antichainTrajectory := antichainTrajectory_eternal_viable
  have hNo : ¬ EternalCurvatureViable (spikeTrajectory T) := fun hAll =>
    spikeTrajectory_breaks_at_T_add_3 T (hAll (T + 3))
  have hPass := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    growthPrefix T hPrefixEq hYes refutes hSound
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => growthPrefix T a = growthPrefix T b)
    (TailProp := EternalCurvatureViable) hPrefixEq hYes hNo cert hClosed
  exact ⟨hPass, hRef.2.2⟩

/-! ## 4. Bidirectional State↔Geometry Backreaction and Blind Fixed-Background Countermodel -/

/-- Coupled state-geometry configuration pairing a finite causal poset `poset` with matter
reserve `matter`, geometric headroom `geomMargin`, and viability floor `floor`. -/
structure CoupledMatterGeom where
  poset : CausalPoset
  matter : Nat
  geomMargin : Nat
  floor : Nat

/-- Coupled viability requires both matter reserve and geometric headroom to meet `floor`. -/
def CoupledViable (s : CoupledMatterGeom) : Prop :=
  s.floor ≤ s.matter ∧ s.floor ≤ s.geomMargin

/-- Control actions in the coupled matter-geometry dynamics:
- `regulate`: compensated step (`drive = 1`, zero net geometry drain, zero matter gain).
- `pulse`: high-load drive (`drive = 4`, `+1` local matter gain, strong matter→geometry backreaction). -/
inductive BackreactionAct where
  | regulate
  | pulse

/-- Matter-to-geometry stress drive induced by `a`. -/
def backreactionDrive : BackreactionAct → Nat
  | .regulate => 1
  | .pulse => 4

/-- Local matter drive before geometric drag feedback. -/
def matterDriveGain : BackreactionAct → Nat
  | .regulate => 0
  | .pulse => 1

/-- Isolated Rideout–Sorkin birth extending `C` without adding past links. -/
def isolatedBirthPoset (C : CausalPoset) : CausalPoset :=
  birthPoset C (fun _ => false) (fun _ _ _ _ _ h => Bool.noConfusion h)

/-- **Bidirectional State↔Geometry Backreaction Step (`coupledBackreactionStep`):**
1. Causal geometry grows by one Rideout–Sorkin `SeqGrowthStep` (`isolatedBirthPoset`).
2. **Matter → Geometry backreaction:** `geomNext := s.geomMargin + 1 - backreactionDrive a`.
3. **Geometry → Matter backreaction:** when `geomNext < s.floor`, geometric collapse exerts
   drag `2` on matter reserve (`matterNext := s.matter + matterDriveGain a - geomDrag`). -/
def coupledBackreactionStep (s : CoupledMatterGeom) (a : BackreactionAct) : CoupledMatterGeom :=
  let geomNext := s.geomMargin + 1 - backreactionDrive a
  let geomDrag := match Nat.ble s.floor geomNext with | true => 0 | false => 2
  ⟨isolatedBirthPoset s.poset, s.matter + matterDriveGain a - geomDrag, geomNext, s.floor⟩

/-- **Frozen-Background Step (`frozenBackgroundStep`):**
Evaluates control action `a` while freezing background geometry (`geomMargin` and `poset` held
fixed, ignoring both matter→geometry backreaction and geometry→matter drag). -/
def frozenBackgroundStep (s : CoupledMatterGeom) (a : BackreactionAct) : CoupledMatterGeom :=
  ⟨s.poset, s.matter + matterDriveGain a, s.geomMargin, s.floor⟩

/-- Backreaction-aware admissibility guard: `regulate` is admissible inside geometric viability,
whereas `pulse` requires geometric headroom `floor + 3 ≤ geomMargin` to absorb backreaction. -/
def coupledAdmissible (s : CoupledMatterGeom) (a : BackreactionAct) : Prop :=
  match a with
  | .regulate => s.floor ≤ s.geomMargin
  | .pulse => s.floor + 3 ≤ s.geomMargin

/-- Backreaction-guarded dynamical process on `CoupledMatterGeom`. -/
def coupledProcess : Process CoupledMatterGeom BackreactionAct :=
  ⟨fun s a t => coupledAdmissible s a ∧ t = coupledBackreactionStep s a⟩

/-- Every admissible `coupledProcess` step preserves `CoupledViable` and extends `poset` by
`SeqGrowthStep`. -/
theorem coupled_backreaction_step_preserves {s t : CoupledMatterGeom} {a : BackreactionAct}
    (hStep : coupledProcess.step s a t) (hViable : CoupledViable s) :
    CoupledViable t ∧ SeqGrowthStep s.poset t.poset := by
  have hAdm : coupledAdmissible s a := hStep.1
  have hEq : t = coupledBackreactionStep s a := hStep.2
  rw [hEq]
  have hPoset : SeqGrowthStep s.poset (isolatedBirthPoset s.poset) :=
    birthPoset_step s.poset (fun _ => false) (fun _ _ _ _ _ h => Bool.noConfusion h)
  cases a with
  | regulate =>
    have hGeomEq : s.geomMargin + 1 - 1 = s.geomMargin := Naturals.add_sub_cancel s.geomMargin 1
    have hGeomLe : s.floor ≤ s.geomMargin + 1 - 1 := hGeomEq.symm ▸ hViable.2
    have hBle : Nat.ble s.floor (s.geomMargin + 1 - 1) = true :=
      (CoreHelpers.natBle_true_iff s.floor (s.geomMargin + 1 - 1)).mpr hGeomLe
    have hMatter : s.floor ≤ s.matter + 0 - (match Nat.ble s.floor (s.geomMargin + 1 - 1) with | true => 0 | false => 2) := by
      rw [hBle]
      exact hViable.1
    exact ⟨⟨hMatter, hGeomLe⟩, hPoset⟩
  | pulse =>
    have hHeadroom : s.floor + 3 ≤ s.geomMargin := hAdm
    have hAdd4 : 4 + s.floor ≤ s.geomMargin + 1 :=
      Nat.add_comm s.floor 4 ▸ Nat.add_le_add_right hHeadroom 1
    have hGeomLe : s.floor ≤ s.geomMargin + 1 - 4 := Naturals.le_sub_of_add_le hAdd4
    have hBle : Nat.ble s.floor (s.geomMargin + 1 - 4) = true :=
      (CoreHelpers.natBle_true_iff s.floor (s.geomMargin + 1 - 4)).mpr hGeomLe
    have hMatter : s.floor ≤ s.matter + 1 - (match Nat.ble s.floor (s.geomMargin + 1 - 4) with | true => 0 | false => 2) := by
      rw [hBle]
      exact Nat.le_succ_of_le hViable.1
    exact ⟨⟨hMatter, hGeomLe⟩, hPoset⟩

/-- **Bidirectional Backreaction Viability Preservation (`coupled_backreaction_preserves_viability`):**
Under `coupledProcess`, `CoupledViable` is `Becoming.Kernel.Modal.Closed` under `procStepRel` and
every `CoupledViable` state lies inside the `Becoming.Viability.Kernel` of `coupledProcess`. -/
theorem coupled_backreaction_preserves_viability :
    Closed (procStepRel coupledProcess) CoupledViable ∧
    (∀ s, CoupledViable s → Viability.Kernel coupledProcess CoupledViable s) := by
  have hInv : Invariant coupledProcess CoupledViable := fun _ _ _ hStep hs =>
    (coupled_backreaction_step_preserves hStep hs).1
  have hClosed : Closed (procStepRel coupledProcess) CoupledViable :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate coupledProcess CoupledViable CoupledViable :=
    ⟨fun _ hs => hs, hInv⟩
  exact ⟨hClosed, fun _ hs => hCert.kernel hs⟩

/-- Along any infinite `Becoming.Run coupledProcess` starting from a `CoupledViable` state,
viability holds at every future time `n`. -/
theorem coupled_backreaction_run_viable (r : Run coupledProcess)
    (hStart : CoupledViable (r.state 0)) (n : Nat) :
    CoupledViable (r.state n) :=
  Viability.Kernel.run r (coupled_backreaction_preserves_viability.2 (r.state 0) hStart) n

/-- Blind fixed-background controller that always picks `.pulse` to maximize `matterDriveGain`
under the false assumption of a frozen background. -/
def blindFixedBgController (_ : CoupledMatterGeom) : BackreactionAct :=
  .pulse

/-- Canonical thin-margin witness state `(matter := 2, geomMargin := 2, floor := 2)`. -/
def blindWitnessState : CoupledMatterGeom :=
  ⟨antichainPoset 1, 2, 2, 2⟩

/-- **Blind Fixed-Background Breakdown Countermodel (`blind_fixed_background_breaks_under_backreaction`):**
At `blindWitnessState`, `blindFixedBgController` succeeds on the frozen-background step
(`CoupledViable (frozenBackgroundStep blindWitnessState (blindFixedBgController blindWitnessState))`)
yet breaches the viability floor under true bidirectional state↔geometry coupling
(`¬ CoupledViable (coupledBackreactionStep blindWitnessState (blindFixedBgController blindWitnessState))`). -/
theorem blind_fixed_background_breaks_under_backreaction :
    CoupledViable blindWitnessState ∧
    CoupledViable (frozenBackgroundStep blindWitnessState (blindFixedBgController blindWitnessState)) ∧
    ¬ CoupledViable (coupledBackreactionStep blindWitnessState (blindFixedBgController blindWitnessState)) := by
  refine ⟨⟨Nat.le_refl 2, Nat.le_refl 2⟩, ⟨Nat.le_succ 2, Nat.le_refl 2⟩, ?_⟩
  intro hBad
  exact Nat.not_succ_le_zero 1 hBad.2

/-- **General Thin-Margin Fixed-Background Breach (`blind_fixed_background_general_breach`):**
For ANY coupled state `s` with positive floor `0 < s.floor`, `CoupledViable s`, and thin
geometric headroom `s.geomMargin < s.floor + 3`, the blind `.pulse` action passes on the frozen
background yet breaches `CoupledViable` under true bidirectional `coupledBackreactionStep`. -/
theorem blind_fixed_background_general_breach (s : CoupledMatterGeom)
    (hPos : 0 < s.floor) (hViable : CoupledViable s) (hThin : s.geomMargin < s.floor + 3) :
    CoupledViable (frozenBackgroundStep s .pulse) ∧
    ¬ CoupledViable (coupledBackreactionStep s .pulse) := by
  refine ⟨⟨Nat.le_succ_of_le hViable.1, hViable.2⟩, ?_⟩
  intro hBad
  have hGeom : s.floor ≤ s.geomMargin + 1 - 4 := hBad.2
  match Nat.lt_or_ge (s.geomMargin + 1) 4 with
  | .inl hLt =>
    have hZero : s.geomMargin + 1 - 4 = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
    have hZeroGe : s.floor ≤ 0 := hZero ▸ hGeom
    exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hPos hZeroGe)
  | .inr hGe =>
    have hAdd : s.floor + 4 ≤ (s.geomMargin + 1 - 4) + 4 := Nat.add_le_add_right hGeom 4
    have hCancel : (s.geomMargin + 1 - 4) + 4 = s.geomMargin + 1 := Naturals.sub_add_cancel hGe
    have hLe1 : (s.floor + 3) + 1 ≤ s.geomMargin + 1 := by
      rw [Nat.add_assoc s.floor 3 1]
      exact hCancel ▸ hAdd
    have hLe : s.floor + 3 ≤ s.geomMargin := le_of_add_le_add_right 1 hLe1
    exact Nat.not_le_of_lt hThin hLe

end CFP9DiscreteGaugeGravity

