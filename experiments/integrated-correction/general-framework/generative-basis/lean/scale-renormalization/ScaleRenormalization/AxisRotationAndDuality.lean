import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.GrammarLaws
import ScaleRenormalization.RenormalizationCore

/-!
# ScaleRenormalization — Temporal Triad, Axis Rotation & Bidirectional Pass-Through (`ScaleRenormalization.AxisRotationAndDuality`)

Pure `0`-axiom (`[]`), `Init`-only module deriving the structural axes and cross-scale
axis-rotation theorems from `RenormalizationCore`:
1. **Past–Present–Future Triad & Temporal Folding:**
   `TimeReversible` makes `pastReach` and `reach` coincide; any `Closed` absorbing trap strictly
   breaks time reversibility (`absorbing_trap_breaks_reversibility`). Across `R : RGMorphism U₁ U₂`,
   `k`-step micro-histories fold into one macro `Present` step (`temporal_folding_micro_history_to_macro_present`).
2. **Structure–Dynamics Axis & Fast–Slow Axis Rotation (`axis_rotation_fast_dynamics_to_slow_structure`):**
   On a coupled `(slow, fast)` unfolding, `slow` is static Structure at the micro-step while
   `fast` is active Dynamics; under `stride = 2` renormalization `fastSlowRG`, the `fast` oscillation
   condenses into an invariant macro-Structure (`t.2 = x.2`) while `slow` rotates into active
   macro-Dynamics (`LivingDance`). Conversely, freezing the fast mode collapses macro-viability
   (`fast_lock_collapses_macro_structure`).
3. **Bidirectional Causality (`blind_top_down_imposition_breaks_micro_viability`):**
   A fiber-blind macro policy `π : Q → A` forcing a single action across conflicting micro-fibers
   necessarily breaks at least one micro-fiber's viability (`∀ π, ¬ Gfp ... ∨ ¬ Gfp ...`), whereas
   fiber-compatible downward gating preserves micro `LivingDance` (`compatible_bidirectional_preserves_living_dance`).
4. **Internal Observer Diagonal & Pigeonhole Wall (`internal_observer_diagonal_and_pigeonhole_wall`):**
   Directly invokes `Becoming.Kernel.Diagonal.{gap_unsaid, unfolding_unfolds}` and
   `Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded`.
-/

namespace ScaleRenormalization.AxisRotationAndDuality

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.Kernel.FiniteCounting
open ScaleRenormalization.RenormalizationCore

universe u v

/-! ## 1. Past–Present–Future Temporal Triad & Cross-Scale Temporal Folding -/

/-- Past reachability (`pastReach U s t`) holds iff `t` reaches `s` forward (`reach U t s`). -/
theorem pastReach_iff_reverse_reach {S : Type u} (U : Unfolding S) (s t : S) :
    pastReach U s t ↔ reach U t s := by
  constructor
  · intro hPast
    exact «所闭之逆».mp hPast
  · intro hFwd
    exact «所闭之逆».mpr hFwd

/-- A relational unfolding is time-reversible when every step has a reverse step. -/
def TimeReversible {S : Type u} (U : Unfolding S) : Prop :=
  ∀ x y, U.step x y → U.step y x

/-- Under time-reversibility, past reachability and future reachability coincide pointwise. -/
theorem reversible_past_eq_future {S : Type u} (U : Unfolding S)
    (hRev : TimeReversible U) (s t : S) :
    pastReach U s t ↔ reach U s t := by
  have hSymmReach : ∀ a b, reach U a b → reach U b a :=
    «所闭之对称» (R := U.step) hRev
  exact (pastReach_iff_reverse_reach U s t).trans ⟨fun h => hSymmReach t s h, fun h => hSymmReach s t h⟩

/-- Any transition from outside a `Closed` absorbing trap `L` into `L` breaks time-reversibility. -/
theorem absorbing_trap_breaks_reversibility {S : Type u} (U : Unfolding S)
    {L : S → Prop} (hClosed : Closed U.step L) {s t : S}
    (hStep : U.step s t) (hNot : ¬ L s) (hIn : L t) :
    ¬ TimeReversible U :=
  fun hRev => hNot (hClosed t hIn s (hRev s t hStep))

/-- **Cross-Scale Temporal Folding:**
Under `R : RGMorphism U₁ U₂`, a `R.stride`-step micro-history folds into a single atomic macro
present transition `U₂.step (R.proj s) (R.proj t)`. Under `ExactLifting`, macro future lifts to
micro future and any macro past `pastReach U₂ (R.proj t) (R.proj s₀)` lifts to a micro trajectory
from `s₀` into the fiber of `t`. -/
theorem temporal_folding_micro_history_to_macro_present {S₁ : Type u} {S₂ : Type v}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} (R : RGMorphism U₁ U₂)
    (hExact : ExactLifting R) :
    (∀ s t, stepPow U₁.step R.stride s t → U₂.step (R.proj s) (R.proj t)) ∧
    (∀ s q', reach U₂ (R.proj s) q' → ∃ t, reach U₁ s t ∧ R.proj t = q') ∧
    (∀ t s₀, pastReach U₂ (R.proj t) (R.proj s₀) →
      ∃ t', pastReach U₁ t' s₀ ∧ R.proj t' = R.proj t) := by
  have hLift : ∀ s q', reach U₂ (R.proj s) q' → ∃ t, reach U₁ s t ∧ R.proj t = q' := by
    intro s q' hReach₂
    have hPowLift : ∀ a b, reach U₂ a b →
        ∀ x, R.proj x = a → ∃ y, reach U₁ x y ∧ R.proj y = b := by
      intro a b hab
      exact hab (fun z => ∀ x, R.proj x = a → ∃ y, reach U₁ x y ∧ R.proj y = z)
        (fun p q hp hpq x hx => by
          obtain ⟨mid, hMidReach, hMidProj⟩ := hp x hx
          obtain ⟨nxt, hStepPow, hNxtProj⟩ := hExact mid q (hMidProj ▸ hpq)
          exact ⟨nxt, «所闭之传递» hMidReach (stepPow_implies_reach U₁ R.stride hStepPow), hNxtProj⟩)
        (fun x hx => ⟨x, «所闭之自反» U₁.step x, hx⟩)
    exact hPowLift (R.proj s) q' hReach₂ s rfl
  refine ⟨R.forward_sound, hLift, ?_⟩
  intro t s₀ hPast
  have hFwd : reach U₂ (R.proj s₀) (R.proj t) :=
    (pastReach_iff_reverse_reach U₂ (R.proj t) (R.proj s₀)).mp hPast
  obtain ⟨t', hReach', hProj'⟩ := hLift s₀ (R.proj t) hFwd
  exact ⟨t', (pastReach_iff_reverse_reach U₁ t' s₀).mpr hReach', hProj'⟩

/-! ## 2. Structure–Dynamics Axis & Fast–Slow Axis Rotation -/

/-- Non-stagnation (`LivingDance` dynamic half): from every reachable state, a distinct `phase`
value remains reachable. -/
def NonStagnant {S : Type u} {P : Type v} (step : S → S → Prop) (phase : S → P) (s : S) : Prop :=
  ∀ t, «所闭» step s t → ∃ u, «所闭» step t u ∧ phase u ≠ phase t

/-- Living Dance: eternal `Gfp` viability (Structure) joined with reachable phase change (Dynamics). -/
def LivingDance {S : Type u} {P : Type v} (step : S → S → Prop)
    (guard : S → Prop) (phase : S → P) (s : S) : Prop :=
  Gfp (guardBoxOp step guard) s ∧ NonStagnant step phase s

/-- Coupled fast–slow step on `(slow, fast) : Bool × Bool`:
when `fast = false`, `fast` flips to `true` while `slow` stays fixed (intra-block Structure);
when `fast = true`, `fast` resets to `false` while `slow` toggles. -/
def fastSlowStep (s t : Bool × Bool) : Prop :=
  match s.2 with
  | false => t = (s.1, true)
  | true => t = (!s.1, false)

def fastSlowUnfolding : Unfolding (Bool × Bool) :=
  ⟨fastSlowStep⟩

def macroSlowUnfolding : Unfolding Bool :=
  ⟨fun s t => t = !s⟩

theorem fastSlow_two_step_eq (x t : Bool × Bool) :
    stepPow fastSlowStep 2 x t ↔ t = (!x.1, x.2) := by
  constructor
  · rintro ⟨mid, h1, z, h2, hEq⟩
    subst hEq
    rcases x with ⟨s, b⟩
    cases b
    · have hm : mid = (s, true) := h1
      subst hm
      exact h2
    · have hm : mid = (!s, false) := h1
      subst hm
      exact h2
  · intro h
    subst h
    rcases x with ⟨s, b⟩
    cases b
    · exact ⟨(s, true), rfl, (!s, false), rfl, rfl⟩
    · exact ⟨(!s, false), rfl, (!s, true), rfl, rfl⟩

/-- `stride = 2` space–time RG morphism projecting `(slow, fast)` onto `slow`. -/
def fastSlowRG : RGMorphism fastSlowUnfolding macroSlowUnfolding where
  stride := 2
  stride_pos := Nat.zero_lt_succ 1
  proj x := x.1
  forward_sound x t hPow := by
    have ht := (fastSlow_two_step_eq x t).mp hPow
    subst ht
    rfl

theorem fastSlowRG_exactLifting : ExactLifting fastSlowRG := by
  intro x q' hStep
  have hq : q' = !x.1 := hStep
  subst hq
  exact ⟨(!x.1, x.2), (fastSlow_two_step_eq x (!x.1, x.2)).mpr rfl, rfl⟩

/-- **Fast–Slow Axis Rotation Theorem (`axis_rotation_fast_dynamics_to_slow_structure`):**
1. At the micro 1-step scale: `slow` is static Structure on intra-block steps (`x.2 = false → t.1 = x.1`)
   while `fast` always changes (`t.2 ≠ x.2`);
2. Across `fastSlowRG` (`stride = 2`): `fast` condenses into an invariant macro-Structure
   (`t.2 = x.2` across every 2-step block), `ExactLifting` holds, and `slow` rotates into active
   macro-Dynamics (`LivingDance macroSlowUnfolding.step (fun _ => True) id s`). -/
theorem axis_rotation_fast_dynamics_to_slow_structure :
    (∀ x t, fastSlowUnfolding.step x t → x.2 = false → t.1 = x.1) ∧
    (∀ x t, fastSlowUnfolding.step x t → t.2 ≠ x.2) ∧
    (∀ x t, stepPow fastSlowUnfolding.step fastSlowRG.stride x t → t.2 = x.2) ∧
    ExactLifting fastSlowRG ∧
    (∀ s : Bool, LivingDance macroSlowUnfolding.step (fun _ => True) (fun b => b) s) := by
  refine ⟨?_, ?_, ?_, fastSlowRG_exactLifting, ?_⟩
  · intro x t hStep hf
    have h1 : t = (x.1, true) := by simpa [fastSlowUnfolding, fastSlowStep, hf] using hStep
    subst h1
    rfl
  · intro x t hStep
    rcases x with ⟨s, b⟩
    cases b
    · have h1 : t = (s, true) := hStep
      subst h1
      intro hEq
      exact Bool.noConfusion hEq
    · have h1 : t = (!s, false) := hStep
      subst h1
      intro hEq
      exact Bool.noConfusion hEq
  · intro x t hPow
    have ht := (fastSlow_two_step_eq x t).mp hPow
    subst ht
    rfl
  · intro s
    constructor
    · refine ⟨fun _ => True, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, trivial⟩
    · intro t _
      refine ⟨!t, «缘在所闭» rfl, ?_⟩
      cases t <;> decide

/-- When the fast coordinate locks into a failing trap (`fast = false` freezes and fails renewal),
macro-viability collapses (`¬ Gfp`). -/
def lockedFastStep (s t : Bool × Bool) : Prop :=
  t = (s.1, false)

theorem fast_lock_collapses_macro_structure :
    let guard : Bool × Bool → Prop := fun x => x.2 = true
    ∀ s : Bool, ¬ Gfp (guardBoxOp lockedFastStep guard) (s, false) := by
  intro guard s ⟨K, hPost, hK⟩
  have hBad : guard (s, false) := (hPost (s, false) hK).1
  exact Bool.noConfusion hBad

/-! ## 3. Bidirectional Causality: Compatible Gating vs. Fiber-Blind Imposition -/

/-- Bidirectional scale loop pairing upward projection `proj` with macro-policy-controlled
downward step `gatedStep`. -/
structure BidirectionalScaleLoop (S : Type u) (Q : Type v) (A : Type u) where
  proj : S → Q
  gatedStep : (Q → A) → S → S → Prop
  guard : S → Prop
  phase : S → Bool

/-- When a macro-policy `π : Q → A` respects a closed invariant inside `L.guard` and drives
phase transitions along `L.gatedStep π`, downward gating preserves micro `LivingDance`. -/
theorem compatible_bidirectional_preserves_living_dance {S : Type u} {Q : Type v} {A : Type u}
    (L : BidirectionalScaleLoop S Q A) (π : Q → A) (K : S → Prop)
    (hWithin : ∀ s, K s → L.guard s)
    (hClosed : Closed (L.gatedStep π) K)
    (hFlip : ∀ s, K s → ∃ t, L.gatedStep π s t ∧ L.phase t ≠ L.phase s)
    {s : S} (hs : K s) :
    LivingDance (L.gatedStep π) L.guard L.phase s := by
  refine ⟨gfp_greatest ((postFixed_guardBoxOp_iff (L.gatedStep π) L.guard K).mpr ⟨hWithin, hClosed⟩) s hs, ?_⟩
  intro t hReach
  have htK : K t := hReach K (fun a b ha hab => hClosed a ha b hab) hs
  obtain ⟨u, hStep, hNe⟩ := hFlip t htK
  exact ⟨u, «缘在所闭» hStep, hNe⟩

/-- **Fiber-Blind Top-Down Imposition Wall (`blind_top_down_imposition_breaks_micro_viability`):**
When two micro-states `(true)` and `(false)` lie in the same macro-fiber `proj _ = ()` with
opposite action requirements (`a = true` vs. `a = false`), EVERY macro-policy `π : Unit → Bool`
drives at least one micro-fiber outside its viability guard in one step. -/
def conflictingFiberLoop : BidirectionalScaleLoop (Bool × Bool) Unit Bool where
  proj _ := ()
  gatedStep π s t := t = (s.1, π ())
  guard s := s.1 = s.2
  phase s := s.1

theorem blind_top_down_imposition_breaks_micro_viability :
    ∀ π : Unit → Bool,
      ¬ Gfp (guardBoxOp (conflictingFiberLoop.gatedStep π) conflictingFiberLoop.guard) (true, true) ∨
      ¬ Gfp (guardBoxOp (conflictingFiberLoop.gatedStep π) conflictingFiberLoop.guard) (false, false) :=
  fun π =>
    match hpi : π () with
    | false => Or.inl fun ⟨K, hPost, hK⟩ =>
      have hStep : conflictingFiberLoop.gatedStep π (true, true) (true, false) :=
        congrArg (fun b => (true, b)) hpi.symm
      have hNext : K (true, false) := (hPost (true, true) hK).2 (true, false) hStep
      have hGuard : conflictingFiberLoop.guard (true, false) := (hPost (true, false) hNext).1
      Bool.noConfusion hGuard
    | true => Or.inr fun ⟨K, hPost, hK⟩ =>
      have hStep : conflictingFiberLoop.gatedStep π (false, false) (false, true) :=
        congrArg (fun b => (false, b)) hpi.symm
      have hNext : K (false, true) := (hPost (false, false) hK).2 (false, true) hStep
      have hGuard : conflictingFiberLoop.guard (false, true) := (hPost (false, true) hNext).1
      Bool.noConfusion hGuard

/-! ## 4. Internal Observer-in-the-Loop: Diagonal & Pigeonhole Unclosability -/

/-- **Internal Observer Unclosability (`internal_observer_diagonal_and_pigeonhole_wall`):**
Combines `Becoming.Kernel.Diagonal.{gap_unsaid, unfolding_unfolds}` and
`Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded`:
1. Any self-indexed observer family `ψ` misses its shifted diagonal `gap f ψ`;
2. The open unfolding `unfolding` never returns to an earlier stage (`Unfolds.never_returns`);
3. Any bounded finite-code observer `J : Nat → Nat` (`< M`) collides on two distinct stages
   `i < j ≤ M`. -/
theorem internal_observer_diagonal_and_pigeonhole_wall
    {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    (hMoves : Moves same f) (ψ : A → A → B)
    (M : Nat) (J : Nat → Nat) (hBound : ∀ i, i ≤ M → J i < M) :
    ¬ Says same ψ (gap f ψ) ∧
    (∀ n k, ¬ ∀ g, Says Eq (unfolding (n + 1 + k)) g → Says Eq (unfolding n) g) ∧
    (∃ i j, i < j ∧ j ≤ M ∧ J i = J j) :=
  ⟨gap_unsaid hMoves ψ,
   fun n k => unfolding_unfolds.never_returns flip_moves n k,
   nat_pigeonhole_bounded M J hBound⟩

end ScaleRenormalization.AxisRotationAndDuality
