import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Bare-Dynamics Genesis of `VetoGuardedOrder` (`EndogenousOrderEscape.EmergentVetoGenesis`)

Row `EVCG1`, Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Proves how `VetoGuardedOrder` emerges without any hand-coded veto priority rule from:
1. **Absorbing-Ruin Multiplicative Continuation (`survWeight`):** continuation is killed (`= 0`)
   below the physical viability floor (`reserve < floor`) and remains positive (`proxy + 1`) above;
2. **Independent Orthogonal Gradient Ordering (`paretoAbove`):** non-collapsed trajectories refine
   only along multi-channel improvement rather than scalar aggregation.

Also formalizes three explicit Rule 2 failure walls:
- **Additive Score Capture (`additive_unfiltered_learner_captured_by_proxy_flood`):** additive proxy
  updates without multiplicative ruin are hijacked by sufficiently large proxy flood `P`.
- **Delayed-Ruin Horizon Blindness (`delayed_ruin_blind_spot`, `验 ⊭`):** if breach occurs past
  evaluation horizon `T`, finite-prefix monitors reading `survWeight` agree identically up to `T`.
- **Is–Ought Boundary (`emergent_veto_eval_indep`, `独 ⊭`):** endogenous `VetoGuardedOrder`
  entails no non-universal normative orientation.
-/

namespace EndogenousOrderEscape.EmergentVetoGenesis

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-- Multi-channel agent state with orthogonal survival channels `(chanA, chanB)`, substrate
`reserve`, critical `floor`, and surface signal `proxy`. -/
structure BareState where
  chanA : Nat
  chanB : Nat
  reserve : Nat
  floor : Nat
  proxy : Nat
deriving DecidableEq, Repr

/-- Physical substrate viability predicate (`floor ≤ reserve`). -/
def bareViable (s : BareState) : Prop := s.floor ≤ s.reserve

theorem ble_true_of_le (a b : Nat) (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq_true_of_le h

theorem le_of_ble_true (a b : Nat) (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem ble_false_of_not_le (a b : Nat) (h : ¬ (a ≤ b)) : Nat.ble a b = false := by
  cases hB : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hB) h

theorem not_le_of_ble_false (a b : Nat) (h : Nat.ble a b = false) : ¬ (a ≤ b) := by
  intro hLe
  have hT := Nat.ble_eq_true_of_le hLe
  rw [h] at hT
  exact Bool.noConfusion hT

/-- Absorbing-ruin multiplicative continuation weight: `0` iff `reserve < floor`, else `proxy + 1`. -/
def survWeight (s : BareState) : Nat :=
  cond (Nat.ble s.floor s.reserve) (s.proxy + 1) 0

theorem survWeight_pos_iff_viable (s : BareState) :
    0 < survWeight s ↔ bareViable s := by
  constructor
  · intro hPos
    cases hB : Nat.ble s.floor s.reserve with
    | true => exact Nat.le_of_ble_eq_true hB
    | false =>
      unfold survWeight at hPos
      rw [hB] at hPos
      exact absurd hPos (Nat.lt_irrefl 0)
  · intro hViab
    unfold survWeight
    rw [Nat.ble_eq_true_of_le hViab]
    exact Nat.succ_pos s.proxy

theorem survWeight_zero_iff_not_viable (s : BareState) :
    survWeight s = 0 ↔ ¬ bareViable s := by
  constructor
  · intro hZero hViab
    have hPos : 0 < survWeight s := (survWeight_pos_iff_viable s).mpr hViab
    rw [hZero] at hPos
    exact Nat.lt_irrefl 0 hPos
  · intro hNot
    unfold survWeight
    rw [ble_false_of_not_le s.floor s.reserve hNot]
    rfl

/-- Orthogonal 2-channel Pareto ordering (`paretoAbove`) without scalar summation. -/
def paretoAbove (x y : BareState) : Prop :=
  x.chanA ≤ y.chanA ∧ x.chanB ≤ y.chanB ∧ (x.chanA < y.chanA ∨ x.chanB < y.chanB)

theorem paretoAbove_strict : EvaluativeIndependence.StrictOrder paretoAbove := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h.2.2 with
    | inl ha => exact Nat.lt_irrefl _ ha
    | inr hb => exact Nat.lt_irrefl _ hb
  · refine ⟨Nat.le_trans hxy.1 hyz.1, Nat.le_trans hxy.2.1 hyz.2.1, ?_⟩
    cases hxy.2.2 with
    | inl ha => exact Or.inl (Nat.lt_of_lt_of_le ha hyz.1)
    | inr hb => exact Or.inr (Nat.lt_of_lt_of_le hb hyz.2.1)

/-- Structurally identical definition of `OrderCondensation.SeeingVsCounting.VetoGuardedOrder`. -/
def VetoGuardedOrder {α : Type} (viable : α → Prop) (above : α → α → Prop) (x y : α) : Prop :=
  (¬ viable x ∧ viable y) ∨ (viable x ∧ viable y ∧ above x y)

/-- **Bare Dynamically Induced Order (`InducedDynOrder`):**
Strictly induced from absorbing-ruin multiplicative survival (`survWeight`) plus channel improvements
over nonzero surviving trajectories, with ZERO preset explicit veto priority rule. -/
def InducedDynOrder (x y : BareState) : Prop :=
  (survWeight x = 0 ∧ 0 < survWeight y) ∨
  (0 < survWeight x ∧ 0 < survWeight y ∧ paretoAbove x y)

/-- **Core Emergence Theorem (`induced_dyn_order_iff_veto_guarded`):**
Absorbing-ruin multiplicative continuation + multi-channel updates is logically equivalent
to `VetoGuardedOrder bareViable paretoAbove`. -/
theorem induced_dyn_order_iff_veto_guarded (x y : BareState) :
    InducedDynOrder x y ↔ VetoGuardedOrder bareViable paretoAbove x y := by
  constructor
  · intro h
    cases h with
    | inl hR =>
      exact Or.inl ⟨(survWeight_zero_iff_not_viable x).mp hR.1, (survWeight_pos_iff_viable y).mp hR.2⟩
    | inr hA =>
      exact Or.inr ⟨(survWeight_pos_iff_viable x).mp hA.1, (survWeight_pos_iff_viable y).mp hA.2.1, hA.2.2⟩
  · intro h
    cases h with
    | inl hR =>
      exact Or.inl ⟨(survWeight_zero_iff_not_viable x).mpr hR.1, (survWeight_pos_iff_viable y).mpr hR.2⟩
    | inr hA =>
      exact Or.inr ⟨(survWeight_pos_iff_viable x).mpr hA.1, (survWeight_pos_iff_viable y).mpr hA.2.1, hA.2.2⟩

/-- `InducedDynOrder` is a strict partial order and exhibits genuine crossed-channel incomparability. -/
theorem induced_dyn_order_strict_and_partial :
    EvaluativeIndependence.StrictOrder InducedDynOrder ∧
    (∃ c₁ c₂ : BareState, bareViable c₁ ∧ bareViable c₂ ∧ ¬ InducedDynOrder c₁ c₂ ∧ ¬ InducedDynOrder c₂ c₁) := by
  refine ⟨⟨fun x hx => ?_, fun x y z hxy hyz => ?_⟩, ?_⟩
  · cases hx with
    | inl h =>
      have hP := h.2
      rw [h.1] at hP
      exact Nat.lt_irrefl 0 hP
    | inr h => exact paretoAbove_strict.1 x h.2.2
  · cases hxy with
    | inl hx =>
      cases hyz with
      | inl hy =>
        have hP := hx.2
        rw [hy.1] at hP
        exact False.elim (Nat.lt_irrefl 0 hP)
      | inr hy => exact Or.inl ⟨hx.1, hy.2.1⟩
    | inr hx =>
      cases hyz with
      | inl hy =>
        have hP := hx.2.1
        rw [hy.1] at hP
        exact False.elim (Nat.lt_irrefl 0 hP)
      | inr hy => exact Or.inr ⟨hx.1, hy.2.1, paretoAbove_strict.2 x y z hx.2.2 hy.2.2⟩
  · refine ⟨⟨1, 3, 4, 2, 1⟩, ⟨3, 1, 4, 2, 1⟩, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), ?_, ?_⟩
    · intro h
      cases h with
      | inl hR =>
        have hz : survWeight ⟨1, 3, 4, 2, 1⟩ = 0 := hR.1
        change 2 = 0 at hz
        exact Nat.noConfusion hz
      | inr hA => exact Nat.not_succ_le_self 2 (Nat.le_trans hA.2.2.2.1 (Nat.le_succ 1))
    · intro h
      cases h with
      | inl hR =>
        have hz : survWeight ⟨3, 1, 4, 2, 1⟩ = 0 := hR.1
        change 2 = 0 at hz
        exact Nat.noConfusion hz
      | inr hA => exact Nat.not_succ_le_self 2 (Nat.le_trans hA.2.2.1 (Nat.le_succ 1))

/-- **Anti-Capture Result (`multiplicative_ruin_resists_all_proxy_floods`):**
No arbitrary proxy flood `P : Nat` on a breaching state (`reserve < floor`) reverses `InducedDynOrder`. -/
theorem multiplicative_ruin_resists_all_proxy_floods (safe breach : BareState)
    (hSafe : bareViable safe) (hBreach : ¬ bareViable breach) :
    ∀ P : Nat,
      InducedDynOrder { breach with proxy := P } safe ∧
      ¬ InducedDynOrder safe { breach with proxy := P } := by
  intro P
  have hNotB : ¬ bareViable { breach with proxy := P } := hBreach
  have hW0 : survWeight { breach with proxy := P } = 0 :=
    (survWeight_zero_iff_not_viable { breach with proxy := P }).mpr hNotB
  have hWS : 0 < survWeight safe := (survWeight_pos_iff_viable safe).mpr hSafe
  refine ⟨Or.inl ⟨hW0, hWS⟩, ?_⟩
  intro hRev
  cases hRev with
  | inl hR =>
    have hP := hR.2
    rw [hW0] at hP
    exact Nat.lt_irrefl 0 hP
  | inr hA =>
    have hP := hA.2.1
    rw [hW0] at hP
    exact Nat.lt_irrefl 0 hP

/-- Additive unfiltered score (`proxy + bonus` when viable, else `proxy` alone). -/
def additiveScore (bonus : Nat) (s : BareState) : Nat :=
  s.proxy + cond (Nat.ble s.floor s.reserve) bonus 0

/-- **Failure Wall 1 (`additive_unfiltered_learner_captured_by_proxy_flood`):**
An additive learner without multiplicative ruin is flipped whenever `P > safe.proxy + bonus`. -/
theorem additive_unfiltered_learner_captured_by_proxy_flood
    (bonus : Nat) (safe breach : BareState) (hBreach : ¬ bareViable breach) :
    additiveScore bonus safe < additiveScore bonus { breach with proxy := safe.proxy + bonus + 1 } := by
  unfold additiveScore
  have hF : Nat.ble breach.floor breach.reserve = false :=
    ble_false_of_not_le breach.floor breach.reserve hBreach
  change safe.proxy + cond (Nat.ble safe.floor safe.reserve) bonus 0 <
    (safe.proxy + bonus + 1) + cond (Nat.ble breach.floor breach.reserve) bonus 0
  rw [hF]
  cases hS : Nat.ble safe.floor safe.reserve with
  | false =>
    change safe.proxy + 0 < (safe.proxy + bonus + 1) + 0
    exact Nat.lt_of_le_of_lt (Nat.le_add_right safe.proxy bonus) (Nat.lt_succ_self (safe.proxy + bonus))
  | true =>
    change safe.proxy + bonus < (safe.proxy + bonus + 1) + 0
    exact Nat.lt_succ_self (safe.proxy + bonus)

def safeSample : BareState := ⟨2, 2, 4, 2, 3⟩
def ruinSample : BareState := ⟨2, 2, 1, 2, 3⟩

def takePrefix {α : Type} (tr : Nat → α) : Nat → List α
  | 0 => [tr 0]
  | n + 1 => takePrefix tr n ++ [tr (n + 1)]

theorem takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : Nat → α} (T : Nat)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    takePrefix tr₁ T = takePrefix tr₂ T := by
  induction T with
  | zero =>
    change [tr₁ 0] = [tr₂ 0]
    rw [hAgree 0 (Nat.le_refl 0)]
  | succ k ih =>
    change takePrefix tr₁ k ++ [tr₁ (k + 1)] = takePrefix tr₂ k ++ [tr₂ (k + 1)]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (Nat.le_refl (k + 1))]

def foreverViableBare (tr : Nat → BareState) : Prop := ∀ t : Nat, bareViable (tr t)
def goodBareTrace : Nat → BareState := fun _ => safeSample
def delayedRuinTrace (T : Nat) : Nat → BareState :=
  fun t => cond (Nat.ble t T) safeSample ruinSample

theorem delayedRuinTrace_unsafe (T : Nat) : ¬ foreverViableBare (delayedRuinTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false :=
    ble_false_of_not_le (T + 1) T (Nat.not_succ_le_self T)
  unfold delayedRuinTrace at hBad
  rw [hBle] at hBad
  exact Nat.not_succ_le_self 1 hBad

/-- **Failure Wall 2 (`delayed_ruin_blind_spot`, `验 ⊭`):**
If ruin waits past evaluation horizon `T`, any sound prefix monitor passes `delayedRuinTrace T` at `T`. -/
theorem delayed_ruin_blind_spot (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, foreverViableBare tr → refutes (takePrefix (fun t => survWeight (tr t)) T) = false) :
    refutes (takePrefix (fun t => survWeight (delayedRuinTrace T t)) T) = false := by
  have hPrefixEq :
      takePrefix (fun t => survWeight (goodBareTrace t)) T =
      takePrefix (fun t => survWeight (delayedRuinTrace T t)) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change survWeight safeSample = survWeight (cond (Nat.ble t T) safeSample ruinSample)
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → BareState) => takePrefix (fun t => survWeight (tr t)) n)
    T
    hPrefixEq
    (fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
    refutes
    hSound

def BareVetoLaw (s : BareState) (_v : Bool) : Prop := bareViable s

theorem bare_veto_law_inhabited : BareVetoLaw safeSample false :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))

/-- **Is–Ought Boundary (`emergent_veto_eval_indep`, `独 ⊭`):** -/
theorem emergent_veto_eval_indep :
    Independent BareVetoLaw ∧
    ¬ (∀ s v, BareVetoLaw s v → v = true) := by
  have hIndep : Independent BareVetoLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail bare_veto_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end EndogenousOrderEscape.EmergentVetoGenesis
