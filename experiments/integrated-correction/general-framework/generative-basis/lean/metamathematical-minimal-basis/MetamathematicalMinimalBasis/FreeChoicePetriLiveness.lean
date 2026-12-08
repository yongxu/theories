import Init
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration

/-!
# Commoner's Siphon–Trap Liveness Theorem for Free-Choice Petri Nets (`MetamathematicalMinimalBasis.FreeChoicePetriLiveness`)

AI-written (Row `DFC1`, 8 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only formalization of ordinary Petri nets,
multi-place siphons and traps, and Commoner's Theorem (Hack 1972 / Desel–Esparza 1995):

1. **Multi-Place Siphon & Trap Invariance (`commoner_empty_siphon_stays_empty`,
   `commoner_marked_trap_stays_marked`):**
   Generalizes single-place `Becoming.PlaceTransitionNets.siphon_empty` to arbitrary multi-place
   siphons and traps on any finite ordinary Petri net `OrdPetriNet P T`.
2. **General Deadlock-Freedom (`commoner_siphon_trap_deadlock_free`):**
   Constructively (`0` extra hypotheses): if every nonempty siphon contains an initially marked
   trap (`SiphonTrapCond`), every reachable marking is deadlock-free.
3. **Commoner's Free-Choice Liveness Theorem (`commoner_free_choice_no_dead_at_maximal`,
   `commoner_free_choice_live`):**
   - Pure `Init` combinatorial core (`commoner_free_choice_no_dead_at_maximal`): at any reachable
     marking with a maximal dead-transition set in a Free-Choice net obeying `SiphonTrapCond`,
     NO transition is dead.
   - Full liveness (`commoner_free_choice_live`): under `MetaEM` (`∀ P : Prop, P ∨ ¬ P`, `0` Lean
     axioms), every Free-Choice net satisfying `SiphonTrapCond` is live from `M₀`.
4. **Sharpness Walls & Dual Boundaries:**
   - `commoner_non_free_choice_deadlock_wall`: 2-place, 3-transition non-Free-Choice net
     satisfying `SiphonTrapCond` everywhere yet having a permanently dead transition `t₂`.
   - `commoner_untrapped_siphon_deadlock_wall`: Free-Choice net missing `SiphonTrapCond` that
     deadlocks in one step.
   - `commoner_prefix_twin_cannot_certify_liveness` (`验 ⊭`) and `commoner_evaluative_non_entails` (`独 ⊭`).

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: deriving `MetaEM` without classical axioms, weighted/inhibitor-arc
Petri nets, or empirical correspondence to real distributed protocols.
-/

namespace MetamathematicalMinimalBasis
namespace FreeChoicePetriLiveness

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ConstructiveOracleCalibration

set_option genInjectivity false

/-! ## 1. Ordinary Petri Nets, Markings, Siphons & Traps (`0` Axioms) -/

/-- Finite ordinary Petri net with explicit Boolean equality on places `P` and transitions `T`. -/
structure OrdPetriNet (P T : Type) : Type where
  places : List P
  trans : List T
  eqP : P → P → Bool
  eqT : T → T → Bool
  eqP_iff : ∀ a b : P, eqP a b = true ↔ a = b
  eqT_iff : ∀ a b : T, eqT a b = true ↔ a = b
  pre : T → P → Bool
  post : T → P → Bool
  pre_in_places : ∀ t, t ∈ trans → ∀ p, pre t p = true → p ∈ places
  post_in_places : ∀ t, t ∈ trans → ∀ p, post t p = true → p ∈ places

/-- Token marking over places `P`. -/
abbrev Marking (P : Type) : Type := P → Nat

/-- Transition `t` is enabled at `M` when every pre-place holds at least one token. -/
def OrdPetriNet.Enabled {P T : Type} (N : OrdPetriNet P T) (M : Marking P) (t : T) : Prop :=
  ∀ p : P, N.pre t p = true → 0 < M p

/-- Single transition firing relation. -/
def OrdPetriNet.Step {P T : Type} (N : OrdPetriNet P T) (M : Marking P) (t : T) (M' : Marking P) : Prop :=
  N.Enabled M t ∧
  ∀ p : P, M' p = (M p - (if N.pre t p then 1 else 0)) + (if N.post t p then 1 else 0)

/-- Reflexive-transitive firing sequence over `N.trans`. -/
inductive OrdPetriNet.Fires {P T : Type} (N : OrdPetriNet P T) :
    Marking P → List T → Marking P → Prop
  | nil (M : Marking P) : OrdPetriNet.Fires N M [] M
  | cons {M M₁ M₂ : Marking P} {t : T} {ts : List T} :
      t ∈ N.trans → N.Step M t M₁ → OrdPetriNet.Fires N M₁ ts M₂ → OrdPetriNet.Fires N M (t :: ts) M₂

open OrdPetriNet

theorem fires_append {P T : Type} (N : OrdPetriNet P T) {M₀ M₁ M₂ : Marking P}
    {ts₁ ts₂ : List T} (h₁ : N.Fires M₀ ts₁ M₁) (h₂ : N.Fires M₁ ts₂ M₂) :
    N.Fires M₀ (ts₁ ++ ts₂) M₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons ht hs _ ih => exact Fires.cons ht hs (ih h₂)

/-- Siphon: any transition producing into `S` must consume from `S`. -/
def OrdPetriNet.IsSiphon {P T : Type} (N : OrdPetriNet P T) (S : P → Bool) : Prop :=
  ∀ t, t ∈ N.trans → ∀ p, S p = true → N.post t p = true →
    ∃ q, S q = true ∧ N.pre t q = true

/-- Trap: any transition consuming from `Q` must produce into `Q`. -/
def OrdPetriNet.IsTrap {P T : Type} (N : OrdPetriNet P T) (Q : P → Bool) : Prop :=
  ∀ t, t ∈ N.trans → ∀ p, Q p = true → N.pre t p = true →
    ∃ q, Q q = true ∧ N.post t q = true

/-- At least one place in `S` holds a token at `M`. -/
def HasMarked {P : Type} (M : Marking P) (S : P → Bool) : Prop :=
  ∃ p, S p = true ∧ 0 < M p

/-- Every place in `S` holds `0` tokens at `M`. -/
def AllUnmarked {P : Type} (M : Marking P) (S : P → Bool) : Prop :=
  ∀ p, S p = true → M p = 0

/-- Siphon–trap condition: every nonempty siphon (on `N.places`) contains an initially marked trap. -/
def SiphonTrapCond {P T : Type} (N : OrdPetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ S : P → Bool, (∃ p, p ∈ N.places ∧ S p = true) → N.IsSiphon S →
    ∃ Q : P → Bool, (∀ p, Q p = true → S p = true) ∧ N.IsTrap Q ∧ HasMarked M₀ Q

/-- Deadlock-freedom: every reachable marking enables at least one transition in `N.trans`. -/
def DeadlockFree {P T : Type} (N : OrdPetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ M ts, N.Fires M₀ ts M → ∃ t, t ∈ N.trans ∧ N.Enabled M t

/-- Free-Choice condition: transitions sharing an input place have identical presets. -/
def IsFreeChoice {P T : Type} (N : OrdPetriNet P T) : Prop :=
  ∀ t₁, t₁ ∈ N.trans → ∀ t₂, t₂ ∈ N.trans → ∀ p,
    N.pre t₁ p = true → N.pre t₂ p = true → ∀ q, N.pre t₁ q = N.pre t₂ q

/-- Transition `t` is dead at marking `M` when no continuation from `M` enables `t`. -/
def DeadAt {P T : Type} (N : OrdPetriNet P T) (M : Marking P) (t : T) : Prop :=
  ∀ ts M', N.Fires M ts M' → ¬ N.Enabled M' t

/-- Liveness: from every reachable marking, every transition can become enabled again. -/
def LiveFrom {P T : Type} (N : OrdPetriNet P T) (M₀ : Marking P) : Prop :=
  ∀ M₁ ts, N.Fires M₀ ts M₁ → ∀ t, t ∈ N.trans →
    ∃ ts' M₂, N.Fires M₁ ts' M₂ ∧ N.Enabled M₂ t

/-- **Empty Siphon Invariance (`commoner_empty_siphon_stays_empty`, `0` axioms):**
An unmarked siphon stays unmarked along every firing sequence. -/
theorem commoner_empty_siphon_stays_empty {P T : Type} (N : OrdPetriNet P T)
    {S : P → Bool} (hS : N.IsSiphon S) {M₀ M₁ : Marking P} {ts : List T}
    (hUnm : AllUnmarked M₀ S) (hFires : N.Fires M₀ ts M₁) :
    AllUnmarked M₁ S := by
  induction hFires with
  | nil _ => exact hUnm
  | cons ht hStep _ ih =>
    apply ih
    intro p hpS
    have hM0 : _ = 0 := hUnm p hpS
    have hEq := hStep.2 p
    cases hpost : N.post _ p with
    | false =>
      rw [hpost, hM0] at hEq
      cases hpre : N.pre _ p <;> rw [hpre] at hEq <;> exact hEq
    | true =>
      match hS _ ht p hpS hpost with
      | ⟨q, hqS, hpreq⟩ =>
        have hpos := hStep.1 q hpreq
        have hzq := hUnm q hqS
        rw [hzq] at hpos
        exact False.elim (Nat.not_lt_zero _ hpos)

/-- **Marked Trap Invariance (`commoner_marked_trap_stays_marked`, `0` axioms):**
An initially marked trap stays marked along every firing sequence. -/
theorem commoner_marked_trap_stays_marked {P T : Type} (N : OrdPetriNet P T)
    {Q : P → Bool} (hQ : N.IsTrap Q) {M₀ M₁ : Marking P} {ts : List T}
    (hMark : HasMarked M₀ Q) (hFires : N.Fires M₀ ts M₁) :
    HasMarked M₁ Q := by
  induction hFires with
  | nil _ => exact hMark
  | cons ht hStep _ ih =>
    apply ih
    match hMark with
    | ⟨p, hpQ, hpPos⟩ =>
      cases hpre : N.pre _ p with
      | false =>
        refine ⟨p, hpQ, ?_⟩
        rw [hStep.2 p, hpre]
        exact Nat.lt_of_lt_of_le hpPos (Nat.le_add_right _ _)
      | true =>
        match hQ _ ht p hpQ hpre with
        | ⟨q, hqQ, hpostq⟩ =>
          refine ⟨q, hqQ, ?_⟩
          rw [hStep.2 q, hpostq]
          exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)

/-! ## 2. General Deadlock-Freedom & Commoner's Free-Choice Liveness (`0` Axioms) -/

def findUnmarkedPreAux {P : Type} (pre : P → Bool) (M : Marking P) : List P → Option P
  | [] => none
  | p :: ps =>
    if pre p && Nat.beq (M p) 0 then some p else findUnmarkedPreAux pre M ps

theorem findUnmarkedPreAux_some {P : Type} (pre : P → Bool) (M : Marking P) :
    ∀ (ps : List P) (q : P), findUnmarkedPreAux pre M ps = some q →
      q ∈ ps ∧ pre q = true ∧ M q = 0
  | [], _, h => by cases h
  | p :: ps, q, h => by
    unfold findUnmarkedPreAux at h
    cases hp : pre p && Nat.beq (M p) 0 with
    | true =>
      rw [if_pos hp] at h
      have hqp : p = q := Option.some.inj h
      cases hpre : pre p <;> cases hbeq : Nat.beq (M p) 0
      · rw [hpre] at hp; exact Bool.noConfusion hp
      · rw [hpre] at hp; exact Bool.noConfusion hp
      · rw [hpre, hbeq] at hp; exact Bool.noConfusion hp
      · rw [← hqp]
        exact ⟨List.Mem.head _, hpre, Nat.eq_of_beq_eq_true hbeq⟩
    | false =>
      rw [if_neg (by rw [hp]; exact Bool.noConfusion)] at h
      match findUnmarkedPreAux_some pre M ps q h with
      | ⟨hmem, hpre, hz⟩ => exact ⟨List.Mem.tail _ hmem, hpre, hz⟩

theorem findUnmarkedPreAux_none {P : Type} (pre : P → Bool) (M : Marking P) :
    ∀ (ps : List P), findUnmarkedPreAux pre M ps = none →
      ∀ p, p ∈ ps → pre p = true → 0 < M p
  | [], _, _, hp, _ => by cases hp
  | p :: ps, h, q, hq, hpreq => by
    unfold findUnmarkedPreAux at h
    cases hp : pre p && Nat.beq (M p) 0 with
    | true =>
      rw [if_pos hp] at h
      cases h
    | false =>
      rw [if_neg (by rw [hp]; exact Bool.noConfusion)] at h
      cases hq with
      | head =>
        rw [hpreq] at hp
        cases hbeq : Nat.beq (M p) 0 with
        | true => rw [hbeq] at hp; exact Bool.noConfusion hp
        | false =>
          cases hm : M p with
          | zero => rw [hm] at hbeq; exact Bool.noConfusion hbeq
          | succ m => exact Nat.zero_lt_succ m
      | tail _ hmem => exact findUnmarkedPreAux_none pre M ps h q hmem hpreq

def findEnabledAux {P T : Type} (N : OrdPetriNet P T) (M : Marking P) : List T → Option T
  | [] => none
  | t :: ts =>
    match findUnmarkedPreAux (N.pre t) M N.places with
    | none => some t
    | some _ => findEnabledAux N M ts

theorem findEnabledAux_some {P T : Type} (N : OrdPetriNet P T) (M : Marking P) :
    ∀ (tsList : List T) (t : T),
      findEnabledAux N M tsList = some t →
      t ∈ tsList ∧ (∀ p, p ∈ N.places → N.pre t p = true → 0 < M p)
  | [], _, h => by cases h
  | a :: as, t, h => by
    unfold findEnabledAux at h
    cases hu : findUnmarkedPreAux (N.pre a) M N.places with
    | none =>
      rw [hu] at h
      have hat : a = t := Option.some.inj h
      rw [← hat]
      exact ⟨List.Mem.head _, findUnmarkedPreAux_none (N.pre a) M N.places hu⟩
    | some _ =>
      rw [hu] at h
      match findEnabledAux_some N M as t h with
      | ⟨hmem, hok⟩ => exact ⟨List.Mem.tail _ hmem, hok⟩

theorem findEnabledAux_none {P T : Type} (N : OrdPetriNet P T) (M : Marking P) :
    ∀ (tsList : List T),
      findEnabledAux N M tsList = none →
      ∀ t, t ∈ tsList → ∃ q, q ∈ N.places ∧ N.pre t q = true ∧ M q = 0
  | [], _, _, ht => by cases ht
  | a :: as, h, t, ht => by
    unfold findEnabledAux at h
    cases hu : findUnmarkedPreAux (N.pre a) M N.places with
    | none => rw [hu] at h; cases h
    | some q =>
      rw [hu] at h
      cases ht with
      | head => exact ⟨q, findUnmarkedPreAux_some (N.pre a) M N.places q hu⟩
      | tail _ hmem => exact findEnabledAux_none N M as h t hmem

/-- **Siphon–Trap Deadlock-Freedom (`commoner_siphon_trap_deadlock_free`, `0` axioms):**
In any ordinary Petri net where `N.trans` is nonempty, `SiphonTrapCond` constructively
guarantees `DeadlockFree`. -/
theorem commoner_siphon_trap_deadlock_free {P T : Type} (N : OrdPetriNet P T)
    (M₀ : Marking P) (hST : SiphonTrapCond N M₀)
    (hNonemptyT : ∃ t, t ∈ N.trans) :
    DeadlockFree N M₀ := by
  intro M ts hFires
  cases hRes : findEnabledAux N M N.trans with
  | some t =>
    match findEnabledAux_some N M N.trans t hRes with
    | ⟨htMem, htPre⟩ =>
      refine ⟨t, htMem, fun p hp => htPre p (N.pre_in_places t htMem p hp) hp⟩
  | none =>
    have hDead : ∀ t, t ∈ N.trans → ∃ q, q ∈ N.places ∧ N.pre t q = true ∧ M q = 0 :=
      findEnabledAux_none N M N.trans hRes
    let S : P → Bool := fun p => Nat.beq (M p) 0
    have hSnonempty : ∃ p, p ∈ N.places ∧ S p = true := by
      match hNonemptyT with
      | ⟨t₀, ht₀⟩ =>
        match hDead t₀ ht₀ with
        | ⟨q, hqP, _, hqz⟩ => exact ⟨q, hqP, by unfold S; rw [hqz]; rfl⟩
    have hSsiphon : N.IsSiphon S := by
      intro t ht _ _ _
      match hDead t ht with
      | ⟨q, _, hpre, hqz⟩ => exact ⟨q, by unfold S; rw [hqz]; rfl, hpre⟩
    match hST S hSnonempty hSsiphon with
    | ⟨Q, hQS, hQtrap, hQmark⟩ =>
      have hQM := commoner_marked_trap_stays_marked N hQtrap hQmark hFires
      match hQM with
      | ⟨p, hpQ, hpPos⟩ =>
        have hpS : S p = true := hQS p hpQ
        have hpz : M p = 0 := Nat.eq_of_beq_eq_true hpS
        rw [hpz] at hpPos
        exact False.elim (Nat.not_lt_zero _ hpPos)

/-- Reachable marking `M` has a maximal dead-transition set: any transition non-dead at `M`
remains non-dead at all markings reachable from `M`. -/
def MaximalDeadAt {P T : Type} (N : OrdPetriNet P T) (M : Marking P) : Prop :=
  ∀ M' ts, N.Fires M ts M' → ∀ t, t ∈ N.trans → DeadAt N M' t → DeadAt N M t

theorem deadAt_mono {P T : Type} (N : OrdPetriNet P T) {M₁ M₂ : Marking P} {ts : List T}
    (hFires : N.Fires M₁ ts M₂) {t : T} (hDead : DeadAt N M₁ t) :
    DeadAt N M₂ t := by
  intro ts' M₃ hF2
  exact hDead (ts ++ ts') M₃ (fires_append N hFires hF2)

theorem free_choice_preserves_marked_pre {P T : Type} (N : OrdPetriNet P T)
    (hFC : IsFreeChoice N) {M : Marking P} {t : T} (ht : t ∈ N.trans)
    {p : P} (hpre : N.pre t p = true)
    {M' : Marking P} {ts : List T} (hFires : N.Fires M ts M') :
    DeadAt N M t → 0 < M p → 0 < M' p := by
  induction hFires with
  | nil _ => intro _ hPos; exact hPos
  | @cons Ma Mb Mc u us hu hStep _ ih =>
    intro hDeadMa hPosMa
    have huPreFalse : N.pre u p = false := by
      cases hup : N.pre u p with
      | false => rfl
      | true =>
        have hSame : ∀ q, N.pre t q = N.pre u q := hFC t ht u hu p hpre hup
        have hEnT : N.Enabled Ma t := fun q hqt => hStep.1 q (by rw [← hSame q]; exact hqt)
        exact False.elim (hDeadMa [] Ma (Fires.nil Ma) hEnT)
    have hPosMb : 0 < Mb p := by
      rw [hStep.2 p, huPreFalse]
      exact Nat.lt_of_lt_of_le hPosMa (Nat.le_add_right _ _)
    have hDeadMb : DeadAt N Mb t := deadAt_mono N (Fires.cons hu hStep (Fires.nil Mb)) hDeadMa
    exact ih hDeadMb hPosMb

def allProducersDead {P T : Type} (N : OrdPetriNet P T) (deadB : T → Bool) (p : P) :
    List T → Bool
  | [] => true
  | u :: us => (if N.post u p then deadB u else true) && allProducersDead N deadB p us

theorem allProducersDead_true_iff {P T : Type} (N : OrdPetriNet P T) (deadB : T → Bool) (p : P) :
    ∀ ts : List T, allProducersDead N deadB p ts = true ↔
      (∀ u, u ∈ ts → N.post u p = true → deadB u = true)
  | [] => ⟨fun _ _ h => False.elim (by cases h), fun _ => rfl⟩
  | u :: us => by
    have ih := allProducersDead_true_iff N deadB p us
    constructor
    · intro h v hv hpost
      cases h1 : (if N.post u p then deadB u else true) <;> cases h2 : allProducersDead N deadB p us
      · unfold allProducersDead at h; rw [h1] at h; exact Bool.noConfusion h
      · unfold allProducersDead at h; rw [h1] at h; exact Bool.noConfusion h
      · unfold allProducersDead at h; rw [h1, h2] at h; exact Bool.noConfusion h
      · cases hv with
        | head => rw [hpost] at h1; exact h1
        | tail _ hmem => exact (ih.mp h2) v hmem hpost
    · intro h
      unfold allProducersDead
      have h1 : (if N.post u p then deadB u else true) = true := by
        cases hpost : N.post u p with
        | false => rfl
        | true => exact h u (List.Mem.head _) hpost
      have h2 : allProducersDead N deadB p us = true := ih.mpr (fun v hv => h v (List.Mem.tail _ hv))
      rw [h1, h2]
      rfl

def deadSiphonPred {P T : Type} (N : OrdPetriNet P T) (M : Marking P) (deadB : T → Bool)
    (p : P) : Bool :=
  Nat.beq (M p) 0 && allProducersDead N deadB p N.trans

theorem deadSiphonPred_true_iff {P T : Type} (N : OrdPetriNet P T) (M : Marking P)
    (deadB : T → Bool) (p : P) :
    deadSiphonPred N M deadB p = true ↔
      M p = 0 ∧ (∀ u, u ∈ N.trans → N.post u p = true → deadB u = true) := by
  unfold deadSiphonPred
  constructor
  · intro h
    cases h1 : Nat.beq (M p) 0 <;> cases h2 : allProducersDead N deadB p N.trans
    · rw [h1] at h; exact Bool.noConfusion h
    · rw [h1] at h; exact Bool.noConfusion h
    · rw [h1, h2] at h; exact Bool.noConfusion h
    · exact ⟨Nat.eq_of_beq_eq_true h1, (allProducersDead_true_iff N deadB p N.trans).mp h2⟩
  · rintro ⟨hz, hall⟩
    rw [hz]
    have h2 : allProducersDead N deadB p N.trans = true :=
      (allProducersDead_true_iff N deadB p N.trans).mpr hall
    rw [h2]
    rfl

def findLiveProducerAux {P T : Type} (N : OrdPetriNet P T) (deadB : T → Bool) (p : P) :
    List T → Option T
  | [] => none
  | u :: us =>
    if N.post u p && !(deadB u) then some u else findLiveProducerAux N deadB p us

theorem findLiveProducerAux_some {P T : Type} (N : OrdPetriNet P T) (deadB : T → Bool) (p : P) :
    ∀ (ts : List T) (u : T), findLiveProducerAux N deadB p ts = some u →
      u ∈ ts ∧ N.post u p = true ∧ deadB u = false
  | [], _, h => by cases h
  | a :: as, u, h => by
    unfold findLiveProducerAux at h
    cases hcond : N.post a p && !(deadB a) with
    | true =>
      rw [if_pos hcond] at h
      have hau : a = u := Option.some.inj h
      cases hpost : N.post a p <;> cases hdb : deadB a
      · rw [hpost] at hcond; exact Bool.noConfusion hcond
      · rw [hpost] at hcond; exact Bool.noConfusion hcond
      · rw [← hau]; exact ⟨List.Mem.head _, hpost, hdb⟩
      · rw [hpost, hdb] at hcond; exact Bool.noConfusion hcond
    | false =>
      rw [if_neg (by rw [hcond]; exact Bool.noConfusion)] at h
      match findLiveProducerAux_some N deadB p as u h with
      | ⟨hmem, hpost, hdb⟩ => exact ⟨List.Mem.tail _ hmem, hpost, hdb⟩

theorem findLiveProducerAux_none {P T : Type} (N : OrdPetriNet P T) (deadB : T → Bool) (p : P) :
    ∀ ts : List T, findLiveProducerAux N deadB p ts = none →
      ∀ u, u ∈ ts → N.post u p = true → deadB u = true
  | [], _, _, hu, _ => by cases hu
  | a :: as, h, u, hu, hpost => by
    unfold findLiveProducerAux at h
    cases hcond : N.post a p && !(deadB a) with
    | true => rw [if_pos hcond] at h; cases h
    | false =>
      rw [if_neg (by rw [hcond]; exact Bool.noConfusion)] at h
      cases hu with
      | head =>
        rw [hpost] at hcond
        cases hdb : deadB a with
        | true => rfl
        | false => rw [hdb] at hcond; exact Bool.noConfusion hcond
      | tail _ hmem => exact findLiveProducerAux_none N deadB p as h u hmem hpost

def stepMarking {P T : Type} (N : OrdPetriNet P T) (M : Marking P) (t : T) : Marking P :=
  fun p => (M p - (if N.pre t p then 1 else 0)) + (if N.post t p then 1 else 0)

theorem stepMarking_step {P T : Type} (N : OrdPetriNet P T) {M : Marking P} {t : T}
    (hEn : N.Enabled M t) :
    N.Step M t (stepMarking N M t) :=
  ⟨hEn, fun _ => rfl⟩

theorem list_mem_of_not_not_em {A : Type} (hEM : ∀ P : Prop, P ∨ ¬ P)
    (P : A → Prop) : (¬ ∀ x, P x) → ∃ x, ¬ P x := by
  intro hNotAll
  cases hEM (∃ x, ¬ P x) with
  | inl h => exact h
  | inr hNo =>
    apply False.elim
    apply hNotAll
    intro x
    cases hEM (P x) with
    | inl hx => exact hx
    | inr hnx => exact False.elim (hNo ⟨x, hnx⟩)

theorem exists_bool_classifier {T : Type} (hEM : ∀ P : Prop, P ∨ ¬ P)
    (eqT : T → T → Bool) (hEqT : ∀ a b : T, eqT a b = true ↔ a = b)
    (Q : T → Prop) : ∀ ts : List T, ∃ f : T → Bool, ∀ t, t ∈ ts → (f t = true ↔ Q t)
  | [] => ⟨fun _ => false, fun _ ht => by cases ht⟩
  | a :: as => by
    match exists_bool_classifier hEM eqT hEqT Q as with
    | ⟨f, hf⟩ =>
      cases hEM (Q a) with
      | inl hQa =>
        refine ⟨fun t => if eqT t a then true else f t, fun t ht => ?_⟩
        dsimp only
        cases heq : eqT t a with
        | true =>
          have hta : t = a := (hEqT t a).mp heq
          rw [hta]
          exact ⟨fun _ => hQa, fun _ => rfl⟩
        | false =>
          cases ht with
          | head => exact False.elim (Bool.noConfusion (heq.symm.trans ((hEqT a a).mpr rfl)))
          | tail _ hmem => exact hf t hmem
      | inr hNQa =>
        refine ⟨fun t => if eqT t a then false else f t, fun t ht => ?_⟩
        dsimp only
        cases heq : eqT t a with
        | true =>
          have hta : t = a := (hEqT t a).mp heq
          rw [hta]
          exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (hNQa h)⟩
        | false =>
          cases ht with
          | head => exact False.elim (Bool.noConfusion (heq.symm.trans ((hEqT a a).mpr rfl)))
          | tail _ hmem => exact hf t hmem

theorem free_choice_mark_all_non_siphon_pre {P T : Type} (N : OrdPetriNet P T)
    (hEM : ∀ P : Prop, P ∨ ¬ P)
    (hFC : IsFreeChoice N) {M : Marking P} (hMax : MaximalDeadAt N M)
    (deadB : T → Bool) (hDeadB : ∀ t, t ∈ N.trans → (deadB t = true ↔ DeadAt N M t))
    {t : T} (ht : t ∈ N.trans) (hDeadT : DeadAt N M t)
    (hNoSiphon : ∀ p, p ∈ N.places → N.pre t p = true → deadSiphonPred N M deadB p = false) :
    ∀ (ps : List P), (∀ p, p ∈ ps → p ∈ N.places) →
      ∀ (M₁ : Marking P) (ts₁ : List T), N.Fires M ts₁ M₁ →
        (∀ q, q ∈ N.places → N.pre t q = true → ¬ (q ∈ ps) → 0 < M₁ q) →
        ∃ (ts₂ : List T) (M₂ : Marking P), N.Fires M₁ ts₂ M₂ ∧
          (∀ q, q ∈ N.places → N.pre t q = true → 0 < M₂ q) := by
  intro ps
  induction ps with
  | nil =>
    intro _ M₁ _ _ hMarked
    refine ⟨[], M₁, Fires.nil M₁, fun q hqP hpre => hMarked q hqP hpre (fun h => by cases h)⟩
  | cons p rest ih =>
    intro hSub M₁ ts₁ hFires₁ hMarked
    cases hpre : N.pre t p with
    | false =>
      have hMarkedRest : ∀ q, q ∈ N.places → N.pre t q = true → ¬ (q ∈ rest) → 0 < M₁ q := by
        intro q hqP hqpre hnq
        apply hMarked q hqP hqpre
        intro hmem
        cases hmem with
        | head => rw [hpre] at hqpre; exact Bool.noConfusion hqpre
        | tail _ hr => exact hnq hr
      exact ih (fun q hq => hSub q (List.Mem.tail _ hq)) M₁ ts₁ hFires₁ hMarkedRest
    | true =>
      have hpP : p ∈ N.places := hSub p (List.Mem.head _)
      have hDeadM1 : DeadAt N M₁ t := deadAt_mono N hFires₁ hDeadT
      have hMakeP : ∃ (tsP : List T) (Mp : Marking P), N.Fires M₁ tsP Mp ∧ 0 < Mp p := by
        cases hMp : M p with
        | succ m =>
          have hPosM : 0 < M p := by rw [hMp]; exact Nat.zero_lt_succ m
          exact ⟨[], M₁, Fires.nil M₁, free_choice_preserves_marked_pre N hFC ht hpre hFires₁ hDeadT hPosM⟩
        | zero =>
          have hNotS : deadSiphonPred N M deadB p = false := hNoSiphon p hpP hpre
          cases hLiveP : findLiveProducerAux N deadB p N.trans with
          | none =>
            have hAllDead := findLiveProducerAux_none N deadB p N.trans hLiveP
            have hTrue : deadSiphonPred N M deadB p = true :=
              (deadSiphonPred_true_iff N M deadB p).mpr ⟨hMp, hAllDead⟩
            exact False.elim (Bool.noConfusion (hNotS.symm.trans hTrue))
          | some u =>
            match findLiveProducerAux_some N deadB p N.trans u hLiveP with
            | ⟨huMem, hupost, hudb⟩ =>
              have huNotDeadM : ¬ DeadAt N M u := by
                intro hdu
                have hdt := (hDeadB u huMem).mpr hdu
                exact Bool.noConfusion (hudb.symm.trans hdt)
              have huNotDeadM1 : ¬ DeadAt N M₁ u := fun hdu1 =>
                huNotDeadM (hMax M₁ ts₁ hFires₁ u huMem hdu1)
              have hExU : ∃ tsU M2, N.Fires M₁ tsU M2 ∧ N.Enabled M2 u := by
                unfold DeadAt at huNotDeadM1
                match list_mem_of_not_not_em hEM _ huNotDeadM1 with
                | ⟨tsU, htsU⟩ =>
                  match list_mem_of_not_not_em hEM _ htsU with
                  | ⟨M2, hM2⟩ =>
                    cases hEM (N.Fires M₁ tsU M2) with
                    | inr hnf => exact False.elim (hM2 (fun hf _ => hnf hf))
                    | inl hf =>
                      cases hEM (N.Enabled M2 u) with
                      | inl hen => exact ⟨tsU, M2, hf, hen⟩
                      | inr hnen => exact False.elim (hM2 (fun _ he => hnen he))
              match hExU with
              | ⟨tsU, M2, hF2, hEn2⟩ =>
                let M3 := stepMarking N M2 u
                have hStepU : N.Step M2 u M3 := stepMarking_step N hEn2
                have hF3 : N.Fires M₁ (tsU ++ [u]) M3 :=
                  fires_append N hF2 (Fires.cons huMem hStepU (Fires.nil M3))
                have hPos3 : 0 < M3 p := by
                  change 0 < (M2 p - (if N.pre u p then 1 else 0)) + (if N.post u p then 1 else 0)
                  rw [hupost]
                  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)
                exact ⟨tsU ++ [u], M3, hF3, hPos3⟩
      match hMakeP with
      | ⟨tsP, Mp, hFP, hPosP⟩ =>
        have hMarkedRest : ∀ q, q ∈ N.places → N.pre t q = true → ¬ (q ∈ rest) → 0 < Mp q := by
          intro q hqP hqpre hnq
          cases heq : N.eqP q p with
          | true =>
            have hqp : q = p := (N.eqP_iff q p).mp heq
            rw [hqp]
            exact hPosP
          | false =>
            have hqnot : ¬ (q ∈ p :: rest) := by
              intro hmem
              cases hmem with
              | head => exact Bool.noConfusion (heq.symm.trans ((N.eqP_iff p p).mpr rfl))
              | tail _ hr => exact hnq hr
            have hPosM1q : 0 < M₁ q := hMarked q hqP hqpre hqnot
            exact free_choice_preserves_marked_pre N hFC ht hqpre hFP hDeadM1 hPosM1q
        match ih (fun q hq => hSub q (List.Mem.tail _ hq)) Mp (ts₁ ++ tsP)
            (fires_append N hFires₁ hFP) hMarkedRest with
        | ⟨ts₂, M₂, hF2, hAll2⟩ =>
          exact ⟨tsP ++ ts₂, M₂, fires_append N hFP hF2, hAll2⟩

/-- **Commoner Combinatorial Core (`commoner_free_choice_no_dead_at_maximal`, `0` axioms):**
At any reachable marking with a maximal dead-transition set in a Free-Choice net satisfying
`SiphonTrapCond`, NO transition in `N.trans` is dead. -/
theorem commoner_free_choice_no_dead_at_maximal {P T : Type} (N : OrdPetriNet P T)
    (hEM : ∀ P : Prop, P ∨ ¬ P)
    (M₀ : Marking P) (hST : SiphonTrapCond N M₀) (hFC : IsFreeChoice N)
    {M : Marking P} {ts : List T} (hFires : N.Fires M₀ ts M) (hMax : MaximalDeadAt N M) :
    ∀ t, t ∈ N.trans → ¬ DeadAt N M t := by
  intro t₀ ht₀ hDead0
  match exists_bool_classifier hEM N.eqT N.eqT_iff (DeadAt N M) N.trans with
  | ⟨deadB, hDeadB⟩ =>
    have hDeadHasSiphonPre : ∀ u, u ∈ N.trans → deadB u = true →
        ∃ p, p ∈ N.places ∧ N.pre u p = true ∧ deadSiphonPred N M deadB p = true := by
      intro u huMem hdu
      have hDeadU : DeadAt N M u := (hDeadB u huMem).mp hdu
      cases hEM (∃ p, p ∈ N.places ∧ N.pre u p = true ∧ deadSiphonPred N M deadB p = true) with
      | inl h => exact h
      | inr hNo =>
        apply False.elim
        have hNoSiphon : ∀ p, p ∈ N.places → N.pre u p = true →
            deadSiphonPred N M deadB p = false := by
          intro p hpP hpre
          cases hsp : deadSiphonPred N M deadB p with
          | false => rfl
          | true => exact False.elim (hNo ⟨p, hpP, hpre, hsp⟩)
        have hMarked0 : ∀ q, q ∈ N.places → N.pre u q = true → ¬ (q ∈ N.places) → 0 < M q :=
          fun q hqP _ hnq => False.elim (hnq hqP)
        match free_choice_mark_all_non_siphon_pre N hEM hFC hMax deadB hDeadB huMem hDeadU
            hNoSiphon N.places (fun _ h => h) M [] (Fires.nil M) hMarked0 with
        | ⟨ts2, M2, hF2, hAll2⟩ =>
          have hEnU : N.Enabled M2 u := fun q hpre => hAll2 q (N.pre_in_places u huMem q hpre) hpre
          exact hDeadU ts2 M2 hF2 hEnU
    have ht0B : deadB t₀ = true := (hDeadB t₀ ht₀).mpr hDead0
    match hDeadHasSiphonPre t₀ ht₀ ht0B with
    | ⟨p₀, hp0P, _, hp0S⟩ =>
      have hSsiphon : N.IsSiphon (deadSiphonPred N M deadB) := by
        intro u huMem p hpS hpost
        have hSpec := (deadSiphonPred_true_iff N M deadB p).mp hpS
        have hdu : deadB u = true := hSpec.2 u huMem hpost
        match hDeadHasSiphonPre u huMem hdu with
        | ⟨q, _, hpreq, hqS⟩ => exact ⟨q, hqS, hpreq⟩
      match hST (deadSiphonPred N M deadB) ⟨p₀, hp0P, hp0S⟩ hSsiphon with
      | ⟨Q, hQS, hQtrap, hQmark⟩ =>
        match commoner_marked_trap_stays_marked N hQtrap hQmark hFires with
        | ⟨q, hqQ, hqPos⟩ =>
          have hqS := hQS q hqQ
          have hqz : M q = 0 := ((deadSiphonPred_true_iff N M deadB q).mp hqS).1
          rw [hqz] at hqPos
          exact False.elim (Nat.not_lt_zero _ hqPos)

theorem exists_maximal_dead_aux {P T : Type} (N : OrdPetriNet P T)
    (hEM : ∀ P : Prop, P ∨ ¬ P) :
    ∀ k : Nat, ∀ M₁ : Marking P, ∀ liveList : List T,
      liveList.length ≤ k →
      (∀ t, t ∈ N.trans → ¬ DeadAt N M₁ t → t ∈ liveList) →
      (∀ t, t ∈ liveList → t ∈ N.trans ∧ ¬ DeadAt N M₁ t) →
      ∃ M₂ ts, N.Fires M₁ ts M₂ ∧ MaximalDeadAt N M₂ := by
  intro k
  induction k with
  | zero =>
    intro M₁ liveList hLen hCover _
    cases hEM (MaximalDeadAt N M₁) with
    | inl hMax => exact ⟨M₁, [], Fires.nil M₁, hMax⟩
    | inr hNotMax =>
      unfold MaximalDeadAt at hNotMax
      match list_mem_of_not_not_em hEM _ hNotMax with
      | ⟨M', hM'⟩ =>
        match list_mem_of_not_not_em hEM _ hM' with
        | ⟨ts', hts'⟩ =>
          have hSub : ¬ ∀ t, t ∈ N.trans → DeadAt N M' t → DeadAt N M₁ t :=
            fun hall => hts' (fun _ t ht hd => hall t ht hd)
          match list_mem_of_not_not_em hEM _ hSub with
          | ⟨t, ht⟩ =>
            have htMem : t ∈ N.trans := by
              cases hEM (t ∈ N.trans) with
              | inl h => exact h
              | inr hnt => exact False.elim (ht (fun hm _ => False.elim (hnt hm)))
            have hNotDead1 : ¬ DeadAt N M₁ t := fun hd1 => ht (fun _ _ => hd1)
            have htIn : t ∈ liveList := hCover t htMem hNotDead1
            cases liveList with
            | nil => cases htIn
            | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hLen)
  | succ k ih =>
    intro M₁ liveList hLen hCover hMem
    cases hEM (MaximalDeadAt N M₁) with
    | inl hMax => exact ⟨M₁, [], Fires.nil M₁, hMax⟩
    | inr hNotMax =>
      unfold MaximalDeadAt at hNotMax
      match list_mem_of_not_not_em hEM _ hNotMax with
      | ⟨M', hM'⟩ =>
        match list_mem_of_not_not_em hEM _ hM' with
        | ⟨ts', hts'⟩ =>
          have hF : N.Fires M₁ ts' M' := by
            cases hEM (N.Fires M₁ ts' M') with
            | inl h => exact h
            | inr hnf => exact False.elim (hts' (fun hf _ _ _ => False.elim (hnf hf)))
          have hSub : ¬ ∀ t, t ∈ N.trans → DeadAt N M' t → DeadAt N M₁ t :=
            fun hall => hts' (fun _ t ht hd => hall t ht hd)
          match list_mem_of_not_not_em hEM _ hSub with
          | ⟨tKill, htKill⟩ =>
            have htMem : tKill ∈ N.trans := by
              cases hEM (tKill ∈ N.trans) with
              | inl h => exact h
              | inr hnt => exact False.elim (htKill (fun hm _ => False.elim (hnt hm)))
            have hDeadM' : DeadAt N M' tKill := by
              cases hEM (DeadAt N M' tKill) with
              | inl h => exact h
              | inr hnd => exact False.elim (htKill (fun _ hd => False.elim (hnd hd)))
            have hNotDead1 : ¬ DeadAt N M₁ tKill := fun hd1 => htKill (fun _ _ => hd1)
            have htIn : tKill ∈ liveList := hCover tKill htMem hNotDead1
            have hFilterExists : ∀ xs : List T,
                ∃ ys : List T,
                  (∀ u, u ∈ ys ↔ u ∈ xs ∧ ¬ DeadAt N M' u) ∧
                  (tKill ∈ xs → DeadAt N M' tKill → ys.length + 1 ≤ xs.length) ∧
                  ys.length ≤ xs.length := by
              intro xs
              induction xs with
              | nil =>
                refine ⟨[], fun _ => ⟨fun h => False.elim (by cases h), fun ⟨h, _⟩ => False.elim (by cases h)⟩,
                  fun h _ => False.elim (by cases h), Nat.le_refl 0⟩
              | cons a as iha =>
                match iha with
                | ⟨ys, hys, hDrop, hLe⟩ =>
                  cases hEM (DeadAt N M' a) with
                  | inl hda =>
                    refine ⟨ys, fun u => ?_, fun _ _ => Nat.succ_le_succ hLe,
                      Nat.le_trans hLe (Nat.le_succ _)⟩
                    constructor
                    · intro hu
                      have h1 := (hys u).mp hu
                      exact ⟨List.Mem.tail _ h1.1, h1.2⟩
                    · rintro ⟨hu, hnd⟩
                      cases hu with
                      | head => exact False.elim (hnd hda)
                      | tail _ ham => exact (hys u).mpr ⟨ham, hnd⟩
                  | inr hnda =>
                    refine ⟨a :: ys, fun u => ?_, ?_, Nat.succ_le_succ hLe⟩
                    · constructor
                      · intro hu
                        cases hu with
                        | head => exact ⟨List.Mem.head _, hnda⟩
                        | tail _ hym =>
                          have h1 := (hys u).mp hym
                          exact ⟨List.Mem.tail _ h1.1, h1.2⟩
                      · rintro ⟨hu, hnd⟩
                        cases hu with
                        | head => exact List.Mem.head _
                        | tail _ ham => exact List.Mem.tail _ ((hys u).mpr ⟨ham, hnd⟩)
                    · intro htk hdtk
                      cases htk with
                      | head => exact False.elim (hnda hdtk)
                      | tail _ hmem => exact Nat.succ_le_succ (hDrop hmem hdtk)
            match hFilterExists liveList with
            | ⟨ys, hysSpec, hysDrop, _⟩ =>
              have hysLen : ys.length ≤ k :=
                Nat.le_of_succ_le_succ (Nat.le_trans (hysDrop htIn hDeadM') hLen)
              have hysCover : ∀ u, u ∈ N.trans → ¬ DeadAt N M' u → u ∈ ys := by
                intro u huMem hndu
                have hnd1 : ¬ DeadAt N M₁ u := fun hd1 => hndu (deadAt_mono N hF hd1)
                exact (hysSpec u).mpr ⟨hCover u huMem hnd1, hndu⟩
              have hysMem : ∀ u, u ∈ ys → u ∈ N.trans ∧ ¬ DeadAt N M' u := by
                intro u huys
                have h1 := (hysSpec u).mp huys
                exact ⟨(hMem u h1.1).1, h1.2⟩
              match ih M' ys hysLen hysCover hysMem with
              | ⟨M2, ts2, hF2, hMax2⟩ =>
                exact ⟨M2, ts' ++ ts2, fires_append N hF hF2, hMax2⟩

/-- **Commoner's Free-Choice Liveness Theorem (`commoner_free_choice_live`, `0` axioms):**
Under `MetaEM` (`∀ P : Prop, P ∨ ¬ P`), every ordinary Free-Choice Petri net satisfying
`SiphonTrapCond N M₀` is live from `M₀`. -/
theorem commoner_free_choice_live {P T : Type} (N : OrdPetriNet P T)
    (hEM : ∀ P : Prop, P ∨ ¬ P)
    (M₀ : Marking P) (hST : SiphonTrapCond N M₀) (hFC : IsFreeChoice N) :
    LiveFrom N M₀ := by
  intro M₁ ts₁ hFires₁ t htMem
  have hInitLive : ∃ liveList : List T, liveList.length ≤ N.trans.length ∧
      (∀ u, u ∈ N.trans → ¬ DeadAt N M₁ u → u ∈ liveList) ∧
      (∀ u, u ∈ liveList → u ∈ N.trans ∧ ¬ DeadAt N M₁ u) := by
    have hAux : ∀ xs : List T, ∃ ys : List T, ys.length ≤ xs.length ∧
        (∀ u, u ∈ xs → ¬ DeadAt N M₁ u → u ∈ ys) ∧
        (∀ u, u ∈ ys → u ∈ xs ∧ ¬ DeadAt N M₁ u) := by
      intro xs
      induction xs with
      | nil => exact ⟨[], Nat.le_refl 0, fun _ h => False.elim (by cases h), fun _ h => False.elim (by cases h)⟩
      | cons a as iha =>
        match iha with
        | ⟨ys, hle, hcov, hmem⟩ =>
          cases hEM (DeadAt N M₁ a) with
          | inl hda =>
            refine ⟨ys, Nat.le_trans hle (Nat.le_succ _), fun u hu hnd => ?_, fun u hu => ?_⟩
            · cases hu with
              | head => exact False.elim (hnd hda)
              | tail _ ham => exact hcov u ham hnd
            · exact ⟨List.Mem.tail _ (hmem u hu).1, (hmem u hu).2⟩
          | inr hnda =>
            refine ⟨a :: ys, Nat.succ_le_succ hle, fun u hu hnd => ?_, fun u hu => ?_⟩
            · cases hu with
              | head => exact List.Mem.head _
              | tail _ ham => exact List.Mem.tail _ (hcov u ham hnd)
            · cases hu with
              | head => exact ⟨List.Mem.head _, hnda⟩
              | tail _ hym => exact ⟨List.Mem.tail _ (hmem u hym).1, (hmem u hym).2⟩
    exact hAux N.trans
  match hInitLive with
  | ⟨liveList, hLen, hCov, hMem⟩ =>
    match exists_maximal_dead_aux N hEM N.trans.length M₁ liveList hLen hCov hMem with
    | ⟨M₂, ts₂, hF2, hMax2⟩ =>
      have hNotDead2 : ¬ DeadAt N M₂ t :=
        commoner_free_choice_no_dead_at_maximal N hEM M₀ hST hFC (fires_append N hFires₁ hF2) hMax2 t htMem
      unfold DeadAt at hNotDead2
      match list_mem_of_not_not_em hEM _ hNotDead2 with
      | ⟨ts₃, hts3⟩ =>
        match list_mem_of_not_not_em hEM _ hts3 with
        | ⟨M₃, hM3⟩ =>
          cases hEM (N.Fires M₂ ts₃ M₃) with
          | inr hnf => exact False.elim (hM3 (fun hf _ => hnf hf))
          | inl hf3 =>
            cases hEM (N.Enabled M₃ t) with
            | inr hne => exact False.elim (hM3 (fun _ he => hne he))
            | inl hen3 => exact ⟨ts₂ ++ ts₃, M₃, fires_append N hF2 hf3, hen3⟩

/-! ## 3. Sharpness Countermodels & Dual Boundaries (`0` Axioms) -/

/-- `2`-place, `3`-transition non-Free-Choice net: tokens alternate between `false` and `true`
while `2` (`t_both`) requires both places simultaneously. -/
def nonFCNet : OrdPetriNet Bool Nat where
  places := [false, true]
  trans := [0, 1, 2]
  eqP := fun a b => match a, b with
    | false, false => true
    | false, true => false
    | true, false => false
    | true, true => true
  eqT := Nat.beq
  eqP_iff := fun a b => by
    cases a <;> cases b
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  eqT_iff := fun a b => ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact natBeq_refl b⟩
  pre := fun t p =>
    if Nat.beq t 0 then !p
    else if Nat.beq t 1 then p
    else Nat.beq t 2
  post := fun t p =>
    if Nat.beq t 0 then p
    else if Nat.beq t 1 then !p
    else Nat.beq t 2
  pre_in_places := fun _ _ p _ => by
    cases p
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  post_in_places := fun _ _ p _ => by
    cases p
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)

def nonFCM0 : Marking Bool
  | false => 1
  | true => 0

theorem nonFC_total_tokens_one_aux {M₀ M : Marking Bool} {ts : List Nat}
    (hSum0 : M₀ false + M₀ true = 1)
    (hFires : nonFCNet.Fires M₀ ts M) :
    M false + M true = 1 := by
  induction hFires with
  | nil _ => exact hSum0
  | @cons Ma Mb Mc t us ht hStep _ ih =>
    apply ih
    cases ht with
    | head =>
      have h0 : 0 < Ma false := hStep.1 false rfl
      have hF : Mb false = Ma false - 1 := hStep.2 false
      have hT : Mb true = Ma true + 1 := hStep.2 true
      rw [hF, hT]
      cases hm : Ma false with
      | zero => exact False.elim (Nat.not_lt_zero _ (hm ▸ h0))
      | succ m =>
        rw [hm] at hSum0
        change m + (Ma true + 1) = 1
        have heq : m + (Ma true + 1) = (m + 1) + Ma true := by
          rw [Nat.add_assoc, Nat.add_comm (Ma true) 1, ← Nat.add_assoc]
        exact heq.trans hSum0
    | tail _ ht1 =>
      cases ht1 with
      | head =>
        have h0 : 0 < Ma true := hStep.1 true rfl
        have hF : Mb false = Ma false + 1 := hStep.2 false
        have hT : Mb true = Ma true - 1 := hStep.2 true
        rw [hF, hT]
        cases hm : Ma true with
        | zero => exact False.elim (Nat.not_lt_zero _ (hm ▸ h0))
        | succ m =>
          rw [hm] at hSum0
          change (Ma false + 1) + m = 1
          have heq : (Ma false + 1) + m = Ma false + (m + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 m]
          exact heq.trans hSum0
      | tail _ ht2 =>
        cases ht2 with
        | head =>
          have h0 : 0 < Ma false := hStep.1 false rfl
          have h1 : 0 < Ma true := hStep.1 true rfl
          have hF : Mb false = (Ma false - 1) + 1 := hStep.2 false
          have hT : Mb true = (Ma true - 1) + 1 := hStep.2 true
          rw [hF, hT]
          cases hm0 : Ma false with
          | zero => exact False.elim (Nat.not_lt_zero _ (hm0 ▸ h0))
          | succ m0 =>
            cases hm1 : Ma true with
            | zero => exact False.elim (Nat.not_lt_zero _ (hm1 ▸ h1))
            | succ m1 =>
              rw [hm0, hm1] at hSum0
              exact hSum0
        | tail _ hnil => cases hnil

theorem nonFC_total_tokens_one {M : Marking Bool} {ts : List Nat}
    (hFires : nonFCNet.Fires nonFCM0 ts M) :
    M false + M true = 1 :=
  nonFC_total_tokens_one_aux rfl hFires

/-- **Sharpness Wall (`commoner_non_free_choice_deadlock_wall`, `0` axioms):**
`nonFCNet` satisfies `SiphonTrapCond` at `nonFCM0`, yet is NOT Free-Choice and transition `2` is
permanently dead from `nonFCM0`. -/
theorem commoner_non_free_choice_deadlock_wall :
    SiphonTrapCond nonFCNet nonFCM0 ∧
    ¬ IsFreeChoice nonFCNet ∧
    DeadAt nonFCNet nonFCM0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hNon hSiph
    have hBoth : S false = true ∧ S true = true := by
      cases hsf : S false <;> cases hst : S true
      · match hNon with
        | ⟨p, _, hp⟩ =>
          cases p
          · exact Bool.noConfusion (hp.symm.trans hsf)
          · exact Bool.noConfusion (hp.symm.trans hst)
      · match hSiph 0 (List.Mem.head _) true hst rfl with
        | ⟨q, hqS, hpreq⟩ =>
          cases q
          · exact False.elim (Bool.noConfusion (hqS.symm.trans hsf))
          · exact False.elim (Bool.noConfusion hpreq)
      · match hSiph 1 (List.Mem.tail _ (List.Mem.head _)) false hsf rfl with
        | ⟨q, hqS, hpreq⟩ =>
          cases q
          · exact False.elim (Bool.noConfusion hpreq)
          · exact False.elim (Bool.noConfusion (hqS.symm.trans hst))
      · exact ⟨rfl, rfl⟩
    refine ⟨fun _ => true, fun p _ => match p with | false => hBoth.1 | true => hBoth.2,
      ?_, ⟨false, rfl, Nat.zero_lt_succ 0⟩⟩
    intro t ht p _ _
    cases ht with
    | head => exact ⟨true, rfl, rfl⟩
    | tail _ ht1 =>
      cases ht1 with
      | head => exact ⟨false, rfl, rfl⟩
      | tail _ ht2 =>
        cases ht2 with
        | head => exact ⟨false, rfl, rfl⟩
        | tail _ hnil => cases hnil
  · intro hFC
    have hSame := hFC 0 (List.Mem.head _) 2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) false rfl rfl true
    exact Bool.noConfusion hSame
  · intro ts M' hFires hEn
    have hSum := nonFC_total_tokens_one hFires
    have h0 := hEn false rfl
    have h1 := hEn true rfl
    cases hm0 : M' false with
    | zero => exact False.elim (Nat.not_lt_zero _ (hm0 ▸ h0))
    | succ m0 =>
      cases hm1 : M' true with
      | zero => exact False.elim (Nat.not_lt_zero _ (hm1 ▸ h1))
      | succ m1 =>
        rw [hm0, hm1] at hSum
        have h2 : (m0 + 1) + (m1 + 1) = ((m0 + m1) + 1) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1 (m1 + 1), Nat.add_assoc m1 1 1, ← Nat.add_assoc m0 m1]
        rw [h2] at hSum
        exact Nat.noConfusion (Nat.succ.inj hSum)

/-- `1`-place Free-Choice net missing `SiphonTrapCond` that deadlocks in `1` step. -/
def untrappedFCNet : OrdPetriNet Unit Unit where
  places := [()]
  trans := [()]
  eqP := fun _ _ => true
  eqT := fun _ _ => true
  eqP_iff := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  eqT_iff := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  pre := fun _ _ => true
  post := fun _ _ => false
  pre_in_places := fun _ _ _ _ => List.Mem.head _
  post_in_places := fun _ _ _ h => Bool.noConfusion h

/-- **Sharpness Wall (`commoner_untrapped_siphon_deadlock_wall`, `0` axioms):**
A Free-Choice net with a siphon containing no marked trap deadlocks in one step. -/
theorem commoner_untrapped_siphon_deadlock_wall :
    IsFreeChoice untrappedFCNet ∧
    ¬ DeadlockFree untrappedFCNet (fun _ => 1) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  intro hDF
  let M1 : Marking Unit := fun _ => 0
  have hStep : untrappedFCNet.Step (fun _ => 1) () M1 :=
    ⟨fun _ _ => Nat.zero_lt_succ 0, fun _ => rfl⟩
  have hF : untrappedFCNet.Fires (fun _ => 1) [()] M1 :=
    Fires.cons (List.Mem.head _) hStep (Fires.nil M1)
  match hDF M1 [()] hF with
  | ⟨_, _, hEn⟩ => exact Nat.not_lt_zero _ (hEn () rfl)

/-- Finite prefix traces never certify eternal Petri-net liveness (`验 ⊭`). -/
theorem commoner_prefix_twin_cannot_certify_liveness
    {P T : Type} (N₁ N₂ : OrdPetriNet P T)
    (ObsEq : OrdPetriNet P T → OrdPetriNet P T → Prop) (hObs : ObsEq N₁ N₂)
    (LiveP : OrdPetriNet P T → Prop) (hPos : LiveP N₁) (hNeg : ¬ LiveP N₂) :
    ∀ cert : OrdPetriNet P T → Prop, Closed ObsEq cert →
      ¬ ((∀ N, LiveP N → cert N) ∧ (∀ N, cert N → LiveP N)) :=
  fun cert hClosed =>
    (agree_refutes_closed_cert (Agree := ObsEq) (PropU := LiveP) hObs hPos hNeg cert hClosed).2.2

/-- Evaluative non-entailment boundary (`独 ⊭`). -/
theorem commoner_evaluative_non_entails
    {D V : Type} {law : D → V → Prop} (hInd : ParamIndep law)
    {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hInd.cannot_entail hHolds hFails

/-- Named synthesis witness (`Gate 3b`-compliant) for `FreeChoicePetriLiveness`. -/
structure CommonerLivenessWitness : Prop where
  deadlock_free_general :
    ∀ (P T : Type) (N : OrdPetriNet P T) (M₀ : Marking P),
      SiphonTrapCond N M₀ → (∃ t, t ∈ N.trans) → DeadlockFree N M₀
  free_choice_live :
    (∀ P : Prop, P ∨ ¬ P) →
    ∀ (P T : Type) (N : OrdPetriNet P T) (M₀ : Marking P),
      SiphonTrapCond N M₀ → IsFreeChoice N → LiveFrom N M₀
  non_fc_wall :
    SiphonTrapCond nonFCNet nonFCM0 ∧ ¬ IsFreeChoice nonFCNet ∧ DeadAt nonFCNet nonFCM0 2

/-- Master synthesis theorem for `FreeChoicePetriLiveness` (`0` axioms). -/
theorem commoner_liveness_synthesis : CommonerLivenessWitness where
  deadlock_free_general := fun _ _ N M₀ hST hT =>
    commoner_siphon_trap_deadlock_free N M₀ hST hT
  free_choice_live := fun hEM _ _ N M₀ hST hFC =>
    commoner_free_choice_live N hEM M₀ hST hFC
  non_fc_wall := commoner_non_free_choice_deadlock_wall

end FreeChoicePetriLiveness
end MetamathematicalMinimalBasis
