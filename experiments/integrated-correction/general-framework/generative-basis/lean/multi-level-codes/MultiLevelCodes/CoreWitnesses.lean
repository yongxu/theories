import MultiLevelCodes.CoreTheory

/-!
# Multi-Level Lock-In, Cheap-Talk Collapse & Evaluative Independence (`MultiLevelCodes.CoreWitnesses`)

Split leaf for `MultiLevelCodes.Core`.
-/

namespace MultiLevelCodes.Core

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.EvaluativeIndependence
open Generative

universe u v w

/-! ## Section 4: Evolutionary Lock-In, Strategic Collapse, Probe Recovery, & Open Non-Sealing -/

/-! ### 4a. Evolutionary Lock-In & Imposition Walls (`Becoming.SharedCodes` join) -/

inductive RedundantForm where
  | f0
  | f1
  | f2

/-- **Consensus Persistence at a Non-Canonical Form (`shared_code_lockin_preserves_redundancy`):**
Joining `Becoming.SharedCodes.all_agree_rest`: once all agents agree on the third form `f2`
(strictly distinct from canonical forms `f0` and `f1`), mutual hearing stays locked at `f2` forever. -/
theorem shared_code_lockin_preserves_redundancy
    {I M : Type u} [DecidableEq I] [DecidableEq M]
    (adopt : (M → RedundantForm) → (M → RedundantForm) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat} {m : M}
    (hLocked : ∀ i j, r.state n i m = RedundantForm.f2 ∧ r.state n j m = RedundantForm.f2)
    (k : Nat) (i : I) :
    r.state (n + k) i m = RedundantForm.f2 ∧
    RedundantForm.f2 ≠ RedundantForm.f0 ∧
    RedundantForm.f2 ≠ RedundantForm.f1 :=
  ⟨(SharedCodes.all_agree_rest r (fun i j => (hLocked i j).1.trans (hLocked i j).2.symm) k i).trans
     (hLocked i i).1,
   fun h => RedundantForm.noConfusion h,
   fun h => RedundantForm.noConfusion h⟩

/-- **Over-Coarse Imposition Needs External Preservation (`overcoarse_imposition_loses_and_needs_outside`):**
Joins `Becoming.SharedCodes.impose_loses_iff` and `Becoming.SharedCodes.outside_needed`: starting
from pre-imposition state `X` separating `m` and `m'` at agent `i` (`X i m ≠ X i m'`), imposing a
coarse code `c` (`c m = c m'`) immediately erases that distinction in `SharedCodes.impose c X`;
in ANY run `r` reaching that imposed post-state at step `n` (insiders `G` and outsiders `¬ G` both
holding `SharedCodes.impose c X`), every agent preserves `r.state (n + k) h m = r.state (n + k) h m'`
for all future steps `k`. -/
theorem overcoarse_imposition_loses_and_needs_outside
    {I M F : Type u} [DecidableEq I] [DecidableEq M]
    (adopt : (M → F) → (M → F) → M → Bool)
    (r : Run (SharedCodes.process adopt)) {n : Nat}
    {G : I → Bool} {c : M → F} {X : I → M → F} {i : I} {m m' : M}
    (hDist : X i m ≠ X i m') (hMerged : c m = c m')
    (hImp : ∀ j, G j = true → r.state n j = SharedCodes.impose c X j)
    (hOut : ∀ j, G j = false → r.state n j = SharedCodes.impose c X j)
    (k : Nat) (h : I) :
    SharedCodes.Loses X (SharedCodes.impose c X) i m m' ∧
    r.state (n + k) h m = c m ∧
    r.state (n + k) h m' = c m' ∧
    r.state (n + k) h m = r.state (n + k) h m' :=
  have hm : r.state (n + k) h m = c m :=
    SharedCodes.outside_needed r
      (fun j hj => congrFun (hImp j hj) m)
      (fun j hj => congrFun (hOut j hj) m) k h
  have hm' : r.state (n + k) h m' = c m' :=
    SharedCodes.outside_needed r
      (fun j hj => congrFun (hImp j hj) m')
      (fun j hj => congrFun (hOut j hj) m') k h
  ⟨SharedCodes.impose_loses_iff.mpr ⟨hDist, hMerged⟩,
   hm, hm', hm.trans (hMerged.trans hm'.symm)⟩

/-- Explicit non-vacuity witness for `overcoarse_imposition_loses_and_needs_outside` via
`SharedCodes.hearingRun`. -/
theorem overcoarse_imposition_witness (k : Nat) (h : Bool) :
    let X : Bool → Bool → Bool := fun _ b => b
    let c : Bool → Bool := fun _ => false
    let r := SharedCodes.hearingRun (I := Bool) (M := Bool) (F := Bool) SharedCodes.always
      (SharedCodes.impose c X) (fun _ => ⟨false, false, false⟩)
    SharedCodes.Loses X (SharedCodes.impose c X) false false true ∧
    r.state k h false = r.state k h true :=
  let X : Bool → Bool → Bool := fun _ b => b
  let c : Bool → Bool := fun _ => false
  let r := SharedCodes.hearingRun (I := Bool) (M := Bool) (F := Bool) SharedCodes.always
    (SharedCodes.impose c X) (fun _ => ⟨false, false, false⟩)
  have hRes := overcoarse_imposition_loses_and_needs_outside (G := fun _ => true)
    (c := c) (X := X) (i := false) (m := false) (m' := true)
    SharedCodes.always r (n := 0) Bool.noConfusion rfl
    (fun _ _ => rfl) (fun _ hj => Bool.noConfusion hj) k h
  ⟨hRes.1, (Nat.zero_add k) ▸ hRes.2.2.2⟩

/-! ### 4b. Discrete `0`-Axiom Crawford–Sobel Strategic Cheap-Talk Collapse on `State3` -/

/-- Three discrete states `{0, 1, 2}` avoiding `Fin` extensionality axioms. -/
inductive State3 where
  | s0
  | s1
  | s2

def State3.toNat : State3 → Nat
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

theorem state3_toNat_inj : ∀ {a b : State3}, a.toNat = b.toNat → a = b
  | .s0, .s0, _ => rfl
  | .s1, .s1, _ => rfl
  | .s2, .s2, _ => rfl
  | .s0, .s1, h => absurd h (by decide)
  | .s0, .s2, h => absurd h (by decide)
  | .s1, .s0, h => absurd h (by decide)
  | .s1, .s2, h => absurd h (by decide)
  | .s2, .s0, h => absurd h (by decide)
  | .s2, .s1, h => absurd h (by decide)

/-- Symmetric natural-number absolute difference and squared distance (zero subtraction truncation). -/
def natDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def distSq (a b : Nat) : Nat :=
  natDiff a b * natDiff a b

/-- Total receiver quadratic loss across the `send`-fiber of message `m`. -/
def fiberLoss3 {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (send : State3 → Sig) (m : Sig) (a : State3) : Nat :=
  (if eqSig (send .s0) m then distSq 0 a.toNat else 0) +
  (if eqSig (send .s1) m then distSq 1 a.toNat else 0) +
  (if eqSig (send .s2) m then distSq 2 a.toNat else 0)

/-- Receiver best-response on every sent message. -/
def ReceiverBR3 {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (send : State3 → Sig) (act : Sig → State3) : Prop :=
  ∀ s a' : State3, fiberLoss3 eqSig send (send s) (act (send s)) ≤ fiberLoss3 eqSig send (send s) a'

/-- Sender incentive compatibility with upward bias `bias : Nat`. -/
def SenderIC3 {Sig : Type u} (send : State3 → Sig) (act : Sig → State3) (bias : Nat) : Prop :=
  ∀ s s' : State3, distSq (s.toNat + bias) (act (send s)).toNat ≤ distSq (s.toNat + bias) (act (send s')).toNat

def eqState3 : State3 → State3 → Bool
  | .s0, .s0 => true
  | .s0, .s1 => false
  | .s0, .s2 => false
  | .s1, .s0 => false
  | .s1, .s1 => true
  | .s1, .s2 => false
  | .s2, .s0 => false
  | .s2, .s1 => false
  | .s2, .s2 => true

theorem eqState3_iff : ∀ x y : State3, eqState3 x y = true ↔ x = y
  | .s0, .s0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s1, .s1 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s2, .s2 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .s0, .s1 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s0, .s2 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s1, .s0 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s1, .s2 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s2, .s0 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩
  | .s2, .s1 => ⟨fun h => Bool.noConfusion h, fun h => State3.noConfusion h⟩

/-- **Aligned Communication Achieves Full Resolution (`aligned_full_revelation_equilibrium`):**
When `bias = 0`, truthful signaling (`send = id`, `act = id`) is an exact signaling equilibrium. -/
theorem aligned_full_revelation_equilibrium :
    ReceiverBR3 eqState3 id id ∧ SenderIC3 id id 0 := by
  constructor
  · intro s a'
    cases s <;> cases a' <;> decide
  · intro s s'
    cases s <;> cases s' <;> decide

theorem natDiff_zero_right : ∀ b : Nat, natDiff b 0 = b
  | 0 => rfl
  | _ + 1 => rfl

theorem natDiff_one_right : ∀ {b : Nat}, 1 ≤ b → natDiff b 1 = b - 1
  | 0, hb => absurd hb (Nat.not_lt_of_ge (Nat.zero_le 0))
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem natDiff_two_right : ∀ {b : Nat}, 2 ≤ b → natDiff b 2 = b - 2
  | 0, hb => absurd hb (nat_ne_of_lt (Nat.succ_pos 1) |> fun _ => by decide)
  | 1, hb => absurd hb (by decide)
  | 2, _ => rfl
  | _ + 3, _ => rfl

theorem sq_lt_succ_sq (k : Nat) : k * k < (k + 1) * (k + 1) := by
  have hExp : (k + 1) * (k + 1) = k * k + (k + (k + 1)) := by
    calc (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := Nat.succ_mul k (k + 1)
      _ = (k * k + k * 1) + (k + 1) := by rw [Nat.mul_add]
      _ = k * k + (k + (k + 1)) := by rw [Nat.mul_one, Nat.add_assoc]
  rw [hExp]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_add_left (k + 1) k))

theorem distSq_one_lt_zero {b : Nat} (hb : 1 ≤ b) : distSq b 1 < distSq b 0 := by
  unfold distSq
  rw [natDiff_one_right hb, natDiff_zero_right]
  cases b with
  | zero => exact absurd hb (by decide)
  | succ k => exact sq_lt_succ_sq k

theorem distSq_two_lt_one {b : Nat} (hb : 2 ≤ b) : distSq b 2 < distSq b 1 := by
  have hb1 : 1 ≤ b := Nat.le_trans (Nat.le_succ 1) hb
  unfold distSq
  rw [natDiff_two_right hb, natDiff_one_right hb1]
  cases b with
  | zero => exact absurd hb (by decide)
  | succ k =>
    cases k with
    | zero => exact absurd hb (by decide)
    | succ m => exact sq_lt_succ_sq m

theorem distSq_two_lt_zero {b : Nat} (hb : 2 ≤ b) : distSq b 2 < distSq b 0 :=
  Nat.lt_trans (distSq_two_lt_one hb) (distSq_one_lt_zero (Nat.le_trans (Nat.le_succ 1) hb))

theorem fiberLoss3_singleton_best {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : State3) (s : State3)
    (hOnly : ∀ t : State3, t ≠ s → send t ≠ send s)
    (hBest : ∀ a' : State3, fiberLoss3 eqSig send (send s) act ≤ fiberLoss3 eqSig send (send s) a') :
    act = s := by
  have hSelf : eqSig (send s) (send s) = true := (hEq (send s) (send s)).mpr rfl
  have hNot : ∀ t : State3, t ≠ s → eqSig (send t) (send s) = false := fun t hne =>
    ListTests.false_iff_not.mpr fun hT => hOnly t hne ((hEq (send t) (send s)).mp hT)
  have hLossEq : ∀ a : State3, fiberLoss3 eqSig send (send s) a = distSq s.toNat a.toNat := by
    intro a
    cases s with
    | s0 =>
      have h1 : eqSig (send .s1) (send .s0) = false := hNot .s1 (fun h => State3.noConfusion h)
      have h2 : eqSig (send .s2) (send .s0) = false := hNot .s2 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [hSelf, h1, h2]
      rfl
    | s1 =>
      have h0 : eqSig (send .s0) (send .s1) = false := hNot .s0 (fun h => State3.noConfusion h)
      have h2 : eqSig (send .s2) (send .s1) = false := hNot .s2 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [h0, hSelf, h2]
      cases a <;> rfl
    | s2 =>
      have h0 : eqSig (send .s0) (send .s2) = false := hNot .s0 (fun h => State3.noConfusion h)
      have h1 : eqSig (send .s1) (send .s2) = false := hNot .s1 (fun h => State3.noConfusion h)
      unfold fiberLoss3
      rw [h0, h1, hSelf]
      cases a <;> rfl
  have hBound : distSq s.toNat act.toNat ≤ distSq s.toNat s.toNat := by
    rw [← hLossEq act, ← hLossEq s]
    exact hBest s
  have hZero : distSq s.toNat s.toNat = 0 := by
    cases s <;> decide
  rw [hZero] at hBound
  have hDiffZero : natDiff s.toNat act.toNat = 0 := by
    cases hD : natDiff s.toNat act.toNat with
    | zero => rfl
    | succ k =>
      have hPos : 1 ≤ (k + 1) * (k + 1) := Nat.succ_le_succ (Nat.zero_le _)
      have hEqSq : distSq s.toNat act.toNat = (k + 1) * (k + 1) := by
        unfold distSq
        rw [hD]
      rw [hEqSq] at hBound
      exact absurd (Nat.le_trans hPos hBound) (by decide)
  cases s <;> cases act <;> first | rfl | exact absurd hDiffZero (by decide)

/-- **Any Positive Bias Breaks Full Revelation (`misaligned_breaks_full_revelation`):**
For `1 ≤ bias`, no injective signaling equilibrium exists on `State3`. -/
theorem misaligned_breaks_full_revelation {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : Sig → State3) (bias : Nat)
    (hBias : 1 ≤ bias)
    (hInj : ∀ s₁ s₂, send s₁ = send s₂ → s₁ = s₂) :
    ¬ (ReceiverBR3 eqSig send act ∧ SenderIC3 send act bias) := by
  intro ⟨hBR, hIC⟩
  have h0 : act (send .s0) = .s0 :=
    fiberLoss3_singleton_best eqSig hEq send (act (send .s0)) .s0
      (fun t hne hS => hne (hInj t .s0 hS)) (hBR .s0)
  have h1 : act (send .s1) = .s1 :=
    fiberLoss3_singleton_best eqSig hEq send (act (send .s1)) .s1
      (fun t hne hS => hne (hInj t .s1 hS)) (hBR .s1)
  have hStep := hIC .s0 .s1
  rw [h0, h1] at hStep
  dsimp only [State3.toNat] at hStep
  rw [Nat.zero_add] at hStep
  exact absurd (distSq_one_lt_zero hBias) (Nat.not_lt_of_ge hStep)

/-- **Large Bias Forces Complete Babbling Collapse (`large_bias_forces_babbling_only`):**
Whenever `2 ≤ bias`, every signaling equilibrium on `State3` collapses to a constant receiver
action (`∀ s₁ s₂, act (send s₁) = act (send s₂)`). -/
theorem large_bias_forces_babbling_only {Sig : Type u} (eqSig : Sig → Sig → Bool)
    (hEq : ∀ x y, eqSig x y = true ↔ x = y)
    (send : State3 → Sig) (act : Sig → State3) (bias : Nat)
    (hBias : 2 ≤ bias)
    (hBR : ReceiverBR3 eqSig send act) (hIC : SenderIC3 send act bias) :
    ∀ s₁ s₂ : State3, act (send s₁) = act (send s₂) := by
  have hb1 : 1 ≤ bias := Nat.le_trans (Nat.le_succ 1) hBias
  have hTrans : ∀ a b c : State3, send a = send b → send b = send c → send a = send c :=
    fun _ _ _ hab hbc => hab.trans hbc
  have hBoolEq : ∀ a b : State3, eqSig (send a) (send b) = true → send a = send b :=
    fun a b h => (hEq (send a) (send b)).mp h
  have hBoolNe : ∀ a b : State3, eqSig (send a) (send b) = false → send a ≠ send b :=
    fun a b h hS => Bool.noConfusion (h.symm.trans ((hEq (send a) (send b)).mpr hS))
  have hSymm : ∀ a b : State3, send a = send b → eqSig (send b) (send a) = true :=
    fun a b h => (hEq (send b) (send a)).mpr h.symm
  cases h01 : eqSig (send .s0) (send .s1) <;>
  cases h02 : eqSig (send .s0) (send .s2) <;>
  cases h12 : eqSig (send .s1) (send .s2)
  · -- {0}, {1}, {2}: injective -> killed by misaligned_breaks_full_revelation
    exfalso
    refine misaligned_breaks_full_revelation eqSig hEq send act bias hb1 ?_ ⟨hBR, hIC⟩
    intro s₁ s₂ hS
    cases s₁ <;> cases s₂ <;> first
      | rfl
      | exact absurd hS (hBoolNe _ _ h01)
      | exact absurd hS (hBoolNe _ _ h02)
      | exact absurd hS (hBoolNe _ _ h12)
      | exact absurd hS.symm (hBoolNe _ _ h01)
      | exact absurd hS.symm (hBoolNe _ _ h02)
      | exact absurd hS.symm (hBoolNe _ _ h12)
  · -- {0}, {1, 2}
    exfalso
    have s0_eq : act (send .s0) = .s0 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s0)) .s0
        (fun t hne => by
          cases t with
          | s0 => exact absurd rfl hne
          | s1 => exact fun h => hBoolNe .s0 .s1 h01 h.symm
          | s2 => exact fun h => hBoolNe .s0 .s2 h02 h.symm)
        (hBR .s0)
    have h12eq : send .s1 = send .s2 := hBoolEq .s1 .s2 h12
    have h01ne : eqSig (send .s0) (send .s1) = false := h01
    have h11eq : eqSig (send .s1) (send .s1) = true := (hEq _ _).mpr rfl
    have h21eq : eqSig (send .s2) (send .s1) = true := hSymm .s1 .s2 h12eq
    have hBound0 : fiberLoss3 eqSig send (send .s1) (act (send .s1)) ≤
        fiberLoss3 eqSig send (send .s1) .s1 := hBR .s1 .s1
    have hLoss1 : fiberLoss3 eqSig send (send .s1) .s1 = 1 := by
      unfold fiberLoss3
      rw [h01ne, h11eq, h21eq]
      exact (Nat.zero_add 0).symm ▸ (Nat.add_zero 1).symm ▸ rfl
    have hNe0 : act (send .s1) ≠ .s0 := fun hAct0 => by
      have hLoss0 : fiberLoss3 eqSig send (send .s1) .s0 = 5 := by
        unfold fiberLoss3
        rw [h01ne, h11eq, h21eq]
        decide
      rw [hAct0, hLoss0, hLoss1] at hBound0
      exact absurd hBound0 (by decide)
    have hStep := hIC .s0 .s1
    rw [s0_eq] at hStep
    cases hAct1 : act (send .s1) with
    | s0 => exact hNe0 hAct1
    | s1 =>
      rw [hAct1] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_one_lt_zero hb1) (Nat.not_lt_of_ge hStep)
    | s2 =>
      rw [hAct1] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_zero hBias) (Nat.not_lt_of_ge hStep)
  · -- {0, 2}, {1} -> both fibers pick s1!
    have h02eq : send .s0 = send .s2 := hBoolEq .s0 .s2 h02
    have h00eq : eqSig (send .s0) (send .s0) = true := (hEq _ _).mpr rfl
    have h10ne : eqSig (send .s1) (send .s0) = false :=
      ListTests.false_iff_not.mpr fun h => hBoolNe .s0 .s1 h01 ((hEq _ _).mp h).symm
    have h20eq : eqSig (send .s2) (send .s0) = true := hSymm .s0 .s2 h02eq
    have hBound0 : fiberLoss3 eqSig send (send .s0) (act (send .s0)) ≤
        fiberLoss3 eqSig send (send .s0) .s1 := hBR .s0 .s1
    have hLoss01 : fiberLoss3 eqSig send (send .s0) .s1 = 2 := by
      unfold fiberLoss3
      rw [h00eq, h10ne, h20eq]
      decide
    have hAct0 : act (send .s0) = .s1 := by
      cases hA : act (send .s0) with
      | s1 => rfl
      | s0 =>
        have hLoss00 : fiberLoss3 eqSig send (send .s0) .s0 = 4 := by
          unfold fiberLoss3
          rw [h00eq, h10ne, h20eq]
          decide
        rw [hA, hLoss00, hLoss01] at hBound0
        exact absurd hBound0 (by decide)
      | s2 =>
        have hLoss02 : fiberLoss3 eqSig send (send .s0) .s2 = 4 := by
          unfold fiberLoss3
          rw [h00eq, h10ne, h20eq]
          decide
        rw [hA, hLoss02, hLoss01] at hBound0
        exact absurd hBound0 (by decide)
    have hAct1 : act (send .s1) = .s1 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s1)) .s1
        (fun t hne => by
          cases t with
          | s0 => exact fun h => hBoolNe .s0 .s1 h01 h
          | s1 => exact absurd rfl hne
          | s2 => exact fun h => hBoolNe .s1 .s2 h12 h.symm)
        (hBR .s1)
    have hAct2 : act (send .s2) = .s1 := (congrArg act h02eq.symm).trans hAct0
    intro s₁ s₂
    cases s₁ <;> cases s₂
    · rfl
    · exact hAct0.trans hAct1.symm
    · exact hAct0.trans hAct2.symm
    · exact hAct1.trans hAct0.symm
    · rfl
    · exact hAct1.trans hAct2.symm
    · exact hAct2.trans hAct0.symm
    · exact hAct2.trans hAct1.symm
    · rfl
  · -- contradiction: s0 != s1, s0 = s2, s1 = s2
    exact absurd (hTrans .s0 .s2 .s1 (hBoolEq .s0 .s2 h02) (hBoolEq .s1 .s2 h12).symm)
      (hBoolNe .s0 .s1 h01)
  · -- {0, 1}, {2}
    exfalso
    have h01eq : send .s0 = send .s1 := hBoolEq .s0 .s1 h01
    have h00eq : eqSig (send .s0) (send .s0) = true := (hEq _ _).mpr rfl
    have h10eq : eqSig (send .s1) (send .s0) = true := hSymm .s0 .s1 h01eq
    have h20ne : eqSig (send .s2) (send .s0) = false :=
      ListTests.false_iff_not.mpr fun h => hBoolNe .s0 .s2 h02 ((hEq _ _).mp h).symm
    have hBound0 : fiberLoss3 eqSig send (send .s0) (act (send .s0)) ≤
        fiberLoss3 eqSig send (send .s0) .s0 := hBR .s0 .s0
    have hLoss00 : fiberLoss3 eqSig send (send .s0) .s0 = 1 := by
      unfold fiberLoss3
      rw [h00eq, h10eq, h20ne]
      decide
    have hNe2 : act (send .s0) ≠ .s2 := fun hA2 => by
      have hLoss02 : fiberLoss3 eqSig send (send .s0) .s2 = 5 := by
        unfold fiberLoss3
        rw [h00eq, h10eq, h20ne]
        decide
      rw [hA2, hLoss02, hLoss00] at hBound0
      exact absurd hBound0 (by decide)
    have hAct2 : act (send .s2) = .s2 :=
      fiberLoss3_singleton_best eqSig hEq send (act (send .s2)) .s2
        (fun t hne => by
          cases t with
          | s0 => exact fun h => hBoolNe .s0 .s2 h02 h
          | s1 => exact fun h => hBoolNe .s1 .s2 h12 h
          | s2 => exact absurd rfl hne)
        (hBR .s2)
    have hStep := hIC .s0 .s2
    rw [hAct2] at hStep
    cases hA0 : act (send .s0) with
    | s2 => exact hNe2 hA0
    | s0 =>
      rw [hA0] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_zero hBias) (Nat.not_lt_of_ge hStep)
    | s1 =>
      rw [hA0] at hStep
      dsimp only [State3.toNat] at hStep
      rw [Nat.zero_add] at hStep
      exact absurd (distSq_two_lt_one hBias) (Nat.not_lt_of_ge hStep)
  · -- contradiction: s0 = s1, s0 != s2, s1 = s2
    exact absurd (hTrans .s0 .s1 .s2 (hBoolEq .s0 .s1 h01) (hBoolEq .s1 .s2 h12))
      (hBoolNe .s0 .s2 h02)
  · -- contradiction: s0 = s1, s0 = s2, s1 != s2
    exact absurd (hTrans .s1 .s0 .s2 (hBoolEq .s0 .s1 h01).symm (hBoolEq .s0 .s2 h02))
      (hBoolNe .s1 .s2 h12)
  · -- {0, 1, 2}: constant message
    have h01eq : send .s0 = send .s1 := hBoolEq .s0 .s1 h01
    have h02eq : send .s0 = send .s2 := hBoolEq .s0 .s2 h02
    intro s₁ s₂
    cases s₁ <;> cases s₂
    · rfl
    · exact congrArg act h01eq
    · exact congrArg act h02eq
    · exact congrArg act h01eq.symm
    · rfl
    · exact congrArg act (h01eq.symm.trans h02eq)
    · exact congrArg act h02eq.symm
    · exact congrArg act (h02eq.symm.trans h01eq)
    · rfl

/-! ### 4c. Active Private Probe Recovery (`Becoming.PerformativeRecognition` join) -/

/-- **Active Private Probe Catches Collapsed Facade Before Ruin (`private_probe_restores_honest_resolution`):**
Joins `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`: any
channel-blind facade (`facadePolicy true = facadePolicy false`) is caught before stock collapse,
while honest state-distinguishing response stays inside `Viability.Kernel`. -/
theorem private_probe_restores_honest_resolution
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : PerformativeRecognition.PlantState} (hs : PerformativeRecognition.plantGuard s) :
    (∃ c : Bool,
      PerformativeRecognition.auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub ∧
      1 ≤ (PerformativeRecognition.challengeStep expected c (facadePolicy c) true s).sub ∧
      (2 ≤ s.sub → 1 ≤ (PerformativeRecognition.plantStep s (.drain 1)).sub)) ∧
    (∀ c : Bool,
      PerformativeRecognition.auditCatches expected c (expected c) = false ∧
      Viability.Kernel (PerformativeRecognition.honestChallengeProc expected c)
        PerformativeRecognition.plantGuard s) :=
  PerformativeRecognition.private_challenge_catches_facade_before_collapse
    expected hDiff facadePolicy hBlind hs

/-! ### 4d. Open Non-Sealing (`OpenOntology.Core` join) -/

/-- **Living Multi-Level Symbol Systems Cannot Seal (`living_symbol_system_cannot_seal`):**
Joins `OpenOntology.Core.open_ontology_universal_non_sealing`: any certified stage `(O, s₀)` with
live headroom admits an anchored, kernel-preserving, non-sealing extension reaching a newly
distinguishable observational state. -/
theorem living_symbol_system_cannot_seal (O : OpenOntology.OntologyStage.{u}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    let O' := OpenOntology.nonSealingExtensionStage O s₀
    let ext := OpenOntology.nonSealingExtensionRefining O s₀
    ∃ h : OpenOntology.AdmissibleHandoff O O' s₀ (.inl s₀) 0,
      h.pullback = ext.pullback ∧
      ¬ OpenOntology.SealingConstraint ext ∧
      Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
      O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
      O.anchorGuard (h.pullback.projState (.inr PUnit.unit)) :=
  OpenOntology.open_ontology_universal_non_sealing O s₀ hKern hHeadroom

/-! ## Section 5: Firewall 2 Evaluative Independence (`ParamIndep`) -/

/-- **Firewall 2 — Protocol Optimality Never Entails Normative Worth
(`symbol_optimality_never_entails_worth`):**
Any parameter-independent structural optimality law `optLaw : EcologyParams → V → Prop` that is
satisfied at some `p` and `v`, where a rival evaluative standard `v₀` fails `Worth`, cannot entail
`Worth` globally. -/
theorem symbol_optimality_never_entails_worth {V : Type v}
    (optLaw : EcologyParams → V → Prop) (hIndep : ParamIndep optLaw)
    (Worth : V → Prop) {p : EcologyParams} {v v₀ : V}
    (hHolds : optLaw p v) (hFails : ¬ Worth v₀) :
    ¬ (∀ p' v', optLaw p' v' → Worth v') :=
  hIndep.cannot_entail hHolds hFails

/-- Concrete Firewall 2 witness: decoupled-phase optimality of `⟨5, 20, 5, 10, 1⟩` never entails
normative superiority (`Worth true = True`, `Worth false = False`). -/
theorem decoupling_never_entails_community_worth :
    ¬ (∀ p' (b : Bool), decoupledTotalBurden p' < surfaceTotalBurden p' → (b = true)) :=
  symbol_optimality_never_entails_worth
    (fun p' (_ : Bool) => decoupledTotalBurden p' < surfaceTotalBurden p')
    (paramIndep_of_dynamics (fun p' => decoupledTotalBurden p' < surfaceTotalBurden p'))
    (fun b : Bool => b = true)
    (p := ⟨5, 20, 5, 10, 1⟩) (v := true) (v₀ := false)
    decoupled_multidialect_witness
    (fun h => Bool.noConfusion h)

end MultiLevelCodes.Core
