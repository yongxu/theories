import Init
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration

/-!
# Constructive Separation Models (`MetamathematicalMinimalBasis.ConstructiveSeparationModels`)

AI-written (Row `MMB2`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only fixed-domain `Nat` Kripke, topological
sheaf, continuous-modulus, and diagonal-machine separation models calibrating `08-METHOD.md` §12:
Bishop's `LPO`, `WLPO`, `LLPO`, Markov's Principle `MP`, `WLPORule`, and `WLPOChoice`.

## Main Results

1. **Constructive Omniscience Lattice:**
   - `mp_iff_mpNotNot : MP ↔ MPNotNot`
   - `lpo_iff_wlpo_and_mp : LPO ↔ (WLPO ∧ MP)`
   - `wlpo_implies_llpo : WLPO → LLPO` and `lpo_implies_llpo : LPO → LLPO`
   - `wlpoRule_iff_wlpo_and_choice : WLPORule ↔ (WLPO ∧ WLPOChoice)`
2. **Fixed-Domain `Nat` Kripke Model `K2Nat` (`Dom = Nat`, Constant Domain):**
   - Upgrades `Becoming.Tail.KripkeSeparation` from finite increasing domain (`Unit → Bool`) to
     fixed-domain `Nat`: proves `K2WLPO` from meta-EM (`k2nat_wlpo_of_metaEM`) and unconditionally
     with `0` axioms on finite-support `K2FinSeq` (`k2nat_finSeq_separates_wlpo_from_lpo_and_mp`),
     while unconditionally refuting `K2LPO`, `K2MP`, and `K2MPNotNot` on `lateHitZero`.
3. **Fixed-Domain `Nat` Topological Sheaf Models (`NInf := Option Nat` & `WedgeNInf`):**
   - On `NInf`, unconditionally refutes `SheafLPO`, `SheafMP`, and `SheafMPNotNot` on `diagSeq`,
     proves `SheafWLPO` unconditionally (`0` axioms) on `NInfWitnessSeq`, and exhibits `evenDiagSeq`
     refuting unrestricted `SheafWLPO` (non-basic-disconnectedness of `NInf`).
   - On `WedgeNInf`, unconditionally refutes `SheafWLPO` on `wedgeRightDiag`.
4. **Continuous-Modulus & Diagonal-Code Obstructions:**
   - `no_continuous_wlpo_decider`: no functional continuous at `allFalse` realizes `WLPOChoice`.
   - `no_continuous_llpo_selector`: no functional continuous at `allFalse` selects an `LLPO` branch.
   - `diagonal_code_refutes_self_decider`: no universal step-indexed table decides its own
     all-false diagonal stream.

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: deriving `LPO`, `WLPO`, `LLPO`, or `MP` inside constructive type
theory without external axioms, or full `HA^ω` Lifschitz-realizability metatheory separating
`LLPO` from `WLPO` (cited in `08-METHOD.md` §5/§12; here fixed-domain Kripke, topological sheaf,
continuous-modulus, and self-referential diagonal models are verified with `0` axioms).
-/

namespace MetamathematicalMinimalBasis
namespace ConstructiveSeparationModels

open ConstructiveOracleCalibration

/-- Zero-axiom reflexivity of `Nat.beq`. -/
theorem natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

/-- Zero-axiom right cancellation for `Nat` addition. -/
theorem natAddRightCancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => natAddRightCancel (Nat.succ.inj h)

/-! ## 1. Constructive Omniscience Lattice (`0` Axioms) -/

/-- A boolean stream hits `true` at most once. -/
def AtMostOneTrue (f : Nat → Bool) : Prop :=
  ∀ m n : Nat, f m = true → f n = true → m = n

/-- **Lesser Limited Principle of Omniscience (`LLPO`):**
For every stream hitting `true` at most once, either all even entries are `false`
or all odd entries are `false`. -/
def LLPO : Prop :=
  ∀ f : Nat → Bool, AtMostOneTrue f →
    (∀ k : Nat, f (2 * k) = false) ∨ (∀ k : Nat, f (2 * k + 1) = false)

/-- **Markov's Principle (`MP`):**
If a boolean stream is not everywhere `false`, then it hits `true` at some index. -/
def MP : Prop :=
  ∀ f : Nat → Bool, ¬ (∀ n : Nat, f n = false) → ∃ n : Nat, f n = true

/-- **Double-negation Markov's Principle (`MPNotNot`):** -/
def MPNotNot : Prop :=
  ∀ f : Nat → Bool, ¬¬ (∃ n : Nat, f n = true) → ∃ n : Nat, f n = true

/-- **Uniform `WLPO` decision rule (`WLPORule`):** -/
def WLPORule : Prop :=
  Nonempty (∀ f : Nat → Bool, Decidable (∀ n : Nat, f n = false))

/-- **Single-valued Boolean choice for `WLPO` witnesses (`WLPOChoice`):** -/
def WLPOChoice : Prop :=
  (∀ s : Nat → Bool, ∃ b : Bool,
      (b = true → ∀ n : Nat, s n = false) ∧
      (b = false → ¬ ∀ n : Nat, s n = false)) →
    ∃ f : (Nat → Bool) → Bool, ∀ s : Nat → Bool,
      (f s = true → ∀ n : Nat, s n = false) ∧
      (f s = false → ¬ ∀ n : Nat, s n = false)

theorem not_all_false_of_exists_true {f : Nat → Bool} :
    (∃ n : Nat, f n = true) → ¬ (∀ n : Nat, f n = false)
  | ⟨n, hn⟩, hAll => Bool.noConfusion ((hAll n).symm.trans hn)

theorem not_not_exists_true_of_not_all_false {f : Nat → Bool}
    (hNotAll : ¬ (∀ n : Nat, f n = false)) : ¬¬ (∃ n : Nat, f n = true) :=
  fun hNo => hNotAll fun n =>
    match hVal : f n with
    | false => rfl
    | true => False.elim (hNo ⟨n, hVal⟩)

theorem not_all_false_of_not_not_exists_true {f : Nat → Bool}
    (hNN : ¬¬ (∃ n : Nat, f n = true)) : ¬ (∀ n : Nat, f n = false) :=
  fun hAll => hNN fun hEx => not_all_false_of_exists_true hEx hAll

/-- `MP` and `MPNotNot` are constructively equivalent (`0` axioms). -/
theorem mp_iff_mpNotNot : MP ↔ MPNotNot :=
  ⟨fun hMp f hNN => hMp f (not_all_false_of_not_not_exists_true hNN),
   fun hNN f hNotAll => hNN f (not_not_exists_true_of_not_all_false hNotAll)⟩

/-- `LPO` is constructively equivalent to `WLPO ∧ MP` (`0` axioms). -/
theorem lpo_iff_wlpo_and_mp : LPO ↔ (WLPO ∧ MP) :=
  ⟨fun hLpo =>
     ⟨lpo_implies_wlpo hLpo,
      fun f hNotAll => match hLpo f with
        | .inl hEx => hEx
        | .inr hAll => False.elim (hNotAll hAll)⟩,
   fun ⟨hWlpo, hMp⟩ f => match hWlpo f with
     | .inl hAll => .inr hAll
     | .inr hNotAll => .inl (hMp f hNotAll)⟩

theorem two_mul_ne_two_mul_succ : ∀ k j : Nat, 2 * k ≠ 2 * j + 1
  | 0, j, h =>
    have hZero : 0 = 2 * j + 1 := (Nat.mul_zero 2).symm.trans h
    Nat.noConfusion hZero
  | k + 1, 0, h =>
    have hStep : 2 * k + 2 = 1 := h
    Nat.noConfusion (Nat.succ.inj hStep)
  | k + 1, j + 1, h =>
    have hStep : 2 * k = 2 * j + 1 := natAddRightCancel h
    two_mul_ne_two_mul_succ k j hStep

/-- `WLPO` constructively implies `LLPO` (`0` axioms). -/
theorem wlpo_implies_llpo : WLPO → LLPO :=
  fun hWlpo f hUnique =>
    match hWlpo (fun k => f (2 * k)) with
    | .inl hEven => .inl hEven
    | .inr hNotEven =>
      .inr fun j =>
        match hVal : f (2 * j + 1) with
        | false => rfl
        | true =>
          False.elim (hNotEven fun k =>
            match hEvenVal : f (2 * k) with
            | false => rfl
            | true =>
              False.elim (two_mul_ne_two_mul_succ k j (hUnique (2 * k) (2 * j + 1) hEvenVal hVal)))

/-- `LPO` constructively implies `LLPO` (`0` axioms). -/
theorem lpo_implies_llpo : LPO → LLPO :=
  fun hLpo => wlpo_implies_llpo (lpo_implies_wlpo hLpo)

/-- `WLPORule` is constructively equivalent to `WLPO ∧ WLPOChoice` (`0` axioms). -/
theorem wlpoRule_iff_wlpo_and_choice : WLPORule ↔ (WLPO ∧ WLPOChoice) :=
  ⟨fun ⟨dec⟩ =>
     ⟨fun s => match dec s with
        | .isTrue hAll => .inl hAll
        | .isFalse hNotAll => .inr hNotAll,
      fun hEx =>
        let f : (Nat → Bool) → Bool := fun s =>
          match dec s with
          | .isTrue _ => true
          | .isFalse _ => false
        match hEx (fun _ => false) with
        | ⟨_, _⟩ =>
          ⟨f, fun s => match hDec : dec s with
            | .isTrue hAll =>
              ⟨fun _ => hAll, fun hFalse => by
                have hEq : f s = true := by
                  change (match dec s with | .isTrue _ => true | .isFalse _ => false) = true
                  exact congrArg (fun d => match d with | .isTrue _ => true | .isFalse _ => false) hDec
                exact Bool.noConfusion (hEq.symm.trans hFalse)⟩
            | .isFalse hNotAll =>
              ⟨fun hTrue => by
                have hEq : f s = false := by
                  change (match dec s with | .isTrue _ => true | .isFalse _ => false) = false
                  exact congrArg (fun d => match d with | .isTrue _ => true | .isFalse _ => false) hDec
                exact Bool.noConfusion (hEq.symm.trans hTrue),
               fun _ => hNotAll⟩⟩⟩,
   fun ⟨hWlpo, hChoice⟩ =>
     have hEx : ∀ s : Nat → Bool, ∃ b : Bool,
         (b = true → ∀ n : Nat, s n = false) ∧
         (b = false → ¬ ∀ n : Nat, s n = false) := fun s =>
       match hWlpo s with
       | .inl hAll => ⟨true, fun _ => hAll, fun h => Bool.noConfusion h⟩
       | .inr hNotAll => ⟨false, fun h => Bool.noConfusion h, fun _ => hNotAll⟩
     match hChoice hEx with
     | ⟨f, hf⟩ =>
       ⟨fun s => match hVal : f s with
         | true => Decidable.isTrue ((hf s).1 hVal)
         | false => Decidable.isFalse ((hf s).2 hVal)⟩⟩

/-! ## 2. Fixed-Domain `Nat` Kripke Model `K2Nat` (`Dom = Nat`, Constant Domain) -/

/-- Two-world Kripke accessibility on `Bool`: `false ≤ false`, `false ≤ true`, `true ≤ true`. -/
inductive K2Reach : Bool → Bool → Prop where
  | refl (w : Bool) : K2Reach w w
  | step : K2Reach false true

theorem k2Reach_refl (w : Bool) : K2Reach w w :=
  K2Reach.refl w

theorem k2Reach_true : ∀ w : Bool, K2Reach w true
  | false => K2Reach.step
  | true => K2Reach.refl true

set_option genInjectivity false in
/-- Monotone Boolean truth value over `K2Reach` (`ff`, `ft`, `tt`). -/
structure K2Val where
  at0 : Bool
  at1 : Bool
  mono : at0 = true → at1 = true

/-- Evaluate a `K2Val` at world `w : Bool`. -/
def K2Val.eval (v : K2Val) : Bool → Bool
  | false => v.at0
  | true => v.at1

theorem K2Val.eval_mono (v : K2Val) {w w' : Bool} (hR : K2Reach w w')
    (hT : v.eval w = true) : v.eval w' = true :=
  match hR, hT with
  | .refl _, hT => hT
  | .step, hT => v.mono hT

/-- Fixed-domain `Nat` forcing of `∀ n : Nat, (s n).eval = false` at `w`. -/
def K2ForcesAllFalse (s : Nat → K2Val) (w : Bool) : Prop :=
  ∀ w' : Bool, K2Reach w w' → ∀ n : Nat, (s n).eval w' = false

/-- Fixed-domain `Nat` forcing of `¬ ∀ n : Nat, (s n).eval = false` at `w`. -/
def K2ForcesNotAllFalse (s : Nat → K2Val) (w : Bool) : Prop :=
  ∀ w' : Bool, K2Reach w w' → ¬ K2ForcesAllFalse s w'

/-- Fixed-domain `Nat` forcing of `∃ n : Nat, (s n).eval = true` at `w`. -/
def K2ForcesExistsTrue (s : Nat → K2Val) (w : Bool) : Prop :=
  ∃ n : Nat, (s n).eval w = true

/-- Fixed-domain `Nat` forcing of `¬¬ ∃ n : Nat, (s n).eval = true` at `w`. -/
def K2ForcesNotNotExistsTrue (s : Nat → K2Val) (w : Bool) : Prop :=
  ∀ w' : Bool, K2Reach w w' → ∃ w'' : Bool, K2Reach w' w'' ∧ K2ForcesExistsTrue s w''

def K2WLPO : Prop :=
  ∀ (s : Nat → K2Val) (w : Bool), K2ForcesAllFalse s w ∨ K2ForcesNotAllFalse s w

def K2LPO : Prop :=
  ∀ (s : Nat → K2Val) (w : Bool), K2ForcesExistsTrue s w ∨ K2ForcesAllFalse s w

def K2MP : Prop :=
  ∀ (s : Nat → K2Val) (w : Bool), K2ForcesNotAllFalse s w → K2ForcesExistsTrue s w

def K2MPNotNot : Prop :=
  ∀ (s : Nat → K2Val) (w : Bool), K2ForcesNotNotExistsTrue s w → K2ForcesExistsTrue s w

/-- Fixed-domain `Nat` counterexample: hits `true` at index `0` only in future world `true`. -/
def lateHitZero : Nat → K2Val
  | 0 => { at0 := false, at1 := true, mono := fun h => Bool.noConfusion h }
  | _ + 1 => { at0 := false, at1 := false, mono := fun h => Bool.noConfusion h }

theorem lateHitZero_eval_false (n : Nat) : (lateHitZero n).eval false = false :=
  match n with
  | 0 => rfl
  | _ + 1 => rfl

theorem lateHitZero_eval_true_zero : (lateHitZero 0).eval true = true :=
  rfl

theorem k2nat_lateHitZero_not_all_false : K2ForcesNotAllFalse lateHitZero false :=
  fun _ hR hAll =>
    match hR with
    | .refl _ =>
      Bool.noConfusion ((hAll true K2Reach.step 0).symm.trans lateHitZero_eval_true_zero)
    | .step =>
      Bool.noConfusion ((hAll true (K2Reach.refl true) 0).symm.trans lateHitZero_eval_true_zero)

theorem k2nat_lateHitZero_not_not_exists_true : K2ForcesNotNotExistsTrue lateHitZero false :=
  fun _ hR =>
    match hR with
    | .refl _ => ⟨true, K2Reach.step, ⟨0, lateHitZero_eval_true_zero⟩⟩
    | .step => ⟨true, K2Reach.refl true, ⟨0, lateHitZero_eval_true_zero⟩⟩

theorem k2nat_lateHitZero_not_exists_true : ¬ K2ForcesExistsTrue lateHitZero false :=
  fun ⟨n, hn⟩ => Bool.noConfusion ((lateHitZero_eval_false n).symm.trans hn)

theorem k2nat_not_lpo : ¬ K2LPO :=
  fun hLpo =>
    match hLpo lateHitZero false with
    | .inl hEx => k2nat_lateHitZero_not_exists_true hEx
    | .inr hAll => k2nat_lateHitZero_not_all_false false (k2Reach_refl false) hAll

theorem k2nat_not_mp : ¬ K2MP :=
  fun hMp => k2nat_lateHitZero_not_exists_true (hMp lateHitZero false k2nat_lateHitZero_not_all_false)

theorem k2nat_not_mpNotNot : ¬ K2MPNotNot :=
  fun hMp => k2nat_lateHitZero_not_exists_true (hMp lateHitZero false k2nat_lateHitZero_not_not_exists_true)

theorem k2nat_all_false_of_true_all_false (s : Nat → K2Val)
    (hTrue : ∀ n : Nat, (s n).eval true = false) :
    ∀ w : Bool, K2ForcesAllFalse s w :=
  fun _w w' _hR n =>
    match w' with
    | true => hTrue n
    | false =>
      match h0 : (s n).eval false with
      | false => rfl
      | true =>
        False.elim (Bool.noConfusion ((hTrue n).symm.trans ((s n).mono h0)))

/-- Under classical meta-logic (`∀ P, P ∨ ¬ P`), `K2WLPO` holds on `K2Nat` (`0` axioms). -/
theorem k2nat_wlpo_of_metaEM (hEM : ∀ P : Prop, P ∨ ¬ P) : K2WLPO :=
  fun s w =>
    match hEM (∀ n : Nat, (s n).eval true = false) with
    | .inl hTrue => .inl (k2nat_all_false_of_true_all_false s hTrue w)
    | .inr hNotTrue =>
      .inr fun w' _hR hAll => hNotTrue (hAll true (k2Reach_true w'))

set_option genInjectivity false in
/-- Finite-support decidable `K2Nat` stream family (includes `lateHitZero`). -/
structure K2FinSeq where
  seq : Nat → K2Val
  cutoff : Nat
  vanishesPast : ∀ n : Nat, cutoff ≤ n → (seq n).eval true = false

def k2FinBool (s : K2FinSeq) : Nat → Bool
  | 0 => true
  | m + 1 => k2FinBool s m && match (s.seq m).eval true with | false => true | true => false

theorem k2FinBool_true_iff (s : K2FinSeq) :
    ∀ m : Nat, k2FinBool s m = true ↔ ∀ n : Nat, n < m → (s.seq n).eval true = false
  | 0 => ⟨fun _ _ hlt => absurd hlt (Nat.not_lt_zero _), fun _ => rfl⟩
  | m + 1 =>
    let ih := k2FinBool_true_iff s m
    ⟨fun h =>
       match hHead : k2FinBool s m with
       | false =>
         have hF : false = true :=
           (congrArg (· && match (s.seq m).eval true with | false => true | true => false) hHead).symm.trans h
         Bool.noConfusion hF
       | true =>
         have hTail : (match (s.seq m).eval true with | false => true | true => false) = true :=
           (congrArg (· && match (s.seq m).eval true with | false => true | true => false) hHead).symm.trans h
         have hm : (s.seq m).eval true = false :=
           match hV : (s.seq m).eval true with
           | false => rfl
           | true =>
             have hB : false = true :=
               (congrArg (fun b => match b with | false => true | true => false) hV).symm.trans hTail
             Bool.noConfusion hB
         fun n hlt => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
           | .inl hlt' => ih.mp hHead n hlt'
           | .inr heq => heq ▸ hm,
     fun hAll =>
       have hHead : k2FinBool s m = true := ih.mpr fun n hlt => hAll n (Nat.lt_succ_of_lt hlt)
       have hm : (s.seq m).eval true = false := hAll m (Nat.lt_succ_self m)
       have hTail : (match (s.seq m).eval true with | false => true | true => false) = true :=
         congrArg (fun b => match b with | false => true | true => false) hm
       (congrArg (· && match (s.seq m).eval true with | false => true | true => false) hHead).trans hTail⟩

/-- Unconditional (`0` axioms, zero `hEM`) witness packaging fixed-domain `Nat` `K2Nat` separation. -/
structure K2FinSeparationWitness : Prop where
  fin_wlpo : ∀ (s : K2FinSeq) (w : Bool),
    K2ForcesAllFalse s.seq w ∨ K2ForcesNotAllFalse s.seq w
  late_not_lpo : ¬ K2LPO
  late_not_mp : ¬ K2MP
  late_not_mpNotNot : ¬ K2MPNotNot

/-- Fixed-domain `Nat` Kripke separation on `K2FinSeq` with `0` axioms and zero meta-EM. -/
theorem k2nat_finSeq_separates_wlpo_from_lpo_and_mp : K2FinSeparationWitness where
  fin_wlpo := fun s w =>
    match hB : k2FinBool s s.cutoff with
    | true =>
      have hHead : ∀ n : Nat, n < s.cutoff → (s.seq n).eval true = false :=
        (k2FinBool_true_iff s s.cutoff).mp hB
      have hAllTrue : ∀ n : Nat, (s.seq n).eval true = false := fun n =>
        match nat_le_or_gt s.cutoff n with
        | .inl hle => s.vanishesPast n hle
        | .inr hlt => hHead n hlt
      .inl (k2nat_all_false_of_true_all_false s.seq hAllTrue w)
    | false =>
      .inr fun w' _hR hAll =>
        have hHead : ∀ n : Nat, n < s.cutoff → (s.seq n).eval true = false :=
          fun n _ => hAll true (k2Reach_true w') n
        have hT : k2FinBool s s.cutoff = true := (k2FinBool_true_iff s s.cutoff).mpr hHead
        Bool.noConfusion (hB.symm.trans hT)
  late_not_lpo := k2nat_not_lpo
  late_not_mp := k2nat_not_mp
  late_not_mpNotNot := k2nat_not_mpNotNot

/-! ## 3. Fixed-Domain `Nat` Topological Sheaf Models (`NInf` & `WedgeNInf`) -/

/-- One-point compactification of `Nat`: `some n` are isolated points, `none` is `∞`. -/
abbrev NInf : Type := Option Nat

/-- Open sets of `NInf`: containing `none` requires containing a cofinite tail of `some n`. -/
def IsOpenNInf (U : NInf → Prop) : Prop :=
  U none → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (some n)

def univNInf : NInf → Prop := fun _ => True

theorem isOpen_univNInf : IsOpenNInf univNInf :=
  fun hT => match hT with | .intro => ⟨0, fun _ _ => trivial⟩

theorem isOpen_singletonNInf (k : Nat) : IsOpenNInf (fun x => x = some k) :=
  fun hEq => nomatch hEq

set_option genInjectivity false in
/-- Decidable locally-constant continuous map `NInf → Bool`. -/
structure DecLocConst where
  limitVal : Bool
  cutoff : Nat
  finVals : Nat → Bool

def DecLocConst.eval (c : DecLocConst) : NInf → Bool
  | none => c.limitVal
  | some n => match leBool c.cutoff n with
    | true => c.limitVal
    | false => c.finVals n

theorem DecLocConst.eval_tail (c : DecLocConst) {n : Nat} (hle : c.cutoff ≤ n) :
    c.eval (some n) = c.eval none := by
  change (match leBool c.cutoff n with | true => c.limitVal | false => c.finVals n) = c.limitVal
  have hT : leBool c.cutoff n = true := (leBool_true_iff c.cutoff n).mpr hle
  exact congrArg (fun b => match b with | true => c.limitVal | false => c.finVals n) hT

def ForcesAllFalse (s : Nat → DecLocConst) (U : NInf → Prop) : Prop :=
  ∀ x : NInf, U x → ∀ n : Nat, (s n).eval x = false

def ForcesNotAllFalse (s : Nat → DecLocConst) (U : NInf → Prop) : Prop :=
  ∀ V : NInf → Prop, IsOpenNInf V → (∀ x, V x → U x) → (∃ x, V x) → ¬ ForcesAllFalse s V

def ForcesExistsTrue (s : Nat → DecLocConst) (U : NInf → Prop) : Prop :=
  ∀ x : NInf, U x →
    ∃ V : NInf → Prop, IsOpenNInf V ∧ V x ∧ (∀ y, V y → U y) ∧
      ∃ n : Nat, ∀ y : NInf, V y → (s n).eval y = true

def ForcesNotNotExistsTrue (s : Nat → DecLocConst) (U : NInf → Prop) : Prop :=
  ∀ V : NInf → Prop, IsOpenNInf V → (∀ x, V x → U x) → (∃ x, V x) →
    ∃ W : NInf → Prop, IsOpenNInf W ∧ (∀ y, W y → V y) ∧ (∃ y, W y) ∧ ForcesExistsTrue s W

def SheafWLPO : Prop :=
  ∀ s : Nat → DecLocConst, ∀ x : NInf,
    ∃ V : NInf → Prop, IsOpenNInf V ∧ V x ∧ (ForcesAllFalse s V ∨ ForcesNotAllFalse s V)

def SheafLPO : Prop :=
  ∀ s : Nat → DecLocConst, ∀ x : NInf,
    ∃ V : NInf → Prop, IsOpenNInf V ∧ V x ∧ (ForcesExistsTrue s V ∨ ForcesAllFalse s V)

def SheafMP : Prop :=
  ∀ s : Nat → DecLocConst, ForcesNotAllFalse s univNInf → ForcesExistsTrue s univNInf

def SheafMPNotNot : Prop :=
  ∀ s : Nat → DecLocConst, ForcesNotNotExistsTrue s univNInf → ForcesExistsTrue s univNInf

/-- Concrete locally-constant diagonal sequence: `diagSeq n` is `true` only at `some n`. -/
def diagSeq (n : Nat) : DecLocConst where
  limitVal := false
  cutoff := n + 1
  finVals := fun k => Nat.beq k n

theorem diagSeq_eval_self (n : Nat) : (diagSeq n).eval (some n) = true := by
  change (match leBool (n + 1) n with | true => false | false => Nat.beq n n) = true
  have hF : leBool (n + 1) n = false := (leBool_false_iff (n + 1) n).mpr (Nat.lt_succ_self n)
  have hEq : Nat.beq n n = true := natBeq_refl n
  exact (congrArg (fun b => match b with | true => false | false => Nat.beq n n) hF).trans hEq

theorem diagSeq_eval_none (n : Nat) : (diagSeq n).eval none = false :=
  rfl

theorem ninf_diagSeq_forces_not_all_false : ForcesNotAllFalse diagSeq univNInf :=
  fun _ hOpen hSub ⟨x, hx⟩ hAll =>
    match hSub x hx with
    | .intro =>
      match x, hx with
      | some k, hxSome =>
        Bool.noConfusion ((hAll (some k) hxSome k).symm.trans (diagSeq_eval_self k))
      | none, hxNone =>
        match hOpen hxNone with
        | ⟨N, hTail⟩ =>
          Bool.noConfusion ((hAll (some N) (hTail N (Nat.le_refl N)) N).symm.trans (diagSeq_eval_self N))

theorem ninf_diagSeq_forces_not_not_exists_true : ForcesNotNotExistsTrue diagSeq univNInf :=
  fun _ hOpen hSub ⟨x, hx⟩ =>
    match hSub x hx with
    | .intro =>
      match x, hx with
      | some k, hxSome =>
        ⟨fun y => y = some k, isOpen_singletonNInf k,
         fun _ hy => hy.symm ▸ hxSome,
         ⟨some k, rfl⟩,
         fun _ hy => ⟨fun z => z = some k, isOpen_singletonNInf k, hy, fun _ hz => hz,
           ⟨k, fun _ hz => hz.symm ▸ diagSeq_eval_self k⟩⟩⟩
      | none, hxNone =>
        match hOpen hxNone with
        | ⟨N, hTail⟩ =>
          ⟨fun y => y = some N, isOpen_singletonNInf N,
           fun _ hy => hy.symm ▸ hTail N (Nat.le_refl N),
           ⟨some N, rfl⟩,
           fun _ hy => ⟨fun z => z = some N, isOpen_singletonNInf N, hy, fun _ hz => hz,
             ⟨N, fun _ hz => hz.symm ▸ diagSeq_eval_self N⟩⟩⟩

theorem ninf_diagSeq_not_forces_exists_true : ¬ ForcesExistsTrue diagSeq univNInf :=
  fun hEx =>
    match hEx none trivial with
    | ⟨_V, _hOpen, hVnone, _hSub, ⟨n, hWitness⟩⟩ =>
      Bool.noConfusion ((diagSeq_eval_none n).symm.trans (hWitness none hVnone))

/-- `SheafLPO` unconditionally fails on `NInf` (`0` axioms). -/
theorem ninf_not_sheafLPO : ¬ SheafLPO :=
  fun hLpo =>
    match hLpo diagSeq none with
    | ⟨_V, _hOpen, hVnone, .inl hEx⟩ =>
      match hEx none hVnone with
      | ⟨_W, _hWOpen, hWnone, _hSub, ⟨n, hWitness⟩⟩ =>
        Bool.noConfusion ((diagSeq_eval_none n).symm.trans (hWitness none hWnone))
    | ⟨_V, hOpen, hVnone, .inr hAll⟩ =>
      match hOpen hVnone with
      | ⟨N, hTail⟩ =>
        Bool.noConfusion ((hAll (some N) (hTail N (Nat.le_refl N)) N).symm.trans (diagSeq_eval_self N))

/-- `SheafMP` unconditionally fails on `NInf` (`0` axioms). -/
theorem ninf_not_sheafMP : ¬ SheafMP :=
  fun hMp => ninf_diagSeq_not_forces_exists_true (hMp diagSeq ninf_diagSeq_forces_not_all_false)

/-- `SheafMPNotNot` unconditionally fails on `NInf` (`0` axioms). -/
theorem ninf_not_sheafMPNotNot : ¬ SheafMPNotNot :=
  fun hMp => ninf_diagSeq_not_forces_exists_true (hMp diagSeq ninf_diagSeq_forces_not_not_exists_true)

/-- Even-index diagonal sequence on `NInf`: `true` at `some (2*n)`, `false` at `some (2*n+1)`. -/
def evenDiagSeq (n : Nat) : DecLocConst where
  limitVal := false
  cutoff := 2 * n + 1
  finVals := fun k => Nat.beq k (2 * n)

theorem evenDiagSeq_eval_even (n : Nat) : (evenDiagSeq n).eval (some (2 * n)) = true := by
  change (match leBool (2 * n + 1) (2 * n) with | true => false | false => Nat.beq (2 * n) (2 * n)) = true
  have hF : leBool (2 * n + 1) (2 * n) = false :=
    (leBool_false_iff (2 * n + 1) (2 * n)).mpr (Nat.lt_succ_self (2 * n))
  have hEq : Nat.beq (2 * n) (2 * n) = true := natBeq_refl (2 * n)
  exact (congrArg (fun b => match b with | true => false | false => Nat.beq (2 * n) (2 * n)) hF).trans hEq

theorem evenDiagSeq_eval_odd (k n : Nat) : (evenDiagSeq n).eval (some (2 * k + 1)) = false := by
  change (match leBool (2 * n + 1) (2 * k + 1) with | true => false | false => Nat.beq (2 * k + 1) (2 * n)) = false
  cases hCmp : leBool (2 * n + 1) (2 * k + 1) with
  | true => rfl
  | false =>
    cases hBeq : Nat.beq (2 * k + 1) (2 * n) with
    | false => rfl
    | true =>
      have hEq : 2 * k + 1 = 2 * n := Nat.eq_of_beq_eq_true hBeq
      exact False.elim (two_mul_ne_two_mul_succ n k hEq.symm)

/-- `NInf` is not basically disconnected: unrestricted `SheafWLPO` fails on `evenDiagSeq` (`0` axioms). -/
theorem ninf_not_unrestricted_sheafWLPO : ¬ SheafWLPO :=
  fun hWlpo =>
    match hWlpo evenDiagSeq none with
    | ⟨_V, hOpen, hVnone, .inl hAll⟩ =>
      match hOpen hVnone with
      | ⟨N, hTail⟩ =>
        have h2N : N ≤ 2 * N := (Nat.two_mul N).symm ▸ Nat.le_add_left N N
        Bool.noConfusion ((hAll (some (2 * N)) (hTail (2 * N) h2N) N).symm.trans (evenDiagSeq_eval_even N))
    | ⟨V, hOpen, hVnone, .inr hNotAll⟩ =>
      match hOpen hVnone with
      | ⟨N, hTail⟩ =>
        have hOddLe : N ≤ 2 * N + 1 :=
          Nat.le_trans ((Nat.two_mul N).symm ▸ Nat.le_add_left N N) (Nat.le_succ (2 * N))
        have hInV : V (some (2 * N + 1)) := hTail (2 * N + 1) hOddLe
        hNotAll (fun y => y = some (2 * N + 1)) (isOpen_singletonNInf (2 * N + 1))
          (fun _ hy => hy.symm ▸ hInV) ⟨some (2 * N + 1), rfl⟩
          (fun _ hy n => hy.symm ▸ evenDiagSeq_eval_odd N n)

set_option genInjectivity false in
/-- Rich constructive witness algebra on `NInf` (contains `diagSeq`, constants, and tail-true sequences). -/
inductive NInfWitnessSeq : Type where
  | constSeq (b : Bool) : NInfWitnessSeq
  | diag : NInfWitnessSeq
  | tailTrueFrom (N : Nat) : NInfWitnessSeq

def NInfWitnessSeq.toSeq : NInfWitnessSeq → Nat → DecLocConst
  | .constSeq b => fun _ => { limitVal := b, cutoff := 0, finVals := fun _ => b }
  | .diag => diagSeq
  | .tailTrueFrom N => fun n =>
    { limitVal := false, cutoff := 0, finVals := fun _ => false } |> fun base =>
      match leBool N n with
      | true => { limitVal := true, cutoff := 0, finVals := fun _ => true }
      | false => base

theorem tailTrueFrom_eval_self (N : Nat) (x : NInf) :
    ((NInfWitnessSeq.tailTrueFrom N).toSeq N).eval x = true := by
  have hT : leBool N N = true := (leBool_true_iff N N).mpr (Nat.le_refl N)
  change (DecLocConst.eval (match leBool N N with
    | true => { limitVal := true, cutoff := 0, finVals := fun _ => true }
    | false => { limitVal := false, cutoff := 0, finVals := fun _ => false }) x) = true
  have hRec : (match leBool N N with
    | true => ({ limitVal := true, cutoff := 0, finVals := fun _ => true } : DecLocConst)
    | false => { limitVal := false, cutoff := 0, finVals := fun _ => false }) =
      { limitVal := true, cutoff := 0, finVals := fun _ => true } :=
    congrArg (fun b => match b with
      | true => ({ limitVal := true, cutoff := 0, finVals := fun _ => true } : DecLocConst)
      | false => { limitVal := false, cutoff := 0, finVals := fun _ => false }) hT
  have hEv : ({ limitVal := true, cutoff := 0, finVals := fun _ => true } : DecLocConst).eval x = true :=
    match x with
    | none => rfl
    | some _ => rfl
  exact (congrArg (fun c => DecLocConst.eval c x) hRec).trans hEv

/-- Unconditional (`0` axioms, zero `hEM`) separation witness on `NInfWitnessSeq`. -/
structure NInfWitnessSeparation : Prop where
  witness_wlpo : ∀ (w : NInfWitnessSeq) (x : NInf),
    ∃ V : NInf → Prop, IsOpenNInf V ∧ V x ∧
      (ForcesAllFalse w.toSeq V ∨ ForcesNotAllFalse w.toSeq V)
  not_lpo : ¬ SheafLPO
  not_mp : ¬ SheafMP
  not_mpNotNot : ¬ SheafMPNotNot

/-- On `NInfWitnessSeq`, `SheafWLPO` holds unconditionally (`0` axioms) while `LPO` and `MP` fail. -/
theorem ninf_witness_family_separates_unconditionally : NInfWitnessSeparation where
  witness_wlpo := fun w _ =>
    match w with
    | .constSeq false =>
      ⟨univNInf, isOpen_univNInf, trivial, .inl fun y _ _ =>
        match y with
        | none => rfl
        | some _ => rfl⟩
    | .constSeq true =>
      ⟨univNInf, isOpen_univNInf, trivial, .inr fun _ _ _ ⟨y, hy⟩ hAll =>
        have hT : ((NInfWitnessSeq.constSeq true).toSeq 0).eval y = true :=
          match y with
          | none => rfl
          | some _ => rfl
        Bool.noConfusion ((hAll y hy 0).symm.trans hT)⟩
    | .diag => ⟨univNInf, isOpen_univNInf, trivial, .inr ninf_diagSeq_forces_not_all_false⟩
    | .tailTrueFrom N =>
      ⟨univNInf, isOpen_univNInf, trivial, .inr fun _ _ _ ⟨y, hy⟩ hAll =>
        Bool.noConfusion ((hAll y hy N).symm.trans (tailTrueFrom_eval_self N y))⟩
  not_lpo := ninf_not_sheafLPO
  not_mp := ninf_not_sheafMP
  not_mpNotNot := ninf_not_sheafMPNotNot

/-- Two-branch space `WedgeNInf` glued at shared limit `none` (`∞`). -/
abbrev WedgeNInf : Type := Option (Bool × Nat)

def IsOpenWedge (U : WedgeNInf → Prop) : Prop :=
  U none →
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n → U (some (false, n))) ∧
    (∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n → U (some (true, n)))

def isOpen_singletonWedge (b : Bool) (k : Nat) : IsOpenWedge (fun x => x = some (b, k)) :=
  fun hEq => nomatch hEq

def wedgeRightDiag (n : Nat) : WedgeNInf → Bool
  | none => false
  | some (false, _) => false
  | some (true, k) => Nat.beq k n

def WedgeForcesAllFalse (s : Nat → WedgeNInf → Bool) (U : WedgeNInf → Prop) : Prop :=
  ∀ x : WedgeNInf, U x → ∀ n : Nat, s n x = false

def WedgeForcesNotAllFalse (s : Nat → WedgeNInf → Bool) (U : WedgeNInf → Prop) : Prop :=
  ∀ V : WedgeNInf → Prop, IsOpenWedge V → (∀ x, V x → U x) → (∃ x, V x) → ¬ WedgeForcesAllFalse s V

def WedgeSheafWLPO : Prop :=
  ∀ s : Nat → WedgeNInf → Bool, ∀ x : WedgeNInf,
    ∃ V : WedgeNInf → Prop, IsOpenWedge V ∧ V x ∧
      (WedgeForcesAllFalse s V ∨ WedgeForcesNotAllFalse s V)

/-- On `WedgeNInf`, even `WLPO` unconditionally fails (`0` axioms). -/
theorem wedge_not_sheafWLPO : ¬ WedgeSheafWLPO :=
  fun hWlpo =>
    match hWlpo wedgeRightDiag none with
    | ⟨_V, hOpen, hVnone, .inl hAll⟩ =>
      match hOpen hVnone with
      | ⟨_hL, ⟨N₂, hR⟩⟩ =>
        have hT : wedgeRightDiag N₂ (some (true, N₂)) = true := natBeq_refl N₂
        Bool.noConfusion ((hAll (some (true, N₂)) (hR N₂ (Nat.le_refl N₂)) N₂).symm.trans hT)
    | ⟨V, hOpen, hVnone, .inr hNotAll⟩ =>
      match hOpen hVnone with
      | ⟨⟨N₁, hL⟩, _hR⟩ =>
        have hInV : V (some (false, N₁)) := hL N₁ (Nat.le_refl N₁)
        hNotAll (fun y => y = some (false, N₁)) (isOpen_singletonWedge false N₁)
          (fun _ hy => hy.symm ▸ hInV) ⟨some (false, N₁), rfl⟩
          (fun _ hy _n => hy.symm ▸ rfl)

/-! ## 4. Continuous-Modulus & Diagonal Obstructions (`0` Axioms) -/

/-- Functional `f` depends only on the finite prefix `< M` of `s`. -/
def HasModulusAt (f : (Nat → Bool) → Bool) (s : Nat → Bool) (M : Nat) : Prop :=
  ∀ t : Nat → Bool, (∀ n : Nat, n < M → t n = s n) → f t = f s

/-- `f` is continuous at the all-`false` stream. -/
def IsContinuousAtAllFalse (f : (Nat → Bool) → Bool) : Prop :=
  ∃ M : Nat, HasModulusAt f (fun _ => false) M

/-- Flipping coordinate `M` yields `true` only at `M`. -/
def flipAt (M : Nat) (n : Nat) : Bool :=
  Nat.beq n M

theorem flipAt_lt_false {M n : Nat} (hlt : n < M) : flipAt M n = false := by
  cases hB : Nat.beq n M with
  | false => exact hB
  | true => exact False.elim (Nat.ne_of_lt hlt (Nat.eq_of_beq_eq_true hB))

theorem flipAt_self (M : Nat) : flipAt M M = true :=
  natBeq_refl M

/-- **Continuous-Modulus Refutation of `WLPOChoice` (`0` axioms):**
No functional continuous at `allFalse` can decide `∀ n, s n = false`. -/
theorem no_continuous_wlpo_decider (f : (Nat → Bool) → Bool)
    (hCont : IsContinuousAtAllFalse f) :
    ¬ (∀ s : Nat → Bool,
        (f s = true → ∀ n : Nat, s n = false) ∧
        (f s = false → ¬ ∀ n : Nat, s n = false)) :=
  fun hDec =>
    match hCont with
    | ⟨M, hMod⟩ =>
      have hAllFalse : f (fun _ => false) = true :=
        match hF : f (fun _ => false) with
        | true => rfl
        | false => False.elim ((hDec (fun _ => false)).2 hF (fun _ => rfl))
      have hSame : f (flipAt M) = f (fun _ => false) :=
        hMod (flipAt M) (fun _ hlt => flipAt_lt_false hlt)
      have hF : (flipAt M) M = false := (hDec (flipAt M)).1 (hSame.trans hAllFalse) M
      Bool.noConfusion (hF.symm.trans (flipAt_self M))

/-- **Continuous-Modulus Refutation of `LLPO` Branch Selection (`0` axioms):**
No functional continuous at `allFalse` can select an all-false parity branch on `AtMostOneTrue` streams. -/
theorem no_continuous_llpo_selector (sel : (Nat → Bool) → Bool)
    (hCont : IsContinuousAtAllFalse sel) :
    ¬ (∀ s : Nat → Bool, AtMostOneTrue s →
        (sel s = true → ∀ k : Nat, s (2 * k) = false) ∧
        (sel s = false → ∀ k : Nat, s (2 * k + 1) = false)) :=
  fun hSel =>
    match hCont with
    | ⟨M, hMod⟩ =>
      match hZero : sel (fun _ => false) with
      | true =>
        let sEven := flipAt (2 * M)
        have hUnique : AtMostOneTrue sEven := fun _ _ hm hn =>
          (Nat.eq_of_beq_eq_true hm).trans (Nat.eq_of_beq_eq_true hn).symm
        have hAgree : ∀ n : Nat, n < M → sEven n = false := fun _ hlt =>
          flipAt_lt_false (Nat.lt_of_lt_of_le hlt ((Nat.two_mul M).symm ▸ Nat.le_add_left M M))
        have hEq : sel sEven = true := (hMod sEven hAgree).trans hZero
        have hF : sEven (2 * M) = false := (hSel sEven hUnique).1 hEq M
        Bool.noConfusion (hF.symm.trans (flipAt_self (2 * M)))
      | false =>
        let sOdd := flipAt (2 * M + 1)
        have hUnique : AtMostOneTrue sOdd := fun _ _ hm hn =>
          (Nat.eq_of_beq_eq_true hm).trans (Nat.eq_of_beq_eq_true hn).symm
        have hAgree : ∀ n : Nat, n < M → sOdd n = false := fun _ hlt =>
          flipAt_lt_false (Nat.lt_of_lt_of_le hlt (Nat.le_trans
            ((Nat.two_mul M).symm ▸ Nat.le_add_left M M)
            (Nat.le_succ (2 * M))))
        have hEq : sel sOdd = false := (hMod sOdd hAgree).trans hZero
        have hF : sOdd (2 * M + 1) = false := (hSel sOdd hUnique).2 hEq M
        Bool.noConfusion (hF.symm.trans (flipAt_self (2 * M + 1)))

set_option genInjectivity false in
/-- Step-indexed machine table: `step e k` returns `true` when machine `e` triggers at step `k`. -/
structure StepTable where
  step : Nat → Nat → Bool

/-- **Diagonal Self-Refutation (`0` axioms):**
Any step table that represents the negated-diagonal predicate of a candidate decider `decider`
cannot have `decider` correctly decide `∀ k, T.step e k = false`. -/
theorem diagonal_code_refutes_self_decider (T : StepTable) (decider : Nat → Bool)
    (dCode : Nat)
    (hDiag : ∀ k : Nat, T.step dCode k = decider dCode) :
    ¬ (∀ e : Nat,
        (decider e = true → ∀ k : Nat, T.step e k = false) ∧
        (decider e = false → ¬ ∀ k : Nat, T.step e k = false)) :=
  fun hOk =>
    match hVal : decider dCode with
    | true =>
      have hFalse : T.step dCode 0 = false := (hOk dCode).1 hVal 0
      have hTrue : T.step dCode 0 = true := (hDiag 0).trans hVal
      Bool.noConfusion (hFalse.symm.trans hTrue)
    | false =>
      have hAll : ∀ k : Nat, T.step dCode k = false := fun k => (hDiag k).trans hVal
      (hOk dCode).2 hVal hAll

/-- Witness packaging the fixed-domain `Nat` separation results (`Gate 3b`-compliant). -/
structure SeparationModelsWitness : Prop where
  lattice_lpo : LPO ↔ (WLPO ∧ MP)
  lattice_wlpo_llpo : WLPO → LLPO
  lattice_wlpo_rule : WLPORule ↔ (WLPO ∧ WLPOChoice)
  k2nat_fin_sep : K2FinSeparationWitness
  ninf_witness_sep : NInfWitnessSeparation
  wedge_no_wlpo : ¬ WedgeSheafWLPO
  no_cont_wlpo : ∀ f, IsContinuousAtAllFalse f →
    ¬ (∀ s, (f s = true → ∀ n, s n = false) ∧ (f s = false → ¬ ∀ n, s n = false))
  no_cont_llpo : ∀ sel, IsContinuousAtAllFalse sel →
    ¬ (∀ s, AtMostOneTrue s →
        (sel s = true → ∀ k, s (2 * k) = false) ∧
        (sel s = false → ∀ k, s (2 * k + 1) = false))

/-- Master constructive separation synthesis (`0` axioms). -/
theorem constructive_separation_models_synthesis : SeparationModelsWitness where
  lattice_lpo := lpo_iff_wlpo_and_mp
  lattice_wlpo_llpo := wlpo_implies_llpo
  lattice_wlpo_rule := wlpoRule_iff_wlpo_and_choice
  k2nat_fin_sep := k2nat_finSeq_separates_wlpo_from_lpo_and_mp
  ninf_witness_sep := ninf_witness_family_separates_unconditionally
  wedge_no_wlpo := wedge_not_sheafWLPO
  no_cont_wlpo := no_continuous_wlpo_decider
  no_cont_llpo := no_continuous_llpo_selector

end ConstructiveSeparationModels
end MetamathematicalMinimalBasis
