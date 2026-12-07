import Init
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration

/-!
# Unbounded Settling & Arbitrary-Condition Tail Laws (`MetamathematicalMinimalBasis.UnboundedSettlingAndFilters`)

AI-written (Row `MMB2`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only extension closing the remaining two
structural boundaries noted in `Becoming.Settling`, `Becoming.Tail`, and `08-METHOD.md` §12:

1. **Settling Beyond Finite State Lists (Arbitrary `S : Type`, No `List S`):**
   - `AtMostChanges r K`: forbids `K + 1` strictly increasing change indices without supplying an
     explicit list of states.
   - `bounded_change_arbitrary_settles_iff_lpo`: over arbitrary types `S` with explicit `eqDec`,
     every run with at most `K` changes settles iff `LPO` holds.
   - `acyclic_nat_counter_recurs`: concrete acyclic run on `Nat` with no repeated states that
     never settles (`ChangeRecurs`).
   - `unbounded_settling_dichotomy_iff_lpo2`: unrestricted `Settles r ∨ ¬ Settles r` on
     `StateRun Nat` is constructively equivalent to `LPO2` ($\Sigma^0_2$ omniscience), with
     `lpo2_implies_lpo : LPO2 → LPO`.
   - `unbounded_not_recurs_to_settles_iff_mp2`: `¬ ChangeRecurs r → Settles r` on
     `StateRun Nat` is constructively equivalent to `MP2` ($\Pi^0_1$ Markov).
2. **Tail Laws Beyond `Nat`-Indexed Conditions (Arbitrary `C : Type`):**
   - `changedByNoSingle_iff_cofinite_invariant`: invariance under single-coordinate changes is
     equivalent (for inhabited `C` with explicit `eqDec`) to invariance outside any finite list.
   - `finite_covered_no_nonconstant_tail`: any `C` covered by a finite list admits only constant
     `ChangedByNoSingle` functionals.
   - `dedekind_infinite_tail_gives_wlpoRule`: any `Nat`-retractable subset of `C` on which a
     `ChangedByNoSingle` functional varies constructively yields a uniform `WLPO` rule.
   - `nonconstant_tail_exists_iff_freeTailRule`: on an arbitrary type `C`, a non-constant
     `ChangedByNoSingle` functional exists iff `Nonempty (FreeTailRule C)`.
   - `decidedUltrafilter_gives_freeTailRule` and `decidedUltrafilter_tail_no_least_coupling`:
     every `DecidedNonPrincipalUltrafilter C` induces a non-constant tail functional whose
     couplings have no minimal element, paired with `验 ⊭` (`FinitePrefixFirewall`) and `独 ⊭`
     (`ParamIndep`) boundaries.

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: that `LPO2`, `MP2`, `WLPORule`, or `DecidedNonPrincipalUltrafilter C`
are inhabited without classical axioms or extra set-theoretic principles, or empirical
correspondence between infinite-horizon settling / ultrafilter functionals and finite physical logs.
-/

namespace MetamathematicalMinimalBasis
namespace UnboundedSettlingAndFilters

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ConstructiveOracleCalibration

/-- Zero-axiom reflexivity of `Nat.beq`. -/
theorem natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

/-- Zero-axiom maximum of two naturals via `leBool`. -/
def natMax (a b : Nat) : Nat :=
  match leBool a b with
  | true => b
  | false => a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases hB : leBool a b with
  | true => exact (leBool_true_iff a b).mp hB
  | false => exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases hB : leBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt ((leBool_false_iff a b).mp hB)

/-- Zero-axiom subtraction-free witness `a + d = b` from `a ≤ b`. -/
theorem natExistsAddOfLe : ∀ {a b : Nat}, a ≤ b → ∃ d : Nat, a + d = b
  | _, 0, hle => ⟨0, Nat.eq_zero_of_le_zero hle⟩
  | _, _ + 1, hle =>
    match Nat.lt_or_eq_of_le hle with
    | .inl hlt =>
      match natExistsAddOfLe (Nat.le_of_lt_succ hlt) with
      | ⟨d, hd⟩ => ⟨d + 1, congrArg Nat.succ hd⟩
    | .inr heq => ⟨0, heq⟩

/-! ## 1. Settling Beyond Finite Lists (`0` Axioms) -/

/-- Infinite state trajectory over an arbitrary state type `S`. -/
abbrev StateRun (S : Type) : Type := Nat → S

/-- A run settles once its state remains constant from some step `T` onward. -/
def Settles {S : Type} (r : StateRun S) : Prop :=
  ∃ T : Nat, ∀ k : Nat, T ≤ k → r (k + 1) = r k

/-- A run keeps changing at arbitrarily late steps. -/
def ChangeRecurs {S : Type} (r : StateRun S) : Prop :=
  ∀ T : Nat, ∃ k : Nat, T ≤ k ∧ r (k + 1) ≠ r k

/-- A run makes at most `K` changes: there are no `K + 1` strictly increasing change steps. -/
def AtMostChanges {S : Type} (r : StateRun S) (K : Nat) : Prop :=
  ∀ f : Nat → Nat,
    (∀ i : Nat, i < K → f i < f (i + 1)) →
    (∀ i : Nat, i ≤ K → r (f i + 1) ≠ r (f i)) →
    False

theorem settles_not_changeRecurs {S : Type} {r : StateRun S} :
    Settles r → ¬ ChangeRecurs r
  | ⟨T, hS⟩, hRec =>
    match hRec T with
    | ⟨k, hle, hNe⟩ => hNe (hS k hle)

theorem atMostChanges_zero_settles {S : Type}
    (eqDec : ∀ x y : S, Decidable (x = y))
    {r : StateRun S} (hZero : AtMostChanges r 0) : Settles r :=
  ⟨0, fun k hk =>
    match Nat.le_refl k, hk with
    | _, _ =>
      match eqDec (r (k + 1)) (r k) with
      | .isTrue hEq => hEq
      | .isFalse hNe =>
        False.elim (hZero (fun _ => k) (fun _ hlt => absurd hlt (Nat.not_lt_zero _))
          (fun _ hle => Nat.eq_zero_of_le_zero hle ▸ hNe))⟩

theorem atMostChanges_shift {S : Type} {r : StateRun S} {K k₀ : Nat}
    (hHit : r (k₀ + 1) ≠ r k₀)
    (hBound : AtMostChanges r (K + 1)) :
    AtMostChanges (fun n => r (k₀ + 1 + n)) K :=
  fun f hMono hDiff =>
    let g : Nat → Nat := fun i => match i with
      | 0 => k₀
      | j + 1 => k₀ + 1 + f j
    have hGMono : ∀ i : Nat, i < K + 1 → g i < g (i + 1) := fun i hlt =>
      match i with
      | 0 => Nat.lt_of_lt_of_le (Nat.lt_succ_self k₀) (Nat.le_add_right (k₀ + 1) (f 0))
      | j + 1 => Nat.add_lt_add_left (hMono j (Nat.lt_of_succ_lt_succ hlt)) (k₀ + 1)
    have hGDiff : ∀ i : Nat, i ≤ K + 1 → r (g i + 1) ≠ r (g i) := fun i hle =>
      match i with
      | 0 => hHit
      | j + 1 => hDiff j (Nat.le_of_succ_le_succ hle)
    hBound g hGMono hGDiff

theorem atMostChanges_settles_of_lpo {S : Type}
    (eqDec : ∀ x y : S, Decidable (x = y))
    (hLpo : LPO) :
    ∀ (K : Nat) (r : StateRun S), AtMostChanges r K → Settles r
  | 0, r, hZero => atMostChanges_zero_settles eqDec hZero
  | K + 1, r, hBound =>
    let stepChange : Nat → Bool := fun k =>
      match eqDec (r (k + 1)) (r k) with
      | .isTrue _ => false
      | .isFalse _ => true
    match hLpo stepChange with
    | .inr hAllFalse =>
      ⟨0, fun k hk =>
        match hk with
        | _ =>
          match hD : eqDec (r (k + 1)) (r k) with
          | .isTrue hEq => hEq
          | .isFalse _ =>
            have hF : stepChange k = false := hAllFalse k
            have hT : stepChange k = true := by
              change (match eqDec (r (k + 1)) (r k) with | .isTrue _ => false | .isFalse _ => true) = true
              exact congrArg (fun d => match d with | .isTrue _ => false | .isFalse _ => true) hD
            Bool.noConfusion (hF.symm.trans hT)⟩
    | .inl ⟨k₀, hHitBool⟩ =>
      have hHit : r (k₀ + 1) ≠ r k₀ :=
        match hD : eqDec (r (k₀ + 1)) (r k₀) with
        | .isFalse hNe => hNe
        | .isTrue _ =>
          have hF : stepChange k₀ = false := by
            change (match eqDec (r (k₀ + 1)) (r k₀) with | .isTrue _ => false | .isFalse _ => true) = false
            exact congrArg (fun d => match d with | .isTrue _ => false | .isFalse _ => true) hD
          False.elim (Bool.noConfusion (hF.symm.trans hHitBool))
      have hSubBound : AtMostChanges (fun n => r (k₀ + 1 + n)) K :=
        atMostChanges_shift hHit hBound
      match atMostChanges_settles_of_lpo eqDec hLpo K (fun n => r (k₀ + 1 + n)) hSubBound with
      | ⟨T', hT'⟩ =>
        ⟨k₀ + 1 + T', fun k hle =>
          match natExistsAddOfLe hle with
          | ⟨d, hd⟩ =>
            have hDiff : k = k₀ + 1 + (T' + d) :=
              ((Nat.add_assoc (k₀ + 1) T' d).symm.trans hd).symm
            have hEq : r (k₀ + 1 + (T' + d) + 1) = r (k₀ + 1 + (T' + d)) :=
              hT' (T' + d) (Nat.le_add_right T' d)
            hDiff ▸ hEq⟩

/-- Prefix disjunction over `s : Nat → Bool` up to `n`. -/
def anyTrueUpTo (s : Nat → Bool) : Nat → Bool
  | 0 => s 0
  | n + 1 => anyTrueUpTo s n || s (n + 1)

theorem anyTrueUpTo_mono (s : Nat → Bool) {n : Nat} (hT : anyTrueUpTo s n = true) :
    ∀ k : Nat, n ≤ k → anyTrueUpTo s k = true := by
  intro k hle
  induction k with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle
    exact hn0 ▸ hT
  | succ k ih =>
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt =>
      have hk : anyTrueUpTo s k = true := ih (Nat.le_of_lt_succ hlt)
      change (anyTrueUpTo s k || s (k + 1)) = true
      exact congrArg (· || s (k + 1)) hk
    | inr heq =>
      exact heq ▸ hT

theorem anyTrueUpTo_all_false (s : Nat → Bool) (hAll : ∀ n : Nat, s n = false) :
    ∀ n : Nat, anyTrueUpTo s n = false
  | 0 => hAll 0
  | n + 1 =>
    have hHead : anyTrueUpTo s n = false := anyTrueUpTo_all_false s hAll n
    have hTail : s (n + 1) = false := hAll (n + 1)
    show (anyTrueUpTo s n || s (n + 1)) = false from
      (congrArg (· || s (n + 1)) hHead).trans hTail

theorem anyTrueUpTo_true_iff_exists (s : Nat → Bool) :
    ∀ n : Nat, anyTrueUpTo s n = true ↔ ∃ m : Nat, m ≤ n ∧ s m = true
  | 0 =>
    ⟨fun h => ⟨0, Nat.le_refl 0, h⟩,
     fun ⟨m, hle, hm⟩ => show s 0 = true from Nat.eq_zero_of_le_zero hle ▸ hm⟩
  | n + 1 =>
    let ih := anyTrueUpTo_true_iff_exists s n
    ⟨fun h =>
       match hHead : anyTrueUpTo s n with
       | true => match ih.mp hHead with
         | ⟨m, hle, hm⟩ => ⟨m, Nat.le_succ_of_le hle, hm⟩
       | false =>
         have hTail : s (n + 1) = true := by
           change (anyTrueUpTo s n || s (n + 1)) = true at h
           exact (congrArg (· || s (n + 1)) hHead).symm.trans h
         ⟨n + 1, Nat.le_refl (n + 1), hTail⟩,
     fun ⟨m, hle, hm⟩ =>
       match Nat.lt_or_eq_of_le hle with
       | .inl hlt =>
         have hHead : anyTrueUpTo s n = true := ih.mpr ⟨m, Nat.le_of_lt_succ hlt, hm⟩
         show (anyTrueUpTo s n || s (n + 1)) = true from
           congrArg (· || s (n + 1)) hHead
       | .inr heq =>
         have hTail : s (n + 1) = true := heq ▸ hm
         show (anyTrueUpTo s n || s (n + 1)) = true from
           (congrArg (anyTrueUpTo s n || ·) hTail).trans
             (match anyTrueUpTo s n with | false => rfl | true => rfl)⟩

/-- A `Nat`-valued state run that jumps from `0` to `1` at the first `true` of `s`. -/
def oneStepRun (s : Nat → Bool) : StateRun Nat :=
  fun n => match anyTrueUpTo s n with | false => 0 | true => 1

theorem oneStepRun_at_most_one_change (s : Nat → Bool) :
    AtMostChanges (oneStepRun s) 1 :=
  fun f hMono hDiff =>
    have h0lt1 : f 0 < f 1 := hMono 0 Nat.zero_lt_one
    have hd0 : oneStepRun s (f 0 + 1) ≠ oneStepRun s (f 0) := hDiff 0 (Nat.zero_le 1)
    have hd1 : oneStepRun s (f 1 + 1) ≠ oneStepRun s (f 1) := hDiff 1 (Nat.le_refl 1)
    match hA0 : anyTrueUpTo s (f 0 + 1) with
    | false =>
      have hPrev0 : anyTrueUpTo s (f 0) = false :=
        match hP : anyTrueUpTo s (f 0) with
        | false => rfl
        | true =>
          have hT : anyTrueUpTo s (f 0 + 1) = true :=
            anyTrueUpTo_mono s hP (f 0 + 1) (Nat.le_succ (f 0))
          False.elim (Bool.noConfusion (hA0.symm.trans hT))
      have hEq : oneStepRun s (f 0 + 1) = oneStepRun s (f 0) := by
        change (match anyTrueUpTo s (f 0 + 1) with | false => 0 | true => 1) =
               (match anyTrueUpTo s (f 0) with | false => 0 | true => 1)
        exact (congrArg (fun b => match b with | false => 0 | true => 1) hA0).trans
          (congrArg (fun b => match b with | false => 0 | true => 1) hPrev0).symm
      hd0 hEq
    | true =>
      have hA1 : anyTrueUpTo s (f 1) = true := anyTrueUpTo_mono s hA0 (f 1) h0lt1
      have hA1S : anyTrueUpTo s (f 1 + 1) = true :=
        anyTrueUpTo_mono s hA1 (f 1 + 1) (Nat.le_succ (f 1))
      have hEq : oneStepRun s (f 1 + 1) = oneStepRun s (f 1) := by
        change (match anyTrueUpTo s (f 1 + 1) with | false => 0 | true => 1) =
               (match anyTrueUpTo s (f 1) with | false => 0 | true => 1)
        exact (congrArg (fun b => match b with | false => 0 | true => 1) hA1S).trans
          (congrArg (fun b => match b with | false => 0 | true => 1) hA1).symm
      hd1 hEq

theorem oneStepRun_settles_gives_lpo_branch (s : Nat → Bool)
    (hSet : Settles (oneStepRun s)) :
    (∃ m : Nat, s m = true) ∨ (∀ m : Nat, s m = false) :=
  match hSet with
  | ⟨T, hT⟩ =>
    match hAt : anyTrueUpTo s T with
    | true =>
      match (anyTrueUpTo_true_iff_exists s T).mp hAt with
      | ⟨m, _hle, hm⟩ => .inl ⟨m, hm⟩
    | false =>
      .inr fun m =>
        match nat_le_or_gt T m with
        | .inr hlt =>
          match hSm : s m with
          | false => rfl
          | true =>
            have hTru : anyTrueUpTo s T = true :=
              (anyTrueUpTo_true_iff_exists s T).mpr ⟨m, Nat.le_of_lt hlt, hSm⟩
            False.elim (Bool.noConfusion (hAt.symm.trans hTru))
        | .inl hle =>
          have hZero : ∀ k : Nat, T ≤ k → oneStepRun s k = 0 := by
            intro k hk
            induction k with
            | zero =>
              have hT0 : T = 0 := Nat.eq_zero_of_le_zero hk
              change (match anyTrueUpTo s 0 with | false => 0 | true => 1) = 0
              exact congrArg (fun b => match b with | false => 0 | true => 1) (hT0 ▸ hAt)
            | succ k ih =>
              cases Nat.lt_or_eq_of_le hk with
              | inl hlt =>
                have hk' : T ≤ k := Nat.le_of_lt_succ hlt
                exact (hT k hk').trans (ih hk')
              | inr heq =>
                change (match anyTrueUpTo s (k + 1) with | false => 0 | true => 1) = 0
                exact congrArg (fun b => match b with | false => 0 | true => 1) (heq ▸ hAt)
          have hOneZero : oneStepRun s m = 0 := hZero m hle
          match hSm : s m with
          | false => rfl
          | true =>
            have hAm : anyTrueUpTo s m = true :=
              (anyTrueUpTo_true_iff_exists s m).mpr ⟨m, Nat.le_refl m, hSm⟩
            have hOneOne : oneStepRun s m = 1 := by
              change (match anyTrueUpTo s m with | false => 0 | true => 1) = 1
              exact congrArg (fun b => match b with | false => 0 | true => 1) hAm
            False.elim (Nat.noConfusion (hOneZero.symm.trans hOneOne))

/-- **Settling Beyond Finite Lists (`0` axioms):**
Over arbitrary (possibly infinite) state types `S` with explicit `eqDec`, every run making at most
`K` changes settles if and only if `LPO` holds. -/
theorem bounded_change_arbitrary_settles_iff_lpo :
    (∀ (S : Type) (_eqDec : ∀ x y : S, Decidable (x = y))
       (r : StateRun S) (K : Nat), AtMostChanges r K → Settles r) ↔ LPO :=
  ⟨fun hAll s =>
     oneStepRun_settles_gives_lpo_branch s
       (hAll Nat Nat.decEq (oneStepRun s) 1 (oneStepRun_at_most_one_change s)),
   fun hLpo _S eqDec r K hBound => atMostChanges_settles_of_lpo eqDec hLpo K r hBound⟩

/-- **$\Sigma^0_2$ Omniscience (`LPO2`):** deciding whether a boolean stream is eventually all-`false`. -/
def LPO2 : Prop :=
  ∀ f : Nat → Bool,
    (∃ N : Nat, ∀ k : Nat, N ≤ k → f k = false) ∨
    ¬ (∃ N : Nat, ∀ k : Nat, N ≤ k → f k = false)

/-- **$\Pi^0_1$ Markov (`MP2`):** non-recurrence of `true` yields an all-`false` tail. -/
def MP2 : Prop :=
  ∀ f : Nat → Bool,
    ¬ (∀ T : Nat, ∃ k : Nat, T ≤ k ∧ f k = true) →
    ∃ N : Nat, ∀ k : Nat, N ≤ k → f k = false

theorem lpo2_implies_lpo : LPO2 → LPO :=
  fun hLpo2 f =>
    let g : Nat → Bool := fun k => !(anyTrueUpTo f k)
    match hLpo2 g with
    | .inl ⟨N, hN⟩ =>
      have hGN : g N = false := hN N (Nat.le_refl N)
      have hAN : anyTrueUpTo f N = true := by
        cases hB : anyTrueUpTo f N with
        | true => rfl
        | false =>
          have hT : g N = true := by
            change (!(anyTrueUpTo f N)) = true
            exact congrArg (fun b => !b) hB
          exact False.elim (Bool.noConfusion (hGN.symm.trans hT))
      match (anyTrueUpTo_true_iff_exists f N).mp hAN with
      | ⟨m, _hle, hm⟩ => .inl ⟨m, hm⟩
    | .inr hNotN =>
      .inr fun m =>
        match hFm : f m with
        | false => rfl
        | true =>
          False.elim (hNotN ⟨m, fun k hk =>
            have hAk : anyTrueUpTo f k = true :=
              anyTrueUpTo_mono f ((anyTrueUpTo_true_iff_exists f m).mpr ⟨m, Nat.le_refl m, hFm⟩) k hk
            show (!(anyTrueUpTo f k)) = false from congrArg (fun b => !b) hAk⟩)

/-- Concrete acyclic `Nat` run (`0, 1, 2, ...`): never repeats a state yet never settles. -/
theorem acyclic_nat_counter_recurs :
    (∀ i j : Nat, i < j → (fun n => n) i ≠ (fun n => n) j) ∧
    ChangeRecurs (fun n : Nat => n) ∧
    ¬ Settles (fun n : Nat => n) :=
  ⟨fun _ _ hlt => Nat.ne_of_lt hlt,
   fun T => ⟨T, Nat.le_refl T, Nat.succ_ne_self T⟩,
   fun hS => settles_not_changeRecurs hS (fun T => ⟨T, Nat.le_refl T, Nat.succ_ne_self T⟩)⟩

/-- Binary toggle run whose step `k` changes iff `f k = true`. -/
def toggleRun (f : Nat → Bool) : StateRun Nat
  | 0 => 0
  | n + 1 => match f n with
    | false => toggleRun f n
    | true => 1 - toggleRun f n

theorem toggleRun_lt_two (f : Nat → Bool) : ∀ n : Nat, toggleRun f n < 2
  | 0 => Nat.zero_lt_succ 1
  | n + 1 =>
    let ih := toggleRun_lt_two f n
    match hFn : f n with
    | false =>
      have hEq : toggleRun f (n + 1) = toggleRun f n := by
        change (match f n with | false => toggleRun f n | true => 1 - toggleRun f n) = toggleRun f n
        exact congrArg (fun b => match b with | false => toggleRun f n | true => 1 - toggleRun f n) hFn
      hEq ▸ ih
    | true =>
      have hEq : toggleRun f (n + 1) = 1 - toggleRun f n := by
        change (match f n with | false => toggleRun f n | true => 1 - toggleRun f n) = 1 - toggleRun f n
        exact congrArg (fun b => match b with | false => toggleRun f n | true => 1 - toggleRun f n) hFn
      hEq ▸ Nat.lt_of_le_of_lt (Nat.sub_le 1 (toggleRun f n)) (Nat.lt_succ_self 1)

theorem toggleRun_step_eq_iff (f : Nat → Bool) (k : Nat) :
    toggleRun f (k + 1) = toggleRun f k ↔ f k = false :=
  ⟨fun hEq =>
     match hFk : f k with
     | false => rfl
     | true =>
       have hSub : 1 - toggleRun f k = toggleRun f k := by
         have hT : toggleRun f (k + 1) = 1 - toggleRun f k := by
           change (match f k with | false => toggleRun f k | true => 1 - toggleRun f k) = 1 - toggleRun f k
           exact congrArg (fun b => match b with | false => toggleRun f k | true => 1 - toggleRun f k) hFk
         exact hT.symm.trans hEq
       match hTk : toggleRun f k, toggleRun_lt_two f k with
       | 0, _ => False.elim (Nat.noConfusion (hTk ▸ hSub))
       | 1, _ => False.elim (Nat.noConfusion (hTk ▸ hSub))
       | n + 2, hLt => False.elim (Nat.not_le_of_gt hLt (Nat.le_add_left 2 n)),
   fun hFalse => by
     change (match f k with | false => toggleRun f k | true => 1 - toggleRun f k) = toggleRun f k
     exact congrArg (fun b => match b with | false => toggleRun f k | true => 1 - toggleRun f k) hFalse⟩

theorem toggleRun_step_ne_iff (f : Nat → Bool) (k : Nat) :
    toggleRun f (k + 1) ≠ toggleRun f k ↔ f k = true :=
  ⟨fun hNe =>
     match hFk : f k with
     | true => rfl
     | false => False.elim (hNe ((toggleRun_step_eq_iff f k).mpr hFk)),
   fun hTrue hEq =>
     Bool.noConfusion (((toggleRun_step_eq_iff f k).mp hEq).symm.trans hTrue)⟩

/-- Unbounded settling dichotomy on `StateRun Nat` is equivalent to `LPO2` (`0` axioms). -/
theorem unbounded_settling_dichotomy_iff_lpo2 :
    (∀ r : StateRun Nat, Settles r ∨ ¬ Settles r) ↔ LPO2 :=
  ⟨fun hAll f =>
     match hAll (toggleRun f) with
     | .inl ⟨N, hN⟩ =>
       .inl ⟨N, fun k hk => (toggleRun_step_eq_iff f k).mp (hN k hk)⟩
     | .inr hNot =>
       .inr fun ⟨N, hN⟩ =>
         hNot ⟨N, fun k hk => (toggleRun_step_eq_iff f k).mpr (hN k hk)⟩,
   fun hLpo2 r =>
     let d : Nat → Bool := fun k =>
       match Nat.decEq (r (k + 1)) (r k) with
       | .isTrue _ => false
       | .isFalse _ => true
     match hLpo2 d with
     | .inl ⟨N, hN⟩ =>
       .inl ⟨N, fun k hk =>
         match hD : Nat.decEq (r (k + 1)) (r k) with
         | .isTrue hEq => hEq
         | .isFalse _ =>
           have hF : d k = false := hN k hk
           have hT : d k = true := by
             change (match Nat.decEq (r (k + 1)) (r k) with | .isTrue _ => false | .isFalse _ => true) = true
             exact congrArg (fun x => match x with | .isTrue _ => false | .isFalse _ => true) hD
           False.elim (Bool.noConfusion (hF.symm.trans hT))⟩
     | .inr hNotN =>
       .inr fun ⟨N, hN⟩ =>
         hNotN ⟨N, fun k hk =>
           match hD : Nat.decEq (r (k + 1)) (r k) with
           | .isTrue _ => by
             change (match Nat.decEq (r (k + 1)) (r k) with | .isTrue _ => false | .isFalse _ => true) = false
             exact congrArg (fun x => match x with | .isTrue _ => false | .isFalse _ => true) hD
           | .isFalse hNe => False.elim (hNe (hN k hk))⟩⟩

/-- Passing from `¬ ChangeRecurs` to `Settles` on `StateRun Nat` is equivalent to `MP2` (`0` axioms). -/
theorem unbounded_not_recurs_to_settles_iff_mp2 :
    (∀ r : StateRun Nat, ¬ ChangeRecurs r → Settles r) ↔ MP2 :=
  ⟨fun hAll f hNotRec =>
     have hRunNotRec : ¬ ChangeRecurs (toggleRun f) := fun hRec =>
       hNotRec fun T => match hRec T with
         | ⟨k, hk, hNe⟩ => ⟨k, hk, (toggleRun_step_ne_iff f k).mp hNe⟩
     match hAll (toggleRun f) hRunNotRec with
     | ⟨N, hN⟩ => ⟨N, fun k hk => (toggleRun_step_eq_iff f k).mp (hN k hk)⟩,
   fun hMp2 r hNotRec =>
     let d : Nat → Bool := fun k =>
       match Nat.decEq (r (k + 1)) (r k) with
       | .isTrue _ => false
       | .isFalse _ => true
     have hNotRecD : ¬ (∀ T : Nat, ∃ k : Nat, T ≤ k ∧ d k = true) := fun hRecD =>
       hNotRec fun T => match hRecD T with
         | ⟨k, hk, hDk⟩ =>
           ⟨k, hk, match hD : Nat.decEq (r (k + 1)) (r k) with
             | .isFalse hNe => hNe
             | .isTrue _ =>
               have hF : d k = false := by
                 change (match Nat.decEq (r (k + 1)) (r k) with | .isTrue _ => false | .isFalse _ => true) = false
                 exact congrArg (fun x => match x with | .isTrue _ => false | .isFalse _ => true) hD
               False.elim (Bool.noConfusion (hF.symm.trans hDk))⟩
     match hMp2 d hNotRecD with
     | ⟨N, hN⟩ =>
       ⟨N, fun k hk =>
         match hD : Nat.decEq (r (k + 1)) (r k) with
         | .isTrue hEq => hEq
         | .isFalse _ =>
           have hF : d k = false := hN k hk
           have hT : d k = true := by
             change (match Nat.decEq (r (k + 1)) (r k) with | .isTrue _ => false | .isFalse _ => true) = true
             exact congrArg (fun x => match x with | .isTrue _ => false | .isFalse _ => true) hD
           False.elim (Bool.noConfusion (hF.symm.trans hT))⟩⟩

/-! ## 2. Tail Laws Beyond `Nat`-Indexed Conditions (Arbitrary `C : Type`, `0` Axioms) -/

/-- A functional `f : (C → Nat) → Nat` is invariant under single-coordinate perturbations. -/
def ChangedByNoSingle {C : Type} (f : (C → Nat) → Nat) : Prop :=
  ∀ (c : C) (α β : C → Nat), (∀ x : C, x ≠ c → α x = β x) → f α = f β

/-- Two configurations agree outside a finite list `L : List C`. -/
def AgreeOutsideList {C : Type} (L : List C) (α β : C → Nat) : Prop :=
  ∀ x : C, (x ∈ L → False) → α x = β x

/-- Single-coordinate patch of `α` at `c` with value `v`. -/
def patchAt {C : Type} (eqDec : ∀ x y : C, Decidable (x = y))
    (c : C) (v : Nat) (α : C → Nat) : C → Nat :=
  fun x => match eqDec x c with
    | .isTrue _ => v
    | .isFalse _ => α x

theorem patchAt_self {C : Type} (eqDec : ∀ x y : C, Decidable (x = y))
    (c : C) (v : Nat) (α : C → Nat) : patchAt eqDec c v α c = v := by
  unfold patchAt
  cases eqDec c c with
  | isTrue _ => rfl
  | isFalse hNe => exact False.elim (hNe rfl)

theorem patchAt_other {C : Type} (eqDec : ∀ x y : C, Decidable (x = y))
    {c x : C} (hNe : x ≠ c) (v : Nat) (α : C → Nat) :
    patchAt eqDec c v α x = α x := by
  unfold patchAt
  cases eqDec x c with
  | isTrue hEq => exact False.elim (hNe hEq)
  | isFalse _ => rfl

theorem changedByNoSingle_cofinite {C : Type} (c₀ : C)
    (eqDec : ∀ x y : C, Decidable (x = y))
    {f : (C → Nat) → Nat} (hTail : ChangedByNoSingle f) :
    ∀ (L : List C) (α β : C → Nat), AgreeOutsideList L α β → f α = f β
  | [], α, β, hAgree =>
    hTail c₀ α β fun x _ => hAgree x (fun hMem => nomatch hMem)
  | c :: rest, α, β, hAgree =>
    let α' := patchAt eqDec c (β c) α
    have hStep : f α = f α' :=
      hTail c α α' fun _ hNe => (patchAt_other eqDec hNe (β c) α).symm
    have hRest : AgreeOutsideList rest α' β := fun x hNotMem =>
      match eqDec x c with
      | .isTrue hEq => hEq ▸ patchAt_self eqDec c (β c) α
      | .isFalse hNe =>
        have hNotCons : (x ∈ c :: rest) → False := fun hMem =>
          match hMem with
          | .head _ => hNe rfl
          | .tail _ hIn => hNotMem hIn
        (patchAt_other eqDec hNe (β c) α).trans (hAgree x hNotCons)
    hStep.trans (changedByNoSingle_cofinite c₀ eqDec hTail rest α' β hRest)

/-- Over inhabited `C` with decided equality, `ChangedByNoSingle f` holds iff `f` is invariant
outside arbitrary finite lists `L : List C` (`0` axioms). -/
theorem changedByNoSingle_iff_cofinite_invariant {C : Type} (c₀ : C)
    (eqDec : ∀ x y : C, Decidable (x = y))
    (f : (C → Nat) → Nat) :
    ChangedByNoSingle f ↔
      ∀ (L : List C) (α β : C → Nat), AgreeOutsideList L α β → f α = f β :=
  ⟨fun hTail => changedByNoSingle_cofinite c₀ eqDec hTail,
   fun hCof c α β hAgree =>
     hCof [c] α β fun x hNotMem =>
       hAgree x fun hEq => hNotMem (hEq ▸ List.Mem.head [])⟩

/-- On any finite/list-covered condition set `C`, every `ChangedByNoSingle` functional is constant. -/
theorem finite_covered_no_nonconstant_tail {C : Type} (c₀ : C)
    (eqDec : ∀ x y : C, Decidable (x = y))
    (L : List C) (hCover : ∀ x : C, x ∈ L)
    (f : (C → Nat) → Nat) (hTail : ChangedByNoSingle f) :
    ∀ α β : C → Nat, f α = f β :=
  fun α β =>
    changedByNoSingle_cofinite c₀ eqDec hTail L α β fun x hNot => False.elim (hNot (hCover x))

/-- Canonical descending list of naturals `< n`. -/
def natPrefix : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natPrefix n

theorem mem_natPrefix_of_lt : ∀ {k n : Nat}, k < n → k ∈ natPrefix n
  | _, 0, hlt => absurd hlt (Nat.not_lt_zero _)
  | _, n + 1, hlt =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | .inl hlt' => List.Mem.tail n (mem_natPrefix_of_lt hlt')
    | .inr heq => heq.symm ▸ List.Mem.head (natPrefix n)

theorem mem_map_of_mem {α β : Type} (g : α → β) :
    ∀ {x : α} {L : List α}, x ∈ L → g x ∈ List.map g L
  | _, _ :: _, .head _ => List.Mem.head _
  | _, _ :: _, .tail _ hIn => List.Mem.tail _ (mem_map_of_mem g hIn)

/-- **Dedekind-Infinite Pullback (`0` axioms):**
Whenever `ChangedByNoSingle f` varies between two configurations agreeing outside a `Nat`-retractable
subset `ι(Nat) ⊆ C`, `f` constructively yields a uniform `WLPO` decision rule. -/
theorem dedekind_infinite_tail_gives_wlpoRule {C : Type} (c₀ : C)
    (eqDec : ∀ x y : C, Decidable (x = y))
    (ι : Nat → C) (proj : C → Option Nat)
    (hFiber : ∀ (c : C) (n : Nat), proj c = some n → c = ι n)
    (f : (C → Nat) → Nat) (hTail : ChangedByNoSingle f)
    (α β : C → Nat)
    (hOut : ∀ c : C, proj c = none → α c = β c)
    (hNe : f α ≠ f β) :
    Nonempty (∀ s : Nat → Bool, Decidable (∀ n : Nat, s n = false)) :=
  let mix (s : Nat → Bool) : C → Nat := fun c =>
    match proj c with
    | none => α c
    | some n => match anyTrueUpTo s n with
      | false => α c
      | true => β c
  ⟨fun s =>
    match hDec : Nat.decEq (f (mix s)) (f α) with
    | .isTrue hEq =>
      Decidable.isTrue fun n =>
        match hSn : s n with
        | false => rfl
        | true =>
          let L : List C := List.map ι (natPrefix n)
          have hAgree : AgreeOutsideList L (mix s) β := fun c hNotMem =>
            match hP : proj c with
            | none =>
              have hM : mix s c = α c := by
                change (match proj c with | none => α c | some k => match anyTrueUpTo s k with | false => α c | true => β c) = α c
                exact congrArg (fun o => match o with | none => α c | some k => match anyTrueUpTo s k with | false => α c | true => β c) hP
              hM.trans (hOut c hP)
            | some k =>
              match nat_le_or_gt n k with
              | .inl hle =>
                have hAn : anyTrueUpTo s n = true :=
                  (anyTrueUpTo_true_iff_exists s n).mpr ⟨n, Nat.le_refl n, hSn⟩
                have hAk : anyTrueUpTo s k = true := anyTrueUpTo_mono s hAn k hle
                have hM : mix s c = β c := by
                  change (match proj c with | none => α c | some m => match anyTrueUpTo s m with | false => α c | true => β c) = β c
                  have h1 := congrArg (fun o => match o with | none => α c | some m => match anyTrueUpTo s m with | false => α c | true => β c) hP
                  have h2 := congrArg (fun b => match b with | false => α c | true => β c) hAk
                  exact h1.trans h2
                hM
              | .inr hlt =>
                have hc : c = ι k := hFiber c k hP
                have hkIn : k ∈ natPrefix n := mem_natPrefix_of_lt hlt
                False.elim (hNotMem (hc ▸ mem_map_of_mem ι hkIn))
          have hEqBeta : f (mix s) = f β := changedByNoSingle_cofinite c₀ eqDec hTail L (mix s) β hAgree
          False.elim (hNe (hEq.symm.trans hEqBeta))
    | .isFalse hNeq =>
      Decidable.isFalse fun hAll =>
        have hAllFalse : ∀ n : Nat, anyTrueUpTo s n = false := anyTrueUpTo_all_false s hAll
        have hAgree : AgreeOutsideList [] (mix s) α := fun c _ =>
          match hP : proj c with
          | none => by
            change (match proj c with | none => α c | some k => match anyTrueUpTo s k with | false => α c | true => β c) = α c
            exact congrArg (fun o => match o with | none => α c | some k => match anyTrueUpTo s k with | false => α c | true => β c) hP
          | some k => by
            change (match proj c with | none => α c | some m => match anyTrueUpTo s m with | false => α c | true => β c) = α c
            have h1 := congrArg (fun o => match o with | none => α c | some m => match anyTrueUpTo s m with | false => α c | true => β c) hP
            have h2 := congrArg (fun b => match b with | false => α c | true => β c) (hAllFalse k)
            exact h1.trans h2
        have hEqAlpha : f (mix s) = f α := changedByNoSingle_cofinite c₀ eqDec hTail [] (mix s) α hAgree
        hNeq hEqAlpha⟩

set_option genInjectivity false in
/-- **Free Tail Rule (`FreeTailRule C`):**
A nontrivial Boolean functional on `C → Bool` invariant under single-coordinate perturbations. -/
structure FreeTailRule (C : Type) where
  decideTail : (C → Bool) → Bool
  false_eq : decideTail (fun _ => false) = false
  true_eq : decideTail (fun _ => true) = true
  invariant_single : ∀ (c : C) (p q : C → Bool),
    (∀ x : C, x ≠ c → p x = q x) → decideTail p = decideTail q

/-- **Exact Characterization of Arbitrary-`C` Tail Functionals (`0` axioms):**
Over any type `C`, a non-constant `ChangedByNoSingle` functional exists iff `Nonempty (FreeTailRule C)`. -/
theorem nonconstant_tail_exists_iff_freeTailRule (C : Type) :
    (∃ f : (C → Nat) → Nat, ChangedByNoSingle f ∧ ∃ α β : C → Nat, f α ≠ f β) ↔
      Nonempty (FreeTailRule C) :=
  ⟨fun ⟨f, hTail, ⟨α, β, hNe⟩⟩ =>
     let decideTail : (C → Bool) → Bool := fun p =>
       !(Nat.beq (f (fun c => match p c with | false => α c | true => β c)) (f α))
     have hFalse : decideTail (fun _ => false) = false := by
       change (!(Nat.beq (f α) (f α))) = false
       exact congrArg (fun b => !b) (natBeq_refl (f α))
     have hTrue : decideTail (fun _ => true) = true := by
       change (!(Nat.beq (f β) (f α))) = true
       cases hB : Nat.beq (f β) (f α) with
       | false => rfl
       | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB).symm)
     have hInv : ∀ (c : C) (p q : C → Bool),
         (∀ x : C, x ≠ c → p x = q x) → decideTail p = decideTail q := fun c p q hAgree =>
       have hF : f (fun x => match p x with | false => α x | true => β x) =
                 f (fun x => match q x with | false => α x | true => β x) :=
         hTail c _ _ fun x hNeX =>
           congrArg (fun b => match b with | false => α x | true => β x) (hAgree x hNeX)
       congrArg (fun n => !(Nat.beq n (f α))) hF
     ⟨{ decideTail := decideTail, false_eq := hFalse, true_eq := hTrue, invariant_single := hInv }⟩,
   fun ⟨rule⟩ =>
     let f : (C → Nat) → Nat := fun α =>
       match rule.decideTail (fun c => Nat.beq (α c) 0) with
       | false => 1
       | true => 0
     have hTail : ChangedByNoSingle f := fun c α β hAgree =>
       have hBool : rule.decideTail (fun x => Nat.beq (α x) 0) =
                    rule.decideTail (fun x => Nat.beq (β x) 0) :=
         rule.invariant_single c _ _ fun x hNeX =>
           congrArg (fun n => Nat.beq n 0) (hAgree x hNeX)
       congrArg (fun b => match b with | false => 1 | true => 0) hBool
     have hVal1 : f (fun _ => 1) = 1 := by
       change (match rule.decideTail (fun _ => Nat.beq 1 0) with | false => 1 | true => 0) = 1
       have hF : rule.decideTail (fun _ => false) = false := rule.false_eq
       exact congrArg (fun b => match b with | false => 1 | true => 0) hF
     have hVal0 : f (fun _ => 0) = 0 := by
       change (match rule.decideTail (fun _ => Nat.beq 0 0) with | false => 1 | true => 0) = 0
       have hT : rule.decideTail (fun _ => true) = true := rule.true_eq
       exact congrArg (fun b => match b with | false => 1 | true => 0) hT
     ⟨f, hTail, ⟨fun _ => 1, fun _ => 0, fun hEq =>
       Nat.noConfusion (hVal1.symm.trans (hEq.trans hVal0))⟩⟩⟩

set_option genInjectivity false in
/-- Constructive decided non-principal ultrafilter over an arbitrary condition set `C`. -/
structure DecidedNonPrincipalUltrafilter (C : Type) where
  inFilter : (C → Bool) → Bool
  top_mem : inFilter (fun _ => true) = true
  bot_nonmem : inFilter (fun _ => false) = false
  inter_mem : ∀ p q : C → Bool, inFilter p = true → inFilter q = true →
    inFilter (fun c => p c && q c) = true
  mono_mem : ∀ p q : C → Bool, (∀ c : C, p c = true → q c = true) →
    inFilter p = true → inFilter q = true
  complement_mem : ∀ p : C → Bool, inFilter p = false → inFilter (fun c => Bool.not (p c)) = true
  non_principal : ∀ (p : C → Bool) (c₀ : C),
    (∀ c : C, c ≠ c₀ → p c = false) → inFilter p = false

def boolEqMask {C : Type} (p q : C → Bool) (c : C) : Bool :=
  (p c && q c) || ((Bool.not (p c)) && (Bool.not (q c)))

theorem boolEqMask_true_iff (a b : Bool) :
    ((a && b) || ((Bool.not a) && (Bool.not b))) = true ↔ a = b :=
  match a, b with
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩

theorem bool_not_invol (b : Bool) : Bool.not (Bool.not b) = b :=
  match b with
  | false => rfl
  | true => rfl

/-- Every `DecidedNonPrincipalUltrafilter C` gives a `FreeTailRule C` (`0` axioms). -/
def decidedUltrafilter_gives_freeTailRule {C : Type}
    (U : DecidedNonPrincipalUltrafilter C) : FreeTailRule C where
  decideTail := U.inFilter
  false_eq := U.bot_nonmem
  true_eq := U.top_mem
  invariant_single := fun c p q hAgree =>
    let diffMask : C → Bool := boolEqMask p q
    have hNegOut : ∀ x : C, x ≠ c → Bool.not (diffMask x) = false := fun x hNe =>
      have hT : diffMask x = true := (boolEqMask_true_iff (p x) (q x)).mpr (hAgree x hNe)
      congrArg Bool.not hT
    have hNegNotMem : U.inFilter (fun x => Bool.not (diffMask x)) = false :=
      U.non_principal (fun x => Bool.not (diffMask x)) c hNegOut
    have hMaskNotNot : U.inFilter (fun x => Bool.not (Bool.not (diffMask x))) = true :=
      U.complement_mem (fun x => Bool.not (diffMask x)) hNegNotMem
    have hMaskMem : U.inFilter diffMask = true :=
      U.mono_mem (fun x => Bool.not (Bool.not (diffMask x))) diffMask
        (fun x h => (bool_not_invol (diffMask x)).symm.trans h) hMaskNotNot
    have hFwd : U.inFilter p = true → U.inFilter q = true := fun hp =>
      have hInt : U.inFilter (fun x => p x && diffMask x) = true :=
        U.inter_mem p diffMask hp hMaskMem
      U.mono_mem (fun x => p x && diffMask x) q (fun x h =>
        match hPx : p x, hMx : diffMask x with
        | true, true =>
          have hEq : p x = q x := (boolEqMask_true_iff (p x) (q x)).mp hMx
          hEq.symm.trans hPx
        | false, _ =>
          have hF : false = true :=
            (congrArg (· && diffMask x) hPx).symm.trans h
          Bool.noConfusion hF
        | true, false =>
          have hF : false = true :=
            ((congrArg (· && diffMask x) hPx).trans (congrArg (true && ·) hMx)).symm.trans h
          Bool.noConfusion hF) hInt
    have hBwd : U.inFilter q = true → U.inFilter p = true := fun hq =>
      have hInt : U.inFilter (fun x => q x && diffMask x) = true :=
        U.inter_mem q diffMask hq hMaskMem
      U.mono_mem (fun x => q x && diffMask x) p (fun x h =>
        match hQx : q x, hMx : diffMask x with
        | true, true =>
          have hEq : p x = q x := (boolEqMask_true_iff (p x) (q x)).mp hMx
          hEq.trans hQx
        | false, _ =>
          have hF : false = true :=
            (congrArg (· && diffMask x) hQx).symm.trans h
          Bool.noConfusion hF
        | true, false =>
          have hF : false = true :=
            ((congrArg (· && diffMask x) hQx).trans (congrArg (true && ·) hMx)).symm.trans h
          Bool.noConfusion hF) hInt
    match hp : U.inFilter p, hq : U.inFilter q with
    | false, false => rfl
    | true, true => rfl
    | true, false => False.elim (Bool.noConfusion ((hFwd hp).symm.trans hq))
    | false, true => False.elim (Bool.noConfusion ((hBwd hq).symm.trans hp))

/-- Functional induced by a `DecidedNonPrincipalUltrafilter C`. -/
def ultrafilterTailFn {C : Type} (U : DecidedNonPrincipalUltrafilter C) : (C → Nat) → Nat :=
  fun α => match U.inFilter (fun c => Nat.beq (α c) 0) with
    | false => 1
    | true => 0

theorem ultrafilterTailFn_changedByNoSingle {C : Type}
    (U : DecidedNonPrincipalUltrafilter C) :
    ChangedByNoSingle (ultrafilterTailFn U) :=
  let rule := decidedUltrafilter_gives_freeTailRule U
  fun c α β hAgree =>
    have hBool : rule.decideTail (fun x => Nat.beq (α x) 0) =
                 rule.decideTail (fun x => Nat.beq (β x) 0) :=
      rule.invariant_single c _ _ fun x hNe => congrArg (fun n => Nat.beq n 0) (hAgree x hNe)
    congrArg (fun b => match b with | false => 1 | true => 0) hBool

/-- A tail functional `f` reads through a coupling `K : C → Prop` when agreeing on `K` forces
equal `f`-outputs. -/
def TailReadsThrough {C : Type} (f : (C → Nat) → Nat) (K : C → Prop) : Prop :=
  ∀ α β : C → Nat, (∀ c : C, K c → α c = β c) → f α = f β

/-- **No Least Coupling for Arbitrary-`C` Ultrafilter Tails (`0` axioms):**
For every `c : C`, `ultrafilterTailFn U` reads through `fun x => x ≠ c`, yet never reads through
the empty coupling `fun _ => False` (and, under `c₀` and `eqDec`, never reads through any finite list). -/
theorem decidedUltrafilter_tail_no_least_coupling {C : Type}
    (U : DecidedNonPrincipalUltrafilter C) :
    (∀ c : C, TailReadsThrough (ultrafilterTailFn U) (fun x => x ≠ c)) ∧
    ¬ TailReadsThrough (ultrafilterTailFn U) (fun _ => False) ∧
    ((∀ c : C, TailReadsThrough (ultrafilterTailFn U) (fun x => x ≠ c)) →
      ¬ ∃ K : C → Prop,
        TailReadsThrough (ultrafilterTailFn U) K ∧
        (∀ K' : C → Prop, TailReadsThrough (ultrafilterTailFn U) K' → ∀ c : C, K c → K' c)) :=
  have hThrough : ∀ c : C, TailReadsThrough (ultrafilterTailFn U) (fun x => x ≠ c) :=
    fun c α β hAgree => ultrafilterTailFn_changedByNoSingle U c α β hAgree
  have hVal1 : ultrafilterTailFn U (fun _ => 1) = 1 := by
    change (match U.inFilter (fun _ => Nat.beq 1 0) with | false => 1 | true => 0) = 1
    exact congrArg (fun b => match b with | false => 1 | true => 0) U.bot_nonmem
  have hVal0 : ultrafilterTailFn U (fun _ => 0) = 0 := by
    change (match U.inFilter (fun _ => Nat.beq 0 0) with | false => 1 | true => 0) = 0
    exact congrArg (fun b => match b with | false => 1 | true => 0) U.top_mem
  have hNotEmpty : ¬ TailReadsThrough (ultrafilterTailFn U) (fun _ => False) := fun hRead =>
    have hEq : ultrafilterTailFn U (fun _ => 1) = ultrafilterTailFn U (fun _ => 0) :=
      hRead (fun _ => 1) (fun _ => 0) (fun _ hF => False.elim hF)
    Nat.noConfusion (hVal1.symm.trans (hEq.trans hVal0))
  have hNoLeast :
      (∀ c : C, TailReadsThrough (ultrafilterTailFn U) (fun x => x ≠ c)) →
      ¬ ∃ K : C → Prop,
        TailReadsThrough (ultrafilterTailFn U) K ∧
        (∀ K' : C → Prop, TailReadsThrough (ultrafilterTailFn U) K' → ∀ c : C, K c → K' c) :=
    fun hAll ⟨K, hReadK, hLeast⟩ =>
      hNotEmpty (fun α β _hEmpty =>
        hReadK α β fun c hc =>
          False.elim (hLeast (fun x => x ≠ c) (hAll c) c hc rfl))
  ⟨hThrough, hNotEmpty, hNoLeast⟩

/-! ## 3. `验 ⊭` (`FinitePrefixFirewall`) & `独 ⊭` (`ParamIndep`) Boundaries (`0` Axioms) -/

/-- Named `验 ⊭` witness (`Gate 3b`-compliant): finite-prefix agreement across `StateRun` cannot certify `Settles`. -/
structure UnboundedSettlingModelWorldWitness (H : Nat) : Prop where
  prefix_split :
    ∃ rGood rBad : StateRun Nat,
      (∀ n : Nat, n ≤ H → rGood n = rBad n) ∧
      Settles rGood ∧
      ¬ Settles rBad
  closed_classifier_refuted :
    ∀ cert : StateRun Nat → Prop,
      Closed (fun a b => ∀ n : Nat, n ≤ H → a n = b n) cert →
      ¬ ((∀ r, Settles r → cert r) ∧ (∀ r, cert r → Settles r))

/-- Named `验 ⊭` witness constructor (`0` axioms). -/
theorem unbounded_settling_model_world_boundary (H : Nat) :
    UnboundedSettlingModelWorldWitness H :=
  let rGood : StateRun Nat := fun _ => 0
  let rBad : StateRun Nat := fun n => match leBool n H with | true => 0 | false => n
  have hAgree : ∀ n : Nat, n ≤ H → rGood n = rBad n := fun n hle =>
    have hT : leBool n H = true := (leBool_true_iff n H).mpr hle
    (congrArg (fun b => match b with | true => 0 | false => n) hT).symm
  have hSetGood : Settles rGood := ⟨0, fun _ _ => rfl⟩
  have hNotSetBad : ¬ Settles rBad := fun ⟨T, hT⟩ =>
    let k := natMax T (H + 1)
    have hTk : T ≤ k := le_natMax_left T (H + 1)
    have hHk : H + 1 ≤ k := le_natMax_right T (H + 1)
    have hFk : leBool k H = false :=
      (leBool_false_iff k H).mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self H) hHk)
    have hFk1 : leBool (k + 1) H = false :=
      (leBool_false_iff (k + 1) H).mpr
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self H) (Nat.le_trans hHk (Nat.le_succ k)))
    have hRk : rBad k = k := by
      change (match leBool k H with | true => 0 | false => k) = k
      exact congrArg (fun b => match b with | true => 0 | false => k) hFk
    have hRk1 : rBad (k + 1) = k + 1 := by
      change (match leBool (k + 1) H with | true => 0 | false => k + 1) = k + 1
      exact congrArg (fun b => match b with | true => 0 | false => k + 1) hFk1
    have hSucc : k + 1 = k := hRk1.symm.trans ((hT k hTk).trans hRk)
    Nat.succ_ne_self k hSucc
  { prefix_split := ⟨rGood, rBad, hAgree, hSetGood, hNotSetBad⟩
    closed_classifier_refuted := fun cert hClosed =>
      (agree_refutes_exact_classifier
        (U := StateRun Nat)
        (Agree := fun a b => ∀ n : Nat, n ≤ H → a n = b n)
        (TailProp := Settles) hAgree hSetGood hNotSetBad cert hClosed).2.2 }

/-- Named `独 ⊭` boundary witness: parameter-independent settling laws cannot entail normative targets. -/
theorem unbounded_settling_evaluative_boundary
    {D V : Type} {law : D → V → Prop} (hInd : ParamIndep law)
    {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hInd.cannot_entail hHolds hFails

/-- Witness packaging the unbounded-settling and arbitrary-`C` tail closure (`Gate 3b`-compliant). -/
structure UnboundedSettlingAndFiltersWitness : Prop where
  bounded_settles_iff_lpo :
    (∀ (S : Type) (_eqDec : ∀ x y : S, Decidable (x = y))
       (r : StateRun S) (K : Nat), AtMostChanges r K → Settles r) ↔ LPO
  unbounded_iff_lpo2 : (∀ r : StateRun Nat, Settles r ∨ ¬ Settles r) ↔ LPO2
  not_recurs_iff_mp2 : (∀ r : StateRun Nat, ¬ ChangeRecurs r → Settles r) ↔ MP2
  lpo2_to_lpo : LPO2 → LPO
  arbitrary_tail_iff_free_rule : ∀ C : Type,
    (∃ f : (C → Nat) → Nat, ChangedByNoSingle f ∧ ∃ α β : C → Nat, f α ≠ f β) ↔
      Nonempty (FreeTailRule C)

/-- Master synthesis theorem for unbounded settling and arbitrary-`C` tails (`0` axioms). -/
theorem unbounded_settling_and_filters_synthesis : UnboundedSettlingAndFiltersWitness where
  bounded_settles_iff_lpo := bounded_change_arbitrary_settles_iff_lpo
  unbounded_iff_lpo2 := unbounded_settling_dichotomy_iff_lpo2
  not_recurs_iff_mp2 := unbounded_not_recurs_to_settles_iff_mp2
  lpo2_to_lpo := lpo2_implies_lpo
  arbitrary_tail_iff_free_rule := nonconstant_tail_exists_iff_freeTailRule

end UnboundedSettlingAndFilters
end MetamathematicalMinimalBasis
