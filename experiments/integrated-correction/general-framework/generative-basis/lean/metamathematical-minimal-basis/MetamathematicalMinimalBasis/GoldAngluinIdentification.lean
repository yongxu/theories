import Init
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration
import MetamathematicalMinimalBasis.ConstructiveSeparationModels

/-!
# Gold & Angluin Inductive Inference (`MetamathematicalMinimalBasis.GoldAngluinIdentification`)

AI-written (Row `DFC1`, 8 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only formalization of Gold (1967) and
Angluin (1980) language identification in the limit from positive text:

1. **Constructive Prefix Coding & Unbounded Search (`decodePrefix`, `findFirstBool`):**
   Pure `Nat` triangular coding/decoding of `List (Option Nat)` plus `Acc`-based constructive
   search in `Type` (`0` axioms) from an existential `Prop` witness.
2. **Gold's Non-Identifiability Theorem (`gold_locking_sequence_impossible`,
   `gold_superfinite_not_identifiable_under_mp`):**
   - Unconditionally in `Init` (`0` extra hypotheses), no learner identifying a superfinite
     language class `C` on `Nat` can admit a locking sequence for the total language `L_all`.
   - Under Markov's Principle (`MP`) with decidable hypothesis equality `eqI`, diagonalizes
     constructively against any learner to build an explicit text for `L_all` on which `M`
     changes its guess infinitely often.
3. **Angluin's Tell-Tale Characterization (`angluin_tell_tale_of_locking_sequence`,
   `angluin_tell_tale_sufficient`):**
   - Any locking sequence for `C i` yields a finite tell-tale subset `T ⊆ C i` avoiding all
     strict sub-languages of `C i` in `C` (`angluin_tell_tale_of_locking_sequence`).
   - Conversely, given a decidably enumerable indexed class `mem : Nat → A → Bool` equipped with a
     finite tell-tale oracle `tt : Nat → List A`, the explicit constructive enumerator
     `angluinLearner mem eqA tt` identifies every language in the limit under `MetaEM` (with `0`
     Lean axioms).
4. **Finite-Prefix & Evaluative Boundaries (`gold_prefix_twin_cannot_certify_limit`,
   `gold_evaluative_non_entails`):**
   Joins `Becoming.Kernel.Modal.agree_refutes_closed_cert`, `Becoming.FinitePrefixFirewall`, and
   `Becoming.Kernel.Modal.ParamIndep` (`验 ⊭` and `独 ⊭`).

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: deriving `MP` or `MetaEM` without classical axioms, identifying
uncomputable or non-indexed classes without tell-tale witnesses, or empirical correspondence to
human language acquisition.
-/

namespace MetamathematicalMinimalBasis
namespace GoldAngluinIdentification

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ConstructiveOracleCalibration
open ConstructiveSeparationModels

set_option genInjectivity false

/-! ## 1. Constructive Pairing, Prefix Coding & `Acc` Search (`0` Axioms) -/

/-- Constructive maximum of two naturals (`0` axioms). -/
def goldNatMax (a b : Nat) : Nat :=
  match leBool a b with
  | true => b
  | false => a

theorem le_goldNatMax_left (a b : Nat) : a ≤ goldNatMax a b := by
  unfold goldNatMax
  cases hB : leBool a b with
  | true => exact (leBool_true_iff a b).mp hB
  | false => exact Nat.le_refl a

theorem le_goldNatMax_right (a b : Nat) : b ≤ goldNatMax a b := by
  unfold goldNatMax
  cases hB : leBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt ((leBool_false_iff a b).mp hB)

theorem goldNatExistsAddOfLe : ∀ {a b : Nat}, a ≤ b → ∃ d : Nat, a + d = b
  | _, 0, hle => ⟨0, Nat.eq_zero_of_le_zero hle⟩
  | _, _ + 1, hle =>
    match Nat.lt_or_eq_of_le hle with
    | .inl hlt =>
      match goldNatExistsAddOfLe (Nat.le_of_lt_succ hlt) with
      | ⟨d, hd⟩ => ⟨d + 1, congrArg Nat.succ hd⟩
    | .inr heq => ⟨0, heq⟩

theorem goldListLengthAppend {A : Type} (xs ys : List A) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

theorem goldListAppendNil {A : Type} (xs : List A) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem goldListAppendAssoc {A : Type} (xs ys zs : List A) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem goldListTakeLength {A : Type} (xs : List A) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem goldNatSubSub (a b c : Nat) : a - (b + c) = (a - b) - c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a - ((b + c) + 1) = (a - b) - (c + 1)
    exact congrArg Nat.pred ih

theorem goldNatAddSubCancelLeft (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    have h1 : (a + 1) + b = (a + b) + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
    rw [h1, Nat.succ_sub_succ]
    exact ih

theorem goldNatZeroLe : ∀ n : Nat, 0 ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_trans (goldNatZeroLe n) (Nat.le_succ n)

theorem goldNatSubEqZeroOfLe : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => goldNatZeroLe b
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (goldNatSubEqZeroOfLe (Nat.succ_sub_succ a b ▸ h))

/-- Triangular sum `0 + 1 + ... + n`. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

/-- Triangular pairing `Nat × Nat → Nat`. -/
def pairCode (a b : Nat) : Nat :=
  triSum (a + b) + b

/-- One anti-diagonal step for triangular unpairing. -/
def unpairStep : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- Iterated triangular unpairing `Nat → Nat × Nat`. -/
def unpairIter : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => unpairStep (unpairIter n)

theorem unpairIter_add_zero : ∀ k : Nat, unpairIter (triSum k) = (k, 0)
  | 0 => rfl
  | k + 1 => by
    have hprev := unpairIter_add_zero k
    have hstep : ∀ d : Nat, d ≤ k → unpairIter (triSum k + d) = (k - d, d) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.add_zero, Nat.sub_zero]
        exact hprev
      | succ d ih =>
        intro hd1
        have hd0 : d ≤ k := Nat.le_trans (Nat.le_succ d) hd1
        have ih0 := ih hd0
        rw [← Nat.add_assoc]
        change unpairStep (unpairIter (triSum k + d)) = (k - (d + 1), d + 1)
        rw [ih0]
        have hsub : ∃ m : Nat, k - d = m + 1 := by
          cases hm : k - d with
          | zero =>
            have hk : k ≤ d := goldNatSubEqZeroOfLe hm
            exact False.elim (Nat.not_succ_le_self d (Nat.le_trans hd1 hk))
          | succ m => exact ⟨m, rfl⟩
        match hsub with
        | ⟨m, hm⟩ =>
          rw [hm]
          change (m, d + 1) = (k - (d + 1), d + 1)
          have hmd : m = k - (d + 1) := by
            have h1 : k - (d + 1) = (k - d) - 1 := goldNatSubSub k d 1
            rw [h1, hm]
            rfl
          rw [hmd]
    have htri := hstep k (Nat.le_refl k)
    rw [Nat.sub_self] at htri
    change unpairStep (unpairIter (triSum k + k)) = (k + 1, 0)
    rw [htri]
    rfl

theorem unpairIter_step_b : ∀ a b : Nat, unpairIter (triSum (a + b) + b) = (a, b) := by
  intro a b
  induction b generalizing a with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero]
    exact unpairIter_add_zero a
  | succ b ih =>
    have hsum : a + (b + 1) = (a + 1) + b := by
      rw [Nat.add_assoc, Nat.add_comm 1 b, ← Nat.add_assoc]
    have ih1 := ih (a + 1)
    rw [← hsum] at ih1
    have hadd : triSum (a + (b + 1)) + (b + 1) = (triSum (a + (b + 1)) + b) + 1 :=
      (Nat.add_assoc (triSum (a + (b + 1))) b 1).symm
    rw [hadd]
    change unpairStep (unpairIter (triSum (a + (b + 1)) + b)) = (a, b + 1)
    rw [ih1]
    rfl

theorem unpairIter_pairCode (a b : Nat) : unpairIter (pairCode a b) = (a, b) :=
  unpairIter_step_b a b

theorem snd_le_pairCode (a b : Nat) : b ≤ pairCode a b :=
  Nat.le_add_left b (triSum (a + b))

/-- Finite prefix of a text (`List (Option A)`). -/
abbrev Prefix (A : Type) : Type := List (Option A)

/-- Encode `Prefix Nat` as a `Nat`. -/
def encodePrefix : Prefix Nat → Nat
  | [] => 0
  | none :: rest => pairCode 0 (encodePrefix rest) + 1
  | some k :: rest => pairCode (k + 1) (encodePrefix rest) + 1

/-- Fuel-bounded prefix decoder from `Nat`. -/
def decodePrefixAux : Nat → Nat → Prefix Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
    let ab := unpairIter n
    let hd := match ab.1 with | 0 => none | k + 1 => some k
    hd :: decodePrefixAux fuel ab.2

/-- Surjective decoder `Nat → Prefix Nat`. -/
def decodePrefix (n : Nat) : Prefix Nat :=
  decodePrefixAux n n

theorem decodePrefixAux_encode :
    ∀ (p : Prefix Nat) (fuel : Nat), encodePrefix p ≤ fuel → decodePrefixAux fuel (encodePrefix p) = p
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | none :: rest, 0, hle =>
    False.elim (Nat.not_succ_le_zero _ hle)
  | none :: rest, fuel + 1, hle => by
    change decodePrefixAux (fuel + 1) (pairCode 0 (encodePrefix rest) + 1) = none :: rest
    dsimp only [decodePrefixAux]
    rw [unpairIter_pairCode]
    have hrest : encodePrefix rest ≤ fuel := by
      have h1 : encodePrefix rest ≤ pairCode 0 (encodePrefix rest) := snd_le_pairCode 0 (encodePrefix rest)
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ h1) hle)
    change none :: decodePrefixAux fuel (encodePrefix rest) = none :: rest
    rw [decodePrefixAux_encode rest fuel hrest]
  | some k :: rest, 0, hle =>
    False.elim (Nat.not_succ_le_zero _ hle)
  | some k :: rest, fuel + 1, hle => by
    change decodePrefixAux (fuel + 1) (pairCode (k + 1) (encodePrefix rest) + 1) = some k :: rest
    dsimp only [decodePrefixAux]
    rw [unpairIter_pairCode]
    have hrest : encodePrefix rest ≤ fuel := by
      have h1 : encodePrefix rest ≤ pairCode (k + 1) (encodePrefix rest) :=
        snd_le_pairCode (k + 1) (encodePrefix rest)
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ h1) hle)
    change some k :: decodePrefixAux fuel (encodePrefix rest) = some k :: rest
    rw [decodePrefixAux_encode rest fuel hrest]

theorem decodePrefix_encodePrefix (p : Prefix Nat) :
    decodePrefix (encodePrefix p) = p :=
  decodePrefixAux_encode p (encodePrefix p) (Nat.le_refl _)

/-- Accessibility relation for constructive `Nat` search (`0` axioms). -/
def FindRel (f : Nat → Bool) (n m : Nat) : Prop :=
  f m = false ∧ n = m + 1

theorem findRel_acc_below (f : Nat → Bool) :
    ∀ d m : Nat, f (m + d) = true → Acc (FindRel f) m
  | 0, m, h =>
    Acc.intro m (fun _ ⟨hf, _⟩ => absurd (hf.symm.trans h) Bool.noConfusion)
  | d + 1, m, h =>
    Acc.intro m (fun _ ⟨_, hne⟩ =>
      hne ▸ findRel_acc_below f d (m + 1)
        (by
          have heq : (m + 1) + d = m + (d + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
          rw [heq]
          exact h))

/-- Constructive search from `Acc` in `Type` (`0` axioms). -/
def findFirstRec (f : Nat → Bool) (m : Nat) (hAcc : Acc (FindRel f) m) :
    { n : Nat // f n = true } :=
  Acc.rec (motive := fun _ _ => { n : Nat // f n = true })
    (fun x _ ih =>
      match hx : f x with
      | true => ⟨x, hx⟩
      | false => ih (x + 1) ⟨hx, rfl⟩)
    hAcc

/-- Constructive unbounded witness search from `∃ k, f k = true` (`0` axioms). -/
def findFirstBool (f : Nat → Bool) (hEx : ∃ k : Nat, f k = true) :
    { n : Nat // f n = true } :=
  findFirstRec f 0
    (match hEx with
     | ⟨k, hk⟩ => findRel_acc_below f k 0 (by rw [Nat.zero_add]; exact hk))

/-! ## 2. Gold (1967) Inductive Inference Model & Non-Identifiability -/

/-- Infinite positive text presenting elements of `A` (with `none` pauses allowed). -/
abbrev Text (A : Type) : Type := Nat → Option A

/-- Learner mapping a finite prefix to a hypothesis index in `I`. -/
abbrev Learner (A I : Type) : Type := Prefix A → I

/-- Indexed language class over carrier `A`. -/
abbrev LangClass (A I : Type) : Type := I → A → Prop

/-- First `n` entries of a text `t`. -/
def textPrefix {A : Type} (t : Text A) : Nat → Prefix A
  | 0 => []
  | n + 1 => textPrefix t n ++ [t n]

/-- Suffix of length `m` starting at index `s` in `t`. -/
def textSuffix {A : Type} (t : Text A) (s : Nat) : Nat → Prefix A
  | 0 => []
  | m + 1 => textSuffix t s m ++ [t (s + m)]

theorem textPrefix_length {A : Type} (t : Text A) :
    ∀ n : Nat, (textPrefix t n).length = n
  | 0 => rfl
  | n + 1 => by
    unfold textPrefix
    rw [goldListLengthAppend, textPrefix_length t n]
    rfl

theorem textPrefix_add {A : Type} (t : Text A) (s : Nat) :
    ∀ m : Nat, textPrefix t (s + m) = textPrefix t s ++ textSuffix t s m
  | 0 => by
    rw [Nat.add_zero]
    exact (goldListAppendNil (textPrefix t s)).symm
  | m + 1 => by
    have hadd : s + (m + 1) = (s + m) + 1 := (Nat.add_assoc s m 1).symm
    rw [hadd]
    change textPrefix t (s + m) ++ [t (s + m)] = textPrefix t s ++ (textSuffix t s m ++ [t (s + m)])
    rw [textPrefix_add t s m, goldListAppendAssoc]

theorem textPrefix_congr {A : Type} (t₁ t₂ : Text A) :
    ∀ n : Nat, (∀ k : Nat, k < n → t₁ k = t₂ k) → textPrefix t₁ n = textPrefix t₂ n
  | 0, _ => rfl
  | n + 1, h => by
    unfold textPrefix
    have hprev := textPrefix_congr t₁ t₂ n (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hlast := h n (Nat.lt_succ_self n)
    rw [hprev, hlast]

/-- Membership of `x : A` in a finite prefix. -/
def InPrefix {A : Type} (x : A) : Prefix A → Prop
  | [] => False
  | none :: rest => InPrefix x rest
  | some y :: rest => x = y ∨ InPrefix x rest

/-- List of present elements extracted from a finite prefix. -/
def prefixElems {A : Type} : Prefix A → List A
  | [] => []
  | none :: rest => prefixElems rest
  | some y :: rest => y :: prefixElems rest

theorem mem_prefixElems_iff_inPrefix {A : Type} (x : A) :
    ∀ p : Prefix A, x ∈ prefixElems p ↔ InPrefix x p
  | [] => by constructor <;> intro h <;> cases h
  | none :: rest => mem_prefixElems_iff_inPrefix x rest
  | some y :: rest => by
    constructor
    · intro h
      cases h with
      | head => exact .inl rfl
      | tail _ hr => exact .inr ((mem_prefixElems_iff_inPrefix x rest).mp hr)
    · intro h
      cases h with
      | inl hxy => rw [hxy]; exact List.Mem.head _
      | inr hr => exact List.Mem.tail _ ((mem_prefixElems_iff_inPrefix x rest).mpr hr)

theorem inPrefix_append {A : Type} (x : A) :
    ∀ p q : Prefix A, InPrefix x (p ++ q) ↔ InPrefix x p ∨ InPrefix x q
  | [], q => ⟨fun h => .inr h, fun h => match h with | .inl hf => False.elim hf | .inr hq => hq⟩
  | none :: p, q => inPrefix_append x p q
  | some y :: p, q => by
    constructor
    · intro h
      cases h with
      | inl hxy => exact .inl (.inl hxy)
      | inr hpq =>
        cases (inPrefix_append x p q).mp hpq with
        | inl hp => exact .inl (.inr hp)
        | inr hq => exact .inr hq
    · intro h
      cases h with
      | inl hp =>
        cases hp with
        | inl hxy => exact .inl hxy
        | inr hpr => exact .inr ((inPrefix_append x p q).mpr (.inl hpr))
      | inr hq => exact .inr ((inPrefix_append x p q).mpr (.inr hq))

theorem inPrefix_textSuffix {A : Type} (t : Text A) (s : Nat) (x : A) :
    ∀ m : Nat, InPrefix x (textSuffix t s m) → ∃ k : Nat, t k = some x
  | 0, h => False.elim h
  | m + 1, h => by
    unfold textSuffix at h
    cases (inPrefix_append x (textSuffix t s m) [t (s + m)]).mp h with
    | inl hp => exact inPrefix_textSuffix t s x m hp
    | inr hq =>
      cases hval : t (s + m) with
      | none =>
        rw [hval] at hq
        exact False.elim hq
      | some y =>
        rw [hval] at hq
        cases hq with
        | inl hxy => exact ⟨s + m, by rw [hval, hxy]⟩
        | inr hf => exact False.elim hf

theorem textPrefix_lookup_inPrefix {A : Type} (t : Text A) :
    ∀ (n k : Nat) (x : A), k < n → t k = some x → InPrefix x (textPrefix t n)
  | 0, _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, k, x, hk, htx => by
    unfold textPrefix
    apply (inPrefix_append x (textPrefix t n) [t n]).mpr
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hkn => exact .inl (textPrefix_lookup_inPrefix t n k x hkn htx)
    | inr hkeq =>
      rw [hkeq] at htx
      rw [htx]
      exact .inr (.inl rfl)

/-- `t` is a valid positive text for language `L`. -/
def IsTextFor {A : Type} (L : A → Prop) (t : Text A) : Prop :=
  (∀ n x, t n = some x → L x) ∧ (∀ x, L x → ∃ n, t n = some x)

/-- `M` stabilizes at hypothesis `i` on text `t`. -/
def StabilizesAt {A I : Type} (M : Learner A I) (t : Text A) (i : I) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → M (textPrefix t n) = i

/-- `M` identifies every language in `C` in the limit from positive text. -/
def IdentifiesClass {A I : Type} (C : LangClass A I) (M : Learner A I) : Prop :=
  ∀ (i : I) (t : Text A), IsTextFor (C i) t →
    ∃ j : I, (∀ x, C j x ↔ C i x) ∧ StabilizesAt M t j

/-- Superfinite class on `Nat`: contains every finite list-language plus the total language `Nat`. -/
def IsSuperfinite {I : Type} (C : LangClass Nat I) : Prop :=
  (∀ xs : List Nat, ∃ i : I, ∀ x : Nat, C i x ↔ x ∈ xs) ∧
  (∃ iAll : I, ∀ x : Nat, C iAll x)

/-- Locking sequence for language `L` and learner `M`: every continuation inside `L` preserves `M p`. -/
def IsLockingSeq {A I : Type} (L : A → Prop) (M : Learner A I) (p : Prefix A) : Prop :=
  (∀ x, InPrefix x p → L x) ∧
  (∀ q : Prefix A, (∀ x, InPrefix x q → L x) → M (p ++ q) = M p)

/-- Construct a text extending finite prefix `p` by repeating `opt`. -/
def extendByConst {A : Type} (p : Prefix A) (opt : Option A) : Text A :=
  fun n => if h : n < p.length then p[n]'h else opt

/-- Construct a text extending finite prefix `p` by enumerating all naturals. -/
def extendWithAllNat (p : Prefix Nat) : Text Nat :=
  fun n => if h : n < p.length then p[n]'h else some (n - p.length)

theorem list_take_succ {A : Type} :
    ∀ (p : List A) (k : Nat) (hk : k < p.length),
      p.take (k + 1) = p.take k ++ [p[k]'hk]
  | _ :: xs, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    change x :: xs.take (k + 1) = x :: (xs.take k ++ [xs[k]'hk'])
    rw [list_take_succ xs k hk']

theorem textPrefix_extendByConst_prefix {A : Type} (p : Prefix A) (opt : Option A) :
    ∀ k : Nat, k ≤ p.length → textPrefix (extendByConst p opt) k = p.take k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk0 : k ≤ p.length := Nat.le_trans (Nat.le_succ k) hk
    have hlt : k < p.length := hk
    unfold textPrefix
    rw [textPrefix_extendByConst_prefix p opt k hk0]
    unfold extendByConst
    rw [dif_pos hlt]
    exact (list_take_succ p k hlt).symm

theorem textPrefix_extendByConst_len {A : Type} (p : Prefix A) (opt : Option A) :
    textPrefix (extendByConst p opt) p.length = p := by
  rw [textPrefix_extendByConst_prefix p opt p.length (Nat.le_refl _), goldListTakeLength]

theorem textPrefix_extendWithAllNat_prefix (p : Prefix Nat) :
    ∀ k : Nat, k ≤ p.length → textPrefix (extendWithAllNat p) k = p.take k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk0 : k ≤ p.length := Nat.le_trans (Nat.le_succ k) hk
    have hlt : k < p.length := hk
    unfold textPrefix
    rw [textPrefix_extendWithAllNat_prefix p k hk0]
    unfold extendWithAllNat
    rw [dif_pos hlt]
    exact (list_take_succ p k hlt).symm

theorem textPrefix_extendWithAllNat_len (p : Prefix Nat) :
    textPrefix (extendWithAllNat p) p.length = p := by
  rw [textPrefix_extendWithAllNat_prefix p p.length (Nat.le_refl _), goldListTakeLength]

theorem inPrefix_getElem {A : Type} :
    ∀ (p : Prefix A) (n : Nat) (hn : n < p.length) (x : A),
      p[n]'hn = some x → InPrefix x p
  | [], _, hn, _, _ => False.elim (Nat.not_lt_zero _ hn)
  | none :: _, 0, _, _, h => by cases h
  | some y :: _, 0, _, _, h => .inl (Option.some.inj h).symm
  | none :: rest, n + 1, hn, x, h =>
    inPrefix_getElem rest n (Nat.lt_of_succ_lt_succ hn) x h
  | some _ :: rest, n + 1, hn, x, h =>
    .inr (inPrefix_getElem rest n (Nat.lt_of_succ_lt_succ hn) x h)

theorem extendByConst_none_isText {A : Type} (L : A → Prop) (p : Prefix A)
    (hp : ∀ x, InPrefix x p → L x) (hsub : ∀ x, L x → InPrefix x p) :
    IsTextFor L (extendByConst p none) := by
  constructor
  · intro n x hn
    unfold extendByConst at hn
    cases hlt : leBool (n + 1) p.length with
    | true =>
      have hnp : n < p.length := (leBool_true_iff (n + 1) p.length).mp hlt
      rw [dif_pos hnp] at hn
      exact hp x (inPrefix_getElem p n hnp x hn)
    | false =>
      have hnot : ¬ (n < p.length) := Nat.not_lt_of_ge (Nat.le_of_lt_succ ((leBool_false_iff (n + 1) p.length).mp hlt))
      rw [dif_neg hnot] at hn
      cases hn
  · intro x hx
    have hIn : InPrefix x p := hsub x hx
    have hMem : ∀ (q : Prefix A), InPrefix x q → ∃ k : Nat, ∃ hk : k < q.length, q[k]'hk = some x := by
      intro q hq
      induction q with
      | nil => exact False.elim hq
      | cons hd tl ih =>
        cases hd with
        | none =>
          match ih hq with
          | ⟨k, hk, heq⟩ => exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩
        | some y =>
          cases hq with
          | inl hxy => exact ⟨0, Nat.zero_lt_succ _, by rw [hxy]; rfl⟩
          | inr hr =>
            match ih hr with
            | ⟨k, hk, heq⟩ => exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩
    match hMem p hIn with
    | ⟨k, hk, heq⟩ =>
      refine ⟨k, ?_⟩
      unfold extendByConst
      rw [dif_pos hk]
      exact heq

theorem extendWithAllNat_isTextFor_all {I : Type} {C : LangClass Nat I} {iAll : I}
    (hAll : ∀ x : Nat, C iAll x) (p : Prefix Nat) :
    IsTextFor (C iAll) (extendWithAllNat p) := by
  constructor
  · intro _ x _
    exact hAll x
  · intro x _
    refine ⟨p.length + x, ?_⟩
    unfold extendWithAllNat
    have hnot : ¬ (p.length + x < p.length) := Nat.not_lt_of_ge (Nat.le_add_right p.length x)
    rw [dif_neg hnot, goldNatAddSubCancelLeft]

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let m := listMax xs
    if leBool x m then m else x

theorem le_listMax : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ listMax xs
  | [], _, h => by cases h
  | y :: ys, x, h => by
    dsimp only [listMax]
    cases h with
    | head =>
      cases hle : leBool y (listMax ys) with
      | true =>
        exact (leBool_true_iff _ _).mp hle
      | false =>
        exact Nat.le_refl y
    | tail _ hmem =>
      have ih := le_listMax ys x hmem
      cases hle : leBool y (listMax ys) with
      | true =>
        exact ih
      | false =>
        exact Nat.le_trans ih (Nat.le_of_lt ((leBool_false_iff y (listMax ys)).mp hle))

theorem listMax_succ_not_mem (xs : List Nat) : ¬ (listMax xs + 1 ∈ xs) := by
  intro hmem
  have hle := le_listMax xs (listMax xs + 1) hmem
  exact Nat.not_succ_le_self (listMax xs) hle

/-- **Gold Locking-Sequence Impossibility (`gold_locking_sequence_impossible`, `0` axioms):**
Unconditionally in pure `Init` (no `MP` or `Classical` needed), if `M` identifies a superfinite
class `C`, no finite prefix `p` can be a locking sequence for `L_all`. -/
theorem gold_locking_sequence_impossible {I : Type} {C : LangClass Nat I} {M : Learner Nat I}
    (hId : IdentifiesClass C M) (hSup : IsSuperfinite C) (p : Prefix Nat) :
    ¬ (∀ q : Prefix Nat, M (p ++ q) = M p) := by
  intro hLock
  match hSup with
  | ⟨hFin, ⟨iAll, hAll⟩⟩ =>
    match hFin (prefixElems p) with
    | ⟨iFin, hFinSpec⟩ =>
      have hpIn : ∀ x, InPrefix x p → C iFin x :=
        fun x hx => (hFinSpec x).mpr ((mem_prefixElems_iff_inPrefix x p).mpr hx)
      have hpSub : ∀ x, C iFin x → InPrefix x p :=
        fun x hx => (mem_prefixElems_iff_inPrefix x p).mp ((hFinSpec x).mp hx)
      let tFin := extendByConst p none
      have htFin : IsTextFor (C iFin) tFin := extendByConst_none_isText (C iFin) p hpIn hpSub
      let tAll := extendWithAllNat p
      have htAll : IsTextFor (C iAll) tAll := extendWithAllNat_isTextFor_all hAll p
      match hId iFin tFin htFin, hId iAll tAll htAll with
      | ⟨jFin, hjFinEq, ⟨N1, hStab1⟩⟩, ⟨jAll, hjAllEq, ⟨N2, hStab2⟩⟩ =>
        let N := p.length + N1 + N2
        have hGe1 : N1 ≤ N := Nat.le_trans (Nat.le_add_left N1 p.length) (Nat.le_add_right _ N2)
        have hGe2 : N2 ≤ N := Nat.le_add_left N2 (p.length + N1)
        have hM1 : M (textPrefix tFin N) = jFin := hStab1 N hGe1
        have hM2 : M (textPrefix tAll N) = jAll := hStab2 N hGe2
        have hN_eq : N = p.length + (N1 + N2) := Nat.add_assoc p.length N1 N2
        have hPref1 : textPrefix tFin N = p ++ textSuffix tFin p.length (N1 + N2) := by
          rw [hN_eq]
          have h1 := textPrefix_add tFin p.length (N1 + N2)
          rw [textPrefix_extendByConst_len p none] at h1
          exact h1
        have hPref2 : textPrefix tAll N = p ++ textSuffix tAll p.length (N1 + N2) := by
          rw [hN_eq]
          have h2 := textPrefix_add tAll p.length (N1 + N2)
          rw [textPrefix_extendWithAllNat_len p] at h2
          exact h2
        have hj1 : jFin = M p := by rw [← hM1, hPref1]; exact hLock _
        have hj2 : jAll = M p := by rw [← hM2, hPref2]; exact hLock _
        have hjEq : jFin = jAll := hj1.trans hj2.symm
        let z := listMax (prefixElems p) + 1
        have hzAll : C jFin z := by
          rw [hjEq]
          exact (hjAllEq z).mpr (hAll z)
        have hzFin : z ∈ prefixElems p := (hFinSpec z).mp ((hjFinEq z).mp hzAll)
        exact listMax_succ_not_mem (prefixElems p) hzFin

/-- Diagonal stage prefix builder under `MP` (`0` axioms). -/
def goldDiagStage {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true) :
    Nat → Prefix Nat
  | 0 => []
  | k + 1 =>
    let p := goldDiagStage M eqI hEx k ++ [some k]
    let wit := findFirstBool (fun idx => !(eqI (M (p ++ decodePrefix idx)) (M p))) (hEx p)
    p ++ decodePrefix wit.1

theorem goldDiagStage_step_prefix {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true)
    (k : Nat) :
    ∃ r : Prefix Nat, goldDiagStage M eqI hEx (k + 1) = goldDiagStage M eqI hEx k ++ [some k] ++ r := by
  let p := goldDiagStage M eqI hEx k ++ [some k]
  let wit := findFirstBool (fun idx => !(eqI (M (p ++ decodePrefix idx)) (M p))) (hEx p)
  exact ⟨decodePrefix wit.1, rfl⟩

theorem goldDiagStage_append {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true) :
    ∀ k d : Nat, ∃ r : Prefix Nat, goldDiagStage M eqI hEx (k + d) = goldDiagStage M eqI hEx k ++ r
  | k, 0 => ⟨[], by rw [Nat.add_zero, goldListAppendNil]⟩
  | k, d + 1 => by
    match goldDiagStage_append M eqI hEx k d, goldDiagStage_step_prefix M eqI hEx (k + d) with
    | ⟨r1, hr1⟩, ⟨r2, hr2⟩ =>
      have hadd : k + (d + 1) = (k + d) + 1 := (Nat.add_assoc k d 1).symm
      rw [hadd, hr2, hr1, goldListAppendAssoc, goldListAppendAssoc]
      exact ⟨r1 ++ (some (k + d) :: r2), rfl⟩

theorem goldDiagStage_length_ge {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true) :
    ∀ k : Nat, k ≤ (goldDiagStage M eqI hEx k).length
  | 0 => Nat.le_refl 0
  | k + 1 => by
    match goldDiagStage_step_prefix M eqI hEx k with
    | ⟨r, hr⟩ =>
      rw [hr, goldListLengthAppend, goldListLengthAppend]
      have ih := goldDiagStage_length_ge M eqI hEx k
      have h1 : k + 1 ≤ (goldDiagStage M eqI hEx k).length + [some k].length :=
        Nat.add_le_add ih (Nat.le_refl 1)
      exact Nat.le_trans h1 (Nat.le_add_right _ r.length)

/-- Constructive diagonal text extracted from `goldDiagStage`. -/
def goldDiagText {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true) :
    Text Nat :=
  fun n =>
    let stage := goldDiagStage M eqI hEx (n + 1)
    if h : n < stage.length then stage[n]'h else none

theorem list_append_getElem_left {A : Type} (xs ys : List A) (n : Nat) (hn : n < xs.length) :
    (xs ++ ys)[n]'(Nat.lt_of_lt_of_le hn (by rw [goldListLengthAppend]; exact Nat.le_add_right _ _)) =
      xs[n]'hn := by
  induction xs generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero _ hn)
  | cons a tl ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hn)

theorem goldDiagStage_mono_prefix {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true)
    (a b : Nat) (hab : a ≤ b) :
    ∃ r : Prefix Nat, goldDiagStage M eqI hEx b = goldDiagStage M eqI hEx a ++ r := by
  match goldNatExistsAddOfLe hab with
  | ⟨d, hd⟩ =>
    rw [← hd]
    exact goldDiagStage_append M eqI hEx a d

theorem goldDiagText_eq_stage_getElem {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true)
    (k n : Nat) (hn : n < (goldDiagStage M eqI hEx k).length) :
    goldDiagText M eqI hEx n = (goldDiagStage M eqI hEx k)[n]'hn := by
  unfold goldDiagText
  have hn1 : n < (goldDiagStage M eqI hEx (n + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (goldDiagStage_length_ge M eqI hEx (n + 1))
  rw [dif_pos hn1]
  cases nat_le_or_gt k (n + 1) with
  | inl hle =>
    match goldDiagStage_mono_prefix M eqI hEx k (n + 1) hle with
    | ⟨r, hr⟩ =>
      have hlen : (goldDiagStage M eqI hEx k).length ≤
          (goldDiagStage M eqI hEx k ++ r).length := by
        rw [goldListLengthAppend]; exact Nat.le_add_right _ _
      have heq := list_append_getElem_left (goldDiagStage M eqI hEx k) r n hn
      clear hlen
      revert hn1
      rw [hr]
      intro _
      exact heq
  | inr hgt =>
    have hle : n + 1 ≤ k := Nat.le_of_lt hgt
    match goldDiagStage_mono_prefix M eqI hEx (n + 1) k hle with
    | ⟨r, hr⟩ =>
      have heq := list_append_getElem_left (goldDiagStage M eqI hEx (n + 1)) r n hn1
      revert hn
      rw [hr]
      intro _
      exact heq.symm

theorem textPrefix_eq_of_prefix_of_stage {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true)
    (k : Nat) (p r : Prefix Nat) (hEq : goldDiagStage M eqI hEx k = p ++ r) :
    textPrefix (goldDiagText M eqI hEx) p.length = p := by
  have hTake : ∀ m : Nat, m ≤ p.length →
      textPrefix (goldDiagText M eqI hEx) m = p.take m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm0 : m ≤ p.length := Nat.le_trans (Nat.le_succ m) hm
      have hltp : m < p.length := hm
      have hltk : m < (goldDiagStage M eqI hEx k).length := by
        rw [hEq, goldListLengthAppend]
        exact Nat.lt_of_lt_of_le hltp (Nat.le_add_right _ _)
      unfold textPrefix
      rw [ih hm0, goldDiagText_eq_stage_getElem M eqI hEx k m hltk]
      have hget : (goldDiagStage M eqI hEx k)[m]'hltk = p[m]'hltp := by
        have heq := list_append_getElem_left p r m hltp
        revert hltk
        rw [hEq]
        intro _
        exact heq
      rw [hget]
      exact (list_take_succ p m hltp).symm
  rw [hTake p.length (Nat.le_refl _), goldListTakeLength]

theorem goldDiagText_isTextFor_all {I : Type} (M : Learner Nat I) (eqI : I → I → Bool)
    (hEx : ∀ p : Prefix Nat, ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true)
    {C : LangClass Nat I} {iAll : I} (hAll : ∀ x : Nat, C iAll x) :
    IsTextFor (C iAll) (goldDiagText M eqI hEx) := by
  constructor
  · intro _ x _
    exact hAll x
  · intro x _
    let idx := (goldDiagStage M eqI hEx x).length
    refine ⟨idx, ?_⟩
    have hStep := goldDiagStage_step_prefix M eqI hEx x
    match hStep with
    | ⟨r, hr⟩ =>
      have hidx : idx < (goldDiagStage M eqI hEx (x + 1)).length := by
        rw [hr, goldListLengthAppend, goldListLengthAppend]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.le_add_right _ _)
      rw [goldDiagText_eq_stage_getElem M eqI hEx (x + 1) idx hidx]
      have hget : (goldDiagStage M eqI hEx (x + 1))[idx]'hidx = some x := by
        have hrw : goldDiagStage M eqI hEx (x + 1) =
            goldDiagStage M eqI hEx x ++ (some x :: r) := by
          rw [hr, goldListAppendAssoc]
          rfl
        have hlt2 : idx < (goldDiagStage M eqI hEx x ++ (some x :: r)).length := by
          rw [← hrw]; exact hidx
        have hBase : ∀ (xs ys : Prefix Nat) (hlt : xs.length < (xs ++ (some x :: ys)).length),
            (xs ++ (some x :: ys))[xs.length]'hlt = some x := by
          intro xs ys
          induction xs with
          | nil => intro _; rfl
          | cons hd tl ih => intro hlt; exact ih (Nat.lt_of_succ_lt_succ hlt)
        have hRes := hBase (goldDiagStage M eqI hEx x) r hlt2
        revert hidx
        rw [hrw]
        intro _
        exact hRes
      exact hget

/-- **Gold's Superfinite Non-Identifiability Theorem (`gold_superfinite_not_identifiable_under_mp`, `0` axioms):**
Under Markov's Principle (`MP`) and decidable hypothesis equality `eqI`, NO learner can identify a
superfinite class on `Nat` from positive text. -/
theorem gold_superfinite_not_identifiable_under_mp
    {I : Type} {C : LangClass Nat I} {M : Learner Nat I}
    (hMP : MP) (eqI : I → I → Bool) (hEqI : ∀ a b : I, eqI a b = true ↔ a = b)
    (hSup : IsSuperfinite C) :
    ¬ IdentifiesClass C M := by
  intro hId
  have hNotLock : ∀ p : Prefix Nat,
      ∃ idx : Nat, (!(eqI (M (p ++ decodePrefix idx)) (M p))) = true := by
    intro p
    apply hMP
    intro hAllTrue
    have hLock : ∀ q : Prefix Nat, M (p ++ q) = M p := by
      intro q
      have h1 := hAllTrue (encodePrefix q)
      have h2 := bool_not_false_eq_true (eqI (M (p ++ decodePrefix (encodePrefix q))) (M p)) h1
      rw [decodePrefix_encodePrefix] at h2
      exact (hEqI _ _).mp h2
    exact gold_locking_sequence_impossible hId hSup p hLock
  match hSup with
  | ⟨_, ⟨iAll, hAll⟩⟩ =>
    let t := goldDiagText M eqI hNotLock
    have ht : IsTextFor (C iAll) t := goldDiagText_isTextFor_all M eqI hNotLock hAll
    match hId iAll t ht with
    | ⟨_, _, ⟨N, hStab⟩⟩ =>
      let p := goldDiagStage M eqI hNotLock N ++ [some N]
      have hLen1 : N ≤ p.length := by
        have h1 : N ≤ (goldDiagStage M eqI hNotLock N).length :=
          goldDiagStage_length_ge M eqI hNotLock N
        rw [goldListLengthAppend]
        exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have hLen2 : N ≤ (goldDiagStage M eqI hNotLock (N + 1)).length :=
        Nat.le_trans hLen1 (by
          have hApp : (goldDiagStage M eqI hNotLock (N + 1)).length =
              p.length + (decodePrefix (findFirstBool (fun idx => !(eqI (M (p ++ decodePrefix idx)) (M p))) (hNotLock p)).1).length :=
            goldListLengthAppend p _
          exact hApp ▸ Nat.le_add_right p.length _)
      have hPref1 : textPrefix t p.length = p :=
        textPrefix_eq_of_prefix_of_stage M eqI hNotLock (N + 1) p
          (decodePrefix (findFirstBool (fun idx => !(eqI (M (p ++ decodePrefix idx)) (M p))) (hNotLock p)).1)
          rfl
      have hPref2 : textPrefix t (goldDiagStage M eqI hNotLock (N + 1)).length =
          goldDiagStage M eqI hNotLock (N + 1) :=
        textPrefix_eq_of_prefix_of_stage M eqI hNotLock (N + 1)
          (goldDiagStage M eqI hNotLock (N + 1)) [] (goldListAppendNil _).symm
      have hSame : M (textPrefix t (goldDiagStage M eqI hNotLock (N + 1)).length) =
          M (textPrefix t p.length) :=
        (hStab _ hLen2).trans (hStab _ hLen1).symm
      rw [hPref1, hPref2] at hSame
      let wit := findFirstBool (fun idx => !(eqI (M (p ++ decodePrefix idx)) (M p))) (hNotLock p)
      have hDiff : eqI (M (p ++ decodePrefix wit.1)) (M p) = false :=
        bool_not_true_eq_false _ wit.2
      have hStageEq : goldDiagStage M eqI hNotLock (N + 1) = p ++ decodePrefix wit.1 := rfl
      have hSame2 : M (p ++ decodePrefix wit.1) = M p := by rw [← hStageEq]; exact hSame
      rw [hSame2] at hDiff
      have hRefl : eqI (M p) (M p) = true := (hEqI (M p) (M p)).mpr rfl
      exact Bool.noConfusion (hDiff.symm.trans hRefl)

/-! ## 3. Angluin (1980) Tell-Tale Characterization (`0` Axioms) -/

/-- A finite tell-tale `T : List A` for `C i`: contained in `C i` and contained in no strict
sub-language `C j ⊂ C i`. -/
def IsTellTale {A I : Type} (C : LangClass A I) (i : I) (T : List A) : Prop :=
  (∀ x, x ∈ T → C i x) ∧
  (∀ j : I, (∀ x, x ∈ T → C j x) → (∀ x, C j x → C i x) → (∀ x, C i x → C j x))

/-- Prepend a finite prefix `p` before a text `t`. -/
def prependPrefix {A : Type} (p : Prefix A) (t : Text A) : Text A :=
  fun n => if h : n < p.length then p[n]'h else t (n - p.length)

theorem textPrefix_prependPrefix_prefix {A : Type} (p : Prefix A) (t : Text A) :
    ∀ k : Nat, k ≤ p.length → textPrefix (prependPrefix p t) k = p.take k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk0 : k ≤ p.length := Nat.le_trans (Nat.le_succ k) hk
    have hlt : k < p.length := hk
    unfold textPrefix
    rw [textPrefix_prependPrefix_prefix p t k hk0]
    unfold prependPrefix
    rw [dif_pos hlt]
    exact (list_take_succ p k hlt).symm

theorem textPrefix_prependPrefix_len {A : Type} (p : Prefix A) (t : Text A) :
    textPrefix (prependPrefix p t) p.length = p := by
  rw [textPrefix_prependPrefix_prefix p t p.length (Nat.le_refl _), goldListTakeLength]

theorem prependPrefix_isTextFor {A : Type} {L : A → Prop} {p : Prefix A} {t : Text A}
    (hp : ∀ x, InPrefix x p → L x) (ht : IsTextFor L t) :
    IsTextFor L (prependPrefix p t) := by
  constructor
  · intro n x hnx
    unfold prependPrefix at hnx
    cases hlt : leBool (n + 1) p.length with
    | true =>
      have hnp : n < p.length := (leBool_true_iff (n + 1) p.length).mp hlt
      rw [dif_pos hnp] at hnx
      exact hp x (inPrefix_getElem p n hnp x hnx)
    | false =>
      have hnot : ¬ (n < p.length) :=
        Nat.not_lt_of_ge (Nat.le_of_lt_succ ((leBool_false_iff (n + 1) p.length).mp hlt))
      rw [dif_neg hnot] at hnx
      exact ht.1 (n - p.length) x hnx
  · intro x hx
    match ht.2 x hx with
    | ⟨m, hm⟩ =>
      refine ⟨p.length + m, ?_⟩
      unfold prependPrefix
      have hnot : ¬ (p.length + m < p.length) := Nat.not_lt_of_ge (Nat.le_add_right p.length m)
      rw [dif_neg hnot, goldNatAddSubCancelLeft]
      exact hm

theorem prependPrefix_stabilizes_of_locking {A I : Type} {L : A → Prop} {M : Learner A I}
    {p : Prefix A} (hLock : IsLockingSeq L M p) {t : Text A}
    (htIn : ∀ n x, t n = some x → L x) :
    StabilizesAt M (prependPrefix p t) (M p) := by
  refine ⟨p.length, ?_⟩
  intro n hn
  match goldNatExistsAddOfLe hn with
  | ⟨m, hm⟩ =>
    rw [← hm, textPrefix_add, textPrefix_prependPrefix_len]
    apply hLock.2
    intro x hx
    match inPrefix_textSuffix (prependPrefix p t) p.length x m hx with
    | ⟨k, hk⟩ =>
      unfold prependPrefix at hk
      cases hlt : leBool (k + 1) p.length with
      | true =>
        have hkp : k < p.length := (leBool_true_iff (k + 1) p.length).mp hlt
        rw [dif_pos hkp] at hk
        exact hLock.1 x (inPrefix_getElem p k hkp x hk)
      | false =>
        have hnot : ¬ (k < p.length) :=
          Nat.not_lt_of_ge (Nat.le_of_lt_succ ((leBool_false_iff (k + 1) p.length).mp hlt))
        rw [dif_neg hnot] at hk
        exact htIn (k - p.length) x hk

/-- **Angluin Tell-Tale from Locking Sequence (`angluin_tell_tale_of_locking_sequence`, `0` axioms):**
Every locking sequence for a nonempty `C i` yields an explicit finite tell-tale
`prefixElems (p ++ [some x₀])` avoiding every strict sub-language `C j ⊂ C i` that admits a text. -/
theorem angluin_tell_tale_of_locking_sequence
    {A I : Type} {C : LangClass A I} {M : Learner A I}
    (hId : IdentifiesClass C M)
    {i : I} {x₀ : A} (hx₀ : C i x₀)
    {p : Prefix A} (hLock : IsLockingSeq (C i) M p)
    (hTexts : ∀ j : I, (∃ y, C j y) → ∃ t : Text A, IsTextFor (C j) t) :
    IsTellTale C i (prefixElems (p ++ [some x₀])) := by
  let p1 := p ++ [some x₀]
  have hLock1 : IsLockingSeq (C i) M p1 := by
    constructor
    · intro y hy
      cases (inPrefix_append y p [some x₀]).mp hy with
      | inl hyp => exact hLock.1 y hyp
      | inr hy0 =>
        cases hy0 with
        | inl heq => rw [heq]; exact hx₀
        | inr hf => exact False.elim hf
    · intro q hq
      have hq' : ∀ y, InPrefix y ([some x₀] ++ q) → C i y := by
        intro y hy
        cases (inPrefix_append y [some x₀] q).mp hy with
        | inl hy0 =>
          cases hy0 with
          | inl heq => rw [heq]; exact hx₀
          | inr hf => exact False.elim hf
        | inr hyq => exact hq y hyq
      have h1 := hLock.2 ([some x₀] ++ q) hq'
      have h2 := hLock.2 [some x₀] (fun y hy => match hy with | .inl heq => by rw [heq]; exact hx₀ | .inr hf => False.elim hf)
      unfold p1
      rw [goldListAppendAssoc]
      exact h1.trans h2.symm
  constructor
  · intro y hy
    exact hLock1.1 y ((mem_prefixElems_iff_inPrefix y p1).mp hy)
  · intro j hTsub hSubCi x hxi
    have hp1InCj : ∀ y, InPrefix y p1 → C j y :=
      fun y hy => hTsub y ((mem_prefixElems_iff_inPrefix y p1).mpr hy)
    have hjx0 : C j x₀ := hp1InCj x₀ ((inPrefix_append x₀ p [some x₀]).mpr (.inr (.inl rfl)))
    match hTexts i ⟨x₀, hx₀⟩, hTexts j ⟨x₀, hjx0⟩ with
    | ⟨ti, hti⟩, ⟨tj, htj⟩ =>
      let Ti := prependPrefix p1 ti
      let Tj := prependPrefix p1 tj
      have hTi : IsTextFor (C i) Ti := prependPrefix_isTextFor hLock1.1 hti
      have hTj : IsTextFor (C j) Tj := prependPrefix_isTextFor hp1InCj htj
      have hStabTi : StabilizesAt M Ti (M p1) :=
        prependPrefix_stabilizes_of_locking hLock1 hti.1
      have hStabTj : StabilizesAt M Tj (M p1) :=
        prependPrefix_stabilizes_of_locking hLock1 (fun n y hy => hSubCi y (htj.1 n y hy))
      match hId i Ti hTi, hId j Tj hTj, hStabTi, hStabTj with
      | ⟨ki, hkiEq, ⟨Ni1, hNi1⟩⟩, ⟨kj, hkjEq, ⟨Nj1, hNj1⟩⟩, ⟨Ni2, hNi2⟩, ⟨Nj2, hNj2⟩ =>
        let N := Ni1 + Ni2 + Nj1 + Nj2
        have hki : ki = M p1 :=
          (hNi1 N (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).symm.trans
            (hNi2 N (Nat.le_trans (Nat.le_add_left Ni2 Ni1) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        have hkj : kj = M p1 :=
          (hNj1 N (Nat.le_trans (Nat.le_add_left Nj1 _) (Nat.le_add_right _ _))).symm.trans
            (hNj2 N (Nat.le_add_left Nj2 _))
        have hkEq : ki = kj := hki.trans hkj.symm
        have hxki : C ki x := (hkiEq x).mpr hxi
        rw [hkEq] at hxki
        exact (hkjEq x).mp hxki

/-- Decidable check that every `some y` in prefix `p` lies in `mem j`. -/
def consistentWithPrefix {A : Type} (mem : Nat → A → Bool) (j : Nat) : Prefix A → Bool
  | [] => true
  | none :: rest => consistentWithPrefix mem j rest
  | some y :: rest => mem j y && consistentWithPrefix mem j rest

theorem consistentWithPrefix_true_iff {A : Type} (mem : Nat → A → Bool) (j : Nat) :
    ∀ p : Prefix A, consistentWithPrefix mem j p = true ↔ (∀ x, InPrefix x p → mem j x = true)
  | [] => ⟨fun _ _ hf => False.elim hf, fun _ => rfl⟩
  | none :: rest => consistentWithPrefix_true_iff mem j rest
  | some y :: rest => by
    have ih := consistentWithPrefix_true_iff mem j rest
    constructor
    · intro h x hx
      unfold consistentWithPrefix at h
      cases hy : mem j y <;> cases hr : consistentWithPrefix mem j rest
      · rw [hy] at h; exact Bool.noConfusion h
      · rw [hy] at h; exact Bool.noConfusion h
      · rw [hy, hr] at h; exact Bool.noConfusion h
      · cases hx with
        | inl hxy => rw [hxy]; exact hy
        | inr hrest => exact (ih.mp hr) x hrest
    · intro h
      unfold consistentWithPrefix
      rw [h y (.inl rfl), ih.mpr (fun x hx => h x (.inr hx))]
      rfl

/-- Decidable membership of `x` in prefix `p`. -/
def inPrefixBool {A : Type} (eqA : A → A → Bool) (x : A) : Prefix A → Bool
  | [] => false
  | none :: rest => inPrefixBool eqA x rest
  | some y :: rest => eqA x y || inPrefixBool eqA x rest

theorem inPrefixBool_true_iff {A : Type} (eqA : A → A → Bool)
    (hEqA : ∀ a b : A, eqA a b = true ↔ a = b) (x : A) :
    ∀ p : Prefix A, inPrefixBool eqA x p = true ↔ InPrefix x p
  | [] => ⟨fun h => Bool.noConfusion h, fun hf => False.elim hf⟩
  | none :: rest => inPrefixBool_true_iff eqA hEqA x rest
  | some y :: rest => by
    have ih := inPrefixBool_true_iff eqA hEqA x rest
    constructor
    · intro h
      cases heq : eqA x y
      · unfold inPrefixBool at h
        rw [heq] at h
        exact .inr (ih.mp h)
      · exact .inl ((hEqA x y).mp heq)
    · intro h
      unfold inPrefixBool
      cases h with
      | inl hxy => rw [(hEqA x y).mpr hxy]; rfl
      | inr hr => rw [ih.mpr hr, bool_or_true]

/-- Decidable check that every element of list `T` occurs in prefix `p`. -/
def allInPrefixBool {A : Type} (eqA : A → A → Bool) : List A → Prefix A → Bool
  | [], _ => true
  | x :: xs, p => inPrefixBool eqA x p && allInPrefixBool eqA xs p

theorem allInPrefixBool_true_iff {A : Type} (eqA : A → A → Bool)
    (hEqA : ∀ a b : A, eqA a b = true ↔ a = b) :
    ∀ (T : List A) (p : Prefix A), allInPrefixBool eqA T p = true ↔ (∀ x, x ∈ T → InPrefix x p)
  | [], _ => ⟨fun _ _ hx => False.elim (by cases hx), fun _ => rfl⟩
  | x :: xs, p => by
    have ih := allInPrefixBool_true_iff eqA hEqA xs p
    constructor
    · intro h y hy
      unfold allInPrefixBool at h
      cases hx : inPrefixBool eqA x p <;> cases hxs : allInPrefixBool eqA xs p
      · rw [hx] at h; exact Bool.noConfusion h
      · rw [hx] at h; exact Bool.noConfusion h
      · rw [hx, hxs] at h; exact Bool.noConfusion h
      · cases hy with
        | head => exact (inPrefixBool_true_iff eqA hEqA x p).mp hx
        | tail _ hmem => exact (ih.mp hxs) y hmem
    · intro h
      unfold allInPrefixBool
      rw [(inPrefixBool_true_iff eqA hEqA x p).mpr (h x (List.Mem.head _)),
        ih.mpr (fun y hy => h y (List.Mem.tail _ hy))]
      rfl

/-- Constructive Angluin learner: pick smallest `j ≤ p.length` consistent with `p` whose tell-tale
`tt j` has fully appeared in `p`. -/
def findCandidateAux {A : Type} (mem : Nat → A → Bool) (eqA : A → A → Bool)
    (tt : Nat → List A) (p : Prefix A) : Nat → Nat → Nat
  | _, 0 => 0
  | j, fuel + 1 =>
    if consistentWithPrefix mem j p && allInPrefixBool eqA (tt j) p then j
    else findCandidateAux mem eqA tt p (j + 1) fuel

/-- Explicit constructive learner for Angluin's tell-tale characterization. -/
def angluinLearner {A : Type} (mem : Nat → A → Bool) (eqA : A → A → Bool)
    (tt : Nat → List A) : Learner A Nat :=
  fun p => findCandidateAux mem eqA tt p 0 (p.length + 1)

def eligPred {A : Type} (mem : Nat → A → Bool) (eqA : A → A → Bool)
    (tt : Nat → List A) (p : Prefix A) (j : Nat) : Bool :=
  consistentWithPrefix mem j p && allInPrefixBool eqA (tt j) p

theorem findCandidateAux_spec {A : Type} (mem : Nat → A → Bool) (eqA : A → A → Bool)
    (tt : Nat → List A) (p : Prefix A) :
    ∀ (fuel j₀ j : Nat),
      j₀ ≤ j →
      j < j₀ + fuel →
      eligPred mem eqA tt p j = true →
      (∀ k : Nat, j₀ ≤ k → k < j → eligPred mem eqA tt p k = false) →
      findCandidateAux mem eqA tt p j₀ fuel = j
  | 0, j₀, j, hle, hlt, _, _ => by
    rw [Nat.add_zero] at hlt
    exact False.elim (Nat.not_lt_of_ge hle hlt)
  | fuel + 1, j₀, j, hle, hlt, hElig, hBad => by
    unfold findCandidateAux
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      rw [← heq] at hElig
      have hcond : (consistentWithPrefix mem j₀ p && allInPrefixBool eqA (tt j₀) p) = true := hElig
      rw [if_pos hcond, heq]
    | inr hltj =>
      have hfalse := hBad j₀ (Nat.le_refl j₀) hltj
      have hcond : (consistentWithPrefix mem j₀ p && allInPrefixBool eqA (tt j₀) p) = false := hfalse
      rw [if_neg (by rw [hcond]; exact Bool.noConfusion)]
      have hlt' : j < (j₀ + 1) + fuel := by
        have hadd : (j₀ + 1) + fuel = j₀ + (fuel + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 fuel, ← Nat.add_assoc]
        rw [hadd]
        exact hlt
      exact findCandidateAux_spec mem eqA tt p fuel (j₀ + 1) j hltj hlt' hElig
        (fun k hk1 hk2 => hBad k (Nat.le_trans (Nat.le_succ j₀) hk1) hk2)

theorem list_appear_bound {A : Type} (L : A → Prop) (t : Text A) (ht : IsTextFor L t) :
    ∀ T : List A, (∀ x, x ∈ T → L x) → ∃ N : Nat, ∀ x, x ∈ T → ∃ k : Nat, k < N ∧ t k = some x
  | [], _ => ⟨0, fun _ hx => by cases hx⟩
  | x :: xs, hT => by
    have hx : L x := hT x (List.Mem.head _)
    have hxs : ∀ y, y ∈ xs → L y := fun y hy => hT y (List.Mem.tail _ hy)
    match ht.2 x hx, list_appear_bound L t ht xs hxs with
    | ⟨kx, hkx⟩, ⟨Nxs, hNxs⟩ =>
      let N := goldNatMax (kx + 1) Nxs
      refine ⟨N, ?_⟩
      intro y hy
      cases hy with
      | head =>
        exact ⟨kx, Nat.lt_of_lt_of_le (Nat.lt_succ_self kx) (le_goldNatMax_left (kx + 1) Nxs), hkx⟩
      | tail _ hmem =>
        match hNxs y hmem with
        | ⟨ky, hky, hty⟩ =>
          exact ⟨ky, Nat.lt_of_lt_of_le hky (le_goldNatMax_right (kx + 1) Nxs), hty⟩

/-- **Angluin's Constructive Sufficiency Theorem (`angluin_tell_tale_sufficient`, `0` axioms):**
Given decidable indexed languages `mem` with tell-tale oracle `tt`, `angluinLearner mem eqA tt`
identifies every language in the limit under `MetaEM` (`∀ P : Prop, P ∨ ¬ P`). -/
theorem angluin_tell_tale_sufficient
    (hEM : ∀ P : Prop, P ∨ ¬ P)
    {A : Type} (mem : Nat → A → Bool) (eqA : A → A → Bool)
    (hEqA : ∀ a b : A, eqA a b = true ↔ a = b)
    (tt : Nat → List A)
    (hTT : ∀ i : Nat, IsTellTale (fun j x => mem j x = true) i (tt i)) :
    IdentifiesClass (fun j x => mem j x = true) (angluinLearner mem eqA tt) := by
  intro i t ht
  have hGoodBound : ∀ j : Nat, ∃ Nj : Nat,
      ((∀ x, mem j x = true ↔ mem i x = true) ∧ (∀ n, Nj ≤ n → eligPred mem eqA tt (textPrefix t n) j = true)) ∨
      (¬ (∀ x, mem j x = true ↔ mem i x = true) ∧ (∀ n, Nj ≤ n → eligPred mem eqA tt (textPrefix t n) j = false)) := by
    intro j
    cases hEM (∀ x, mem i x = true → mem j x = true) with
    | inr hNotSup =>
      have hExDiff : ∃ x, mem i x = true ∧ mem j x = false := by
        cases hEM (∃ x, mem i x = true ∧ mem j x = false) with
        | inl h => exact h
        | inr hno =>
          apply False.elim
          apply hNotSup
          intro x hxi
          cases hxj : mem j x with
          | true => rfl
          | false => exact False.elim (hno ⟨x, hxi, hxj⟩)
      match hExDiff with
      | ⟨x, hxi, hxj⟩ =>
        match ht.2 x hxi with
        | ⟨kx, hkx⟩ =>
          refine ⟨kx + 1, .inr ⟨?_, ?_⟩⟩
          · intro heqv
            have h1 := (heqv x).mpr hxi
            exact Bool.noConfusion (hxj.symm.trans h1)
          · intro n hn
            have hklt : kx < n := hn
            have hin : InPrefix x (textPrefix t n) := textPrefix_lookup_inPrefix t n kx x hklt hkx
            cases hcons : consistentWithPrefix mem j (textPrefix t n) with
            | false =>
              unfold eligPred
              rw [hcons]
              rfl
            | true =>
              have h1 := (consistentWithPrefix_true_iff mem j (textPrefix t n)).mp hcons x hin
              exact False.elim (Bool.noConfusion (hxj.symm.trans h1))
    | inl hSub =>
      cases hEM (∀ x, mem j x = true → mem i x = true) with
      | inr hNotEq =>
        refine ⟨0, .inr ⟨fun heqv => hNotEq (fun x hx => (heqv x).mp hx), ?_⟩⟩
        intro n _
        have hBadTT : ¬ (∀ x, x ∈ tt j → mem i x = true) := by
          intro hTTin
          have hAll := (hTT j).2 i hTTin hSub
          exact hNotEq hAll
        cases hall : allInPrefixBool eqA (tt j) (textPrefix t n) with
        | false =>
          unfold eligPred
          rw [hall]
          cases consistentWithPrefix mem j (textPrefix t n) <;> rfl
        | true =>
          apply False.elim
          apply hBadTT
          intro x hx
          have hin : InPrefix x (textPrefix t n) :=
            (allInPrefixBool_true_iff eqA hEqA (tt j) (textPrefix t n)).mp hall x hx
          match inPrefix_textSuffix t 0 x n (by have h0n : n = 0 + n := (Nat.zero_add n).symm; rw [h0n, textPrefix_add t 0 n] at hin; exact hin) with
          | ⟨k, hk⟩ => exact ht.1 k x hk
      | inl hEqRev =>
        have hEqv : ∀ x, mem j x = true ↔ mem i x = true := fun x => ⟨hEqRev x, hSub x⟩
        have hTTinI : ∀ x, x ∈ tt j → mem i x = true :=
          fun x hx => (hEqv x).mp ((hTT j).1 x hx)
        match list_appear_bound (fun x => mem i x = true) t ht (tt j) hTTinI with
        | ⟨Nj, hNj⟩ =>
          refine ⟨Nj, .inl ⟨hEqv, ?_⟩⟩
          intro n hn
          unfold eligPred
          have hCons : consistentWithPrefix mem j (textPrefix t n) = true := by
            apply (consistentWithPrefix_true_iff mem j (textPrefix t n)).mpr
            intro x hin
            match inPrefix_textSuffix t 0 x n (by have h0n : n = 0 + n := (Nat.zero_add n).symm; rw [h0n, textPrefix_add t 0 n] at hin; exact hin) with
            | ⟨k, hk⟩ => exact (hEqv x).mpr (ht.1 k x hk)
          have hAllIn : allInPrefixBool eqA (tt j) (textPrefix t n) = true := by
            apply (allInPrefixBool_true_iff eqA hEqA (tt j) (textPrefix t n)).mpr
            intro x hx
            match hNj x hx with
            | ⟨k, hkn, htk⟩ =>
              exact textPrefix_lookup_inPrefix t n k x (Nat.lt_of_lt_of_le hkn hn) htk
          rw [hCons, hAllIn]
          rfl
  have hMinSearch : ∀ m : Nat,
      (∀ k, k ≤ m → (∀ x, mem k x = true ↔ mem i x = true) → False) →
      ∃ N : Nat, ∀ k, k ≤ m → ∀ n, N ≤ n → eligPred mem eqA tt (textPrefix t n) k = false := by
    intro m
    induction m with
    | zero =>
      intro hNo
      match hGoodBound 0 with
      | ⟨N0, .inl ⟨heqv, _⟩⟩ => exact False.elim (hNo 0 (Nat.le_refl 0) heqv)
      | ⟨N0, .inr ⟨_, hBad⟩⟩ =>
        refine ⟨N0, fun k hk n hn => ?_⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        rw [hk0]
        exact hBad n hn
    | succ m ih =>
      intro hNo
      match ih (fun k hk => hNo k (Nat.le_trans hk (Nat.le_succ m))), hGoodBound (m + 1) with
      | ⟨Nm, hNm⟩, ⟨N1, .inl ⟨heqv, _⟩⟩ =>
        exact False.elim (hNo (m + 1) (Nat.le_refl _) heqv)
      | ⟨Nm, hNm⟩, ⟨N1, .inr ⟨_, hBad⟩⟩ =>
        refine ⟨goldNatMax Nm N1, fun k hk n hn => ?_⟩
        cases Nat.eq_or_lt_of_le hk with
        | inl heq =>
          rw [heq]
          exact hBad n (Nat.le_trans (le_goldNatMax_right Nm N1) hn)
        | inr hlt =>
          exact hNm k (Nat.le_of_lt_succ hlt) n (Nat.le_trans (le_goldNatMax_left Nm N1) hn)
  have hLeast : ∀ m : Nat, (∃ k, k ≤ m ∧ (∀ x, mem k x = true ↔ mem i x = true)) →
      ∃ j : Nat, j ≤ m ∧ (∀ x, mem j x = true ↔ mem i x = true) ∧
        (∀ r : Nat, r < j → ¬ (∀ x, mem r x = true ↔ mem i x = true)) := by
    intro m
    induction m with
    | zero =>
      intro hEx
      match hEx with
      | ⟨k, hk, hkeqv⟩ =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        rw [hk0] at hkeqv
        exact ⟨0, Nat.le_refl 0, hkeqv, fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
    | succ m ih =>
      intro hEx
      cases hEM (∃ k : Nat, k ≤ m ∧ (∀ x, mem k x = true ↔ mem i x = true)) with
      | inl hExm =>
        match ih hExm with
        | ⟨j, hjm, hjeqv, hjmin⟩ =>
          exact ⟨j, Nat.le_trans hjm (Nat.le_succ m), hjeqv, hjmin⟩
      | inr hNo =>
        match hEx with
        | ⟨k, hk, hkeqv⟩ =>
          cases Nat.eq_or_lt_of_le hk with
          | inl hkm =>
            rw [hkm] at hkeqv
            refine ⟨m + 1, Nat.le_refl _, hkeqv, ?_⟩
            intro r hr heqv
            exact hNo ⟨r, Nat.le_of_lt_succ hr, heqv⟩
          | inr hklt =>
            exact False.elim (hNo ⟨k, Nat.le_of_lt_succ hklt, hkeqv⟩)
  match hLeast i ⟨i, Nat.le_refl i, fun _ => Iff.rfl⟩ with
  | ⟨jStar, _, hjEqv, hjMin⟩ =>
    match hGoodBound jStar with
    | ⟨Nj, .inr ⟨hNeqv, _⟩⟩ => exact False.elim (hNeqv hjEqv)
    | ⟨Nj, .inl ⟨_, hGood⟩⟩ =>
      cases jStar with
      | zero =>
        refine ⟨0, hjEqv, goldNatMax Nj 0, ?_⟩
        intro n hn
        unfold angluinLearner
        have hlt : 0 < 0 + ((textPrefix t n).length + 1) := by rw [Nat.zero_add]; exact Nat.zero_lt_succ _
        exact findCandidateAux_spec mem eqA tt (textPrefix t n)
          ((textPrefix t n).length + 1) 0 0 (Nat.le_refl 0) hlt
          (hGood n (Nat.le_trans (le_goldNatMax_left Nj 0) hn))
          (fun _ _ hk => False.elim (Nat.not_lt_zero _ hk))
      | succ m =>
        match hMinSearch m (fun k hk heqv => hjMin k (Nat.lt_succ_of_le hk) heqv) with
        | ⟨Nbad, hBad⟩ =>
          let N := goldNatMax (goldNatMax Nj Nbad) (m + 1)
          refine ⟨m + 1, hjEqv, N, ?_⟩
          intro n hn
          unfold angluinLearner
          have hlen : m + 1 < 0 + ((textPrefix t n).length + 1) := by
            rw [Nat.zero_add, textPrefix_length]
            exact Nat.lt_succ_of_le (Nat.le_trans (le_goldNatMax_right _ _) hn)
          have hNj : Nj ≤ n :=
            Nat.le_trans (le_goldNatMax_left Nj Nbad) (Nat.le_trans (le_goldNatMax_left _ _) hn)
          have hNb : Nbad ≤ n :=
            Nat.le_trans (le_goldNatMax_right Nj Nbad) (Nat.le_trans (le_goldNatMax_left _ _) hn)
          exact findCandidateAux_spec mem eqA tt (textPrefix t n)
            ((textPrefix t n).length + 1) 0 (m + 1) (Nat.zero_le _) hlen
            (hGood n hNj) (fun k _ hk => hBad k (Nat.le_of_lt_succ hk) n hNb)

/-! ## 4. Finite-Prefix & Evaluative Boundaries (`验 ⊭`, `独 ⊭`) (`0` Axioms) -/

/-- Twin finite prefixes sharing prefix `p` refute any `PrefixTwin`-closed limit certificate (`验 ⊭`). -/
theorem gold_prefix_twin_cannot_certify_limit
    {A : Type} (C₁ C₂ : Prefix A → Prop) (hAgree : ∀ p, C₁ p ↔ C₂ p)
    (P : (Prefix A → Prop) → Prop) (hPos : P C₁) (hNeg : ¬ P C₂) :
    ∀ cert : (Prefix A → Prop) → Prop, Closed (fun X Y => ∀ p, X p ↔ Y p) cert →
      ¬ ((∀ X, P X → cert X) ∧ (∀ X, cert X → P X)) :=
  fun cert hClosed =>
    (agree_refutes_closed_cert hAgree hPos hNeg cert hClosed).2.2

/-- Evaluative non-entailment boundary (`独 ⊭`): Gold/Angluin identification dynamics invariant under
an evaluative parameter `V` never entail a normative selection admitting a rival parameter `v₀`. -/
theorem gold_evaluative_non_entails
    {D V : Type} {law : D → V → Prop} (hInd : ParamIndep law)
    {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hInd.cannot_entail hHolds hFails

/-- Named synthesis witness (`Gate 3b`-compliant) for `GoldAngluinIdentification`. -/
structure GoldAngluinWitness : Prop where
  superfinite_non_identifiable :
    ∀ (I : Type) (C : LangClass Nat I) (M : Learner Nat I),
      MP → (eqI : I → I → Bool) → (∀ a b : I, eqI a b = true ↔ a = b) →
      IsSuperfinite C → ¬ IdentifiesClass C M
  tell_tale_sufficient :
    (∀ P : Prop, P ∨ ¬ P) →
    ∀ (A : Type) (mem : Nat → A → Bool) (eqA : A → A → Bool),
      (∀ a b : A, eqA a b = true ↔ a = b) →
      ∀ (tt : Nat → List A),
      (∀ i : Nat, IsTellTale (fun j x => mem j x = true) i (tt i)) →
      IdentifiesClass (fun j x => mem j x = true) (angluinLearner mem eqA tt)

/-- Master synthesis theorem for `GoldAngluinIdentification` (`0` axioms). -/
theorem gold_angluin_synthesis : GoldAngluinWitness where
  superfinite_non_identifiable := fun _ _ _ hMP eqI hEqI hSup =>
    gold_superfinite_not_identifiable_under_mp hMP eqI hEqI hSup
  tell_tale_sufficient := fun hEM _ mem eqA hEqA tt hTT =>
    angluin_tell_tale_sufficient hEM mem eqA hEqA tt hTT

end GoldAngluinIdentification
end MetamathematicalMinimalBasis


