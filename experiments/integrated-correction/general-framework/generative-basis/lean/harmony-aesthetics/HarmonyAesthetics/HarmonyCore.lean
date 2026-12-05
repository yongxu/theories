import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Modal
import Becoming.LinearGluing
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Harmony, Gluing Obstructions, `乱 / 和 / 同` Separation, and Negative Space (`HarmonyCore`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering `Gap 1` (combinatorial overtone phase
closure and the Pythagorean comma gluing obstruction via `Becoming.LinearGluing`) and `Gap 2`
(`Xie ≠ He` heterogeneity separation, bounded-encoder `Luan / He / Tong` three-way phase
separation, and negative-space slack `空/止` as both brittle-collapse buffer and conflict-free
co-creation port).
-/

namespace HarmonyAesthetics

open Becoming Generative
open Becoming.Kernel.FiniteCounting
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §1. Combinatorial Overtone Phase Closure & Pythagorean Comma Gluing Obstruction (`Gap 1`) -/

def isOdd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOdd n

private theorem nat_add_two_step (b : Nat) : (b + 1) + (b + 1) = (b + b) + 2 := by
  rw [Nat.add_succ (b + 1) b, Nat.succ_add b b]

private theorem isOdd_add_two_self : ∀ b a : Nat, isOdd (a + (b + b)) = isOdd a
  | 0, a => rfl
  | b + 1, a => by
    have hEq : a + ((b + 1) + (b + 1)) = (a + (b + b)) + 2 := by
      rw [nat_add_two_step b, ← Nat.add_assoc a (b + b) 2]
    rw [hEq]
    exact isOdd_add_two_self b a

private theorem isOdd_two_mul (k : Nat) : isOdd (2 * k) = false := by
  have hEq : 2 * k = 0 + (k + k) := by
    rw [Nat.succ_mul, Nat.one_mul, Nat.zero_add]
  rw [hEq]
  exact isOdd_add_two_self k 0

private theorem isOdd_three_mul (k : Nat) : isOdd (3 * k) = isOdd k := by
  have hEq : 3 * k = k + (k + k) := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_assoc]
  rw [hEq]
  exact isOdd_add_two_self k k

private theorem isOdd_pow_three : ∀ m : Nat, isOdd (3 ^ m) = true
  | 0 => rfl
  | m + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm]
    rw [isOdd_three_mul (3 ^ m)]
    exact isOdd_pow_three m

private theorem isOdd_pow_two : ∀ {n : Nat}, 0 < n → isOdd (2 ^ n) = false
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | n + 1, _ => by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact isOdd_two_mul (2 ^ n)

/-- **Pythagorean Comma Arithmetic Obstruction (`pow_three_ne_pow_two`):**
For any positive integers `m, n > 0`, `3^m ≠ 2^n` (proved constructively by parity mod 2).
Hence no finite sequence of `m` pure fifths (`3/2`) can ever close onto `n` octaves (`2`). -/
theorem pow_three_ne_pow_two (m n : Nat) (_ : 0 < m) (hn : 0 < n) : 3 ^ m ≠ 2 ^ n := by
  intro hEq
  have h1 : isOdd (3 ^ m) = true := isOdd_pow_three m
  have h0 : isOdd (2 ^ n) = false := isOdd_pow_two hn
  have hMod : isOdd (3 ^ m) = isOdd (2 ^ n) := congrArg isOdd hEq
  rw [h1, h0] at hMod
  exact Bool.noConfusion hMod

/-- **Classic 12-Fifth Circle Comma (`pythagorean_comma_no_closure`):**
`(3/2)^12 ≠ 2^7`, equivalently `3^12 ≠ 2^19` (`531441 ≠ 524288`). -/
theorem pythagorean_comma_no_closure : 3 ^ 12 ≠ 2 ^ 19 :=
  pow_three_ne_pow_two 12 19 (Nat.succ_pos 11) (Nat.succ_pos 18)

/-- **Overtone Phase Closure (`coprime_overtone_phase_closure`):**
For any coprime periods `p, q` (`BezoutCoprime p q`), every target phase pair `(r₁, r₂)` hits
simultaneously at a unique step `t < p * q`. -/
theorem coprime_overtone_phase_closure {p q : Nat} (hCop : BezoutCoprime p q)
    {r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < q) :
    (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
    (∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂) :=
  coprime_phase_hit hCop hr₁ hr₂

/-- Concrete `(2, 3)` and `(3, 4)` harmonic phase-closure witnesses. -/
theorem octave_fifth_fourth_phase_closure :
    (∀ r₁ < 2, ∀ r₂ < 3, ∃ t, t < 6 ∧ t % 2 = r₁ ∧ t % 3 = r₂) ∧
    (∀ r₁ < 3, ∀ r₂ < 4, ∃ t, t < 12 ∧ t % 3 = r₁ ∧ t % 4 = r₂) := by
  have h23 : BezoutCoprime 2 3 := bezoutCoprime_of_euclidGcd_one rfl
  have h34 : BezoutCoprime 3 4 := bezoutCoprime_of_euclidGcd_one rfl
  exact ⟨fun r₁ hr₁ r₂ hr₂ => (coprime_phase_hit h23 hr₁ hr₂).1,
         fun r₁ hr₁ r₂ hr₂ => (coprime_phase_hit h34 hr₁ hr₂).1⟩

def parityAmounts : Amounts Bool :=
  Amounts.unordered false xor
    (by intro a b c; cases a <;> cases b <;> cases c <;> rfl)
    (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a; cases a <;> rfl)

private def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBeq a b

private def natBlt : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natBlt a b

private theorem natBeq_refl : ∀ n : Nat, natBeq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

private theorem natBeq_eq : ∀ {a b : Nat}, natBeq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (@natBeq_eq a b h)

private theorem nat_lt_of_natBlt : ∀ {a b : Nat}, natBlt a b = true → a < b
  | 0, 0, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, b + 1, _ => Nat.zero_lt_succ b
  | a + 1, b + 1, h => Nat.succ_lt_succ (@nat_lt_of_natBlt a b h)

private theorem natBlt_of_lt : ∀ {a b : Nat}, a < b → natBlt a b = true
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => @natBlt_of_lt a b (Nat.lt_of_succ_lt_succ (n := a) (m := b) h)

private theorem natBlt_succ_false_eq : ∀ {k N : Nat}, k < N → natBlt (k + 1) N = false → k = N - 1
  | _, 0, hk, _ => absurd hk (Nat.not_lt_zero _)
  | 0, 1, _, _ => rfl
  | 0, _ + 2, _, hF => Bool.noConfusion hF
  | k + 1, 1, hk, _ => absurd (Nat.lt_of_succ_lt_succ (n := k) (m := 0) hk) (Nat.not_lt_zero k)
  | k + 1, m + 2, hk, hF =>
    congrArg Nat.succ (@natBlt_succ_false_eq k (m + 1) (Nat.lt_of_succ_lt_succ (n := k) (m := m + 1) hk) hF)

private theorem nat_pos_of_two_le {N : Nat} (hN : 2 ≤ N) : 0 < N :=
  Nat.lt_of_lt_of_le (Nat.succ_pos 1) hN

private theorem nat_sub_one_lt : ∀ {N : Nat}, 0 < N → N - 1 < N
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => Nat.lt_succ_self n

private def beqFin {N : Nat} (a b : Fin N) : Bool := natBeq a.val b.val

private def finList : (N : Nat) → List (Fin N)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

private theorem mem_map_of_mem {α β : Type} (f : α → β) :
    ∀ {x : α} {l : List α}, x ∈ l → f x ∈ l.map f
  | _, _ :: _, List.Mem.head _ => List.Mem.head _
  | _, _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_map_of_mem f h)

private theorem mem_finList : ∀ {N : Nat} (k : Fin N), k ∈ finList N
  | 0, k => Fin.elim0 k
  | _ + 1, ⟨0, _⟩ => List.Mem.head _
  | _ + 1, ⟨k + 1, hLt⟩ =>
    List.Mem.tail _ (mem_map_of_mem Fin.succ (mem_finList ⟨k, Nat.lt_of_succ_lt_succ hLt⟩))

private def nextVal (N k : Nat) : Nat :=
  if natBlt (k + 1) N = true then k + 1 else 0

private def nextFin {N : Nat} (hN : 2 ≤ N) (k : Fin N) : Fin N :=
  if hCmp : natBlt (k.val + 1) N = true then
    ⟨k.val + 1, nat_lt_of_natBlt hCmp⟩
  else
    ⟨0, nat_pos_of_two_le hN⟩

private theorem nextFin_val {N : Nat} (hN : 2 ≤ N) (k : Fin N) :
    (nextFin hN k).val = nextVal N k.val := by
  dsimp [nextFin, nextVal]
  by_cases hCmp : natBlt (k.val + 1) N = true
  · rw [dif_pos hCmp, if_pos hCmp]
  · rw [dif_neg hCmp, if_neg hCmp]

private def prevFin {N : Nat} (hN : 2 ≤ N) (c : Fin N) : Fin N :=
  match c with
  | ⟨0, _⟩ => ⟨N - 1, nat_sub_one_lt (nat_pos_of_two_le hN)⟩
  | ⟨d + 1, hLt⟩ => ⟨d, Nat.lt_trans (Nat.lt_succ_self d) hLt⟩

private theorem beqFin_nextFin_eq_prevFin {N : Nat} (hN : 2 ≤ N) (k : Fin N) :
    ∀ c : Fin N, beqFin (nextFin hN k) c = beqFin k (prevFin hN c)
  | ⟨0, _⟩ => by
    dsimp [beqFin, prevFin]
    rw [nextFin_val]
    dsimp [nextVal]
    by_cases hCmp : natBlt (k.val + 1) N = true
    · rw [if_pos hCmp]
      have hk1Lt : k.val + 1 < N := nat_lt_of_natBlt hCmp
      have hNe : natBeq k.val (N - 1) = false := by
        cases hEq : natBeq k.val (N - 1) with
        | false => rfl
        | true =>
          have hkv : k.val = N - 1 := natBeq_eq hEq
          have h0N : 0 < N := nat_pos_of_two_le hN
          cases N with
          | zero => exact absurd h0N (Nat.lt_irrefl 0)
          | succ m =>
            rw [hkv] at hk1Lt
            exact absurd hk1Lt (Nat.lt_irrefl (m + 1))
      rw [hNe]
      rfl
    · rw [if_neg hCmp]
      have hF : natBlt (k.val + 1) N = false := by
        cases hV : natBlt (k.val + 1) N with
        | false => rfl
        | true => exact absurd hV hCmp
      have hkEq : k.val = N - 1 := natBlt_succ_false_eq k.isLt hF
      rw [hkEq, natBeq_refl (N - 1)]
      rfl
  | ⟨d + 1, hcLt⟩ => by
    dsimp [beqFin, prevFin]
    rw [nextFin_val]
    dsimp [nextVal]
    by_cases hCmp : natBlt (k.val + 1) N = true
    · rw [if_pos hCmp]
      rfl
    · rw [if_neg hCmp]
      have hdEqFalse : natBeq k.val d = false := by
        cases hEq : natBeq k.val d with
        | false => rfl
        | true =>
          have hkv : k.val = d := natBeq_eq hEq
          have hdLt : k.val + 1 < N := by rw [hkv]; exact hcLt
          exact absurd (natBlt_of_lt hdLt) hCmp
      rw [hdEqFalse]
      rfl

private theorem bool_totalOf_eq_foldr {X : Type} (f : X → Bool) :
    ∀ l : List X, parityAmounts.totalOf l f = (l.map f).foldr xor false
  | [] => rfl
  | x :: xs => by
    change xor (f x) (parityAmounts.totalOf xs f) = xor (f x) ((xs.map f).foldr xor false)
    rw [bool_totalOf_eq_foldr f xs]

private theorem foldr_xor_map_add {X : Type} (f g : X → Bool) :
    ∀ l : List X,
      (l.map (fun x => xor (f x) (g x))).foldr xor false =
        xor ((l.map f).foldr xor false) ((l.map g).foldr xor false)
  | [] => rfl
  | x :: xs => by
    dsimp [List.map, List.foldr]
    rw [foldr_xor_map_add f g xs]
    cases f x <;> cases g x <;>
      cases (xs.map f).foldr xor false <;> cases (xs.map g).foldr xor false <;> rfl

private theorem list_map_congr {α β : Type} (f g : α → β)
    (h : ∀ x, f x = g x) : ∀ l : List α, l.map f = l.map g
  | [] => rfl
  | x :: xs => (congrArg (fun hd => hd :: xs.map f) (h x)).trans (congrArg (g x :: ·) (list_map_congr f g h xs))

private theorem list_map_map {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | _ :: xs => by
    dsimp [List.map]
    rw [list_map_map g f xs]

private theorem foldr_xor_zero_step {X : Type} (f : X → Bool) (hz : ∀ x, f x = false) :
    ∀ l : List X, (l.map f).foldr xor false = false
  | [] => rfl
  | x :: xs => by
    dsimp [List.map, List.foldr]
    rw [hz x, foldr_xor_zero_step f hz xs]
    rfl

private theorem foldr_xor_single_zero (n : Nat) (haLt : 0 < n + 1) (v : Bool) :
    ((finList (n + 1)).map (fun k : Fin (n + 1) => cond (beqFin k ⟨0, haLt⟩) v false)).foldr xor false = v := by
  have hHead : cond (beqFin (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ⟨0, haLt⟩) v false = v := rfl
  have hRest : ((finList n).map (fun k : Fin n =>
      cond (beqFin k.succ ⟨0, haLt⟩) v false)).foldr xor false = false :=
    foldr_xor_zero_step _ (fun _ => rfl) (finList n)
  change xor (cond (beqFin (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ⟨0, haLt⟩) v false)
      ((((finList n).map Fin.succ).map (fun k : Fin (n + 1) => cond (beqFin k ⟨0, haLt⟩) v false)).foldr xor false) = v
  rw [list_map_map, hRest, hHead]
  cases v <;> rfl

private theorem foldr_xor_single_succ (n av' : Nat) (haLt : av' + 1 < n + 1) (v : Bool)
    (ih : ((finList n).map (fun k : Fin n => cond (beqFin k ⟨av', Nat.lt_of_succ_lt_succ haLt⟩) v false)).foldr xor false = v) :
    ((finList (n + 1)).map (fun k : Fin (n + 1) => cond (beqFin k ⟨av' + 1, haLt⟩) v false)).foldr xor false = v := by
  have hHead : cond (beqFin (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ⟨av' + 1, haLt⟩) v false = false := rfl
  have hCongr :
      (finList n).map (fun k : Fin n => cond (beqFin k.succ ⟨av' + 1, haLt⟩) v false) =
      (finList n).map (fun k : Fin n => cond (beqFin k ⟨av', Nat.lt_of_succ_lt_succ haLt⟩) v false) :=
    list_map_congr _ _ (fun _ => rfl) (finList n)
  change xor (cond (beqFin (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ⟨av' + 1, haLt⟩) v false)
      ((((finList n).map Fin.succ).map (fun k : Fin (n + 1) => cond (beqFin k ⟨av' + 1, haLt⟩) v false)).foldr xor false) = v
  rw [list_map_map, hCongr, ih, hHead]
  cases v <;> rfl

private theorem foldr_xor_nat :
    ∀ {N : Nat} (av : Nat) (haLt : av < N) (v : Bool),
      ((finList N).map (fun k : Fin N => cond (beqFin k ⟨av, haLt⟩) v false)).foldr xor false = v
  | 0, _, haLt, _ => absurd haLt (Nat.not_lt_zero _)
  | n + 1, 0, haLt, v => foldr_xor_single_zero n haLt v
  | n + 1, av' + 1, haLt, v =>
      foldr_xor_single_succ n av' haLt v (foldr_xor_nat av' (Nat.lt_of_succ_lt_succ haLt) v)

private theorem foldr_xor_eq_single {N : Nat} (a : Fin N) (v : Bool) :
    ((finList N).map (fun k : Fin N => cond (beqFin k a) v false)).foldr xor false = v :=
  foldr_xor_nat a.val a.isLt v

private theorem foldr_add_zero_list {X : Type} (f : X → Nat) (hz : ∀ x, f x = 0) :
    ∀ l : List X, (l.map f).foldr Nat.add 0 = 0
  | [] => rfl
  | x :: xs => by
    dsimp [List.map, List.foldr]
    rw [hz x, foldr_add_zero_list f hz xs]

private theorem exists_nonzero_of_list {X : Type} (f : X → Nat) :
    ∀ l : List X, (∀ x, x ∈ l → f x = 0) ∨ ∃ x, x ∈ l ∧ f x ≠ 0
  | [] => Or.inl (fun _ hk => by cases hk)
  | x :: xs => by
    cases hx : f x with
    | zero =>
      rcases exists_nonzero_of_list f xs with hXs | ⟨k, hk, hne⟩
      · exact Or.inl (fun k hkMem => by
          cases hkMem with
          | head _ => exact hx
          | tail _ hkXs => exact hXs k hkXs)
      · exact Or.inr ⟨k, List.Mem.tail x hk, hne⟩
    | succ m =>
      exact Or.inr ⟨x, List.Mem.head _, fun h0 => by rw [hx] at h0; exact Nat.noConfusion h0⟩

/-- Telescoping cycle linear system over `Fin N` (`N ≥ 2`) with `ℤ/2ℤ` holonomy defect `H`. -/
def cycleCommaLinearSystem (N : Nat) (hN : 2 ≤ N) (H : Bool) :
    LinearSystem (Fin N) (Fin N) Bool parityAmounts where
  claims := finList N
  counts := fun _ _ => true
  part := fun k c g => xor (cond (beqFin (nextFin hN k) c) g false) (cond (beqFin k c) g false)
  outside := fun _ _ _ hF => Bool.noConfusion hF
  target := fun k => match k.val with | 0 => H | _ + 1 => false

/-- **Pythagorean Comma Gluing Obstruction via `Becoming.LinearGluing` (`comma_gluing_obstruction_int`):**
For any cycle length `N ≥ 2` (in particular `N = 12` for the circle of fifths) and odd
holonomy defect `H` (`isOdd H = true`, such as `7153 = 3^12 - 2^19`):
1. Every error distribution in `Nat` summing to `H` has at least one nonzero step error;
2. The telescoping cycle `cycleCommaLinearSystem N hN (isOdd H)` over `parityAmounts` produces
   a genuine `LinearSystem.Contradicts` witness, so by `LinearSystem.contradicts_noGlobal` and
   `LinearSystem.contradicts_not_glues`, no zero-error global tuning glues across the cycle. -/
theorem comma_gluing_obstruction_int (N : Nat) (hN : 2 ≤ N) (H : Nat) (hOdd : isOdd H = true) :
    (∀ errs : Fin N → Nat,
      ((finList N).map errs).foldr Nat.add 0 = H → ∃ k : Fin N, errs k ≠ 0) ∧
    (∃ ws : List (Fin N × Amounts.Additive parityAmounts parityAmounts),
      (cycleCommaLinearSystem N hN (isOdd H)).Contradicts ws) := by
  refine ⟨fun errs hSum => ?_, ?_⟩
  · have hAllZeroFalse : (∀ k : Fin N, errs k = 0) → False := by
      intro hZero
      have hHZero : 0 = H := (foldr_add_zero_list errs hZero (finList N)).symm.trans hSum
      rw [← hHZero] at hOdd
      exact Bool.noConfusion hOdd
    rcases exists_nonzero_of_list errs (finList N) with hAll | ⟨k, _, hne⟩
    · exact absurd (fun k => hAll k (mem_finList k)) hAllZeroFalse
    · exact ⟨k, hne⟩
  · let ws : List (Fin N × Amounts.Additive parityAmounts parityAmounts) :=
      (finList N).map (fun k => (k, Amounts.Additive.id parityAmounts))
    refine ⟨ws, ?_, ?_⟩
    · intro c _ g
      rw [bool_totalOf_eq_foldr]
      have hMap : ws.map (fun w => w.2.map ((cycleCommaLinearSystem N hN (isOdd H)).part w.1 c g)) =
          (finList N).map (fun k =>
            xor (cond (beqFin (nextFin hN k) c) g false) (cond (beqFin k c) g false)) := by
        dsimp [ws, Amounts.Additive.id, cycleCommaLinearSystem]
        exact list_map_map _ _ (finList N)
      rw [hMap, foldr_xor_map_add]
      have hNextCongr :
          (finList N).map (fun k : Fin N => cond (beqFin (nextFin hN k) c) g false) =
          (finList N).map (fun k : Fin N => cond (beqFin k (prevFin hN c)) g false) :=
        list_map_congr _ _ (fun k => by rw [beqFin_nextFin_eq_prevFin hN k c]) (finList N)
      rw [hNextCongr, foldr_xor_eq_single (prevFin hN c) g, foldr_xor_eq_single c g]
      cases g <;> rfl
    · rw [bool_totalOf_eq_foldr]
      have hMap : ws.map (fun w => w.2.map ((cycleCommaLinearSystem N hN (isOdd H)).target w.1)) =
          (finList N).map (fun k : Fin N => match k.val with | 0 => isOdd H | _ + 1 => false) := by
        dsimp [ws, Amounts.Additive.id, cycleCommaLinearSystem]
        exact list_map_map _ _ (finList N)
      have hStepSum :
          ((finList N).map (fun k : Fin N => match k.val with | 0 => isOdd H | _ + 1 => false)).foldr xor false =
          isOdd H := by
        cases N with
        | zero => exact absurd (nat_pos_of_two_le hN) (Nat.lt_irrefl 0)
        | succ n =>
          dsimp [finList, List.map, List.foldr]
          rw [list_map_map]
          have hRest : ((finList n).map (fun k : Fin n =>
              (fun k' : Fin (n + 1) => match k'.val with | 0 => isOdd H | _ + 1 => false) k.succ)).foldr xor false =
              false := by
            apply foldr_xor_zero_step
            intro k
            rfl
          rw [hRest]
          cases isOdd H <;> rfl
      rw [hMap, hStepSum, hOdd]
      exact fun h => Bool.noConfusion h.symm

/-! ## §2. `谐 ≠ 和`, `乱 / 和 / 同` Three-Way Separation, and Negative Space (`Gap 2`) -/

/-- Structural state for a multi-voice bounded-observer harmonic system. -/
structure VoiceCouplingState where
  res : Nat
  friction : Nat
  diversity : Nat
  openBit : Bool
  deriving DecidableEq

/-- `Xie` (`谐`): low internal coupling friction (`friction = 0`) and viable reserve (`1 ≤ res`). -/
def XieState (st : VoiceCouplingState) : Prop :=
  1 ≤ st.res ∧ st.friction = 0

/-- `HeterogeneityFloor`: non-collapsed plurality (`2 ≤ diversity`). -/
def HeterogeneityFloor (st : VoiceCouplingState) : Prop :=
  2 ≤ st.diversity

/-- `He` (`和`): compatibility (`XieState`) PLUS preserved heterogeneity (`HeterogeneityFloor`) PLUS
open future channel (`openBit = true`). -/
def HeState (st : VoiceCouplingState) : Prop :=
  XieState st ∧ HeterogeneityFloor st ∧ st.openBit = true

private theorem nat_succ_sub_succ : ∀ a b : Nat, (a + 1) - (b + 1) = a - b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

private theorem nat_sub_self : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (nat_succ_sub_succ n n).trans (nat_sub_self n)

private theorem nat_ge_of_not_lt : ∀ {a b : Nat}, ¬ (a < b) → b ≤ a
  | a, 0, _ => Nat.zero_le a
  | 0, _ + 1, h => absurd (Nat.zero_lt_succ _) h
  | a + 1, b + 1, h => Nat.succ_le_succ (@nat_ge_of_not_lt a b (fun hlt => h (Nat.succ_lt_succ hlt)))

private theorem nat_le_of_sub_zero : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h =>
    Nat.succ_le_succ (nat_le_of_sub_zero ((nat_succ_sub_succ a b).symm.trans h))

private theorem nat_add_sub_cancel_le : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => Nat.zero_add b
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ b a, Nat.succ_add]
    exact congrArg Nat.succ (nat_add_sub_cancel_le (Nat.le_of_succ_le_succ h))

private theorem nat_le_add_right (a : Nat) : ∀ δ : Nat, a ≤ a + δ
  | 0 => Nat.le_refl a
  | δ + 1 => Nat.le.step (nat_le_add_right a δ)

private theorem nat_lt_add_pos_right (a : Nat) : ∀ {δ : Nat}, 0 < δ → a < a + δ
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | δ + 1, _ => Nat.lt_of_le_of_lt (nat_le_add_right a δ) (Nat.lt_succ_self (a + δ))

private def repUnit : Nat → List Unit
  | 0 => []
  | k + 1 => repUnit k ++ [()]

/-- **First Hard Cut (`xie_vs_he_separation`):**
`Xie` (low friction) does NOT entail `He` (plural harmony): a collapsed unison (`Tong`)
has zero friction and high reserve, yet destroys diversity (`diversity = 1 < 2`) and closes
exploration (`openBit = false`). -/
theorem xie_vs_he_separation :
    let stTong : VoiceCouplingState := ⟨5, 0, 1, false⟩
    let stHe : VoiceCouplingState := ⟨5, 0, 2, true⟩
    XieState stTong ∧ ¬ HeState stTong ∧ HeState stHe := by
  dsimp [XieState, HeState, HeterogeneityFloor]
  have h15 : 1 ≤ 5 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))
  have h22 : 2 ≤ 2 := Nat.le_refl 2
  have hNot21 : ¬ (2 ≤ 1) := fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)
  exact ⟨⟨h15, rfl⟩, fun h => hNot21 h.2.1, ⟨⟨h15, rfl⟩, h22, rfl⟩⟩

/-- Three dynamical regimes for a bounded-budget observer:
- `Luan` (chaotic overload): drains reserve by 1 each step down to `0` (`¬ Viability.Kernel`);
- `Tong` (dead unison / proxy lock): maintains reserve (`Viability.Kernel`) with `diversity = 1`
  and permanently locked `openBit = false` (`¬ OpenFuture` for target `fun s => 2 ≤ s.diversity ∧ s.openBit = true`);
- `He` (living harmony): stays viable (`Viability.Kernel`), preserves `HeterogeneityFloor`, and
  keeps `OpenFuture` open for both diversity and renewal. -/
inductive HarmonicRegime where
  | luan
  | tong
  | he
  deriving DecidableEq

def regimeStep (r : HarmonicRegime) (st : VoiceCouplingState) : Unit → VoiceCouplingState → Prop
  | (), st' =>
    match r with
    | .luan => st' = ⟨st.res - 1, st.friction + 1, st.diversity, false⟩
    | .tong => st' = ⟨st.res, 0, 1, false⟩
    | .he   => st' = ⟨st.res, 0, if st.diversity < 2 then 2 else st.diversity, true⟩

def regimeProcess (r : HarmonicRegime) : Process VoiceCouplingState Unit :=
  { step := regimeStep r }

def safeFloor (st : VoiceCouplingState) : Prop := 1 ≤ st.res

def liveTargets (g : VoiceCouplingState → Prop) : Prop :=
  g = (fun st => HeterogeneityFloor st ∧ st.openBit = true)

/-- **`Luan / He / Tong` Bounded-Observer Three-Way Separation (`luan_he_tong_three_way_separation`):**
From initial reserve `res₀ ≥ 1`:
1. `Luan` collapses to `0` at step `res₀` (`¬ Viability.Kernel`);
2. `Tong` preserves static safety (`Viability.Kernel`), yet permanently loses `OpenFuture`
   for plural living targets (`¬ OpenFuture`);
3. `He` preserves BOTH `Viability.Kernel` AND `OpenFuture` (`和实生物，同则不继`). -/
theorem luan_he_tong_three_way_separation (res₀ : Nat) (hRes : 1 ≤ res₀) :
    let init : VoiceCouplingState := ⟨res₀, 0, 2, true⟩
    (¬ Viability.Kernel (regimeProcess .luan) safeFloor init) ∧
    (Viability.Kernel (regimeProcess .tong) safeFloor init ∧
      ¬ OpenFuture (regimeProcess .tong) liveTargets init) ∧
    (Viability.Kernel (regimeProcess .he) safeFloor init ∧
      OpenFuture (regimeProcess .he) liveTargets init) := by
  intro init
  have hLuanOrbit : ∀ t, ∃ st, Trace (regimeProcess .luan) init (repUnit t) st ∧
      st.res = res₀ - t := by
    intro t
    induction t with
    | zero => exact ⟨init, Trace.nil _, rfl⟩
    | succ k ih =>
      rcases ih with ⟨st, hTr, hR⟩
      let st' : VoiceCouplingState := ⟨st.res - 1, st.friction + 1, st.diversity, false⟩
      refine ⟨st', ?_, ?_⟩
      · have hStep : (regimeProcess .luan).step st () st' := rfl
        exact trace_append_iff.mpr ⟨st, hTr, Trace.cons hStep (Trace.nil _)⟩
      · change st.res - 1 = res₀ - (k + 1)
        rw [hR]
        rfl
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hKern
    rcases hLuanOrbit res₀ with ⟨st, hTr, hR⟩
    have hSafe := hKern st ⟨repUnit res₀, hTr⟩
    dsimp [safeFloor] at hSafe
    rw [hR, nat_sub_self] at hSafe
    exact Nat.not_succ_le_zero 0 hSafe
  · intro st hReach
    rcases hReach with ⟨as, hTr⟩
    have hStay : ∀ u as t, Trace (regimeProcess .tong) u as t →
        safeFloor u → safeFloor t := by
      intro u as t hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro hU
        apply ih
        change safeFloor _
        rw [hs]
        exact hU
    exact hStay init as st hTr hRes
  · intro hOpen
    let st1 : VoiceCouplingState := ⟨init.res, 0, 1, false⟩
    have hStep1 : (regimeProcess .tong).step init () st1 := rfl
    have hReach1 : Reach (regimeProcess .tong) init st1 := Reach.of_step hStep1
    rcases hOpen st1 hReach1 _ rfl with ⟨u, hRu, hGu⟩
    have hLocked : ∀ s as t, Trace (regimeProcess .tong) s as t →
        s.diversity = 1 → t.diversity = 1 := by
      intro s as t hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro _
        apply ih
        rw [hs]
    rcases hRu with ⟨as, hTr⟩
    have hDiv1 := hLocked st1 as u hTr rfl
    have hDiv2 : 2 ≤ u.diversity := hGu.1
    rw [hDiv1] at hDiv2
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hDiv2)
  · intro t hReach
    rcases hReach with ⟨as, hTr⟩
    have hStay : ∀ u as v, Trace (regimeProcess .he) u as v →
        safeFloor u → safeFloor v := by
      intro u as v hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro hU
        apply ih
        change safeFloor _
        rw [hs]
        exact hU
    exact hStay init as t hTr hRes
  · have hPres : ∀ s as u, Trace (regimeProcess .he) s as u →
        (HeterogeneityFloor s ∧ s.openBit = true) →
        (HeterogeneityFloor u ∧ u.openBit = true) := by
      intro s as u hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro _
        apply ih
        rw [hs]
        refine ⟨?_, rfl⟩
        have hIf : ∀ d : Nat, 2 ≤ if d < 2 then 2 else d := fun d =>
          if h : d < 2 then (if_pos h) ▸ Nat.le_refl 2 else (if_neg h) ▸ nat_ge_of_not_lt h
        exact hIf _
    intro t hReach g hg
    subst hg
    rcases hReach with ⟨as, hTr⟩
    exact ⟨t, Reach.refl _ t, hPres init as t hTr ⟨Nat.le_refl 2, rfl⟩⟩

/-- Negative-space / silence (`空/止`) model: capacity `cap`, saturated fill `fill ≤ cap`,
perturbation load `δ`, and co-creation input `obsIn`. -/
structure NegativeSpaceFrame where
  cap : Nat
  fill : Nat
  hFit : fill ≤ cap

def NegativeSpaceFrame.slack (f : NegativeSpaceFrame) : Nat := f.cap - f.fill

/-- **Negative Space (`空/止`) Anti-Brittleness & Co-Creation Theorem (`negative_space_slack_and_co_creation_port`):**
1. A zero-slack frame (`fill = cap`, AI slop saturation) breaks capacity under ANY positive
   perturbation `δ > 0` and admits NO non-trivial observer co-creation (`obsIn > 0`);
2. A positive-slack frame (`slack > 0`) absorbs every perturbation + co-creation within `slack`
   without breaching capacity (`fill + δ + obsIn ≤ cap`). -/
theorem negative_space_slack_and_co_creation_port (f : NegativeSpaceFrame) :
    (f.slack = 0 →
      (∀ δ : Nat, 0 < δ → f.cap < f.fill + δ) ∧
      (∀ obsIn : Nat, 0 < obsIn → f.cap < f.fill + obsIn)) ∧
    (∀ δ obsIn : Nat, δ + obsIn ≤ f.slack → f.fill + δ + obsIn ≤ f.cap) := by
  constructor
  · intro hZero
    have hGe : f.cap ≤ f.fill := nat_le_of_sub_zero hZero
    have hFull : f.fill = f.cap := Nat.le_antisymm f.hFit hGe
    refine ⟨fun δ hδ => ?_, fun obsIn hObs => ?_⟩
    · rw [hFull]
      exact nat_lt_add_pos_right f.cap hδ
    · rw [hFull]
      exact nat_lt_add_pos_right f.cap hObs
  · intro δ obsIn hBound
    calc f.fill + δ + obsIn
        = f.fill + (δ + obsIn) := Nat.add_assoc f.fill δ obsIn
      _ ≤ f.fill + (f.cap - f.fill) := Nat.add_le_add_left hBound f.fill
      _ = f.cap := nat_add_sub_cancel_le f.hFit

end HarmonyAesthetics
