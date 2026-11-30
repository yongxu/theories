import Becoming.ShortDescriptions

/-!
# Descriptions on a universal member of a family, and the limit of a sound certifier

`ShortDescriptions` counts descriptions under one decoder. This module puts the decoders in a
numbered family and asks what a member that runs every other member adds. Numbers are the
descriptions; the size of a number is its bit length (`size`, defined here by recursion: the
least `k` with `w < 2 ^ k`, `size_le_iff`).

* **The family** (`Family`, `Computes`, `FuelMonotone`, `computes_unique`): `run e w f` is what
  the member with index `e` gives on input `w` within fuel `f`, if anything. Where more fuel never
  changes a given answer, a member computes at most one value on each input.
* **A universal member under a pairing, with an overhead** (`Universal`, `Overhead`): on
  `pair e w` the member computes exactly what `e` computes on `w`; the pairing has overhead `o`
  when `size (pair e w) ≤ size w + o e`. **Invariance** (`invariance`): what `e` describes within
  `k` bits, a universal member describes within `k + o e`.
* **Two pairings.** `word e w = (2 * w + 1) * 2 ^ e` has size exactly `size w + 1 + e`
  (`size_word`), so overhead `e + 1`, linear in the index. The self-delimiting
  `word' e w = (w * 2 ^ size e + e) * 2 ^ (size e + 1) + (2 ^ size e - 1)` (written without
  subtraction through `ones`) is `word (size e) (w * 2 ^ size e + e)` less one (`word'_succ`), and
  has overhead `2 * size e + 1` (`word'_overhead`), linear in the bit length of the index. The
  proofs of `word'_overhead` and of `DescriptionPairing.word''_overhead` call one lemma for the
  index packed under the input (`size_pack_le`).
* **Few short descriptions** (`few_described`, `not_all_described`): under any member whose
  answers more fuel never changes, at most `2 ^ k` distinct values are described within `k`
  bits; so of the values below `2 ^ k + 1`, not all are. The proof is `length_le_of_matched`
  (Prelude), the counting law that `ShortDescriptions.few_short_descriptions` calls, read at the
  numbers below `2 ^ k` instead of the words shorter than `k`.
* **The limit of a sound certifier** (`Sound`, `silent_where_room`, `room_of_ge`,
  `chaitin_limit`, `certifies_only_below`, `no_certifier_without_bound`): let a member `s` be
  sound, in that whatever it outputs on input `n` has no description within `n` bits under the
  universal member. Then `s` outputs nothing on any `n` with `size n + o s ≤ n`, so on no
  `n ≥ 2 * o s + 1`. The proof is Berry's: `pair s n` describes the output within
  `size n + o s` bits. This is the computable-certifier form of Chaitin's limit for description
  complexity. Under `word` the bound is `2 * s + 3` (`chaitin_limit_word`), linear in the index;
  under `word'` it is `4 * size s + 3` (`chaitin_limit_word'`), linear in the index's bit length.
  That is the classical order of growth, not the classical shape "own size plus a constant": the
  exact room is `size n + 2 * size s + 1 ≤ n`.
  *Reading, not a theorem:* a sound checker of "this has no short description" certifies only up
  to a bound fixed by its own size; it is blind to the complexity above its own.
* **Not vacuous** (`toy`, `toy_mono`, `toy_universal`, `toy_describes`): a small family built by
  fuel (index `0` decodes a `word` and runs the member it names, index `1` is the identity, index
  `e + 2` gives `e`), with a universal member and one computed description.
* **Walls.** Soundness cannot be dropped (`soundness_needed`: the identity is not sound and
  outputs on every input). The input must be charged by its size, not its value
  (`input_by_value_no_overhead`, `invariance_fails_when_input_charged_by_value`): the swapped
  pairing `word w e` charges the input `w` by `w` itself; it meets no overhead bound
  `size w + o e`, and a family universal under it has values described by index `1` within
  `size x` bits and by its universal member within no `size x + c`, for every `c`.

**The stock's open premise, met.** `ShortDescriptions` left the Berry and Chaitin limit out
because its content lies in a universality premise with logarithmic overhead. Here the premise is
`Universal run U word'` with `Overhead word' (2 * size e + 1)`, and the Mathlib side
(the module `KolmogorovCodes`, outside the core) discharges it for Mathlib's partial recursive codes,
the overhead counted in the bit length of a code's `Denumerable` number.

**Scope.** This module uses the relation `Described` and leaves least description length
undefined. Its toy family has member 0 universal under `word`. In
`Becoming.SchemeUniversal`, a member built from the indices of `SchemeFamily.scheme`
is universal under `word''` (`scheme_universal`), so a certifier `s` sound under that
member gives no output on any input `n ≥ h + size h + 1`, where
`h = size s + 2 * size (size s) + 1` (`SchemeUniversal.scheme_chaitin_limit`). Neither direction of equality between
the functions of that core family and Mathlib's partial recursive functions is proved.
The instance for the partial recursive functions themselves is on the Mathlib side. A fuelled decoder for `word'` is not built in this module;
`Becoming.DescriptionPairing` has total decoders for `word'` and for its own pairing
(`readWord'_word'`, `readWord''_word''`), brings the overhead to `size e + 2 * size (size e) + 1`
(`word''_overhead`), and shows that no pairing that is one to one on pairs (equal words only
from equal index and equal input) has overhead `size e + c` for a constant `c`
(`no_constant_index_allowance`). Prefix-free
complexity, Chaitin's halting probability and the incompleteness reading for a formal theory are
not stated.
-/

namespace Becoming
namespace DescriptionComplexity

/-! ## Size: the bit length of a number -/

/-- One step of the size: kept where the next number still fits, one more bit where it does not. -/
def sizeStep (w s : Nat) : Decidable (w < 2 ^ s) → Nat
  | isTrue _ => s
  | isFalse _ => s + 1

/-- **The size of a number**, its bit length: `size 0 = 0`, and `size w` is the least `k` with
`w < 2 ^ k` (`size_le_iff`). -/
def size : Nat → Nat
  | 0 => 0
  | w + 1 => sizeStep (w + 1) (size w) (Nat.decLt (w + 1) (2 ^ size w))

theorem sizeStep_cases (w s : Nat) : ∀ d : Decidable (w < 2 ^ s),
    (w < 2 ^ s ∧ sizeStep w s d = s) ∨ (2 ^ s ≤ w ∧ sizeStep w s d = s + 1)
  | isTrue lt => .inl ⟨lt, rfl⟩
  | isFalse ge => .inr ⟨Nat.ge_of_not_lt ge, rfl⟩

/-- Where the next number still fits, the size stays. -/
theorem size_succ_of_lt {w : Nat} (lt : w + 1 < 2 ^ size w) : size (w + 1) = size w :=
  match sizeStep_cases (w + 1) (size w) (Nat.decLt (w + 1) (2 ^ size w)) with
  | .inl ⟨_, same⟩ => same
  | .inr ⟨ge, _⟩ => absurd lt (Nat.not_lt_of_le ge)

/-- Where it does not, the size grows by one. -/
theorem size_succ_of_ge {w : Nat} (ge : 2 ^ size w ≤ w + 1) : size (w + 1) = size w + 1 :=
  match sizeStep_cases (w + 1) (size w) (Nat.decLt (w + 1) (2 ^ size w)) with
  | .inl ⟨lt, _⟩ => absurd lt (Nat.not_lt_of_le ge)
  | .inr ⟨_, same⟩ => same

/-- The next power of two is the power added to itself. -/
theorem pow_two_succ (s : Nat) : 2 ^ (s + 1) = 2 ^ s + 2 ^ s :=
  (Nat.mul_succ (2 ^ s) 1).trans (congrArg (· + 2 ^ s) (Nat.mul_one _))

/-- Below `b`, twice and one more is below `b + b`. -/
theorem double_lt {a b : Nat} (lt : a < b) : 2 * a + 1 < b + b :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1))
    (Nat.le_trans (Nat.le_of_eq (Naturals.two_mul (a + 1))) (Nat.add_le_add lt lt))

/-- A number is below two to its size, and two to its size is at most twice it and one. -/
theorem size_bounds : ∀ w, w < 2 ^ size w ∧ 2 ^ size w ≤ 2 * w + 1
  | 0 => ⟨Nat.succ_pos 0, Nat.le_refl 1⟩
  | w + 1 =>
    match size_bounds w, sizeStep_cases (w + 1) (size w) (Nat.decLt (w + 1) (2 ^ size w)) with
    | ⟨_, above⟩, .inl ⟨lt, same⟩ =>
      Eq.subst (motive := fun s => w + 1 < 2 ^ s ∧ 2 ^ s ≤ 2 * (w + 1) + 1) same.symm
        ⟨lt, Nat.le_trans above (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _)))⟩
    | ⟨below, _⟩, .inr ⟨ge, same⟩ =>
      Eq.subst (motive := fun s => w + 1 < 2 ^ s ∧ 2 ^ s ≤ 2 * (w + 1) + 1) same.symm
        ⟨Nat.lt_of_le_of_lt below
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Naturals.two_pow_pos _))
            (Nat.le_of_eq (pow_two_succ _).symm)),
         Nat.le_trans (Nat.le_of_eq (pow_two_succ _))
          (Nat.le_trans (Nat.add_le_add ge ge)
            (Nat.le_trans (Nat.le_of_eq (Naturals.two_mul (w + 1)).symm) (Nat.le_succ _)))⟩

/-- **The size is at most `k` exactly when the number is below `2 ^ k`.** -/
theorem size_le_iff {w k : Nat} : size w ≤ k ↔ w < 2 ^ k :=
  ⟨fun le => Nat.lt_of_lt_of_le (size_bounds w).1 (Nat.pow_le_pow_right (Nat.succ_pos 1) le),
   fun lt => match Nat.lt_or_ge k (size w) with
    | .inr ge => ge
    | .inl more => absurd
        (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) more) (size_bounds w).2)
          (Nat.lt_of_lt_of_le (double_lt lt) (Nat.le_of_eq (pow_two_succ k).symm)))
        (Nat.lt_irrefl _)⟩

/-- A larger number has no smaller size. -/
theorem size_mono {v w : Nat} (le : v ≤ w) : size v ≤ size w :=
  size_le_iff.mpr (Nat.lt_of_le_of_lt le (size_bounds w).1)

/-! ## Pairings and their overhead -/

/-- A pairing has **overhead** `o` when the word for index `e` and input `w` has size at most
`size w + o e`. -/
def Overhead (pair : Nat → Nat → Nat) (o : Nat → Nat) : Prop :=
  ∀ e w, size (pair e w) ≤ size w + o e

/-- The word naming index `e` and input `w`: the odd number `2 * w + 1` shifted by `e` places. -/
def word (e w : Nat) : Nat := (2 * w + 1) * 2 ^ e

/-- **The word's size is `size w + 1 + e`.** -/
theorem size_word (e w : Nat) : size (word e w) = size w + 1 + e :=
  have small : 2 * w + 1 < 2 ^ (size w + 1) :=
    Nat.lt_of_lt_of_le (double_lt (size_bounds w).1) (Nat.le_of_eq (pow_two_succ _).symm)
  Nat.le_antisymm
    (size_le_iff.mpr
      (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm (2 * w + 1) (2 ^ e)))
          (Nat.lt_of_lt_of_le (Naturals.mul_lt_mul_of_pos (Naturals.two_pow_pos e) small)
            (Nat.le_of_eq (Nat.mul_comm (2 ^ e) (2 ^ (size w + 1))))))
        (Nat.le_of_eq (Naturals.pow_add 2 (size w + 1) e).symm)))
    (match Nat.lt_or_ge (size (word e w)) (size w + 1 + e) with
     | .inr ge => ge
     | .inl lt => absurd
        (Nat.lt_of_lt_of_le
          (size_le_iff.mp (Nat.le_of_succ_le_succ
            (Nat.le_trans lt (Nat.le_of_eq (Nat.add_right_comm (size w) 1 e)))))
          (Nat.le_trans (Nat.le_of_eq (Naturals.pow_add 2 (size w) e))
            (Nat.mul_le_mul_right (2 ^ e) (size_bounds w).2)))
        (Nat.lt_irrefl (word e w)))

/-- **`word` has overhead `e + 1`**, linear in the index. -/
theorem word_overhead : Overhead word (fun e => e + 1) := fun e w =>
  Nat.le_of_eq ((size_word e w).trans
    ((Nat.add_assoc _ 1 e).trans (congrArg (size w + ·) (Nat.add_comm 1 e))))

/-- The index is below the word. -/
theorem lt_word (e w : Nat) : e < word e w :=
  Nat.lt_of_lt_of_le (Naturals.lt_two_pow e)
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le (2 * w)))))

/-- `L` ones in binary: `2 ^ L - 1` without subtraction (`ones_succ`). -/
def ones : Nat → Nat
  | 0 => 0
  | L + 1 => ones L + ones L + 1

theorem ones_succ : ∀ L, ones L + 1 = 2 ^ L
  | 0 => rfl
  | L + 1 =>
    (congrArg (· + 1) (Nat.add_right_comm (ones L) (ones L) 1)).trans
      ((congrArg (fun a => a + a) (ones_succ L)).trans (pow_two_succ L).symm)

/-- **The self-delimiting word** naming index `e` and input `w`: from the low end, `size e` ones,
a zero, the `size e` bits of `e`, then `w`. In closed form
`(w * 2 ^ size e + e) * 2 ^ (size e + 1) + (2 ^ size e - 1)`. -/
def word' (e w : Nat) : Nat := (w * 2 ^ size e + e) * 2 ^ (size e + 1) + ones (size e)

/-- **`word'` is `word` less one**: `word' e w + 1 = word (size e) (w * 2 ^ size e + e)`. -/
theorem word'_succ (e w : Nat) : word' e w + 1 = word (size e) (w * 2 ^ size e + e) :=
  have twice : (w * 2 ^ size e + e) * 2 ^ (size e + 1) =
      2 * (w * 2 ^ size e + e) * 2 ^ size e :=
    (mul_assoc_nat (w * 2 ^ size e + e) (2 ^ size e) 2).symm.trans
      ((Nat.mul_comm _ 2).trans (mul_assoc_nat 2 (w * 2 ^ size e + e) (2 ^ size e)).symm)
  (Nat.add_assoc _ (ones (size e)) 1).trans
    ((congrArg ((w * 2 ^ size e + e) * 2 ^ (size e + 1) + ·) (ones_succ (size e))).trans
      ((congrArg (· + 2 ^ size e) twice).trans
        ((congrArg (2 * (w * 2 ^ size e + e) * 2 ^ size e + ·) (Nat.one_mul _).symm).trans
          (add_mul_split (2 * (w * 2 ^ size e + e)) 1 (2 ^ size e)).symm)))

/-- **An index packed under an input costs at most both sizes**: with `e` in the low `size e`
bits and `w` above them, the size is at most `size w + size e`. Both self-delimiting pairings pack
their index so (`word'_overhead` here, `DescriptionPairing.word''_overhead`). -/
theorem size_pack_le (e w : Nat) : size (w * 2 ^ size e + e) ≤ size w + size e :=
  size_le_iff.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (size_bounds e).1 (w * 2 ^ size e))
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul w (2 ^ size e)).symm)
      (Nat.le_trans (Nat.mul_le_mul_right _ (size_bounds w).1)
        (Nat.le_of_eq (Naturals.pow_add 2 (size w) (size e)).symm))))

/-- **`word'` has overhead `2 * size e + 1`**, linear in the bit length of the index. Through
`size_pack_le`, `word'_succ`, `size_word` and `size_mono`. -/
theorem word'_overhead : Overhead word' (fun e => 2 * size e + 1) := fun e w =>
  Nat.le_trans (size_mono (Nat.le_succ (word' e w)))
    (Nat.le_trans (Nat.le_of_eq ((congrArg size (word'_succ e w)).trans
        (size_word (size e) (w * 2 ^ size e + e))))
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (size_pack_le e w) 1) (size e))
        (Nat.le_of_eq ((Nat.add_assoc (size w + size e) 1 (size e)).trans
          ((Nat.add_assoc (size w) (size e) (1 + size e)).trans
            (congrArg (size w + ·) ((Nat.add_assoc (size e) 1 (size e)).symm.trans
              ((Nat.add_right_comm (size e) 1 (size e)).trans
                (congrArg (· + 1) (Naturals.two_mul (size e)).symm)))))))))

/-! ## A numbered family of fuelled partial functions -/

/-- A numbered family: `run e w f` is what member `e` gives on input `w` within fuel `f`. -/
abbrev Family := Nat → Nat → Nat → Option Nat

/-- More fuel never changes an answer given. -/
def FuelMonotone (run : Family) : Prop :=
  ∀ e w f x, run e w f = some x → run e w (f + 1) = some x

/-- Member `e` computes `x` on input `w`: some fuel gives `x`. -/
def Computes (run : Family) (e w x : Nat) : Prop :=
  ∃ f, run e w f = some x

/-- **A universal member under a pairing**: on `pair e w` it computes exactly what `e` computes
on `w`. -/
def Universal (run : Family) (U : Nat) (pair : Nat → Nat → Nat) : Prop :=
  ∀ e w x, Computes run U (pair e w) x ↔ Computes run e w x

/-- **Described within `k` bits** by member `e`: some input of size at most `k` on which `e`
computes `x`. -/
def Described (run : Family) (e k x : Nat) : Prop :=
  ∃ w, size w ≤ k ∧ Computes run e w x

/-- No answer is no value. -/
theorem none_ne_some {x : Nat} : (none : Option Nat) ≠ some x := fun h => nomatch h

theorem more_fuel {run : Family} (mono : FuelMonotone run) {e w f x : Nat}
    (h : run e w f = some x) : ∀ d, run e w (f + d) = some x
  | 0 => h
  | d + 1 => mono e w (f + d) x (more_fuel mono h d)

/-- **One input, one value.** Where more fuel never changes an answer, a member computes at most
one value on each input. -/
theorem computes_unique {run : Family} (mono : FuelMonotone run) {e w x x' : Nat} :
    Computes run e w x → Computes run e w x' → x = x'
  | ⟨f, h⟩, ⟨f', h'⟩ => Option.some.inj ((more_fuel mono h f').symm.trans
      (Eq.subst (motive := fun n => run e w n = some x') (Nat.add_comm f' f) (more_fuel mono h' f)))

theorem Described.mono {run : Family} {e k k' x : Nat} (le : k ≤ k') :
    Described run e k x → Described run e k' x
  | ⟨w, small, c⟩ => ⟨w, Nat.le_trans small le, c⟩

/-- **Invariance.** Under a pairing with overhead `o`, what member `e` describes within `k` bits,
a universal member describes within `k + o e` bits: the word `pair e w` for the description `w`.
This is the form of the invariance theorem of description complexity stated here. -/
theorem invariance {run : Family} {U : Nat} {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (univ : Universal run U pair) (over : Overhead pair o) {e k x : Nat} :
    Described run e k x → Described run U (k + o e) x
  | ⟨w, small, c⟩ =>
    ⟨pair e w, Nat.le_trans (over e w) (Nat.add_le_add_right small (o e)), (univ e w x).mpr c⟩

/-! ## Few values have short descriptions -/

/-- **At most `2 ^ k` values are described within `k` bits** by any one member whose answers more
fuel never changes. By `length_le_of_matched` at the numbers below `2 ^ k` (the counting law of
`ShortDescriptions.few_short_descriptions`). -/
theorem few_described {run : Family} (mono : FuelMonotone run) (e k : Nat) {xs : List Nat}
    (distinct : Distinct xs) (all : ∀ x, x ∈ xs → Described run e k x) : xs.length ≤ 2 ^ k :=
  Nat.le_trans
    (length_le_of_matched (m := Undecided.upto (2 ^ k))
      (S := fun x w => size w ≤ k ∧ Computes run e w x) distinct
      (fun x mem => match all x mem with
        | ⟨w, small, c⟩ => ⟨w, Undecided.mem_upto (size_le_iff.mp small), small, c⟩)
      (fun _ _ _ _ _ said said' => computes_unique mono said.2 said'.2))
    (Nat.le_of_eq (Kernel.FiniteCounting.upto_length (2 ^ k)))

/-- **Not every value below `2 ^ k + 1` is described within `k` bits.** Which one is not is not
exhibited: `Described` is not decided. -/
theorem not_all_described {run : Family} (mono : FuelMonotone run) (e k : Nat) :
    ¬ ∀ x, x < 2 ^ k + 1 → Described run e k x :=
  fun all => Nat.lt_irrefl (2 ^ k)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 ^ k))
      (Nat.le_trans (Nat.le_of_eq (Kernel.FiniteCounting.upto_length (2 ^ k + 1)).symm)
        (few_described mono e k (PacedStock.upto_distinct (2 ^ k + 1))
          fun x mem => all x (PacedStock.upto_lt mem))))

/-! ## The limit of a sound certifier -/

/-- **A sound certifier** under the universal member `U`: whatever member `s` outputs on input
`n` has no description within `n` bits under `U`. -/
def Sound (run : Family) (U s : Nat) : Prop :=
  ∀ n x, Computes run s n x → ¬ Described run U n x

/-- **Silent where there is room** (Berry's argument). Under a pairing with overhead `o`, a sound
member `s` outputs nothing on an input `n` with `size n + o s ≤ n`: else `pair s n` would describe
its output within `n` bits. -/
theorem silent_where_room {run : Family} {U s : Nat} {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (univ : Universal run U pair) (over : Overhead pair o) (sound : Sound run U s) {n : Nat}
    (room : size n + o s ≤ n) (x : Nat) : ¬ Computes run s n x :=
  fun c => sound n x c ⟨pair s n, Nat.le_trans (over s n) room, (univ s n x).mpr c⟩

theorem room_at {s t : Nat} (gap : s + 1 < t) : size (t + (s + 1)) + (s + 1) ≤ t + (s + 1) :=
  match t, gap with
  | 0, gap => absurd gap (Nat.not_lt_zero _)
  | t + 1, gap =>
    Nat.add_le_add_right (size_le_iff.mpr
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left gap (t + 1))
        (Nat.le_trans (Nat.add_le_add (Naturals.lt_two_pow t) (Naturals.lt_two_pow t))
          (Nat.le_of_eq (pow_two_succ t).symm)))) (s + 1)

theorem room_of_ge_succ {s n : Nat} (big : 2 * s + 3 ≤ n) : size n + s + 1 ≤ n :=
  have sum : s + 1 + (s + 2) ≤ n :=
    Nat.le_trans (Nat.le_of_eq ((Nat.add_add_add_comm s 1 s 2).trans
      (congrArg (· + 3) (Naturals.two_mul s).symm))) big
  have whole : n - (s + 1) + (s + 1) = n :=
    Naturals.sub_add_cancel (Nat.le_trans (Nat.le_add_right (s + 1) (s + 2)) sum)
  Eq.subst (motive := fun m => size m + s + 1 ≤ m) whole
    (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ s 1))
      (room_at (Naturals.le_sub_of_add_le sum)))

/-- **From `2 * m + 1` on there is room for `m`**: `size n + m ≤ n`. -/
theorem room_of_ge {m n : Nat} (big : 2 * m + 1 ≤ n) : size n + m ≤ n :=
  match m, big with
  | 0, _ => size_le_iff.mpr (Naturals.lt_two_pow n)
  | m + 1, big => Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ m 1).symm) (room_of_ge_succ big)

/-- **The limit of a sound certifier.** Under a universal member for a pairing with overhead `o`,
a sound member `s` outputs nothing on any input `n ≥ 2 * o s + 1`. The computable-certifier form
of Chaitin's limit for description complexity; how strong it is depends on `o`
(`chaitin_limit_word`: linear in the index; `chaitin_limit_word'`: linear in its bit length). -/
theorem chaitin_limit {run : Family} {U s : Nat} {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (univ : Universal run U pair) (over : Overhead pair o) (sound : Sound run U s) {n : Nat}
    (big : 2 * o s + 1 ≤ n) (x : Nat) : ¬ Computes run s n x :=
  silent_where_room univ over sound (room_of_ge big) x

/-- **Under `word`, silent from `2 * s + 3`**: a bound linear in the certifier's index. -/
theorem chaitin_limit_word {run : Family} {U s : Nat} (univ : Universal run U word)
    (sound : Sound run U s) {n : Nat} (big : 2 * s + 3 ≤ n) (x : Nat) : ¬ Computes run s n x :=
  chaitin_limit univ word_overhead sound big x

/-- **Under `word'`, silent from `4 * size s + 3`**: a bound linear in the bit length of the
certifier's index. This is the classical order of growth; the classical shape, own size plus a
constant, is not reached (the exact room is `size n + 2 * size s + 1 ≤ n`). -/
theorem chaitin_limit_word' {run : Family} {U s : Nat} (univ : Universal run U word')
    (sound : Sound run U s) {n : Nat} (big : 4 * size s + 3 ≤ n) (x : Nat) :
    ¬ Computes run s n x :=
  chaitin_limit univ word'_overhead sound
    (Nat.le_trans (Nat.le_of_eq (congrArg (· + 3) (mul_assoc_nat 2 2 (size s)).symm :
      2 * (2 * size s + 1) + 1 = 4 * size s + 3)) big) x

/-- What a sound member outputs, it outputs only on inputs below `2 * o s + 1`. -/
theorem certifies_only_below {run : Family} {U s : Nat} {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (univ : Universal run U pair) (over : Overhead pair o) (sound : Sound run U s) {n x : Nat}
    (c : Computes run s n x) : n < 2 * o s + 1 :=
  match Nat.lt_or_ge n (2 * o s + 1) with
  | .inl lt => lt
  | .inr ge => absurd c (chaitin_limit univ over sound ge x)

/-- **No member of the family certifies without bound.** Under a universal member for a pairing
with some overhead, no sound member outputs on inputs beyond every bound. -/
theorem no_certifier_without_bound {run : Family} {U : Nat} {pair : Nat → Nat → Nat}
    {o : Nat → Nat} (univ : Universal run U pair) (over : Overhead pair o) (s : Nat)
    (sound : Sound run U s) : ¬ ∀ c, ∃ n x, c ≤ n ∧ Computes run s n x :=
  fun unbounded => match unbounded (2 * o s + 1) with
    | ⟨_, x, ge, c⟩ => chaitin_limit univ over sound ge x c

/-! ## Not vacuous: a small family with a universal member -/

/-- One halving step on (quotient, remainder bit). -/
def halfStep : Nat × Bool → Nat × Bool
  | (q, false) => (q, true)
  | (q, true) => (q + 1, false)

/-- Halving by counting: the quotient by two and whether one is left. -/
def half : Nat → Nat × Bool
  | 0 => (0, false)
  | n + 1 => halfStep (half n)

theorem half_double : ∀ m, half (2 * m) = (m, false)
  | 0 => rfl
  | m + 1 => by
    show half (2 * m + 1 + 1) = (m + 1, false)
    exact congrArg (fun p => halfStep (halfStep p)) (half_double m)

theorem half_odd (m : Nat) : half (2 * m + 1) = (m, true) :=
  congrArg halfStep (half_double m)

/-- One decoding step: an odd number ends the count; an even one counts one more place. -/
def splitStep (rest : Nat → Nat × Nat) : Nat × Bool → Nat × Nat
  | (q, true) => (0, q)
  | (q, false) => ((rest q).1 + 1, (rest q).2)

/-- Decoding a `word` into (index, input) with fuel `f`. -/
def split : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | f + 1, v => splitStep (split f) (half v)

/-- With more fuel than the index, decoding a word gives its index and input. -/
theorem split_word : ∀ (e w f : Nat), e < f → split f (word e w) = (e, w)
  | _, _, 0, lt => absurd lt (Nat.not_lt_zero _)
  | 0, w, f + 1, _ =>
    (congrArg (fun v => splitStep (split f) (half v)) (Nat.mul_one (2 * w + 1))).trans
      (congrArg (splitStep (split f)) (half_odd w))
  | e + 1, w, f + 1, lt =>
    have twice : word (e + 1) w = 2 * word e w :=
      (mul_assoc_nat (2 * w + 1) (2 ^ e) 2).symm.trans (Nat.mul_comm _ 2)
    (congrArg (fun v => splitStep (split f) (half v)) twice).trans
      ((congrArg (splitStep (split f)) (half_double (word e w))).trans
        (congrArg (fun p : Nat × Nat => (p.1 + 1, p.2))
          (split_word e w f (Nat.lt_of_succ_lt_succ lt))))

/-- The toy members: `0` decodes a word and runs the member it names, `1` is the identity,
`e + 2` gives `e`. -/
def toyStep (rest : Nat → Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, v => rest (split v v).1 (split v v).2
  | 1, w => some w
  | e + 2, _ => some e

/-- The toy family by fuel. -/
def toyRun : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, e, w => toyStep (toyRun f) e w

/-- **The toy family** (index, input, fuel). -/
def toy : Family := fun e w f => toyRun f e w

theorem toyRun_mono : ∀ f e w x, toyRun f e w = some x → toyRun (f + 1) e w = some x
  | 0, _, _, x, h => absurd (h : (none : Option Nat) = some x) none_ne_some
  | f + 1, 0, v, x, h => toyRun_mono f (split v v).1 (split v v).2 x h
  | _ + 1, 1, _, _, h => h
  | _ + 1, _ + 2, _, _, h => h

theorem toy_mono : FuelMonotone toy :=
  fun e w f x => toyRun_mono f e w x

/-- **The toy family has a universal member** under `word`, index `0`. -/
theorem toy_universal : Universal toy 0 word := fun e w x =>
  have dec : split (word e w) (word e w) = (e, w) := split_word e w _ (lt_word e w)
  ⟨fun ⟨fuel, h⟩ => match fuel, h with
    | 0, h => absurd (h : (none : Option Nat) = some x) none_ne_some
    | f + 1, h => ⟨f, Eq.subst (motive := fun p : Nat × Nat => toyRun f p.1 p.2 = some x) dec h⟩,
   fun ⟨f, h⟩ => ⟨f + 1,
     Eq.subst (motive := fun p : Nat × Nat => toyRun f p.1 p.2 = some x) dec.symm h⟩⟩

/-- **One computed description, carried by invariance.** The identity describes `5` within `3`
bits (input `5`, by computation), and so the universal member describes it within `3 + 2 = 5`
bits, by `invariance` with `word_overhead`. -/
theorem toy_describes : Described toy 1 3 5 ∧ Described toy 0 5 5 :=
  have first : Described toy 1 3 5 := ⟨5, Nat.le_refl 3, 1, rfl⟩
  ⟨first, invariance toy_universal word_overhead first⟩

/-! ## Walls -/

/-- **Soundness cannot be dropped.** In the toy family the identity (index `1`) outputs on every
input, so on inputs beyond every bound, and it is not sound: it outputs `5` on `5`, which the
universal member describes within `5` bits. -/
theorem soundness_needed : ¬ Sound toy 0 1 ∧ ∀ n, Computes toy 1 n n :=
  ⟨fun sound => sound 5 5 ⟨1, rfl⟩ toy_describes.2, fun _ => ⟨1, rfl⟩⟩

/-- **Charging the input by its value meets no overhead bound.** The swapped pairing `word w e`
(index `e`, input `w`) has size `size e + 1 + w` (`size_word`): it charges the input by its value.
No `o` gives `size (word w e) ≤ size w + o e`. -/
theorem input_by_value_no_overhead : ¬ ∃ o, Overhead (fun e w => word w e) o :=
  fun ⟨o, over⟩ =>
    have room : size (2 * o 0 + 1) + o 0 ≤ 2 * o 0 + 1 := room_of_ge (Nat.le_refl _)
    Nat.lt_irrefl (2 * o 0 + 1)
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * o 0 + 1))
          (Nat.le_of_eq (Nat.add_comm _ 1)))
        (Nat.le_trans (Nat.le_of_eq (size_word (2 * o 0 + 1) 0).symm)
          (Nat.le_trans (over 0 (2 * o 0 + 1)) room)))

/-- Run the member named by a checked word with index and input swapped. -/
def runSwapped (rest : Nat → Nat → Option Nat) (v : Nat) (p : Nat × Nat) :
    Decidable (word p.1 p.2 = v) → Option Nat
  | isTrue _ => rest p.2 p.1
  | isFalse _ => none

theorem runSwapped_some {rest : Nat → Nat → Option Nat} {v : Nat} {p : Nat × Nat} {x : Nat} :
    ∀ d, runSwapped rest v p d = some x → word p.1 p.2 = v ∧ rest p.2 p.1 = some x
  | isTrue same, h => ⟨same, h⟩
  | isFalse _, h => absurd (h : (none : Option Nat) = some x) none_ne_some

theorem runSwapped_of {rest : Nat → Nat → Option Nat} {v : Nat} {p : Nat × Nat}
    (same : word p.1 p.2 = v) : ∀ d, runSwapped rest v p d = rest p.2 p.1
  | isTrue _ => rfl
  | isFalse no => absurd same no

theorem runSwapped_mono {rest rest' : Nat → Nat → Option Nat} {v : Nat} {p : Nat × Nat} {x : Nat}
    (step : ∀ e w, rest e w = some x → rest' e w = some x) :
    ∀ d, runSwapped rest v p d = some x → runSwapped rest' v p d = some x
  | isTrue _, h => step p.2 p.1 h
  | isFalse _, h => h

/-- The wall's members: `0` decodes a word under the swapped pairing (`word w e` names index `e`
and input `w`), checks it, and runs the member it names; `1` is the identity; `e + 2` gives
nothing. -/
def wallStep (rest : Nat → Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, v => runSwapped rest v (split v v) (Nat.decEq _ _)
  | 1, w => some w
  | _ + 2, _ => none

def wallRun : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, e, w => wallStep (wallRun f) e w

/-- **The wall family** (index, input, fuel). -/
def wall : Family := fun e w f => wallRun f e w

theorem wallRun_mono : ∀ f e w x, wallRun f e w = some x → wallRun (f + 1) e w = some x
  | 0, _, _, x, h => absurd (h : (none : Option Nat) = some x) none_ne_some
  | f + 1, 0, v, x, h =>
    runSwapped_mono (rest := wallRun f) (rest' := wallRun (f + 1)) (v := v) (p := split v v)
      (fun e w => wallRun_mono f e w x) (Nat.decEq _ _) h
  | _ + 1, 1, _, _, h => h
  | _ + 1, _ + 2, _, x, h => absurd (h : (none : Option Nat) = some x) none_ne_some

/-- Under the wall family, what is output was the input of the identity, or what the universal
member outputs on `w` satisfies `3 * 2 ^ x ≤ w`. -/
theorem wall_lower : ∀ f e w x, wallRun f e w = some x → (e = 1 ∧ w = x) ∨ (e = 0 ∧ 3 * 2 ^ x ≤ w)
  | 0, _, _, x, h => absurd (h : (none : Option Nat) = some x) none_ne_some
  | f + 1, 0, v, x, h =>
    match runSwapped_some (rest := wallRun f) (v := v) (p := split v v) (Nat.decEq _ _) h with
    | ⟨same, inner⟩ => match wall_lower f _ _ x inner with
      | .inl ⟨one, input⟩ =>
        have named : word (split v v).1 (split v v).2 = word x 1 := by rw [one, input]
        .inr ⟨rfl, Nat.le_of_eq (named.symm.trans same)⟩
      | .inr ⟨zero, le⟩ =>
        have named : word (split v v).1 (split v v).2 = word (split v v).1 0 := by rw [zero]
        .inr ⟨rfl, Nat.le_trans le (Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_word _ 0)
          (Nat.le_of_eq (named.symm.trans same))))⟩
  | _ + 1, 1, w, x, h => .inl ⟨rfl, Option.some.inj (h : some w = some x)⟩
  | _ + 1, _ + 2, _, x, h => absurd (h : (none : Option Nat) = some x) none_ne_some

/-- The wall family's member `0` is universal under the swapped pairing `word w e`. -/
theorem wall_universal : Universal wall 0 (fun e w => word w e) := fun e w x =>
  have dec : split (word w e) (word w e) = (w, e) := split_word w e _ (lt_word w e)
  have agrees : word (split (word w e) (word w e)).1 (split (word w e) (word w e)).2 = word w e :=
    Eq.subst (motive := fun p : Nat × Nat => word p.1 p.2 = word w e) dec.symm rfl
  ⟨fun ⟨fuel, h⟩ => match fuel, h with
    | 0, h => absurd (h : (none : Option Nat) = some x) none_ne_some
    | f + 1, h =>
      match runSwapped_some (rest := wallRun f) (v := word w e)
          (p := split (word w e) (word w e)) (Nat.decEq _ _) h with
      | ⟨_, inner⟩ =>
        ⟨f, Eq.subst (motive := fun p : Nat × Nat => wallRun f p.2 p.1 = some x) dec inner⟩,
   fun ⟨f, h⟩ => ⟨f + 1,
     (runSwapped_of (rest := wallRun f) (v := word w e) (p := split (word w e) (word w e))
        agrees (Nat.decEq _ _)).trans
       (Eq.subst (motive := fun p : Nat × Nat => wallRun f p.2 p.1 = some x) dec.symm h)⟩⟩

/-- **Invariance fails when the input is charged by its value.** The wall family is monotone in
fuel and universal under the swapped pairing `word w e`, which meets no overhead bound
(`input_by_value_no_overhead`). For every `c`, some value is described by the identity within
`size x` bits and by the universal member within no `size x + c` bits. -/
theorem invariance_fails_when_input_charged_by_value :
    FuelMonotone wall ∧ Universal wall 0 (fun e w => word w e) ∧
      ¬ (∃ o, Overhead (fun e w => word w e) o) ∧
      ∀ c, ∃ x, Described wall 1 (size x) x ∧ ¬ Described wall 0 (size x + c) x :=
  ⟨fun e w f x => wallRun_mono f e w x, wall_universal, input_by_value_no_overhead, fun c =>
    ⟨2 * c + 1, ⟨2 * c + 1, Nat.le_refl _, 1, rfl⟩, fun ⟨v, small, f, h⟩ =>
      match wall_lower f 0 v (2 * c + 1) h with
      | .inl ⟨one, _⟩ => Naturals.succ_ne_zero 0 one.symm
      | .inr ⟨_, le⟩ => Nat.lt_irrefl v
          (Nat.lt_of_lt_of_le (size_le_iff.mp small)
            (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1)
                (room_of_ge (Nat.le_refl (2 * c + 1))))
              (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
                  (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le 2)))) le)))⟩⟩

end DescriptionComplexity
end Becoming
