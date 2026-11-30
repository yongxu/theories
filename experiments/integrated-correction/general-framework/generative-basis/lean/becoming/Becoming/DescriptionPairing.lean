import Becoming.DescriptionComplexity
import Becoming.ReadingSchedule

/-!
# Pairing by a self-delimited bit length

The pairing `word''` writes the index length self-delimited, then the index and input.
Its overhead is at most `H(e) = size e + 2 * size (size e) + 1` bits. Total core
decoders recover both arguments of every encoding under `word'` and `word''`.

If a family has a universal member for `word''` and a certifier is sound for that
member, the certifier outputs nothing when `size n + H(s) ≤ n`. This holds from
`H(s) + size (H(s)) + 1` onward, charging the index length once plus logarithmic
terms. The coarser threshold `2 * H(s) + 1` charges the index length twice.

For an injective pairing with overhead `o`, the sum of `2 ^ (N - o e)` over any
list of distinct indices whose overheads fit in `N` is at most `2 ^ N`.
Consequently every constant allowance above `size e` fails for such a pairing.
For a prefix-free list of binary words of lengths at most `L`, the dyadic
weights at depth `L` also total at most `2 ^ L`. One reading schedule then
reads each listed word within every window of two to the power of its length.
-/

namespace Becoming.DescriptionPairing

open DescriptionComplexity

/-- Encode the length of the index with the preceding pairing. -/
def word'' (e w : Nat) : Nat := word' (size e) (w * 2 ^ size e + e)

/-- The paired word costs at most the input's size, the index's size, and
twice the size of that length plus one. -/
theorem word''_overhead : Overhead word'' (fun e => size e + 2 * size (size e) + 1) := by
  intro e w
  have inner : size (w * 2 ^ size e + e) ≤ size w + size e :=
    size_le_iff.mpr (calc
      w * 2 ^ size e + e < w * 2 ^ size e + 2 ^ size e :=
        Nat.add_lt_add_left (size_bounds e).1 _
      _ = (w + 1) * 2 ^ size e := (Nat.succ_mul _ _).symm
      _ ≤ 2 ^ size w * 2 ^ size e := Nat.mul_le_mul_right _ (size_bounds w).1
      _ = 2 ^ (size w + size e) := (Naturals.pow_add 2 (size w) (size e)).symm)
  calc
    size (word'' e w) ≤ size (w * 2 ^ size e + e) + (2 * size (size e) + 1) :=
      word'_overhead _ _
    _ ≤ (size w + size e) + (2 * size (size e) + 1) := Nat.add_le_add_right inner _
    _ = size w + (size e + 2 * size (size e) + 1) := by rw [Nat.add_assoc, Nat.add_assoc (size e)]

/-- Read the low block of a given width and the remaining high bits. -/
def readBlock (width v : Nat) : Nat × Nat :=
  let base := 2 ^ width
  let high := v / base
  (v - (high * base), high)

/-- A low block below its base and any high part are recovered at the given width. -/
theorem readBlock_pack {width e : Nat} (fits : e < 2 ^ width) (w : Nat) :
    readBlock width (w * 2 ^ width + e) = (e, w) := by
  change ((w * 2 ^ width + e) - ((w * 2 ^ width + e) / 2 ^ width) * 2 ^ width,
    (w * 2 ^ width + e) / 2 ^ width) = (e, w)
  rw [CoreHelpers.div_mul_add_rem (Naturals.two_pow_pos width) fits w,
    Naturals.add_sub_cancel_left]

/-- Decode the length and payload carried by the preceding pairing. -/
def readWord' (v : Nat) : Nat × Nat :=
  let p := split (v + 1) (v + 1)
  readBlock p.1 p.2

/-- The decoder recovers both arguments from every encoded word of the preceding pairing. -/
theorem readWord'_word' (e w : Nat) : readWord' (word' e w) = (e, w) := by
  unfold readWord'
  rw [word'_succ, split_word _ _ _ (lt_word _ _)]
  exact readBlock_pack (size_bounds e).1 w

/-- Decode the length with the preceding pairing, then read the index at that width. -/
def readWord'' (v : Nat) : Nat × Nat :=
  let p := readWord' v
  readBlock p.1 p.2

/-- Decoding a paired word recovers its index and input. -/
theorem readWord''_word'' (e w : Nat) : readWord'' (word'' e w) = (e, w) := by
  unfold readWord'' word''
  rw [readWord'_word']
  exact readBlock_pack (size_bounds e).1 w

/-- Equal paired words have equal indices and equal inputs. -/
theorem word''_inj {e w e' w' : Nat} (h : word'' e w = word'' e' w') :
    e = e' ∧ w = w' := by
  have same := (readWord''_word'' e w).symm.trans ((congrArg readWord'' h).trans
    (readWord''_word'' e' w'))
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Under a universal member for this pairing, a sound certifier is silent when
the threshold covers the index length once, twice the bit length of that length,
one delimiter bit and the threshold's own bit length. For injective pairings on
all natural inputs, `no_constant_index_allowance` proves that a constant above
the index length cannot cover pairing overhead uniformly. -/
theorem silent_where_room_word'' {run : Family} {U s n : Nat} (univ : Universal run U word'')
    (sound : Sound run U s) (room : size n + size s + 2 * size (size s) + 1 ≤ n) (x : Nat) :
    ¬ Computes run s n x := by
  refine silent_where_room univ word''_overhead sound ?_ x
  rw [Nat.add_assoc (size n) (size s), Nat.add_assoc (size n)] at room
  exact room

/-- The threshold consisting of a budget, its bit length and one extra bit
fits below the next power of two after the budget's bit length. -/
theorem threshold_lt_pow (m : Nat) : m + size m + 1 < 2 ^ (size m + 1) := by
  rw [Nat.add_assoc, pow_two_succ]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (size_bounds m).1 _)
    (Nat.add_le_add_left (Naturals.lt_two_pow (size m)) _)

/-- Increasing the threshold by `d` increases its bit length by at most `d`.
This expresses monotonicity of the room left after charging the bit length. -/
theorem size_add_le (n : Nat) : ∀ d, size (n + d) ≤ size n + d
  | 0 => Nat.le_refl _
  | d + 1 => by
    have step : size (n + d + 1) ≤ size (n + d) + 1 := by
      cases Nat.lt_or_ge (n + d + 1) (2 ^ size (n + d)) with
      | inl lt => rw [size_succ_of_lt lt]; exact Nat.le_succ _
      | inr ge => exact Nat.le_of_eq (size_succ_of_ge ge)
    exact Nat.le_trans step (Nat.succ_le_succ (size_add_le n d))

/-- A budget fits alongside the threshold's bit length from the budget plus
its own bit length plus one onward. -/
theorem room_of_ge_size {m n : Nat} (big : m + size m + 1 ≤ n) : size n + m ≤ n := by
  let t := m + size m + 1
  have base : size t + m ≤ t := calc
    size t + m ≤ (size m + 1) + m := Nat.add_le_add_right (size_le_iff.mpr (threshold_lt_pow m)) _
    _ = t := (Nat.add_comm _ m).trans (Nat.add_assoc m _ _).symm
  obtain ⟨d, rfl⟩ := le_dest (show t ≤ n from big)
  calc
    size (t + d) + m ≤ size t + d + m := Nat.add_le_add_right (size_add_le t d) _
    _ = size t + m + d := Nat.add_right_comm _ _ _
    _ ≤ t + d := Nat.add_le_add_right base _

/-- Under a universal member for this pairing, a sound certifier is silent from
its index overhead plus the bit length of that overhead plus one onward.
The threshold charges the index's bit length once plus logarithmic terms. -/
theorem chaitin_limit_word'' {run : Family} {U s n : Nat} (univ : Universal run U word'')
    (sound : Sound run U s)
    (big : let h := size s + 2 * size (size s) + 1; h + size h + 1 ≤ n) (x : Nat) :
    ¬ Computes run s n x :=
  silent_where_room univ word''_overhead sound (room_of_ge_size big) x

/-- Under a universal member for this pairing, a sound certifier is also silent
from twice its index overhead plus one. This coarser threshold charges the
index's bit length twice, in addition to the logarithmic terms. -/
theorem chaitin_limit_word''_double {run : Family} {U s n : Nat} (univ : Universal run U word'')
    (sound : Sound run U s) (big : 2 * (size s + 2 * size (size s) + 1) + 1 ≤ n) (x : Nat) :
    ¬ Computes run s n x :=
  chaitin_limit univ word''_overhead sound big x

/-! ## Kraft's bound for a finite list of binary words -/

/-- Extend each word by every suffix of the remaining length. -/
def completions (L : Nat) : List (List Bool) → List (List Bool)
  | [] => []
  | p :: ps => ((Typicality.courses (L - p.length)).map (p ++ ·)) ++ completions L ps

/-- Counting the generated extensions with multiplicity gives the sum of the dyadic weights. -/
theorem completions_length (L : Nat) : ∀ ps,
    (completions L ps).length = total ps (fun p => 2 ^ (L - p.length))
  | [] => rfl
  | p :: ps => by
    change (_ ++ completions L ps).length = 2 ^ (L - p.length) + _
    rw [ListTests.length_append, length_map, Typicality.courses_length, completions_length L ps]

/-- Each generated extension consists of a listed prefix and a suffix of the remaining length. -/
theorem completion_parts {L : Nat} : ∀ {ps v}, v ∈ completions L ps →
    ∃ p ∈ ps, ∃ t : List Bool, p ++ t = v ∧ t.length = L - p.length
  | [], _, mem => nomatch mem
  | p :: _, _, mem => by
    cases mem_append_cases mem with
    | inl head =>
      obtain ⟨t, listed, same⟩ := preimage_of_mem_map head
      exact ⟨p, .head _, t, same, Typicality.mem_courses_iff.mp listed⟩
    | inr tail =>
      obtain ⟨q, listed, t, same, len⟩ := completion_parts tail
      exact ⟨q, .tail p listed, t, same, len⟩

/-- No word at one position is a prefix of the word at another position, so in
particular no word repeats. -/
def PrefixFree (ps : List (List Bool)) : Prop :=
  DistinctUnder (fun p q => p.IsPrefix q ∨ q.IsPrefix p) ps

/-- A prefix-free list generates each extension at most once. -/
theorem completions_distinct (L : Nat) : ∀ {ps}, PrefixFree ps → Distinct (completions L ps)
  | [], _ => trivial
  | p :: ps, ⟨apart, free⟩ => by
    refine distinct_append (l := (Typicality.courses (L - p.length)).map (p ++ ·))
      (m := completions L ps) ?_ (completions_distinct L free) ?_
    · exact distinct_map_on (fun _ _ _ _ eq => List.append_cancel_left eq)
        (TypicalRuns.distinct_courses _)
    · intro v head tail
      obtain ⟨t, _, ht⟩ := preimage_of_mem_map head
      obtain ⟨q, listed, u, hu, _⟩ := completion_parts tail
      exact apart q listed (List.prefix_or_prefix_of_prefix
        (show p.IsPrefix v from ⟨t, ht⟩) (show q.IsPrefix v from ⟨u, hu⟩))

/-- For a prefix-free list of binary words of length at most L, the sum of the
numbers of length-L extensions is at most the number of length-L binary words. -/
theorem kraft_of_prefix_free {ps : List (List Bool)} {L : Nat} (free : PrefixFree ps)
    (fits : ∀ p, p ∈ ps → p.length ≤ L) : total ps (fun p => 2 ^ (L - p.length)) ≤ 2 ^ L := by
  rw [← completions_length, ← Typicality.courses_length]
  apply length_le_of_matched (S := fun v w => v = w) (completions_distinct L free)
  · intro v mem
    obtain ⟨p, listed, t, rfl, len⟩ := completion_parts mem
    refine ⟨p ++ t, Typicality.mem_courses_iff.mpr ?_, rfl⟩
    rw [ListTests.length_append, len, Naturals.add_sub_of_le (fits p listed)]
  · exact fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm

/-- For a prefix-free list of words of lengths at most L, the code built from
their lengths reads every listed word within every window of its dyadic period. -/
theorem prefix_free_reads {ps : List (List Bool)} {L : Nat} (free : PrefixFree ps)
    (fits : ∀ p, p ∈ ps → p.length ≤ L) (p : List Bool) (listed : p ∈ ps) :
    ReadingSchedule.Within (ReadingSchedule.ofItems (ps.map fun q => (q, q.length)) L).reader
      (some p) (2 ^ p.length) := by
  let tag := fun q : List Bool => (q, q.length)
  apply ReadingSchedule.kraft_reads (items := ps.map tag) (D := L) _ _ p p.length
    (ListTests.mem_map_of listed)
  · intro i mem
    obtain ⟨q, inside, rfl⟩ := preimage_of_mem_map mem
    exact fits q inside
  · exact Nat.le_trans (Nat.le_of_eq (total_map tag _ ps)) (kraft_of_prefix_free free fits)

/-- At depth zero the two one-bit words are prefix-free, but natural
subtraction gives each weight one. Their total exceeds the sole depth-zero slot. -/
theorem kraft_depth_needed :
    ∃ ps : List (List Bool), PrefixFree ps ∧
      (∀ p, p ∈ ps → 0 < p.length) ∧ 2 ^ 0 < total ps (fun p => 2 ^ (0 - p.length)) := by
  refine ⟨[[false], [true]], ?_, ?_, Nat.lt_succ_self 1⟩
  · refine ⟨?_, ⟨(fun _ h => nomatch h), trivial⟩⟩
    intro q listed comp
    cases listed with
    | head =>
      cases comp with
      | inl h => obtain ⟨_, eq⟩ := h; cases eq
      | inr h => obtain ⟨_, eq⟩ := h; cases eq
    | tail _ mem => nomatch mem
  · intro p mem
    cases mem with
    | head => exact Nat.succ_pos 0
    | tail _ mem =>
      cases mem with
      | head => exact Nat.succ_pos 0
      | tail _ empty => nomatch empty

/-! ## Kraft's bound for the overhead of any injective pairing -/

/-- Each of a list of distinct indices with overhead at most N can encode
every input of size at most N minus its overhead within N bits. If the pairing
is injective, the total number of these inputs across all listed indices
is at most the number of N-bit slots. -/
theorem kraft_of_injective_overhead {pair : Nat → Nat → Nat} {o : Nat → Nat}
    (inj : ∀ {e w e' w'}, pair e w = pair e' w' → e = e' ∧ w = w')
    (over : Overhead pair o) {es : List Nat} (distinct : Distinct es) {N : Nat}
    (fits : ∀ e, e ∈ es → o e ≤ N) : total es (fun e => 2 ^ (N - o e)) ≤ 2 ^ N := by
  let count := fun e => 2 ^ (N - o e)
  let row := fun e => (Undecided.upto (count e)).map (pair e)
  have rows : ∀ (ks : List Nat), Distinct ks →
      Distinct (ks.flatMap row) ∧ (ks.flatMap row).length = total ks count := by
    intro ks
    induction ks with
    | nil => exact fun _ => ⟨trivial, rfl⟩
    | cons e rest ih =>
      intro ⟨fresh, tail⟩
      obtain ⟨unique, len⟩ := ih tail
      change Distinct (row e ++ rest.flatMap row) ∧
        (row e ++ rest.flatMap row).length = count e + total rest count
      constructor
      · refine distinct_append (distinct_map_on (fun _ _ _ _ h => (inj h).2)
          (PacedStock.upto_distinct (count e))) unique ?_
        intro v first later
        obtain ⟨w, _, hw⟩ := preimage_of_mem_map first
        obtain ⟨j, mem, inRow⟩ := ListTests.mem_flatMap_iff.mp later
        obtain ⟨u, _, hu⟩ := preimage_of_mem_map inRow
        exact fresh ((inj (hu.trans hw.symm)).1 ▸ mem)
      · rw [ListTests.length_append, len]
        exact congrArg (· + total rest count)
          ((length_map (pair e) _).trans (Kernel.FiniteCounting.upto_length (count e)))
  obtain ⟨unique, len⟩ := rows es distinct
  rw [← len, ← Kernel.FiniteCounting.upto_length (2 ^ N)]
  apply length_le_of_matched (S := fun v y => v = y) unique
  · intro v mem
    obtain ⟨e, listed, inRow⟩ := ListTests.mem_flatMap_iff.mp mem
    obtain ⟨w, small, rfl⟩ := preimage_of_mem_map inRow
    refine ⟨pair e w, Undecided.mem_upto (size_le_iff.mp ?_), rfl⟩
    calc
      size (pair e w) ≤ size w + o e := over e w
      _ ≤ (N - o e) + o e := Nat.add_le_add_right (size_le_iff.mpr (PacedStock.upto_lt small)) _
      _ = N := Naturals.sub_add_cancel (fits e listed)
  · exact fun _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm

/-- At depth D + 1, index zero contributes the full capacity, and each of the
first k positive bit lengths contributes another half-capacity when k ≤ D + 1. -/
theorem index_size_weight (D : Nat) : ∀ k, k ≤ D + 1 →
    total (steps 0 (2 ^ k)) (fun e => 2 ^ ((D + 1) - size e)) =
      2 ^ (D + 1) + k * 2 ^ D
  | 0, _ => by
    change 2 ^ (D + 1) + 0 = 2 ^ (D + 1) + 0 * 2 ^ D
    rw [Nat.zero_mul]
  | k + 1, le => by
    have kD := Nat.le_of_succ_le_succ le
    have block : total (steps (2 ^ k) (2 ^ k)) (fun e => 2 ^ ((D + 1) - size e)) = 2 ^ D := by
      calc
        _ = total (steps (2 ^ k) (2 ^ k)) (fun _ => 2 ^ (D - k)) := by
          apply Regulation.total_steps_congr
          intro e low high
          have upper : size e ≤ k + 1 :=
            size_le_iff.mpr (Nat.lt_of_lt_of_le high (Nat.le_of_eq (pow_two_succ k).symm))
          have lower : k < size e := Nat.lt_of_not_ge fun small =>
            Nat.not_lt_of_ge low (size_le_iff.mp small)
          rw [Nat.le_antisymm upper lower, Naturals.succ_sub_succ]
        _ = 2 ^ k * 2 ^ (D - k) := Regulation.total_steps_const _ _ _
        _ = 2 ^ D := (Naturals.pow_add 2 k (D - k)).symm.trans
          (congrArg (2 ^ ·) (Naturals.add_sub_of_le kD))
    rw [pow_two_succ k, total_steps_add, Nat.zero_add, block,
      index_size_weight D k (Nat.le_of_succ_le le), Nat.succ_mul, Nat.add_assoc]

/-- For every constant c, an injective pairing of arbitrary natural indices
and inputs cannot have overhead bounded by the index's bit length plus c. -/
theorem no_constant_index_allowance {pair : Nat → Nat → Nat}
    (inj : ∀ {e w e' w'}, pair e w = pair e' w' → e = e' ∧ w = w') (c : Nat) :
    ¬ Overhead pair (fun e => size e + c) := by
  intro over
  let D := 2 ^ (1 + c)
  let es := steps 0 (2 ^ (D + 1))
  have fits : ∀ e, e ∈ es → size e + c ≤ D + 1 + c := by
    intro e mem
    have below := steps_within mem
    rw [Nat.zero_add] at below
    exact Nat.add_le_add_right (size_le_iff.mpr below) c
  have cap := kraft_of_injective_overhead inj over (steps_distinct 0 (2 ^ (D + 1))) fits
  have mass : total es (fun e => 2 ^ ((D + 1 + c) - (size e + c))) =
      2 ^ (D + 1) + (D + 1) * 2 ^ D :=
    by
      refine (total_congr (q := fun e => 2 ^ (D + 1 - size e)) (fun e => ?_) es).trans
        (index_size_weight D (D + 1) (Nat.le_refl _))
      rw [Nat.add_comm (size e) c, ← Naturals.sub_sub, Naturals.add_sub_cancel]
  have capacity : 2 ^ (D + 1 + c) = D * 2 ^ D :=
    (congrArg (2 ^ ·) (Nat.add_assoc D 1 c)).trans
      ((Naturals.pow_add 2 D (1 + c)).trans (Nat.mul_comm _ _))
  have tooMany : D * 2 ^ D < (D + 1) * 2 ^ D := by
    rw [Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Naturals.two_pow_pos D)
  exact Nat.not_lt_of_ge cap (calc
    2 ^ (D + 1 + c) = D * 2 ^ D := capacity
    _ < (D + 1) * 2 ^ D := tooMany
    _ ≤ 2 ^ (D + 1) + (D + 1) * 2 ^ D := Nat.le_add_left _ _
    _ = _ := mass.symm)

end Becoming.DescriptionPairing
