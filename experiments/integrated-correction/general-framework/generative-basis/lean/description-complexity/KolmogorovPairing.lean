import KolmogorovCodes
import Becoming.DescriptionPairing

/-!
# Plain description complexity for codes paired by self-delimited index length

The size charged for a code is the bit length of its number in Mathlib's
enumeration. If a code certifies only outputs of complexity above its input under
a universal member for this pairing, it is silent from H + size H + 1 onward,
where H is its code length plus twice the bit length of that length plus one.
This module's `exists_universal_word''` supplies the universal code used by
`KolmogorovHalting.exists_universal_halting_gap`. That theorem, in `KolmogorovHalting`,
proves that some code universal under `word''` gives no output on the word formed by
pairing its chosen successor-after code number with itself, admits no total output
table on paired words, and has no code deciding its halting.
-/

open Becoming.DescriptionComplexity Becoming.DescriptionPairing KolmogorovCodes

namespace KolmogorovPairing

/-- Encoding the index length, index, and input is primitive recursive. -/
theorem primrec_word'' : Primrec₂ word'' :=
  primrec_word'.comp (primrec_size.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd
      (primrec_pow.comp (Primrec.const 2) (primrec_size.comp Primrec.fst))) Primrec.fst)

/-- Some partial recursive code simulates every code on its paired inputs. -/
theorem exists_universal_word'' : ∃ U, Universal codeRun U word'' :=
  exists_universal_of primrec_word'' word''_inj

/-- Under a universal code for this pairing, a code whose every output has
complexity above its input threshold is silent when the threshold covers the
threshold's bit length, the code length, twice the bit length of the code
length, and one delimiter bit. -/
theorem chaitin_K_word'' {U s n : ℕ} (hU : Universal codeRun U word'')
    (sound : ∀ t x, Computes codeRun s t x → t < K hU x)
    (room : size n + size s + 2 * size (size s) + 1 ≤ n) (x : ℕ) :
    ¬ Computes codeRun s n x :=
  silent_where_room_word'' hU (sound_of_K hU sound) room x

/-- Under a universal code for this pairing, a code whose every output has
complexity above its input is silent from its index overhead plus the bit
length of that overhead plus one. This charges the code length once. -/
theorem chaitin_K_word''_closed {U s n : ℕ} (hU : Universal codeRun U word'')
    (sound : ∀ t x, Computes codeRun s t x → t < K hU x)
    (big : let h := size s + 2 * size (size s) + 1; h + size h + 1 ≤ n) (x : ℕ) :
    ¬ Computes codeRun s n x :=
  chaitin_limit_word'' hU (sound_of_K hU sound) big x

end KolmogorovPairing
