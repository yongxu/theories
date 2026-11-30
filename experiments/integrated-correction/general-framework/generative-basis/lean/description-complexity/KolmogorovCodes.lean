import Mathlib.Computability.PartrecCode
import Becoming.DescriptionComplexity

/-!
# Mathlib's partial recursive codes as an instance of `Becoming.DescriptionComplexity`

The core module states invariance and the limit of a sound certifier for any numbered family of
fuelled partial functions with a universal member under a pairing with an overhead. Here the
family is Mathlib's: member `e` is the partial recursive code numbered `e`
(`Denumerable.ofNat Nat.Partrec.Code e`), run with fuel by `Nat.Partrec.Code.evaln`.

* `codeRun_mono`: more fuel never changes an answer (`Code.evaln_mono`).
* `computes_iff_eval`: a member computes `x` on `w` exactly when `x ∈ eval c w`.
* **The family is the partial recursive functions**: every member computes a partial recursive
  function (`index_partrec`), and every partial recursive function is computed by some member
  (`every_partrec_has_index`, through `Code.exists_code`).
* **Universal members for two of the core's pairings, `word` and `word'`** (`exists_universal_of`): for any pairing
  that is primitive recursive and one to one, some code decodes a word by unbounded search and
  runs the code it names (`Code.eval_part`, `Partrec.rfind`, `Code.exists_code`). Instances:
  `exists_universal_word` (`word`, `word_inj`) and `exists_universal_word'` (the self-delimiting
  `word'`, through `primrec_size` for the core's `size` and `word'_inj`). The length-first instance is in
  `KolmogorovPairing`. For this same numbered family, `KolmogorovHalting` proves
  that no total binary-valued code decides whether the input code halts on itself.
* `K` (classical, by `Nat.find`): the least size of a description under a universal member;
  `K_spec`, `K_min`, `K_invariance` (by the core's `invariance`), `K_invariant`.
* `chaitin_K`, `chaitin_K_word`, `chaitin_K_word'`: the core's `chaitin_limit`, read here: a member
  `s` that on input `n` outputs only values `x` with `n < K x` outputs nothing on any
  `n ≥ 2 * o s + 1`; under `word'` from `4 * size s + 3` on, linear in the bit length of `s`.

This discharges the premise that `ShortDescriptions` named as missing for the Berry and Chaitin
limit (a universal member with logarithmic overhead): `Universal codeRun U word'` with overhead
`2 * size e + 1`, the overhead counted in the bit length of a code's `Denumerable` number.

*Reading, not a theorem:* no partial recursive procedure certifies "complexity above `n`" for `n`
beyond a bound fixed by its own size.

Not here: prefix-free complexity, the halting probability, and the incompleteness reading for a
formal theory (which needs the theory's theorems enumerated by a member).
-/

open Nat.Partrec Encodable Denumerable
open Becoming.DescriptionComplexity

namespace KolmogorovCodes

/-- **The family of partial recursive codes**: member `e` is the code numbered `e`, run with fuel. -/
def codeRun : Family := fun e w fuel => Code.evaln fuel (ofNat Code e) w

/-- More fuel never changes an answer. -/
theorem codeRun_mono : FuelMonotone codeRun := fun _ _ f _ h =>
  Code.evaln_mono (Nat.le_succ f) h

/-- A member computes `x` on `w` exactly when `x` is a value of its code at `w`. -/
theorem computes_iff_eval {e w x : ℕ} : Computes codeRun e w x ↔ x ∈ (ofNat Code e).eval w :=
  Code.evaln_complete.symm

/-- **Every member computes a partial recursive function.** -/
theorem index_partrec (e : ℕ) : Nat.Partrec (ofNat Code e).eval :=
  Code.exists_code.2 ⟨_, rfl⟩

/-- **Every partial recursive function is computed by a member of the family.** -/
theorem every_partrec_has_index {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ e, ∀ w x, Computes codeRun e w x ↔ x ∈ f w := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hf
  exact ⟨encode c, fun w x => by rw [computes_iff_eval, ofNat_encode]⟩

theorem word_inj_of_le {e w e' w' : ℕ} (hle : e ≤ e') (h : word e w = word e' w') :
    e = e' ∧ w = w' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h' : (2 * w + 1) * 2 ^ e = ((2 * w' + 1) * 2 ^ d) * 2 ^ e := by
    have h0 := h
    simp only [word] at h0
    rw [h0, pow_add, Nat.mul_comm (2 ^ e) (2 ^ d), ← Nat.mul_assoc]
  have h2 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos e) h'
  cases d with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp at h2
    omega
  | succ d =>
    have h3 : 2 * w + 1 = 2 * ((2 * w' + 1) * 2 ^ d) := by
      rw [h2, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    generalize (2 * w' + 1) * 2 ^ d = X at h3
    omega

/-- **`word` is one to one.** -/
theorem word_inj {e w e' w' : ℕ} (h : word e w = word e' w') : e = e' ∧ w = w' := by
  rcases le_total e e' with hle | hle
  · exact word_inj_of_le hle h
  · obtain ⟨h1, h2⟩ := word_inj_of_le hle h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- **`word'` is one to one**, through the core's `word'_succ` and `word_inj`. -/
theorem word'_inj {e w e' w' : ℕ} (h : word' e w = word' e' w') : e = e' ∧ w = w' := by
  have h1 : word (size e) (w * 2 ^ size e + e) = word (size e') (w' * 2 ^ size e' + e') := by
    rw [← word'_succ, ← word'_succ, h]
  obtain ⟨hL, hA⟩ := word_inj h1
  have he : e < 2 ^ size e := (size_bounds e).1
  have he' : e' < 2 ^ size e := by rw [hL]; exact (size_bounds e').1
  rw [← hL] at hA
  have hm : (e + w * 2 ^ size e) % 2 ^ size e = (e' + w' * 2 ^ size e) % 2 ^ size e := by
    rw [Nat.add_comm e, Nat.add_comm e', hA]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he,
    Nat.mod_eq_of_lt he'] at hm
  subst hm
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (size e)) (Nat.add_right_cancel hA)⟩

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_word : Primrec₂ word :=
  (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
    (primrec_pow.comp (Primrec.const 2) Primrec.fst)).of_eq fun _ => rfl

/-- The step of the core's `size`, as an `if`. -/
def sizeRecStep (w s : ℕ) : ℕ := if w + 1 < 2 ^ s then s else s + 1

theorem size_eq_rec : ∀ n, size n = Nat.rec (motive := fun _ => ℕ) 0 sizeRecStep n
  | 0 => rfl
  | w + 1 => by
    show size (w + 1) = sizeRecStep w (Nat.rec (motive := fun _ => ℕ) 0 sizeRecStep w)
    rw [← size_eq_rec w, sizeRecStep]
    by_cases h : w + 1 < 2 ^ size w
    · rw [if_pos h]
      exact size_succ_of_lt h
    · rw [if_neg h]
      exact size_succ_of_ge (Nat.le_of_not_lt h)

/-- **The core's `size` is primitive recursive.** -/
theorem primrec_size : Primrec size := by
  have hstep : Primrec (fun p : ℕ × ℕ => if p.1 + 1 < 2 ^ p.2 then p.2 else p.2 + 1) :=
    Primrec.ite
      (Primrec.nat_lt.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
        (primrec_pow.comp (Primrec.const 2) Primrec.snd))
      Primrec.snd (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  exact (Primrec.nat_rec₁ (f := sizeRecStep) 0 hstep).of_eq fun n => (size_eq_rec n).symm

theorem primrec_word' : Primrec₂ word' := by
  have h : Primrec (fun p : ℕ × ℕ => word (size p.1) (p.2 * 2 ^ size p.1 + p.1) - 1) :=
    Primrec.nat_sub.comp
      (primrec_word.comp (primrec_size.comp Primrec.fst)
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp Primrec.snd
            (primrec_pow.comp (Primrec.const 2) (primrec_size.comp Primrec.fst)))
          Primrec.fst))
      (Primrec.const 1)
  exact h.of_eq fun p => by
    show word (size p.1) (p.2 * 2 ^ size p.1 + p.1) - 1 = word' p.1 p.2
    have := word'_succ p.1 p.2
    omega

/-- Decode a word of the pairing by searching for the pair it names, then run that code. -/
def decodeRun (pair : ℕ → ℕ → ℕ) (v : ℕ) : Part ℕ :=
  (Nat.rfind fun k => Part.some (decide (pair k.unpair.1 k.unpair.2 = v))).bind
    fun k => (ofNat Code k.unpair.1).eval k.unpair.2

theorem partrec_decodeRun {pair : ℕ → ℕ → ℕ} (hp : Primrec₂ pair) : Partrec (decodeRun pair) := by
  have hcheck : Primrec₂ (fun v k : ℕ => decide (pair k.unpair.1 k.unpair.2 = v)) :=
    Primrec.eq.decide.comp
      (hp.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      Primrec.fst
  have hrf : Partrec fun v : ℕ =>
      Nat.rfind fun k => Part.some (decide (pair k.unpair.1 k.unpair.2 = v)) :=
    Partrec.rfind hcheck.to_comp.partrec₂
  have hev : Partrec₂ fun (_ : ℕ) (k : ℕ) => (ofNat Code k.unpair.1).eval k.unpair.2 :=
    Code.eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  exact hrf.bind hev

theorem decodeRun_pair {pair : ℕ → ℕ → ℕ}
    (inj : ∀ {e w e' w'}, pair e w = pair e' w' → e = e' ∧ w = w') (e w : ℕ) :
    decodeRun pair (pair e w) = (ofNat Code e).eval w := by
  have hr : Nat.rfind (fun k => Part.some (decide (pair k.unpair.1 k.unpair.2 = pair e w))) =
      Part.some (Nat.pair e w) := by
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, ?_⟩)
    · rw [Part.mem_some_iff, Nat.unpair_pair]
      exact (decide_eq_true rfl).symm
    · intro m hm
      rw [Part.mem_some_iff]
      refine (decide_eq_false ?_).symm
      intro h
      obtain ⟨h1, h2⟩ := inj h
      have hm' : m = Nat.pair e w := by rw [← h1, ← h2, Nat.pair_unpair]
      omega
  simp only [decodeRun, hr, Part.bind_some, Nat.unpair_pair]

/-- **A universal member for every primitive recursive one-to-one pairing**, in the core's sense. -/
theorem exists_universal_of {pair : ℕ → ℕ → ℕ} (hp : Primrec₂ pair)
    (inj : ∀ {e w e' w'}, pair e w = pair e' w' → e = e' ∧ w = w') :
    ∃ U, Universal codeRun U pair := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (partrec_decodeRun hp))
  refine ⟨encode c, ?_⟩
  intro e w x
  rw [computes_iff_eval, computes_iff_eval, ofNat_encode, hc, decodeRun_pair inj]

/-- A universal member under `word` (overhead `e + 1`). -/
theorem exists_universal_word : ∃ U, Universal codeRun U word :=
  exists_universal_of primrec_word word_inj

/-- **A universal member under the self-delimiting `word'`** (overhead `2 * size e + 1`). -/
theorem exists_universal_word' : ∃ U, Universal codeRun U word' :=
  exists_universal_of primrec_word' word'_inj

/-- The code numbered by the constant code's number computes `x` on input `0`. -/
theorem const_computes (x : ℕ) : Computes codeRun (encode (Code.const x)) 0 x := by
  rw [computes_iff_eval, ofNat_encode, Code.eval_const]
  exact Part.mem_some x

/-- Under a universal member every value has some description: the word for the constant code. -/
theorem exists_described {U : ℕ} {pair : ℕ → ℕ → ℕ} (hU : Universal codeRun U pair) (x : ℕ) :
    ∃ k, Described codeRun U k x :=
  ⟨_, pair (encode (Code.const x)) 0, Nat.le_refl _, (hU _ _ _).2 (const_computes x)⟩

open scoped Classical in
/-- **The least size of a description of `x` under a universal member `U`** (classical, by
`Nat.find`). `Universal` is relative to the pairing `pair` (`word` or `word'`), and the
overhead of a code is counted in its Mathlib `Denumerable` number (for `word'`, in that number's
bit length): one reasonable measure of a code's size, not a canonical one. So `K` is a form of
plain Kolmogorov complexity relative to `U`. *Reading, not proved here:* it equals the classical
plain complexity up to an additive constant, by the usual argument. -/
noncomputable def K {U : ℕ} {pair : ℕ → ℕ → ℕ} (hU : Universal codeRun U pair) (x : ℕ) : ℕ :=
  Nat.find (exists_described hU x)

theorem K_spec {U : ℕ} {pair : ℕ → ℕ → ℕ} (hU : Universal codeRun U pair) (x : ℕ) :
    Described codeRun U (K hU x) x := by
  classical
  exact Nat.find_spec (exists_described hU x)

theorem K_min {U k x : ℕ} {pair : ℕ → ℕ → ℕ} (hU : Universal codeRun U pair)
    (h : Described codeRun U k x) : K hU x ≤ k := by
  classical
  exact Nat.find_min' (exists_described hU x) h

/-- **Invariance for `K`**: under a pairing with overhead `o`, a description of `x` within `k` bits
by member `e` bounds `K x` by `k + o e`. By the core's `invariance`. -/
theorem K_invariance {U e k x : ℕ} {pair : ℕ → ℕ → ℕ} {o : ℕ → ℕ}
    (hU : Universal codeRun U pair) (over : Overhead pair o) (h : Described codeRun e k x) :
    K hU x ≤ k + o e :=
  K_min hU (invariance hU over h)

/-- **Two universal members differ by at most the overhead of the other's index.** -/
theorem K_invariant {U U' : ℕ} {pair pair' : ℕ → ℕ → ℕ} {o : ℕ → ℕ}
    (hU : Universal codeRun U pair) (over : Overhead pair o) (hU' : Universal codeRun U' pair')
    (x : ℕ) : K hU x ≤ K hU' x + o U' :=
  K_invariance hU over (K_spec hU' x)

/-- **Few short descriptions** for the codes: at most `2 ^ k` values are described within `k`
bits by any member. By the core's `few_described`. -/
theorem few_described_codes (e k : ℕ) {xs : List ℕ} (distinct : Becoming.Distinct xs)
    (all : ∀ x, x ∈ xs → Described codeRun e k x) : xs.length ≤ 2 ^ k :=
  few_described codeRun_mono e k distinct all

theorem sound_of_K {U s : ℕ} {pair : ℕ → ℕ → ℕ} (hU : Universal codeRun U pair)
    (sound : ∀ n x, Computes codeRun s n x → n < K hU x) : Sound codeRun U s :=
  fun n x c d => absurd (K_min hU d) (Nat.not_le.2 (sound n x c))

/-- **The limit in terms of `K`** (a form of Chaitin's incompleteness theorem). Under a pairing
with overhead `o`, a member `s` that on input `n` outputs only values `x` with `n < K x` outputs
nothing on any `n ≥ 2 * o s + 1`. By the core's `chaitin_limit`. -/
theorem chaitin_K {U s : ℕ} {pair : ℕ → ℕ → ℕ} {o : ℕ → ℕ} (hU : Universal codeRun U pair)
    (over : Overhead pair o) (sound : ∀ n x, Computes codeRun s n x → n < K hU x) {n : ℕ}
    (big : 2 * o s + 1 ≤ n) (x : ℕ) : ¬ Computes codeRun s n x :=
  chaitin_limit hU over (sound_of_K hU sound) big x

/-- Under `word`: silent from `2 * s + 3`, linear in the index. By `chaitin_limit_word`. -/
theorem chaitin_K_word {U s : ℕ} (hU : Universal codeRun U word)
    (sound : ∀ n x, Computes codeRun s n x → n < K hU x) {n : ℕ} (big : 2 * s + 3 ≤ n) (x : ℕ) :
    ¬ Computes codeRun s n x :=
  chaitin_limit_word hU (sound_of_K hU sound) big x

/-- **Under `word'`: silent from `4 * size s + 3`**, linear in the bit length of the certifier's
code number. By `chaitin_limit_word'`. -/
theorem chaitin_K_word' {U s : ℕ} (hU : Universal codeRun U word')
    (sound : ∀ n x, Computes codeRun s n x → n < K hU x) {n : ℕ} (big : 4 * size s + 3 ≤ n)
    (x : ℕ) : ¬ Computes codeRun s n x :=
  chaitin_limit_word' hU (sound_of_K hU sound) big x

end KolmogorovCodes
