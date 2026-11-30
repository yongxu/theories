import Becoming.Identity
import Becoming.LossMatching
import Becoming.TypicalRuns
import Becoming.Likeness
import Becoming.PacedStock

/-!
# Short descriptions: how many things the words shorter than `k` can tell apart

A description is a word of bits, and a description system says which words describe which things.
Under every description system in which no word describes two things, fewer than `2 ^ k` things
have a description shorter than `k` bits, because there are only `2 ^ k - 1` such words. This module
states that count and what follows from it, joined to the laws already in the core that carry it.

* **The words shorter than `k`** (`shorter`, `mem_shorter_iff`, `shorter_length`,
  `distinct_shorter`): every word of length below `k`, each once, `2 ^ k - 1` of them.
* **The count** (`few_short_descriptions`): a list without repetition each member of which has a
  description shorter than `k`, no description describing two members, has fewer than `2 ^ k`
  members. It is `length_le_of_matched` read at the words shorter than `k`. The premise that no
  description describes two members is sufficient and cannot be dropped, but at this one list of
  descriptions it is not necessary (`once_not_necessary`); over every list of descriptions,
  `forces_iff_noSplit` (Identity) shows it is exactly what forcing needs.
* **Exact** (`codable_of_lt`, `codable_iff`, `uncodable_iff`): for any things, a code giving each
  member of a list a description shorter than `k` exists exactly when the list has fewer than
  `2 ^ k` members.
* **A witness, constructively** (`exists_unmatched`, `exists_undescribed`, `undescribed_iff_weakly`,
  `incompressible_exists`, `incompressible_record`, `most_incompressible`,
  `most_incompressible_attained`): where whether a word describes a thing is weakly decided (its
  failure holds or is refuted), a member with no description shorter than `k` is exhibited from
  `2 ^ k` members, with no principle of reasoning. Dropping that premise, the witness is exactly
  weak excluded middle (which De Morgan's law for a conjunction gives,
  `Presence.weakly_of_deMorgan`). Under every decoder some word
  of `n` bits (some `n`-step record of a run of free branching) has no shorter description
  (`Frame.exists_fresh`, by proof term), and the words of `n` bits with a description shorter than `k` are fewer
  than `2 ^ k` (stated without subtraction: `2 ^ n < count + 2 ^ k`), a bound that, for `k ≤ n`, some decoder attains.
* **Descriptions found by search: a calibration** (`UndescribedBySearchAt`,
  `search_not_all_described`, `undescribedBySearchAt_succ_iff`): where a description outputs its
  thing after some number of steps, so that whether it ever does is not decided, that not every
  word of `n` bits has a shorter description still needs no principle. Pointing, at any one length
  `n + 1`, to a word that no search from a shorter description ever outputs is exactly `LLPO` for
  decided families (review L-14): through `EitherNever` at length one, which every longer length
  gives (`UndescribedBySearchAt.lower`), and `EitherThroughout.list` back. At length zero it holds
  outright. Without determinism (one description, one output) the pointing is refuted at every
  positive length (`determinism_needed`).
* **The diagonal in bits** (`gaps_need_long_codes`): for every reading of words as readings, the
  gaps of the first `2 ^ k` stages of an unfolding self-reading completion (`Diagonal.Unfolds`)
  are not all read off words shorter than `k`, by `PacedStock.diagonal_covering_stock_le` at the
  words shorter than `k`. (Which gap needs the long code is not exhibited: that would need a
  decision of sameness at every argument.)
* **Prediction gives compression** (`far_ahead_codable`, `rightMarks`, `replay`,
  `well_predicted_count`, `few_well_predicted`, `predicted_codable`): recoding a record by where a
  predictor reading the earlier bits was right is one to one on the records of `n` bits, with
  replay as its inverse. So every such predictor is right at least `k` times on exactly as many
  records as there are words with at least `k` ones, which number, times `3 ^ k`, at most `4 ^ n`
  (`Typicality.few_far_ahead`); a predictor that also reads the bit it guesses breaks the equality
  (`peeking_breaks_count`). Every record a predictor guesses right at least `k` times has a code
  shorter than `j` where `4 ^ n < 3 ^ k * 2 ^ j`. Only this direction is stated: that a short code
  gives a predictor that guesses well is not.

**What is not here.** No universal machine is built, so neither the invariance theorem nor a
complexity function is stated, and nothing here is Kolmogorov's, Chaitin's or Berry's theorem.
The Berry and Chaitin limit (a sound certifier of "no description shorter than `L`" that the
system runs with an overhead is silent beyond its own length plus the overhead) was cut: its
content lies wholly in the premise that the system describes its own certifier's output, which
needs a decoder universal for the system's own runs with logarithmic overhead.
`Becoming.DescriptionComplexity`, which imports this module, states that premise for a numbered
family of fuelled programs (`Universal`, a member that runs every member under a pairing, with an
`Overhead`) and proves the limit under it (`chaitin_limit`: a sound member `s` outputs nothing on
inputs from `2 * o s + 1` on). In the core it builds a universal member only for a small toy
family under the pairing `word` (`toy_universal`), none for a family that runs every computable
function, and no fuelled decoder for the pairing `word'`. Outside the core, `KolmogorovCodes`
discharges the premise for Mathlib's partial recursive codes under `word'`
(`exists_universal_word'`), whose overhead is `2 * size e + 1` (the core's `word'_overhead`), with
the three standard axioms. The constructive content in reach in this module is
`undescribedBySearchAt_succ_iff`. `paired_covers`, `paired_noSplit` and
`forces_iff_noSplit` (Identity) pair or force lists of one type, so they are cited, not called,
for things of any type. The Occam corollaries (halving over the rules describable below `k` bits,
`VotedElimination.realizable_halving`; the draw-based bound `SurvivingDraws.bad_survives_le`) wait
on row PL's landing.
-/

namespace Becoming

namespace ShortDescriptions

/-! ## The words shorter than `k` -/

/-- The words shorter than `k` bits: those of each length below `k`, shortest first. -/
def shorter : Nat → List (List Bool)
  | 0 => []
  | k + 1 => shorter k ++ Typicality.courses k

/-- A word is among the words shorter than `k` exactly when its length is below `k`. -/
theorem mem_shorter_iff : ∀ {k : Nat} {p : List Bool}, p ∈ shorter k ↔ p.length < k
  | 0, _ => ⟨fun mem => absurd mem ListTests.not_mem_nil, fun lt => absurd lt (Nat.not_lt_zero _)⟩
  | k + 1, _ =>
    ⟨fun mem => match mem_append_cases (l := shorter k) (m := Typicality.courses k) mem with
      | .inl early => Nat.lt_succ_of_lt (mem_shorter_iff.mp early)
      | .inr late => Nat.lt_succ_of_le (Nat.le_of_eq (Typicality.mem_courses_iff.mp late)),
     fun lt => match Nat.lt_or_ge _ k with
      | .inl early => mem_append_of_left _ (mem_shorter_iff.mpr early)
      | .inr late => mem_append_of_right _ (Typicality.mem_courses_iff.mpr
          (Nat.le_antisymm (Nat.le_of_lt_succ lt) late))⟩

/-- **There are `2 ^ k - 1` words shorter than `k` bits**, stated without subtraction. -/
theorem shorter_length : ∀ k, (shorter k).length + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 =>
    (congrArg (· + 1) (ListTests.length_append (shorter k) (Typicality.courses k))).trans
      ((Nat.add_right_comm _ _ 1).trans
        ((congrArg (· + (Typicality.courses k).length) (shorter_length k)).trans
          ((congrArg (2 ^ k + ·) (Typicality.courses_length k)).trans (Nat.mul_two (2 ^ k)).symm)))

/-- The words shorter than `k` are listed without repetition. -/
theorem distinct_shorter : ∀ k, Distinct (shorter k)
  | 0 => trivial
  | k + 1 => distinct_append (l := shorter k) (m := Typicality.courses k) (distinct_shorter k)
      (TypicalRuns.distinct_courses k) fun _ early late => Nat.lt_irrefl k
        (Eq.subst (motive := fun n => n < k) (Typicality.mem_courses_iff.mp late)
          (mem_shorter_iff.mp early))

/-- Fewer words are shorter than `k` than `2 ^ k`. -/
theorem shorter_lt (k : Nat) : (shorter k).length < 2 ^ k :=
  Eq.subst (motive := fun n => (shorter k).length < n) (shorter_length k) (Nat.lt_succ_self _)

/-! ## The count -/

/-- **Fewer than `2 ^ k` things have descriptions shorter than `k`.** Of a list without repetition,
where each member has a description shorter than `k` bits and no description describes two
members, the list has fewer than `2 ^ k` members. This is `length_le_of_matched` with the words
shorter than `k` as the second list. The premise `once` is sufficient and cannot be dropped
(`shared_description_breaks_count`, at `k = 1`), but at the words shorter than `k` it is not
necessary (`once_not_necessary`). Over every list of descriptions, `forces_iff_noSplit` shows
that it is exactly what forcing needs; that is a statement over all lists, not over this one. -/
theorem few_short_descriptions {X : Type} {S : X → List Bool → Prop} {xs : List X}
    (distinct : Distinct xs) {k : Nat} (described : ∀ x, x ∈ xs → ∃ p, p.length < k ∧ S x p)
    (once : ∀ x x' p, x ∈ xs → x' ∈ xs → S x p → S x' p → x = x') : xs.length < 2 ^ k :=
  Nat.lt_of_le_of_lt
    (length_le_of_matched (m := shorter k) distinct
      (fun x mem => match described x mem with
        | ⟨p, short, says⟩ => ⟨p, mem_shorter_iff.mpr short, says⟩)
      once)
    (shorter_lt k)

/-! ## Exact: a code exists exactly below the count -/

/-- The first value where a decision holds, the second where it fails. -/
def pick {X : Type} {c : Prop} : Decidable c → X → Option X → Option X
  | isTrue _, x, _ => some x
  | isFalse _, _, o => o

theorem pick_holds {X : Type} {c : Prop} (holds : c) (dec : Decidable c) (x : X) (o : Option X) :
    pick dec x o = some x :=
  match dec with
  | isTrue _ => rfl
  | isFalse fails => absurd holds fails

theorem pick_fails {X : Type} {c : Prop} (fails : ¬ c) (dec : Decidable c) (x : X) (o : Option X) :
    pick dec x o = o :=
  match dec with
  | isTrue holds => absurd holds fails
  | isFalse _ => rfl

/-- What `pick` gives is its first value or what the second gives. -/
theorem pick_some {X : Type} {c : Prop} :
    ∀ (dec : Decidable c) (x : X) (o : Option X) {r : X}, pick dec x o = some r → r = x ∨ o = some r
  | isTrue _, _, _, _, found => .inl (Option.some.inj found).symm
  | isFalse _, _, _, _, found => .inr found

/-- Read a word against a list of words and a list of things paired in order: the thing paired
with the word's first occurrence, if any. -/
def lookup {X : Type} : List (List Bool) → List X → List Bool → Option X
  | [], _, _ => none
  | _ :: _, [], _ => none
  | p :: ps, x :: xs, q => pick (decEq p q) x (lookup ps xs q)

theorem lookup_cons {X : Type} (p : List Bool) (ps : List (List Bool)) (x : X) (xs : List X)
    (q : List Bool) : lookup (p :: ps) (x :: xs) q = pick (decEq p q) x (lookup ps xs q) :=
  rfl

/-- Paired in order with a list of words without repetition that is no shorter, each thing is
read off the word paired with it. -/
theorem lookup_covers {X : Type} : ∀ {ps : List (List Bool)} {xs : List X}, Distinct ps →
    xs.length ≤ ps.length → ∀ x, x ∈ xs → ∃ p, p ∈ ps ∧ lookup ps xs p = some x
  | _, [], _, _, _, mem => absurd mem ListTests.not_mem_nil
  | [], _ :: _, _, le, _, _ => absurd le (Nat.not_succ_le_zero _)
  | p :: ps, y :: xs, ⟨fresh, distinct⟩, le, x, mem => match mem_cons_cases mem with
    | .inl same => ⟨p, .head ps, (lookup_cons p ps y xs p).trans
        ((pick_holds rfl _ y _).trans (congrArg some same.symm))⟩
    | .inr inside => match lookup_covers distinct (Nat.le_of_succ_le_succ le) x inside with
      | ⟨q, memQ, found⟩ => ⟨q, .tail p memQ, (lookup_cons p ps y xs q).trans
          ((pick_fails (fun same : p = q =>
            fresh (Eq.subst (motive := fun r => r ∈ ps) same.symm memQ)) _ y _).trans found)⟩

/-- The lookup reads only listed things. -/
theorem lookup_mem {X : Type} : ∀ {ps : List (List Bool)} {xs : List X} {q : List Bool} {x : X},
    lookup ps xs q = some x → x ∈ xs
  | [], _, _, _, found => absurd found ListTests.none_ne_some
  | _ :: _, [], _, _, found => absurd found ListTests.none_ne_some
  | p :: _, y :: xs, q, _, found => match pick_some (decEq p q) y _ found with
    | .inl same => Eq.subst (motive := fun z => z ∈ y :: xs) same.symm (.head xs)
    | .inr rest => .tail y (lookup_mem rest)

/-- **A list of fewer than `2 ^ k` things has a code shorter than `k`**: a decoder from words
under which each listed thing is the reading of some word shorter than `k` bits, pairing the
things in order with the words shorter than `k`. It is the decoder form, for things of any type,
of `paired_covers` with `paired_noSplit` (Identity), which pair two lists of one type in order;
those are cited here, not called. -/
theorem codable_of_lt {X : Type} (xs : List X) {k : Nat} (fewer : xs.length < 2 ^ k) :
    ∃ d : List Bool → Option X, ∀ x, x ∈ xs → ∃ p, p.length < k ∧ d p = some x :=
  ⟨lookup (shorter k) xs, fun x mem =>
    match lookup_covers (distinct_shorter k)
        (Nat.le_of_lt_succ (Eq.subst (motive := fun n => xs.length < n) (shorter_length k).symm
          fewer)) x mem with
    | ⟨p, memP, found⟩ => ⟨p, mem_shorter_iff.mp memP, found⟩⟩

/-- **A code shorter than `k` exists exactly below `2 ^ k`.** For a list without repetition, a
decoder giving each member a description shorter than `k` bits exists exactly when the list has
fewer than `2 ^ k` members: `few_short_descriptions` one way, `codable_of_lt` the other. -/
theorem codable_iff {X : Type} {xs : List X} (distinct : Distinct xs) (k : Nat) :
    (∃ d : List Bool → Option X, ∀ x, x ∈ xs → ∃ p, p.length < k ∧ d p = some x) ↔
      xs.length < 2 ^ k :=
  ⟨fun ⟨d, codes⟩ => few_short_descriptions (S := fun x p => d p = some x) distinct codes
      fun _ _ _ _ _ says says' => Option.some.inj (says.symm.trans says'),
   codable_of_lt xs⟩

/-- **No code shorter than `k` exactly from `2 ^ k` on, under every relation.** For a list of
things of any type without repetition, every relation from descriptions to things in which no
description describes two things fails to give each listed thing a description shorter than `k`
exactly when the list has at least `2 ^ k` members: `few_short_descriptions` one way, and
`codable_of_lt` the other, since a decoder is such a relation. -/
theorem uncodable_iff {X : Type} {xs : List X} (distinct : Distinct xs) (k : Nat) :
    (∀ S : List Bool → X → Prop, (∀ p x x', S p x → S p x' → x = x') →
      ¬ ∀ x, x ∈ xs → ∃ p, p.length < k ∧ S p x) ↔ 2 ^ k ≤ xs.length :=
  ⟨fun uncodable => match Nat.lt_or_ge xs.length (2 ^ k) with
    | .inr many => many
    | .inl fewer => match codable_of_lt xs fewer with
      | ⟨d, codes⟩ => absurd codes (uncodable (fun p x => d p = some x)
          fun _ _ _ says says' => Option.some.inj (says.symm.trans says')),
   fun many S once covered => Nat.not_le_of_gt
     (few_short_descriptions (S := fun x p => S p x) distinct covered
       fun x x' p _ _ says says' => once p x x' says says') many⟩

/-! ## A witness, constructively -/

/-- **A member matched to none of a shorter list, exhibited.** Of a list without repetition that
is longer than a list `ds`, under a relation weakly decided on their members (`WeaklyDecided`:
its failure holds or is refuted) and relating no member of `ds` to two members, some member is
related to no member of `ds`. No principle of reasoning is used: under double negation
(`not_not_all`) the count `length_le_of_matched` refutes that every member is related to one, and
`Decided.exists_not_in` turns that into a member. `Frame.exists_fresh` (LossMatching) is its case
at `S e c := image c = e`, decided by decidable equality, and `Web.arisesFrom_of_more` (Identity)
is its form on a web, with whether a formation continues one decided. -/
theorem exists_unmatched {X D : Type} {S : X → D → Prop} {xs : List X} {ds : List D}
    (weakly : ∀ x c, x ∈ xs → c ∈ ds → WeaklyDecided (S x c)) (distinct : Distinct xs)
    (once : ∀ x x' c, x ∈ xs → x' ∈ xs → c ∈ ds → S x c → S x' c → x = x')
    (fewer : ds.length < xs.length) : ∃ x, x ∈ xs ∧ ∀ c, c ∈ ds → ¬ S x c :=
  match Decided.exists_not_in (P := fun x => ∃ c, c ∈ ds ∧ ¬ ¬ S x c) (l := xs)
      (fun x mem => Decided.exists_mem (l := ds) (P := fun c => ¬ ¬ S x c)
        fun c memC => Decided.not (p := ¬ S x c) (weakly x c mem memC))
      (fun all => not_not_all (E := xs) (P := fun x => ∃ c, c ∈ ds ∧ S x c)
        (fun x mem => match all x mem with
          | ⟨c, memC, unrefuted⟩ => fun none => unrefuted fun holds => none ⟨c, memC, holds⟩)
        fun covered => Nat.not_le_of_gt fewer
          (length_le_of_matched (S := fun x c => c ∈ ds ∧ S x c) (m := ds) distinct
            (fun x mem => match covered x mem with
              | ⟨c, memC, says⟩ => ⟨c, memC, memC, says⟩)
            fun x x' c mem mem' says says' => once x x' c mem mem' says.1 says.2 says'.2)) with
  | ⟨x, mem, absent⟩ => ⟨x, mem, fun c memC holds => absent ⟨c, memC, fun fails => fails holds⟩⟩

/-- **A member with no short description, exhibited.** Where whether a word describes a thing is
weakly decided, no word describes two members of a list without repetition, and the list has at
least `2 ^ k` members, some member has no description shorter than `k` bits, with no principle of
reasoning: `exists_unmatched` at the words shorter than `k`. A decided relation is weakly decided
(`Decided.weakly`). Without the premise the statement is exactly weak excluded middle
(`undescribed_iff_weakly`). -/
theorem exists_undescribed {X : Type} {S : X → List Bool → Prop} {xs : List X}
    (weakly : ∀ x p, WeaklyDecided (S x p)) (distinct : Distinct xs)
    (once : ∀ x x' p, x ∈ xs → x' ∈ xs → S x p → S x' p → x = x') {k : Nat}
    (many : 2 ^ k ≤ xs.length) : ∃ x, x ∈ xs ∧ ∀ p, p.length < k → ¬ S x p :=
  match exists_unmatched (ds := shorter k) (fun x p _ _ => weakly x p) distinct
      (fun x x' p mem mem' _ => once x x' p mem mem') (Nat.lt_of_lt_of_le (shorter_lt k) many) with
  | ⟨x, mem, silent⟩ => ⟨x, mem, fun p short => silent p (mem_shorter_iff.mpr short)⟩

/-- The two truth values, listed without repetition. -/
theorem distinct_bools : Distinct [true, false] :=
  ⟨fun mem => match mem_cons_cases mem with
    | .inl same => Bool.noConfusion same
    | .inr nothing => absurd nothing ListTests.not_mem_nil,
   fun nothing => absurd nothing ListTests.not_mem_nil, trivial⟩

/-- **Without a weak decision, the witness is exactly weak excluded middle.** That every list
without repetition of at least `2 ^ k` things, under every relation in which no description
describes two members, has a member with no description shorter than `k` holds for every type,
relation, list and `k` exactly where every proposition is weakly decided (`¬ p ∨ ¬ ¬ p`, which De
Morgan's law for a conjunction gives, `Presence.weakly_of_deMorgan`). On the two truth values,
with every word describing `true` where `p` holds and `false` where it fails, the member left
without a description shorter than one bit refutes `p` or its failure. Back, it is
`exists_undescribed`. -/
theorem undescribed_iff_weakly :
    (∀ (X : Type) (S : X → List Bool → Prop) (xs : List X) (k : Nat), Distinct xs →
        (∀ x x' p, x ∈ xs → x' ∈ xs → S x p → S x' p → x = x') → 2 ^ k ≤ xs.length →
        ∃ x, x ∈ xs ∧ ∀ p, p.length < k → ¬ S x p) ↔ ∀ p : Prop, WeaklyDecided p :=
  ⟨fun undescribed p =>
    match undescribed Bool (fun b _ => cond b p (¬ p)) [true, false] 1 distinct_bools
        (fun x x' _ _ _ => match x, x' with
          | true, true => fun _ _ => rfl
          | false, false => fun _ _ => rfl
          | true, false => fun (holds : p) (fails : ¬ p) => absurd holds fails
          | false, true => fun (fails : ¬ p) (holds : p) => absurd holds fails)
        (Nat.le_refl 2) with
    | ⟨true, _, silent⟩ => .inl (silent [] Nat.zero_lt_one)
    | ⟨false, _, silent⟩ => .inr (silent [] Nat.zero_lt_one),
   fun weakly _ _ _ _ distinct once many =>
    exists_undescribed (fun _ _ => weakly _) distinct once many⟩

/-- **Under every decoder, some word of `n` bits has no shorter description**, exhibited with no
principle of reasoning. It is `Frame.exists_fresh` (LossMatching), called with the words shorter
than `n` as the shorter list, the `2 ^ n` words of `n` bits as the longer, and the image of a
description its reading where it has one. -/
theorem incompressible_exists (d : List Bool → Option (List Bool)) (n : Nat) :
    ∃ x, x.length = n ∧ ∀ p, p.length < n → d p ≠ some x :=
  match Frame.exists_fresh (image := fun p => (d p).getD p) (lb := shorter n)
      (lw := Typicality.courses n) (TypicalRuns.distinct_courses n)
      (Eq.subst (motive := fun m => (shorter n).length < m) (Typicality.courses_length n).symm
        (shorter_lt n)) with
  | ⟨x, mem, fresh⟩ => ⟨x, Typicality.mem_courses_iff.mp mem, fun p short says =>
      fresh p (mem_shorter_iff.mpr short) (congrArg (fun o => o.getD p) says)⟩

/-- **The same over runs**: under every decoder, some run of free branching on two values has an
`n`-step record with no description shorter than `n` (`TypicalRuns.mem_courses_iff`). -/
theorem incompressible_record (d : List Bool → Option (List Bool)) (n : Nat) :
    ∃ r : Run (Parting.free Bool), ∀ p, p.length < n → d p ≠ some (TypicalRuns.record r n) :=
  match incompressible_exists d n with
  | ⟨_, len, silent⟩ =>
    match (TypicalRuns.mem_courses_iff (n := n)).mp (Typicality.mem_courses_iff.mpr len) with
    | ⟨r, same⟩ => ⟨r, fun p short says => silent p short (says.trans (congrArg some same))⟩

/-- Whether an output is a given word. -/
def decodesTo : Option (List Bool) → List Bool → Bool
  | some y, x => decide (y = x)
  | none, _ => false

theorem decodesTo_true_iff : ∀ {o : Option (List Bool)} {x : List Bool},
    decodesTo o x = true ↔ o = some x
  | some _, _ => ⟨fun yes => congrArg some (of_decide_eq_true yes),
      fun same => decide_eq_true (Option.some.inj same)⟩
  | none, _ => ⟨fun yes => Bool.noConfusion yes, fun same => absurd same ListTests.none_ne_some⟩

/-- Whether some word shorter than `k` decodes to `x`. -/
def describedBelow (d : List Bool → Option (List Bool)) (k : Nat) (x : List Bool) : Bool :=
  (shorter k).any fun p => decodesTo (d p) x

/-- A list splits into the members that pass a test and those that fail it. -/
theorem length_filter_split {α : Type} (q : α → Bool) : ∀ l : List α,
    (l.filter q).length + (l.filter fun a => !q a).length = l.length
  | [] => rfl
  | a :: l => by
    show (match q a with | true => a :: l.filter q | false => l.filter q).length +
      (match !q a with
        | true => a :: l.filter (fun a => !q a)
        | false => l.filter (fun a => !q a)).length = l.length + 1
    cases q a with
    | true => exact (Nat.add_right_comm _ _ _).trans (congrArg (· + 1) (length_filter_split q l))
    | false =>
      exact (Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) (length_filter_split q l))

/-- A filter keeps a list without repetition. -/
theorem distinct_filter {α : Type} (q : α → Bool) :
    ∀ {l : List α}, Distinct l → Distinct (l.filter q)
  | [], _ => trivial
  | a :: l, ⟨fresh, distinct⟩ => by
    show Distinct (match q a with | true => a :: l.filter q | false => l.filter q)
    cases q a with
    | true => exact ⟨fun mem => fresh (ListTests.mem_filter_iff.mp mem).1, distinct_filter q distinct⟩
    | false => exact distinct_filter q distinct

/-- **Most words have no short description.** Under every decoder, the words of `n` bits with no
description shorter than `k` number more than `2 ^ n - 2 ^ k`, stated without subtraction: the
described ones are fewer than `2 ^ k` (`few_short_descriptions`). For `k ≤ n` some decoder
attains the bound (`most_incompressible_attained`). -/
theorem most_incompressible (d : List Bool → Option (List Bool)) (n k : Nat) :
    2 ^ n < ((Typicality.courses n).filter fun x => !describedBelow d k x).length + 2 ^ k :=
  have described : ((Typicality.courses n).filter (describedBelow d k)).length < 2 ^ k :=
    few_short_descriptions (S := fun x p => d p = some x)
      (distinct_filter _ (TypicalRuns.distinct_courses n))
      (fun x mem => match (ListTests.any_true_iff (l := shorter k)
          (p := fun p => decodesTo (d p) x)).mp (ListTests.mem_filter_iff.mp mem).2 with
        | ⟨p, memP, yes⟩ => ⟨p, mem_shorter_iff.mp memP, decodesTo_true_iff.mp yes⟩)
      (fun _ _ _ _ _ says says' => Option.some.inj (says.symm.trans says'))
  Nat.lt_of_le_of_lt
    (Nat.le_of_eq (((length_filter_split (describedBelow d k) (Typicality.courses n)).trans
      (Typicality.courses_length n)).symm.trans (Nat.add_comm _ _)))
    (Nat.add_lt_add_left described _)

/-- A list without repetition has a part without repetition of every length up to its own. -/
theorem exists_distinct_part {α : Type} : ∀ (m : Nat) {l : List α}, Distinct l → m ≤ l.length →
    ∃ ys : List α, Distinct ys ∧ ys.length = m ∧ ∀ y, y ∈ ys → y ∈ l
  | 0, _, _, _ => ⟨[], trivial, rfl, fun _ mem => absurd mem ListTests.not_mem_nil⟩
  | _ + 1, [], _, le => absurd le (Nat.not_succ_le_zero _)
  | m + 1, a :: l, ⟨fresh, distinct⟩, le =>
    match exists_distinct_part m distinct (Nat.le_of_succ_le_succ le) with
    | ⟨ys, distinctY, len, inside⟩ =>
      ⟨a :: ys, ⟨fun mem => fresh (inside a mem), distinctY⟩, congrArg (· + 1) len,
       fun y mem => match mem_cons_cases mem with
        | .inl same => Eq.subst (motive := fun z => z ∈ a :: l) same.symm (.head l)
        | .inr later => .tail a (inside y later)⟩

/-- **The bound of `most_incompressible` is attained.** For `k ≤ n`, some decoder leaves exactly
`2 ^ n - 2 ^ k + 1` words of `n` bits with no description shorter than `k`, stated without
subtraction: the lookup pairing the `2 ^ k - 1` words shorter than `k` with as many distinct words
of `n` bits describes exactly those. -/
theorem most_incompressible_attained {n k : Nat} (le : k ≤ n) :
    ∃ d : List Bool → Option (List Bool),
      ((Typicality.courses n).filter fun x => !describedBelow d k x).length + 2 ^ k = 2 ^ n + 1 :=
  have room : (shorter k).length ≤ (Typicality.courses n).length :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le (shorter_lt k)
      (Eq.subst (motive := fun m => 2 ^ k ≤ m) (Typicality.courses_length n).symm
        (Nat.pow_le_pow_right (Nat.succ_pos 1) le)))
  match exists_distinct_part (shorter k).length (TypicalRuns.distinct_courses n) room with
  | ⟨ys, distinctY, len, inside⟩ =>
    have described :
        ((Typicality.courses n).filter (describedBelow (lookup (shorter k) ys) k)).length =
          ys.length :=
      Nat.le_antisymm
        (length_le_of_matched (S := fun x y => x = y)
          (distinct_filter _ (TypicalRuns.distinct_courses n))
          (fun x mem => match (ListTests.any_true_iff (l := shorter k)
              (p := fun p => decodesTo (lookup (shorter k) ys p) x)).mp
                (ListTests.mem_filter_iff.mp mem).2 with
            | ⟨_, _, yes⟩ => ⟨x, lookup_mem (decodesTo_true_iff.mp yes), rfl⟩)
          fun _ _ _ _ _ same same' => same.trans same'.symm)
        (length_le_of_matched (S := fun y x => y = x) distinctY
          (fun y mem => match lookup_covers (distinct_shorter k) (Nat.le_of_eq len) y mem with
            | ⟨p, memP, found⟩ => ⟨y, ListTests.mem_filter_iff.mpr ⟨inside y mem,
                (ListTests.any_true_iff (l := shorter k)
                  (p := fun p => decodesTo (lookup (shorter k) ys p) y)).mpr
                  ⟨p, memP, decodesTo_true_iff.mpr found⟩⟩, rfl⟩)
          fun _ _ _ _ _ same same' => same.trans same'.symm)
    ⟨lookup (shorter k) ys,
      (congrArg (_ + ·) (shorter_length k).symm).trans
        ((Nat.add_assoc _ _ _).symm.trans
          (congrArg (· + 1) ((Nat.add_comm _ _).trans
            ((congrArg (· + _) (described.trans len).symm).trans
              ((length_filter_split _ _).trans (Typicality.courses_length n))))))⟩

/-! ## Descriptions found by search: the calibration -/

/-- **Pointing, at length `n`, to a word no search over shorter descriptions outputs.** For every
decided relation `Out p t x` ("the search from description `p` has output `x` by step `t`") in
which a description outputs at most one word, at any steps, some word of `n` bits is output by no
search from a description shorter than `n`, at any step. At every positive length it is a
principle of reasoning, `LLPO` for decided families (`undescribedBySearchAt_succ_iff`). -/
def UndescribedBySearchAt (n : Nat) : Prop :=
  ∀ Out : List Bool → Nat → List Bool → Prop, (∀ p t x, Decided (Out p t x)) →
    (∀ p t t' x x', Out p t x → Out p t' x' → x = x') →
      ∃ x, x.length = n ∧ ∀ p, p.length < n → ∀ t, ¬ Out p t x

/-- Pointing at every length (`undescribedBySearch_iff_llpoForDecided`). -/
def UndescribedBySearch : Prop :=
  ∀ n, UndescribedBySearchAt n

/-- At length zero the pointing holds outright: no description is shorter than zero bits. -/
theorem undescribedBySearchAt_zero : UndescribedBySearchAt 0 :=
  fun _ _ _ => ⟨[], rfl, fun _ short => absurd short (Nat.not_lt_zero _)⟩

/-- **That not every word is output by a search over shorter descriptions needs no principle.**
Where a description outputs at most one word, at any steps, not every word of `n` bits is output
by some search from a description shorter than `n`: `few_short_descriptions` with "outputs at
some step" as the description relation. -/
theorem search_not_all_described (Out : List Bool → Nat → List Bool → Prop)
    (once : ∀ p t t' x x', Out p t x → Out p t' x' → x = x') (n : Nat) :
    ¬ ∀ x, x.length = n → ∃ p, p.length < n ∧ ∃ t, Out p t x :=
  fun all => Nat.lt_irrefl (2 ^ n)
    (Eq.subst (motive := fun m => m < 2 ^ n) (Typicality.courses_length n)
      (few_short_descriptions (S := fun x p => ∃ t, Out p t x) (TypicalRuns.distinct_courses n)
        (fun x mem => all x (Typicality.mem_courses_iff.mp mem))
        fun x x' p _ _ ⟨t, out⟩ ⟨t', out'⟩ => once p t t' x x' out out'))

/-- The search read off two decided families: the empty description outputs `[true]` at the
steps where the first holds and `[false]` where the second does. -/
def twoSearch (α β : Nat → Prop) (p : List Bool) (t : Nat) (x : List Bool) : Prop :=
  p = [] ∧ ((x = [true] ∧ α t) ∨ (x = [false] ∧ β t))

theorem twoSearch_decided {α β : Nat → Prop} (decided : ∀ k, Decided (α k))
    (decided' : ∀ k, Decided (β k)) (p : List Bool) (t : Nat) (x : List Bool) :
    Decided (twoSearch α β p t x) :=
  have empty : Decided (p = []) := match p with
    | [] => .inl rfl
    | _ :: _ => .inr fun same => nomatch same
  have yes : Decided (x = [true] ∧ α t) := match decEq x [true] with
    | isTrue same => match decided t with
      | .inl holds => .inl ⟨same, holds⟩
      | .inr fails => .inr fun both => fails both.2
    | isFalse other => .inr fun both => other both.1
  have no : Decided (x = [false] ∧ β t) := match decEq x [false] with
    | isTrue same => match decided' t with
      | .inl holds => .inl ⟨same, holds⟩
      | .inr fails => .inr fun both => fails both.2
    | isFalse other => .inr fun both => other both.1
  match empty with
  | .inr fails => .inr fun both => fails both.1
  | .inl holds => match yes, no with
    | .inl first, _ => .inl ⟨holds, .inl first⟩
    | .inr _, .inl second => .inl ⟨holds, .inr second⟩
    | .inr fails, .inr fails' => .inr fun ⟨_, either⟩ => match either with
      | .inl first => fails first
      | .inr second => fails' second

/-- Where two families do not both hold somewhere, their search outputs at most one word. -/
theorem twoSearch_once {α β : Nat → Prop} (apart : ¬ ((∃ k, α k) ∧ (∃ k, β k))) :
    ∀ p t t' x x', twoSearch α β p t x → twoSearch α β p t' x' → x = x'
  | _, _, _, _, _, ⟨_, .inl ⟨same, _⟩⟩, ⟨_, .inl ⟨same', _⟩⟩ => same.trans same'.symm
  | _, t, t', _, _, ⟨_, .inl ⟨_, holds⟩⟩, ⟨_, .inr ⟨_, holds'⟩⟩ =>
    absurd ⟨⟨t, holds⟩, ⟨t', holds'⟩⟩ apart
  | _, t, t', _, _, ⟨_, .inr ⟨_, holds⟩⟩, ⟨_, .inl ⟨_, holds'⟩⟩ =>
    absurd ⟨⟨t', holds'⟩, ⟨t, holds⟩⟩ apart
  | _, _, _, _, _, ⟨_, .inr ⟨same, _⟩⟩, ⟨_, .inr ⟨same', _⟩⟩ => same.trans same'.symm

/-- A word of one bit is `[true]` or `[false]`. -/
theorem length_one : ∀ {x : List Bool}, x.length = 1 → x = [true] ∨ x = [false]
  | [true], _ => .inl rfl
  | [false], _ => .inr rfl
  | [], same => absurd same.symm (Naturals.succ_ne_zero 0)
  | _ :: _ :: _, same => absurd (LLPO.succ_inj same) (Naturals.succ_ne_zero _)

/-- A search one bit longer: each description of `n` bits outputs, at once, itself after `true`;
a description shorter than `n` outputs, after `false`, what it outputs under `Out`. -/
def raise (Out : List Bool → Nat → List Bool → Prop) (n : Nat) (p : List Bool) (t : Nat) :
    List Bool → Prop
  | [] => False
  | true :: y => p.length = n ∧ y = p
  | false :: y => p.length < n ∧ Out p t y

theorem raise_decided {Out : List Bool → Nat → List Bool → Prop} {n : Nat}
    (decided : ∀ p t x, Decided (Out p t x)) : ∀ p t x, Decided (raise Out n p t x)
  | _, _, [] => .inr fun never => never
  | p, _, true :: y => Decided.and
      (match Nat.decEq p.length n with
        | isTrue same => .inl same
        | isFalse other => .inr other)
      (match decEq y p with
        | isTrue same => .inl same
        | isFalse other => .inr other)
  | p, t, false :: y => Decided.and
      (match Nat.decLt p.length n with
        | isTrue lt => .inl lt
        | isFalse ge => .inr ge)
      (decided p t y)

theorem raise_once {Out : List Bool → Nat → List Bool → Prop} {n : Nat}
    (once : ∀ p t t' x x', Out p t x → Out p t' x' → x = x') :
    ∀ p t t' x x', raise Out n p t x → raise Out n p t' x' → x = x'
  | _, _, _, [], _, never, _ => nomatch never
  | _, _, _, _ :: _, [], _, never => nomatch never
  | _, _, _, true :: _, true :: _, ⟨_, same⟩, ⟨_, same'⟩ =>
    congrArg (true :: ·) (same.trans same'.symm)
  | _, _, _, true :: _, false :: _, ⟨len, _⟩, ⟨lt, _⟩ =>
    absurd (Eq.subst (motive := fun m => m < n) len lt) (Nat.lt_irrefl n)
  | _, _, _, false :: _, true :: _, ⟨lt, _⟩, ⟨len, _⟩ =>
    absurd (Eq.subst (motive := fun m => m < n) len lt) (Nat.lt_irrefl n)
  | p, t, t', false :: y, false :: y', ⟨_, out⟩, ⟨_, out'⟩ =>
    congrArg (false :: ·) (once p t t' y y' out out')

/-- **Pointing one bit longer gives pointing at the shorter length.** Under `raise`, every word of
`n + 1` bits that begins with `true` is output by a description of `n` bits, so a word of `n + 1`
bits that no shorter search outputs is `false` followed by a word of `n` bits that no search under
`Out` from a description shorter than `n` outputs. -/
theorem UndescribedBySearchAt.lower {n : Nat} (pointing : UndescribedBySearchAt (n + 1)) :
    UndescribedBySearchAt n :=
  fun Out decided once =>
    match pointing (raise Out n) (raise_decided decided) (raise_once once) with
    | ⟨[], len, _⟩ => absurd len.symm (Naturals.succ_ne_zero n)
    | ⟨true :: y, len, silent⟩ =>
      absurd (And.intro (LLPO.succ_inj len) rfl)
        (silent y (Nat.lt_succ_of_le (Nat.le_of_eq (LLPO.succ_inj len))) 0)
    | ⟨false :: y, len, silent⟩ => ⟨y, LLPO.succ_inj len, fun p short t out =>
        silent p (Nat.lt_succ_of_lt short) t (And.intro short out)⟩

/-- Pointing at any positive length gives pointing at length one. -/
theorem UndescribedBySearchAt.at_one :
    ∀ {n : Nat}, UndescribedBySearchAt (n + 1) → UndescribedBySearchAt 1
  | 0, pointing => pointing
  | _ + 1, pointing => UndescribedBySearchAt.at_one pointing.lower

/-- "Some search from a description in `ps` has output `x` by step `t`." -/
def outputBy (Out : List Bool → Nat → List Bool → Prop) (ps : List (List Bool)) (t : Nat)
    (x : List Bool) : Prop :=
  ∃ p, p ∈ ps ∧ ∃ s, 0 ≤ s ∧ s < t + 1 ∧ Out p s x

/-- **`LLPO` for decided families gives the pointing at every length.** At each step some word of
`n` bits has not been output by then (`exists_undescribed`), "not yet output" is decided and
decreasing, and `EitherThroughout.list`, from `eitherThroughout_iff_llpoForDecided`, gives one word
never output. -/
theorem UndescribedBySearchAt.of_llpo (llpo : LLPOForDecided) (n : Nat) :
    UndescribedBySearchAt n :=
  fun Out decided once =>
    match EitherThroughout.list (eitherThroughout_iff_llpoForDecided.mpr llpo)
        (P := fun t x => ¬ outputBy Out (shorter n) t x)
        (fun t x => Decided.not (Decided.exists_mem (l := shorter n)
          (P := fun p => ∃ s, 0 ≤ s ∧ s < t + 1 ∧ Out p s x) fun p _ =>
            Decided.exists_below (M := 0) (U := t + 1) fun s _ _ => decided p s x))
        (fun _ _ silent ⟨p, mem, s, from_, below, out⟩ =>
          silent ⟨p, mem, s, from_, Nat.lt_succ_of_lt below, out⟩)
        (Typicality.courses n)
        (fun t => match exists_undescribed
            (S := fun x p => ∃ s, 0 ≤ s ∧ s < t + 1 ∧ Out p s x) (xs := Typicality.courses n)
            (fun x p => Decided.weakly
              (Decided.exists_below (M := 0) (U := t + 1) fun s _ _ => decided p s x))
            (TypicalRuns.distinct_courses n)
            (fun x x' p _ _ ⟨s, _, _, out⟩ ⟨s', _, _, out'⟩ => once p s s' x x' out out')
            (k := n) (Nat.le_of_eq (Typicality.courses_length n).symm) with
          | ⟨x, mem, silent⟩ =>
            ⟨x, mem, fun ⟨p, memP, found⟩ => silent p (mem_shorter_iff.mp memP) found⟩) with
    | ⟨x, mem, never⟩ => ⟨x, Typicality.mem_courses_iff.mp mem, fun p short t out =>
        never t ⟨p, mem_shorter_iff.mpr short, t, Nat.zero_le t, Nat.lt_succ_self t, out⟩⟩

/-- **Pointing at any one positive length is `LLPO`.** `UndescribedBySearchAt (n + 1)` holds
exactly where every decided family holding at most once fails at every even place or at every
odd place. Forward: pointing at `n + 1` bits gives pointing at one bit
(`UndescribedBySearchAt.at_one`); there the empty description is the only one shorter than one
bit, and its search read off two decided families outputs `[true]` or `[false]`, so pointing to
the word it never outputs is `EitherNever` (`eitherNever_iff_llpoForDecided`). Backward:
`UndescribedBySearchAt.of_llpo`. -/
theorem undescribedBySearchAt_succ_iff (n : Nat) :
    UndescribedBySearchAt (n + 1) ↔ LLPOForDecided :=
  ⟨fun pointing => eitherNever_iff_llpoForDecided.mp fun α β decided decided' apart =>
    match pointing.at_one (twoSearch α β) (twoSearch_decided decided decided')
        (twoSearch_once apart) with
    | ⟨_, len, silent⟩ => match length_one len with
      | .inl yes => .inl fun t holds => silent [] Nat.zero_lt_one t ⟨rfl, .inl ⟨yes, holds⟩⟩
      | .inr no => .inr fun t holds => silent [] Nat.zero_lt_one t ⟨rfl, .inr ⟨no, holds⟩⟩,
   fun llpo => UndescribedBySearchAt.of_llpo llpo (n + 1)⟩

/-- **Pointing at every length is `LLPO`**, a corollary of `undescribedBySearchAt_succ_iff` at one
bit and `UndescribedBySearchAt.of_llpo`. -/
theorem undescribedBySearch_iff_llpoForDecided : UndescribedBySearch ↔ LLPOForDecided :=
  ⟨fun pointing => (undescribedBySearchAt_succ_iff 0).mp (pointing 1),
   fun llpo n => UndescribedBySearchAt.of_llpo llpo n⟩

/-- `UndescribedBySearch` gives `LLPO` in its standard form, for Boolean sequences. -/
theorem UndescribedBySearch.llpo (pointing : UndescribedBySearch) : LLPO :=
  LLPO.of_forDecided (undescribedBySearch_iff_llpoForDecided.mp pointing)

/-- **Without determinism the pointing is refuted, at every positive length.** Dropping the
premise that a description outputs at most one word, the conclusion of
`UndescribedBySearchAt (n + 1)` fails: where the empty description outputs every word at every
step, every word of `n + 1` bits is output by a description shorter than `n + 1` bits. -/
theorem determinism_needed (n : Nat) :
    ¬ ∀ Out : List Bool → Nat → List Bool → Prop, (∀ p t x, Decided (Out p t x)) →
      ∃ x, x.length = n + 1 ∧ ∀ p, p.length < n + 1 → ∀ t, ¬ Out p t x :=
  fun pointing =>
    match pointing (fun p _ _ => p = [])
        (fun p _ _ => match p with
          | [] => .inl rfl
          | _ :: _ => .inr fun same => nomatch same) with
    | ⟨_, _, silent⟩ => silent [] (Nat.succ_pos n) 0 rfl

/-! ## The diagonal in bits -/

/-- **Not all of the first `2 ^ k` gaps of an unfolding completion have codes shorter than `k`.**
For every reading of words as readings, the gaps of the first `2 ^ k` stages of an unfolding
family (`Diagonal.Unfolds`, under a symmetric and transitive sameness whose move `f` moves every
value) are not all read off words shorter than `k` bits. It is
`PacedStock.diagonal_covering_stock_le` with the words shorter than `k` as the stock, where
`Unfolds.gaps_differ` keeps any two gaps apart; the count of words gives the bits. -/
theorem gaps_need_long_codes {A B : Type} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Diagonal.Unfolds same f φ) (moves : Diagonal.Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (read : List Bool → A → B) (k : Nat) :
    ¬ ∀ i, i < 2 ^ k → ∃ p, p.length < k ∧ ∀ x, same (read p x) (Diagonal.gap f (φ i) x) :=
  fun covered => Nat.not_succ_le_self (shorter k).length
    (Eq.subst (motive := fun n => n ≤ (shorter k).length) (shorter_length k).symm
      (PacedStock.diagonal_covering_stock_le U moves symm trans read (shorter k) (2 ^ k)
        fun i lt => match covered i lt with
          | ⟨p, short, reads⟩ => ⟨p, mem_shorter_iff.mpr short, reads⟩))

/-! ## Prediction gives compression -/

/-- The weight of a course under counting weights is one. -/
theorem weight_one : ∀ w, Typicality.weight 1 1 w = 1
  | [] => rfl
  | true :: w => (Nat.one_mul _).trans (weight_one w)
  | false :: w => (Nat.one_mul _).trans (weight_one w)

/-- Under counting weights, the total of `atLeast 1 1 k` over a list is the number of its
members with at least `k` ones. -/
theorem total_atLeast_one (k : Nat) : ∀ ws : List (List Bool),
    total ws (Typicality.atLeast 1 1 k) =
      (ws.filter fun w => decide (k ≤ Typicality.ones w)).length
  | [] => rfl
  | w :: ws => by
    show (if k ≤ Typicality.ones w then Typicality.weight 1 1 w else 0) +
        total ws (Typicality.atLeast 1 1 k) =
      (match decide (k ≤ Typicality.ones w) with
        | true => w :: ws.filter fun w => decide (k ≤ Typicality.ones w)
        | false => ws.filter fun w => decide (k ≤ Typicality.ones w)).length
    cases h : decide (k ≤ Typicality.ones w) with
    | true =>
      exact (congrArg (· + total ws (Typicality.atLeast 1 1 k))
          ((if_pos (of_decide_eq_true h)).trans (weight_one w))).trans
        ((Nat.add_comm 1 _).trans (congrArg (· + 1) (total_atLeast_one k ws)))
    | false =>
      exact (congrArg (· + total ws (Typicality.atLeast 1 1 k))
          (if_neg (of_decide_eq_false h))).trans
        ((Nat.zero_add _).trans (total_atLeast_one k ws))

/-- **Words with at least `k` ones of `n` have codes shorter than `j`**, where
`4 ^ n < 3 ^ k * 2 ^ j`; under fair coins these words are improbable. `Typicality.few_far_ahead`
counts them, times `3 ^ k`, at most `4 ^ n`, so fewer than `2 ^ j`, and `codable_of_lt` codes
them. -/
theorem far_ahead_codable (n k j : Nat) (room : 4 ^ n < 3 ^ k * 2 ^ j) :
    ∃ d : List Bool → Option (List Bool), ∀ w, w.length = n → k ≤ Typicality.ones w →
      ∃ p, p.length < j ∧ d p = some w :=
  have count := Typicality.few_far_ahead k n
  have fewer : ((Typicality.courses n).filter fun w => decide (k ≤ Typicality.ones w)).length <
      2 ^ j :=
    Naturals.lt_of_mul_lt_mul_left (m := 3 ^ k)
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
          (Eq.subst (motive := fun m => m * 3 ^ k ≤ 4 ^ n)
            (total_atLeast_one k (Typicality.courses n)) count))
        room)
  match codable_of_lt _ fewer with
  | ⟨d, codes⟩ => ⟨d, fun w len enough => codes w (ListTests.mem_filter_iff.mpr
      ⟨Typicality.mem_courses_iff.mpr len, decide_eq_true enough⟩)⟩

/-- The right-marks of a record under a predictor: at each step, whether the predictor, reading
the earlier bits, guessed the bit. The newest bit is at the head, as in `Typicality.courses`. -/
def rightMarks (pred : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | b :: w => CoreHelpers.boolEq (pred w) b :: rightMarks pred w

/-- Replaying a predictor over right-marks: where a mark says right, the bit is the guess;
otherwise its opposite. -/
def replay (pred : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | c :: cs => cond c (pred (replay pred cs)) (!pred (replay pred cs)) :: replay pred cs

/-- A guess and whether it was right give back the bit. -/
theorem cond_boolEq : ∀ g b : Bool, cond (CoreHelpers.boolEq g b) g (!g) = b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- A guess and the bit replayed from a mark give back the mark. -/
theorem boolEq_cond : ∀ g c : Bool, CoreHelpers.boolEq g (cond c g (!g)) = c
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- **Replaying the predictor inverts the recoding**, whatever the predictor. -/
theorem replay_rightMarks (pred : List Bool → Bool) : ∀ w, replay pred (rightMarks pred w) = w
  | [] => rfl
  | b :: w => by
    show cond (CoreHelpers.boolEq (pred w) b) (pred (replay pred (rightMarks pred w)))
        (!pred (replay pred (rightMarks pred w))) :: replay pred (rightMarks pred w) = b :: w
    rw [replay_rightMarks pred w]
    exact congrArg (· :: w) (cond_boolEq (pred w) b)

/-- **And the recoding inverts the replay**: every word of marks is the right-marks of one record. -/
theorem rightMarks_replay (pred : List Bool → Bool) : ∀ c, rightMarks pred (replay pred c) = c
  | [] => rfl
  | c :: cs => by
    show CoreHelpers.boolEq (pred (replay pred cs))
        (cond c (pred (replay pred cs)) (!pred (replay pred cs))) ::
          rightMarks pred (replay pred cs) = c :: cs
    rw [rightMarks_replay pred cs]
    exact congrArg (· :: cs) (boolEq_cond (pred (replay pred cs)) c)

theorem rightMarks_length (pred : List Bool → Bool) : ∀ w, (rightMarks pred w).length = w.length
  | [] => rfl
  | _ :: w => congrArg (· + 1) (rightMarks_length pred w)

theorem replay_length (pred : List Bool → Bool) : ∀ c, (replay pred c).length = c.length
  | [] => rfl
  | _ :: cs => congrArg (· + 1) (replay_length pred cs)

/-- **Over the records of `n` bits, every predictor is right at least `k` times on as many records
as have at least `k` ones.** For every predictor reading the earlier bits, the records of `n` bits
that it guesses right at least `k` times are exactly as many as the words of `n` bits with at
least `k` ones: the right-marks recode the records of `n` bits one to one onto the words of `n`
bits (`replay_rightMarks`, `rightMarks_replay`), each way counted by `length_le_of_matched`. Under
fair coins, so, the number of right guesses of every such predictor is distributed as the number
of ones. -/
theorem well_predicted_count (pred : List Bool → Bool) (n k : Nat) :
    ((Typicality.courses n).filter fun w =>
        decide (k ≤ Typicality.ones (rightMarks pred w))).length =
      ((Typicality.courses n).filter fun w => decide (k ≤ Typicality.ones w)).length :=
  Nat.le_antisymm
    (length_le_of_matched (S := fun w v => rightMarks pred w = v)
      (distinct_filter _ (TypicalRuns.distinct_courses n))
      (fun w mem => match ListTests.mem_filter_iff.mp mem with
        | ⟨memC, right⟩ => ⟨rightMarks pred w, ListTests.mem_filter_iff.mpr
            ⟨Typicality.mem_courses_iff.mpr
              ((rightMarks_length pred w).trans (Typicality.mem_courses_iff.mp memC)), right⟩,
            rfl⟩)
      fun w w' _ _ _ same same' => (replay_rightMarks pred w).symm.trans
        ((congrArg (replay pred) (same.trans same'.symm)).trans (replay_rightMarks pred w')))
    (length_le_of_matched (S := fun v w => replay pred v = w)
      (distinct_filter _ (TypicalRuns.distinct_courses n))
      (fun v mem => match ListTests.mem_filter_iff.mp mem with
        | ⟨memC, enough⟩ => ⟨replay pred v, ListTests.mem_filter_iff.mpr
            ⟨Typicality.mem_courses_iff.mpr
              ((replay_length pred v).trans (Typicality.mem_courses_iff.mp memC)),
             Eq.subst (motive := fun u => decide (k ≤ Typicality.ones u) = true)
              (rightMarks_replay pred v).symm enough⟩, rfl⟩)
      fun v v' _ _ _ same same' => (rightMarks_replay pred v).symm.trans
        ((congrArg (rightMarks pred) (same.trans same'.symm)).trans (rightMarks_replay pred v')))

/-- **Few records are guessed right often, by any predictor.** For every predictor reading the
earlier bits, the records of `n` bits it guesses right at least `k` times number, times `3 ^ k`,
at most `4 ^ n`: `well_predicted_count` and `Typicality.few_far_ahead`. -/
theorem few_well_predicted (pred : List Bool → Bool) (n k : Nat) :
    ((Typicality.courses n).filter fun w =>
        decide (k ≤ Typicality.ones (rightMarks pred w))).length * 3 ^ k ≤ 4 ^ n :=
  Eq.subst (motive := fun m => m * 3 ^ k ≤ 4 ^ n)
    ((total_atLeast_one k (Typicality.courses n)).trans (well_predicted_count pred n k).symm)
    (Typicality.few_far_ahead k n)

/-- **A record that a predictor often guesses has a short code.** For every predictor reading the
earlier bits, where `4 ^ n < 3 ^ k * 2 ^ j`, every record of `n` bits that the predictor guesses
right at least `k` times has a code shorter than `j` bits: code its right-marks
(`far_ahead_codable`) and decode by replaying the predictor (`replay_rightMarks`). Read the other
way, a record of `n` bits with no description shorter than `j` under this code is guessed right by
the predictor fewer than `k` times. -/
theorem predicted_codable (pred : List Bool → Bool) (n k j : Nat) (room : 4 ^ n < 3 ^ k * 2 ^ j) :
    ∃ d : List Bool → Option (List Bool), ∀ w, w.length = n →
      k ≤ Typicality.ones (rightMarks pred w) → ∃ p, p.length < j ∧ d p = some w :=
  match far_ahead_codable n k j room with
  | ⟨d, codes⟩ => ⟨fun p => (d p).map (replay pred), fun w len enough =>
      match codes (rightMarks pred w) ((rightMarks_length pred w).trans len) enough with
      | ⟨p, short, says⟩ => ⟨p, short,
          (congrArg (Option.map (replay pred)) says).trans
            (congrArg some (replay_rightMarks pred w))⟩⟩

/-- Under the predictor that always guesses `true`, the right-marks are the record itself, so
`far_ahead_codable` is `predicted_codable` at that predictor and `well_predicted_count` holds
there with both sides the same list. -/
theorem rightMarks_true : ∀ w, rightMarks (fun _ => true) w = w
  | [] => rfl
  | true :: w => congrArg (true :: ·) (rightMarks_true w)
  | false :: w => congrArg (false :: ·) (rightMarks_true w)

/-! ## Tests

Tests that could fail are the counts (`shorter_length`, `well_predicted_count`), the calibration
(`undescribedBySearchAt_succ_iff`, `undescribed_iff_weakly`) and the premise tests below
(`repeated_member_breaks_count`, `shared_description_breaks_count`, `once_not_necessary`,
`determinism_needed`, `peeking_breaks_count`). The checks marked as such instantiate theorems
already proved for every `k`; they show the theorems are not vacuous, nothing more. -/

/-- **Check (T2, non-vacuity).** The four words of two bits have no code shorter than two bits,
through `forced_iff_more` with the three words shorter than two bits as the earlier list. -/
theorem four_not_codable : ¬ ∃ d : List Bool → Option (List Bool),
    ∀ x, x ∈ Typicality.courses 2 → ∃ p, p.length < 2 ∧ d p = some x :=
  fun ⟨d, codes⟩ =>
    (forced_iff_more (distinct_shorter 2) (TypicalRuns.distinct_courses 2)).mpr
      (Nat.le_of_eq ((shorter_length 2).trans (Typicality.courses_length 2).symm))
      (fun p x => d p = some x) (fun _ _ _ says says' => Option.some.inj (says.symm.trans says'))
      fun x mem => match codes x mem with
        | ⟨p, short, says⟩ => ⟨p, mem_shorter_iff.mpr short, says⟩

/-- **Check (T2, non-vacuity).** Three words of two bits have a code shorter than two bits,
through `codable_of_lt`. -/
theorem three_codable : ∃ d : List Bool → Option (List Bool),
    ∀ x, x ∈ [[true, true], [true, false], [false, true]] → ∃ p, p.length < 2 ∧ d p = some x :=
  codable_of_lt _ (Nat.lt_succ_self 3)

/-- **Test (premise of `few_short_descriptions`: no repetition).** With a member listed twice, each
described by the empty word and no word describing two different things, the list of two is not
below `2 ^ 1`. -/
theorem repeated_member_breaks_count :
    (∀ x, x ∈ [true, true] → ∃ p : List Bool, p.length < 1 ∧ p = []) ∧
      (∀ x x' (p : List Bool), x ∈ [true, true] → x' ∈ [true, true] → p = [] → p = [] →
        x = x') ∧ ¬ [true, true].length < 2 ^ 1 :=
  have only : ∀ x, x ∈ [true, true] → x = true := fun _ mem => match mem_cons_cases mem with
    | .inl same => same
    | .inr mem => match mem_cons_cases mem with
      | .inl same => same
      | .inr nothing => absurd nothing ListTests.not_mem_nil
  ⟨fun _ _ => ⟨[], Nat.zero_lt_one, rfl⟩,
   fun x x' _ mem mem' _ _ => (only x mem).trans (only x' mem').symm,
   Nat.lt_irrefl 2⟩

/-- **Test (premise of `few_short_descriptions`: one description, one thing).** Two different
things both described by the empty word: the list is without repetition and described, and not
below `2 ^ 1`. -/
theorem shared_description_breaks_count :
    Distinct [true, false] ∧ (∀ x, x ∈ [true, false] → ∃ p : List Bool, p.length < 1 ∧ p = []) ∧
      ¬ [true, false].length < 2 ^ 1 :=
  ⟨distinct_bools, fun _ _ => ⟨[], Nat.zero_lt_one, rfl⟩, Nat.lt_irrefl 2⟩

/-- A list of truth values without repetition has at most two members. -/
theorem at_most_two {xs : List Bool} (distinct : Distinct xs) : xs.length ≤ 2 :=
  length_le_of_matched (m := [true, false]) (S := fun x y => x = y) distinct
    (fun x _ => match x with
      | true => ⟨true, .head _, rfl⟩
      | false => ⟨false, .tail _ (.head _), rfl⟩)
    fun _ _ _ _ _ same same' => same.trans same'.symm

/-- **Test (`once` is not necessary at the words shorter than `k`).** Over the two truth values,
let `[true]` describe both and no other word describe anything. The premise `once` of
`few_short_descriptions` fails, yet its conclusion holds at every list and `k`: a described member
needs `k ≥ 2`, and a list of truth values without repetition has at most two members. -/
theorem once_not_necessary :
    (∀ (xs : List Bool) (k : Nat), Distinct xs →
        (∀ x, x ∈ xs → ∃ p : List Bool, p.length < k ∧ p = [true]) → xs.length < 2 ^ k) ∧
      ¬ ∀ x x' (p : List Bool), x ∈ [true, false] → x' ∈ [true, false] → p = [true] →
        p = [true] → x = x' :=
  ⟨fun xs k distinct described => match xs, distinct, described with
    | [], _, _ => Naturals.two_pow_pos k
    | x :: rest, distinct, described => match described x (.head rest) with
      | ⟨_, short, same⟩ =>
        have two : 2 ≤ k := Eq.subst (motive := fun p : List Bool => p.length < k) same short
        Nat.lt_of_le_of_lt (at_most_two distinct)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
            (Nat.pow_le_pow_right (Nat.succ_pos 1) two)),
   fun once => Bool.noConfusion (once true false [true] (.head _) (.tail _ (.head _)) rfl rfl)⟩

/-- **Check (T5, non-vacuity).** The gaps of the first two stages of `Diagonal.unfolding` are not
both read off the empty word, under any reading: `gaps_need_long_codes` at the stock unfolding. -/
theorem first_two_gaps_need_a_bit (read : List Bool → Nat → Bool) :
    ¬ ∀ i, i < 2 ^ 1 → ∃ p, p.length < 1 ∧
      ∀ x, read p x = Diagonal.gap (fun b => !b) (Diagonal.unfolding i) x :=
  gaps_need_long_codes Diagonal.unfolding_unfolds Diagonal.flip_moves (fun _ _ same => same.symm)
    (fun _ _ _ same same' => same.trans same') read 1

/-- **Example (the bound attained, by `codable_of_lt`; the diagonal plays no part).** The gaps of
the first `2 ^ k - 1` stages of `Diagonal.unfolding` are read off words shorter than `k` under one
reading. -/
theorem unfolding_gaps_codable (k : Nat) : ∃ read : List Bool → Nat → Bool,
    ∀ i, i + 1 < 2 ^ k → ∃ p, p.length < k ∧
      ∀ x, read p x = Diagonal.gap (fun b => !b) (Diagonal.unfolding i) x :=
  match codable_of_lt ((Undecided.upto (shorter k).length).map fun i =>
      Diagonal.gap (fun b => !b) (Diagonal.unfolding i))
      (Eq.subst (motive := fun n => n < 2 ^ k)
        ((PacedStock.upto_length (shorter k).length).symm.trans (length_map _ _).symm)
        (shorter_lt k)) with
  | ⟨d, codes⟩ => ⟨fun p x => (d p).elim false fun g => g x, fun i lt =>
      match codes _ (ListTests.mem_map_of (Undecided.mem_upto
          (Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun n => i + 1 < n) (shorter_length k).symm
            lt)))) with
      | ⟨p, short, says⟩ => ⟨p, short, fun x =>
          congrArg (fun o : Option (Nat → Bool) => o.elim false fun g => g x) says⟩⟩

/-- The predictor that repeats the latest bit, `false` before any. -/
def repeatLast : List Bool → Bool
  | [] => false
  | b :: _ => b

/-- **Check (T5b, non-vacuity).** Under `repeatLast` the right-marks are not the record (on
`[true, true, true]` they are `[true, true, false]`), and replaying it returns every word of three
bits (`replay_rightMarks`). -/
theorem repeatLast_round_trip :
    rightMarks repeatLast [true, true, true] = [true, true, false] ∧
      ∀ w, w ∈ Typicality.courses 3 → replay repeatLast (rightMarks repeatLast w) = w :=
  ⟨rfl, fun w _ => replay_rightMarks repeatLast w⟩

/-- Right-marks under a predictor that also reads the bit it guesses. -/
def peekMarks (pred : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | b :: w => CoreHelpers.boolEq (pred (b :: w)) b :: peekMarks pred w

/-- **Test (premise of `well_predicted_count`: the guess reads only the earlier bits).** Read with
the bit it guesses, `repeatLast` guesses both words of one bit right once, while one word of one
bit has a one; so the equality of `well_predicted_count` fails for a predictor that peeks. -/
theorem peeking_breaks_count :
    ((Typicality.courses 1).filter fun w =>
        decide (1 ≤ Typicality.ones (peekMarks repeatLast w))).length = 2 ∧
      ((Typicality.courses 1).filter fun w => decide (1 ≤ Typicality.ones w)).length = 1 :=
  ⟨rfl, rfl⟩

end ShortDescriptions

end Becoming
