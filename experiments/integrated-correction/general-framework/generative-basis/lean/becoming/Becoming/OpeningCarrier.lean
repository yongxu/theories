import Becoming.Prelude

/-!
# Every carrier of an opening takes arbitrarily many values

Suppose each admission persists on a tail, some later admission exceeds every snapshot
there, and equal carrier values carry later admissions back. For every `n` the carrier
then has `n` pairwise distinct values between the start of the tail and a common later
step. The proof adds one fresh value at a time using `preimage_of_mem_map`.
-/

namespace Becoming

/-- The carrier takes arbitrarily many distinct values. The steps can be supplied in any order. -/
def UnboundedCarrierValues {V : Type} (read : Nat → V) : Prop :=
  ∀ n, ∃ ss : List Nat, ss.length = n ∧ Distinct (ss.map read)

/-- On a tail where admissions persist and a new admission follows every step, suppose
equal carrier values carry later admissions back. For every n there are n steps of that
tail with pairwise distinct carrier values, all at or before a common later step. -/
theorem distinct_carrier_values_of_opening {X V : Type} {T : Nat} {Q : Nat → X → Prop}
    {read : Nat → V} (retain : ∀ s t, T ≤ s → s ≤ t → ∀ x, Q s x → Q t x)
    (opens : ∀ s, T ≤ s → ∃ t, s ≤ t ∧ ∃ x, Q t x ∧ ¬ Q s x)
    (reads : ∀ s t, T ≤ s → s ≤ t → read s = read t → ∀ x, Q t x → Q s x) :
    ∀ n, ∃ ss : List Nat, ∃ S, T ≤ S ∧ ss.length = n ∧
      (∀ s, s ∈ ss → T ≤ s ∧ s ≤ S) ∧ Distinct (ss.map read)
  | 0 => ⟨[], T, Nat.le_refl T, rfl, (fun _ mem => nomatch mem), trivial⟩
  | n + 1 => by
    obtain ⟨ss, S, fromT, length, within, distinct⟩ :=
      distinct_carrier_values_of_opening retain opens reads n
    obtain ⟨U, later, x, after, before⟩ := opens S fromT
    exact ⟨U :: ss, U, Nat.le_trans fromT later, congrArg Nat.succ length,
      fun s mem => match mem_cons_cases mem with
        | .inl same => ⟨Nat.le_trans (Nat.le_trans fromT later) (Nat.le_of_eq same.symm), Nat.le_of_eq same⟩
        | .inr prev => ⟨(within s prev).1, Nat.le_trans (within s prev).2 later⟩,
      ⟨fun mem => match preimage_of_mem_map mem with
        | ⟨s, prev, same⟩ =>
          before (retain s S (within s prev).1 (within s prev).2 x
            (reads s U (within s prev).1 (Nat.le_trans (within s prev).2 later) same x after)),
       distinct⟩⟩

/-- A bounded list of n steps with distinct readings for each n, as given by the
carrier law on any tail from T, exhibits arbitrarily many values of the carrier. -/
theorem UnboundedCarrierValues.of_distinct_steps {V : Type} {read : Nat → V} {T : Nat}
    (steps : ∀ n, ∃ ss : List Nat, ∃ S, T ≤ S ∧ ss.length = n ∧
      (∀ s, s ∈ ss → T ≤ s ∧ s ≤ S) ∧ Distinct (ss.map read)) :
    UnboundedCarrierValues read :=
  fun n => match steps n with
  | ⟨ss, _, _, len, _, distinct⟩ => ⟨ss, len, distinct⟩

end Becoming
