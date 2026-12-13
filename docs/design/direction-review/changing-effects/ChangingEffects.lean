import TwoReadings

/-!
How an earlier history changes what a *later* difference can do.
The repertoire of operations and the tests are fixed. Every operation
word runs, including repetitions. We compare all common continuations.
-/
namespace ChangingEffects

open TwoReadings Dao.Core.Continuation

variable {S A C : Type} {step : S → A → S} {ask : C → S → Prop} {s : S}

def before (p : List A) : Nat → List A → List A
  | 0, w => w
  | n + 1, w => p ++ before p n w

private theorem concat (p : List A) (i j : Nat) (u : List A) :
    before p (i+j) u = before p i (before p j u) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add, before, ih]; rfl

private theorem suffix (p : List A) (i : Nat) (u : List A) :
    before p i [] ++ u = before p i u := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [before, List.append_assoc, ih]

local notation "E" => asRecord step ask s

private theorem later {a b : List A} (h : E a b) (w : List A) :
    E (a ++ w) (b ++ w) := by
  induction w generalizing a b with
  | nil => simpa only [List.append_nil] using h
  | cons x w ih =>
    have eh : E (a ++ [x]) (b ++ [x]) := by
      unfold asRecord
      rw [List.foldl_append, List.foldl_append]
      exact sameStep h x
    simpa only [List.append_assoc, List.singleton_append] using ih eh

def lost (step : S → A → S) (ask : C → S → Prop) (s : S) (p a b : List A) :=
  ¬ asRecord step ask s a b ∧ asRecord step ask s (p ++ a) (p ++ b)

local notation "L" => lost step ask s

/-- At least one of the two procedures is sensitive to *when* p happens. -/
theorem orderMatters {p u v : List A} (old : E u v)
    (new : ¬ E (p ++ u) (p ++ v)) :
    ¬ (E (p ++ u) (u ++ p) ∧ E (p ++ v) (v ++ p)) := by
  rintro ⟨eu, ev⟩
  exact new fun q => (eu q).trans (((later old p) q).trans (ev q).symm)

/-- Work back only along the observed finite chain. The witness is bounded
by the number of copies, without estimating the entire state space. -/
private theorem descend (p a b : List A) (n : Nat)
    (e : E (before p n a) (before p n b)) :
    E a b ∨ ∃ r < n, L p (before p r a) (before p r b) := by
  induction n with
  | zero => exact Or.inl e
  | succ n ih =>
    by_cases h : E (before p n a) (before p n b)
    · rcases ih h with same | ⟨r,lt,hits⟩
      · exact Or.inl same
      · exact Or.inr ⟨r, Nat.lt_succ_of_lt lt, hits⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h, e⟩

/-- A new distinction under prefix p plus a single repetition in the
observable p-orbit forces a lost distinction under *that same prefix*.
If the collision is i versus i+k+1, only pure powers below i+k+1
or the original pair shifted by one through k copies are needed. -/
theorem exchange {p u v : List A} (old : E u v)
    (new : ¬ E (p ++ u) (p ++ v)) {i k : Nat}
    (repeatAt : E (before p i []) (before p (i+(k+1)) [])) :
    (∃ r < i, L p (before p r []) (before p (r+(k+1)) [])) ∨
    (∃ r < k, L p (before p (r+1) u) (before p (r+1) v)) := by
  rw [concat] at repeatAt
  rcases descend p [] (before p (k+1) []) i repeatAt with back | ⟨r,hr,h⟩
  · have eu := later back u
    have ev := later back v
    rw [List.nil_append, suffix, concat p k 1] at eu ev
    have same : E (before p k (p ++ u)) (before p k (p ++ v)) :=
      fun q => (eu q).symm.trans ((old q).trans (ev q))
    rcases descend p (p ++ u) (p ++ v) k same with h | ⟨r,hr,h⟩
    · exact False.elim (new h)
    · right
      refine ⟨r,hr,?_⟩
      rw [concat p r 1, concat p r 1]
      exact h
  · left
    exact ⟨r,hr,by rw [concat p r (k+1)]; exact h⟩

/-- It is enough to have a finite list of possible observable codes along
this one orbit. Codes may distinguish more states than necessary. -/
theorem finiteOrbit {p u v : List A} (old : E u v)
    (new : ¬ E (p ++ u) (p ++ v))
    {X : Type} (states : List X) (code : Nat → X)
    (covers : ∀ n, n ≤ states.length → code n ∈ states)
    (sound : ∀ i j, code i = code j → E (before p i []) (before p j [])) :
    ∃ a b, L p a b := by
  obtain ⟨i,j,lt,_,same⟩ := Dao.Core.Arithmetic.revisitsWithin states code covers
  obtain ⟨k,eq⟩ := Dao.Core.Arithmetic.leDest lt
  rw [eq, Nat.succ_add, ← Nat.add_succ] at same
  rcases exchange old new (sound _ _ same) with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> exact ⟨_,_,h⟩

#print axioms orderMatters
#print axioms exchange
#print axioms finiteOrbit

end ChangingEffects
