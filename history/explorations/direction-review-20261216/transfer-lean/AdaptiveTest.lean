/-!
# One-bit tests of a universal claim

A single unknown situation responds to each query. Queries may depend
on all previous answers, newest first. At every situation satisfying
the claim, every query returns true. No restriction is put on replies
outside it. The claim has at least one instance.
-/

namespace AdaptiveTest

universe u v
variable {S : Type u} {X : Type v}
  (reply : S → X → Bool) (claim : S → Prop) (ask : List Bool → X)

def history (s : S) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let past := history s n
    reply s (ask past) :: past

def path (j : Nat) := ask (List.replicate j true)

def Decides (n : Nat) :=
  ∃ judge : List Bool → Bool, ∀ s, judge (history reply ask s n) = true ↔ claim s

def Covers (w : Nat → X) (n : Nat) :=
  ∀ s, (∀ j, j < n → reply s (w j) = true) → claim s

theorem pathIff (s : S) (n : Nat) :
    history reply ask s n = List.replicate n true ↔
      ∀ j, j < n → reply s (path ask j) = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ => rfl⟩
  | succ k ih =>
    rw [history,List.replicate_succ]
    constructor
    · intro eq j hj
      have both := List.cons.inj eq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | same
      · exact ih.mp both.2 j lt
      · rw [same,path,← both.2]
        exact both.1
    · intro yes
      have h := ih.mpr fun j hj => yes j (Nat.lt_succ_of_lt hj)
      rw [h]
      exact congrArg (fun b => b :: List.replicate k true) (yes k (Nat.lt_succ_self _))

/-- Any successful adaptive procedure can be replaced, at the same
worst-case budget, by its fixed sequence on the all-true branch. -/
theorem decidesIff (real : ∃ s, claim s)
    (honest : ∀ s, claim s → ∀ x, reply s x = true) (n : Nat) :
    Decides reply claim ask n ↔ Covers reply claim (path ask) n := by
  constructor
  · rintro ⟨judge,correct⟩ s passed
    obtain ⟨a,good⟩ := real
    apply (correct s).mp
    have yes := (correct a).mpr good
    rw [(pathIff reply ask s n).mpr passed,
      ← (pathIff reply ask a n).mpr (fun _ _ => honest a good _)]
    exact yes
  · intro enough
    refine ⟨fun answers => decide (answers = List.replicate n true),fun s => ?_⟩
    exact ⟨fun yes => enough s ((pathIff reply ask s n).mp (of_decide_eq_true yes)),
      fun good => decide_eq_true ((pathIff reply ask s n).mpr (fun _ _ => honest s good _))⟩

def fixed (w : Nat → X) (past : List Bool) := w past.length

theorem scheduled (w : Nat → X) (j : Nat) : path (fixed w) j = w j := by
  apply congrArg w
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ]
    exact congrArg Nat.succ ih

theorem fixedIff (real : ∃ s, claim s)
    (honest : ∀ s, claim s → ∀ x, reply s x = true) (w : Nat → X) (n : Nat) :
    Decides reply claim (fixed w) n ↔ Covers reply claim w n := by
  apply (decidesIff reply claim _ real honest n).trans
  exact ⟨fun h s all => h s fun j lt => (scheduled w j).symm ▸ all j lt,
    fun h s all => h s fun j lt => (scheduled w j) ▸ all j lt⟩

#print axioms pathIff
#print axioms decidesIff
#print axioms scheduled
#print axioms fixedIff

end AdaptiveTest
