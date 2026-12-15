import Outing
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Max

/-! The learned values may be quite arbitrary. Only what the decision
    can distinguish about them matters here. -/
set_option autoImplicit false
namespace Meeting
variable {P : Type} {V : Type} [LinearOrder V]

def Top (score : P → P → V) (f : P → P) :=
  ∀ i, f i ≠ i ∧ ∀ j, j ≠ i → j ≠ f i → score i j < score i (f i)

/-- The actual tie breaker (smaller destination first) can be implemented
    by a *symmetric* priority. M is strictly larger than every identifier. -/
def priority (M : ℤ) (s i j : ℤ) := M*s - (i+j)

theorem priorityOrder (M a b i j k : ℤ) (hj : 0 ≤ j) (hk : 0 ≤ k) (uj : j < M)
    (uk : k < M) :
    priority M a i j < priority M b i k ↔ a < b ∨ a = b ∧ k < j := by
  unfold priority
  have step (x y : ℤ) (lt : x < y) : M*x + M ≤ M*y := by
    have h := Int.mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega) (show 0 ≤ M by omega)
    simpa [Int.mul_add] using h
  rcases lt_trichotomy a b with h|h|h
  · have := step a b h
    omega
  · rw [h]; omega
  · have := step b a h
    omega

theorem reciprocal [Fintype P] [Nonempty P] {s : P → P → V} {f : P → P}
    (symm : ∀ i j, s i j = s j i) (pick : Top s f) :
    ∃ i, f (f i) = i := by
  obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ (fun i => s i (f i))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  by_contra ne
  have gain := (pick (f i)).2 i (Ne.symm (pick i).1) (Ne.symm ne)
  rw [symm (f i) i] at gain
  exact (not_lt.mpr (top (f i) (Finset.mem_univ _))) gain

/-- This failure is forced for any symmetric strict scores, not evidence
    about a particular learner or its training quality. -/
theorem topFails [Fintype P] [Nontrivial P] {s : P → P → V} {f : P → P}
    (third : ∀ i j : P, ∃ k, k ≠ i ∧ k ≠ j)
    (symm : ∀ i j, s i j = s j i) (pick : Top s f) : ¬ Robust (visits f) := by
  obtain ⟨i,two⟩ := reciprocal symm pick
  obtain ⟨k,ki,kj⟩ := third i (f i)
  have only (u : P) (r : Follows f i u) : u = i ∨ u = f i := by
    induction r with
    | start => exact Or.inl rfl
    | next _ ih =>
      rcases ih with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl two
  intro h
  exact (only k ((robustIffOrbit f).mp h i k)).elim ki kj

/-- A single revised score and a best remaining alternative. -/
def prefer (new fallback : P) (score rival : V) :=
  if rival < score then new else fallback

theorem changeIff (x y : P) (ne : x ≠ y) (old fresh rival : V) :
    prefer x y old rival ≠ prefer x y fresh rival ↔
    (old ≤ rival ∧ rival < fresh) ∨ (fresh ≤ rival ∧ rival < old) := by
  unfold prefer
  by_cases a : rival < old <;> by_cases b : rival < fresh <;>
    simp [a,b,ne,Ne.symm ne,← not_lt]

/-- All decisions are taken from past evidence. If neither score crosses
    any comparison, no subsequent appointment can distinguish the updates. -/
theorem unchanged {J : Type} (v : (P → P) → P → J → Prop)
    (candidate other : P → P) (old fresh rival : P → V)
    (side : ∀ i, rival i < old i ↔ rival i < fresh i) :
    let select := fun score i => prefer (candidate i) (other i) (score i) (rival i)
    ∀ t a b, Can (lose (v (select old)) t) a b ↔ Can (lose (v (select fresh)) t) a b := by
  intro select
  have eq : select old = select fresh := by
    funext i
    simp only [select,prefer,side]
  rw [eq]
  exact fun _ _ _ => Iff.rfl

/-- Passing the right slot and passing the downstream review are distinct.
    Review is clock independent conditional on meeting; it may fail. -/
theorem usableIff {J : Type} (v : P → J → Prop) (a b : P) (review : Prop) :
    Dao.Core.Observation.Response.Shared (fun _ => True) (file v)
      (fun s slot => meet a b s slot ∧ review) ↔ (∃ n, Route v a b n) ∧ review := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨transmission.mp ⟨f,fun s _ => (h s trivial).1⟩,
      (h ⟨fun _ => false,fun _ => false⟩ trivial).2⟩
  · rintro ⟨r,yes⟩
    obtain ⟨f,h⟩ := transmission.mpr r
    exact ⟨f,fun s _ => ⟨h s trivial,yes⟩⟩

end Meeting
