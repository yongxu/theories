import Becoming.Prelude

/-!
# Core Kernel I — Lawvere Cartesian Diagonal Core (`Becoming.Kernel.Diagonal`)

AI-written (Core Kernel I, 28 November 2026). Pure `0`-axiom, `Init`-only Lawvere diagonal nucleus
depending solely on `Becoming.Prelude`, strictly separated from finite pigeonhole counting (which
lives in `Becoming.Kernel.FiniteCounting`).

Formalizes:
* **The diagonal gap (`Says`, `gap`, `Moves`, `gap_unsaid`, `fixed_of_complete`, `Says.congr`):**
  For any family `ψ : A → A → B`, equivalence/likeness relation `same : B → B → Prop`, and
  fixed-point-free endomap `f : B → B`, no index `a : A` says `gap f ψ := fun x => f (ψ x x)`.
* **Claims (`moves_not`, `claims_incomplete`, `claims_gap`):**
  No claim is equivalent to its negation, so no `A`-indexed family of predicates `A → A → Prop`
  realizes every predicate on `A`.
* **Exact completeness boundary (`alike_of_complete`, `complete_of_alike`, `complete_iff_alike`):**
  Under equality, a self-indexed family says every reading iff `B` has at most one element.
* **Open completion unfolding (`Unfolds`, `Unfolds.keeps_on`, `Unfolds.incomplete`,
  `Unfolds.gap_new`, `Unfolds.gaps_differ`, `Unfolds.never_returns`):**
  Iteratively adjoining each stage's diagonal gap never closes, generates pairwise distinct gaps,
  and never returns to an earlier expressive scope, inhabited constructively by `unfolding`.
-/

namespace Becoming.Kernel.Diagonal

universe u v

variable {A : Type u} {B : Type v}

/-! ## 1. Lawvere Diagonal Gap -/

/-- Some member `a : A` says `g : A → B`: `ψ a x` is alike to `g x` at every `x : A`. -/
def Says (same : B → B → Prop) (ψ : A → A → B) (g : A → B) : Prop :=
  ∃ a, ∀ x, same (ψ a x) (g x)

/-- The diagonal gap of `ψ` under `f`: each member's self-reading shifted by `f`. -/
def gap (f : B → B) (ψ : A → A → B) (x : A) : B :=
  f (ψ x x)

/-- `f` has no fixed point up to `same`: no `b : B` is alike to `f b`. -/
def Moves (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ b, ¬ same b (f b)

/-- **Lawvere Gap Theorem (`gap_unsaid`):** no member of `ψ` says `gap f ψ` whenever `f` moves every value. -/
theorem gap_unsaid {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) :=
  fun ⟨a, h⟩ => moves (ψ a a) (h a)

/-- **Lawvere Fixed-Point Theorem (`fixed_of_complete`):** if `ψ` says every reading `A → B`,
every endomap `f : B → B` has a value alike to its image. -/
theorem fixed_of_complete {same : B → B → Prop} (ψ : A → A → B) (all : ∀ g, Says same ψ g)
    (f : B → B) : ∃ b, same b (f b) :=
  match all (gap f ψ) with
  | ⟨a, h⟩ => ⟨ψ a a, h a⟩

/-- Saying transfers across pointwise-alike readings when `same` is transitive. -/
theorem Says.congr {same : B → B → Prop}
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    {ψ : A → A → B} {g g' : A → B} (h : Says same ψ g) (e : ∀ x, same (g x) (g' x)) :
    Says same ψ g' :=
  match h with
  | ⟨a, ha⟩ => ⟨a, fun x => trans _ _ _ (ha x) (e x)⟩

/-! ## 2. Claims (Prop-Valued Self-Reference) -/

/-- No proposition is logically equivalent to its negation. -/
theorem moves_not : Moves Iff Not :=
  fun P h =>
    have np : ¬ P := fun p => h.mp p p
    np (h.mpr np)

/-- No `A`-indexed family of predicates realizes every predicate on `A`. -/
theorem claims_incomplete (ψ : A → A → Prop) : ¬ ∀ g : A → Prop, Says Iff ψ g :=
  fun all => match fixed_of_complete ψ all Not with
    | ⟨P, h⟩ => moves_not P h

/-- No member realizes the diagonal predicate `fun x => ¬ ψ x x`. -/
theorem claims_gap (ψ : A → A → Prop) : ¬ Says Iff ψ (fun x => ¬ ψ x x) :=
  gap_unsaid moves_not ψ

/-! ## 3. Exact Completeness Characterization -/

/-- Where equality with `b` is decided, a complete family collapses all values of `B` to `b`. -/
theorem alike_of_complete (ψ : A → A → B) (all : ∀ g, Says Eq ψ g) (b b' : B)
    (decided : ∀ x : B, Decidable (x = b)) : b' = b :=
  match fixed_of_complete ψ all (fun x => match decided x with
      | isTrue _ => b'
      | isFalse _ => b) with
  | ⟨x, fixed⟩ => by
    revert fixed
    cases decided x with
    | isTrue same => exact fun fixed => fixed.symm.trans same
    | isFalse differ => exact fun fixed => absurd fixed differ

/-- Where all values of `B` coincide, one constant family says every reading. -/
theorem complete_of_alike (a₀ : A) (b₀ : B) (alike : ∀ b b' : B, b = b') :
    ∃ ψ : A → A → B, ∀ g, Says Eq ψ g :=
  ⟨fun _ _ => b₀, fun g => ⟨a₀, fun x => alike b₀ (g x)⟩⟩

/-- A self-indexed family says every reading under equality iff `B` is subsingleton. -/
theorem complete_iff_alike [DecidableEq B] (a₀ : A) (b₀ : B) :
    (∃ ψ : A → A → B, ∀ g, Says Eq ψ g) ↔ ∀ b b' : B, b = b' :=
  ⟨fun ⟨ψ, all⟩ b b' => alike_of_complete ψ all b' b (fun x => decEq x b'),
   complete_of_alike a₀ b₀⟩

/-! ## 4. Open Diagonal Unfolding -/

/-- A sequence of families that retains everything said so far and adjoins each stage's diagonal gap. -/
structure Unfolds (same : B → B → Prop) (f : B → B) (φ : Nat → A → A → B) : Prop where
  keeps : ∀ n g, Says same (φ n) g → Says same (φ (n + 1)) g
  chases : ∀ n, Says same (φ (n + 1)) (gap f (φ n))

section Unfolding

variable {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}

/-- Monotonicity of expressive scope across `k` stages of an unfolding. -/
theorem Unfolds.keeps_on (U : Unfolds same f φ) {g : A → B} :
    ∀ n k, Says same (φ n) g → Says same (φ (n + k)) g
  | _, 0, h => h
  | n, k + 1, h => U.keeps (n + k) g (U.keeps_on n k h)

/-- Every stage `n` remains incomplete, missing its own diagonal gap. -/
theorem Unfolds.incomplete (_ : Unfolds same f φ) (moves : Moves same f) (n : Nat) :
    ¬ Says same (φ n) (gap f (φ n)) :=
  gap_unsaid moves (φ n)

/-- Stage `m + k`'s diagonal gap is unsaid at every earlier stage `m`. -/
theorem Unfolds.gap_new (U : Unfolds same f φ) (moves : Moves same f) (m k : Nat) :
    ¬ Says same (φ m) (gap f (φ (m + k))) :=
  fun h => gap_unsaid moves (φ (m + k)) (U.keeps_on m k h)

/-- Any two gaps at distinct stages are non-alike. -/
theorem Unfolds.gaps_differ (U : Unfolds same f φ) (moves : Moves same f)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'') (m k : Nat) :
    ¬ ∀ x, same (gap f (φ m) x) (gap f (φ (m + 1 + k)) x) :=
  fun e => gap_unsaid moves (φ (m + 1 + k)) ((U.keeps_on (m + 1) k (U.chases m)).congr trans e)

/-- No later stage of an unfolding returns to the expressive scope of an earlier stage. -/
theorem Unfolds.never_returns (U : Unfolds same f φ) (moves : Moves same f) (n k : Nat) :
    ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g :=
  fun back => gap_unsaid moves (φ n) (back _ (U.keeps_on (n + 1) k (U.chases n)))

end Unfolding

/-! ## 5. Constructive Non-Vacuity Witness -/

/-- Constructive boolean unfolding on `Nat`: stage `n + 1` assigns slot `n + 1` to stage `n`'s gap. -/
def unfolding : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, x => if a = n + 1 then !(unfolding n x x) else unfolding n a x

theorem unfolding_fresh : ∀ n a, n < a → ∀ x, unfolding n a x = false
  | 0, _, _, _ => rfl
  | n + 1, a, h, x => by
    have ne : a ≠ n + 1 := fun e => Nat.lt_irrefl (n + 1) (e ▸ h)
    show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = false
    exact (if_neg ne).trans (unfolding_fresh n a (Nat.lt_of_succ_lt h) x)

theorem unfolding_zero : ∀ n x, unfolding n 0 x = false
  | 0, _ => rfl
  | n + 1, x => by
    show (if (0 : Nat) = n + 1 then !(unfolding n x x) else unfolding n 0 x) = false
    exact (if_neg (fun e : (0 : Nat) = n + 1 => nomatch e)).trans (unfolding_zero n x)

theorem flip_moves : Moves (@Eq Bool) (fun b => !b)
  | true => fun h => nomatch h
  | false => fun h => nomatch h

/-- `unfolding` witnesses `Unfolds Eq (!·)` constructively. -/
theorem unfolding_unfolds : Unfolds Eq (fun b => !b) unfolding where
  keeps n g := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue e => ⟨0, fun x => (unfolding_zero (n + 1) x).trans
        ((unfolding_fresh n a (e ▸ Nat.lt_succ_self n) x).symm.trans (ha x))⟩
    | isFalse ne => ⟨a, fun x => by
        show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = g x
        exact (if_neg ne).trans (ha x)⟩
  chases n := ⟨n + 1, fun x => by
    show (if n + 1 = n + 1 then !(unfolding n x x) else unfolding n (n + 1) x) = !(unfolding n x x)
    exact if_pos rfl⟩

end Becoming.Kernel.Diagonal
