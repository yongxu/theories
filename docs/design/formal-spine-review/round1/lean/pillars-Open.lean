import Dao.Core.Openness

/-!
Scratch check (round 1, pillars): the P3 × P4 seam.
An open unfolding cannot live on a listed (finite) carrier.
Tactics used: `omega`, `obtain`, `rcases`, `cases`, `subst` (truth check, not Core style).
-/

namespace PillarsScratch

open Dao.Core.Arithmetic
open Dao.Core.Openness

universe u v

theorem ltOfMemUpto : ∀ {n i : Nat}, i ∈ upto n → i < n
  | n + 1, i, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ h' => exact Nat.lt_succ_of_lt (ltOfMemUpto h')

theorem distinctUpto : ∀ n, Distinct (upto n)
  | 0 => trivial
  | n + 1 => ⟨fun h => Nat.lt_irrefl n (ltOfMemUpto h), distinctUpto n⟩

section

variable {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}

/-- At any stage, one member cannot say two different stages' gaps. -/
theorem unfoldsOneSpeakerOneGap (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (N : Nat) (a : A) (m k : Nat)
    (h₁ : ∀ x, same (φ N a x) (gap f (φ m) x))
    (h₂ : ∀ x, same (φ N a x) (gap f (φ (m + 1 + k)) x)) : False :=
  U.gapsDiffer moves trans m k (fun x => trans _ _ _ (symm _ _ (h₁ x)) (h₂ x))

/-- Stage `i`'s gap is said at every later stage. -/
theorem unfoldsGapSaidLater (U : Unfolds same f φ) (i d : Nat) :
    Says same (φ (i + 1 + d)) (gap f (φ i)) :=
  U.keepsOn (i + 1) d (U.chases i)

/-- Stage `n` holds `n` members that are pairwise different: each says a different gap.
Stated as: any list that contains every member has length at least `n`. -/
theorem unfoldsStageNeedsMembers (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (n : Nat) (all : List A) (hAll : ∀ a, a ∈ all) : n ≤ all.length := by
  have hLe : (upto n).length ≤ all.length :=
    lengthLeOfMatched (S := fun (i : Nat) (a : A) => ∀ x, same (φ n a x) (gap f (φ i) x))
      (distinctUpto n)
      (fun i hi => by
        have hlt : i < n := ltOfMemUpto hi
        obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = n := ⟨n - (i + 1), by omega⟩
        obtain ⟨a, ha⟩ := unfoldsGapSaidLater U i d
        exact ⟨a, hAll a, hd ▸ ha⟩)
      (fun i i' a _ _ h h' => by
        rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
        · obtain ⟨k, hk⟩ : ∃ k, i' = i + 1 + k := ⟨i' - (i + 1), by omega⟩
          subst hk
          exact (unfoldsOneSpeakerOneGap U moves symm trans n a i k h h').elim
        · exact heq
        · obtain ⟨k, hk⟩ : ∃ k, i = i' + 1 + k := ⟨i - (i' + 1), by omega⟩
          subst hk
          exact (unfoldsOneSpeakerOneGap U moves symm trans n a i' k h' h).elim)
  rw [uptoLength] at hLe
  exact hLe

/-- **No open unfolding on a listed carrier.** -/
theorem noUnfoldsOnListedCarrier (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (all : List A) (hAll : ∀ a, a ∈ all) : False :=
  Nat.not_succ_le_self all.length
    (unfoldsStageNeedsMembers U moves symm trans (all.length + 1) all hAll)

end

end PillarsScratch

#print axioms PillarsScratch.unfoldsStageNeedsMembers
#print axioms PillarsScratch.noUnfoldsOnListedCarrier
