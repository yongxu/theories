import Cascade

namespace Contact.Square.Six
open Three Expense

variable {s t : Nat → Op} {w : Net Op}

/-- An inductive invariant on a pair of incoming edges. -/
theorem Region.closed {P Q : Op → Prop} (p : Region w s t)
    (hs : ∀ i, P (s i)) (ht : ∀ j, Q (t j))
    (keep : ∀ a b, P a → Q b → P (step a b).1 ∧ Q (step a b).2) (i j : Nat) :
    P (w.h i j) ∧ Q (w.v i j) := by
  have layer (n : Nat) : (∀ k, P (w.h k n)) ∧ (∀ k, Q (w.v k n)) := by
    have sweep (r : Nat) (h : ∀ k, P (w.h k r)) : ∀ k, Q (w.v k r) := by
      intro k
      induction k with
      | zero => rw [p.west]; exact ht _
      | succ k ih =>
        have q := (keep _ _ (h k) ih).2
        rw [← p.law] at q
        exact q
    induction n with
    | zero =>
      have h : ∀ k, P (w.h k 0) := fun k => (p.south k).symm ▸ hs k
      exact ⟨h, sweep _ h⟩
    | succ n ih =>
      have h (k : Nat) : P (w.h k (n+1)) := by
        have q := (keep _ _ (ih.1 k) (ih.2 k)).1
        rw [← p.law] at q
        exact q
      exact ⟨h, sweep _ h⟩
  exact ⟨(layer j).1 i, (layer j).2 i⟩

theorem on_z : step z z = (1,1) := by
  have size : weight z = 2 := Equiv.Perm.card_support_swap (by decide : (3 : M) ≠ 4)
  simp [step, nextPair, size]

theorem z_ne : z ≠ 1 :=
  fun e => (by decide : (4 : M) ≠ 3) (congrArg (fun q : Op => q 3) e)

theorem only (u : Op) (t : Nat → Op) : Common u (train u t) := by
  intro j
  unfold train
  split <;> simp

/-- The costs on this downstream sector need not be numerically equal:
their minimizers coincide for all reachable inputs. -/
theorem bridge (p : Region w s t) (hs : Common z s) (ht : Common z t) :
    Follows 1 2 s t w := by
  have labels := p.closed (P := fun x => x = 1 ∨ x = z) (Q := fun x => x = 1 ∨ x = z) hs ht
    (by
      rintro a b (rfl|rfl) (rfl|rfl) <;> simp [step, next_h_empty, next_v_empty,
        show nextPair weight z z = (1,1) from on_z])
  refine ⟨p.south, p.west, fun i j => ?_⟩
  change Best 1 2 _ _ (out w i j)
  rw [p.law]
  rcases labels i j with ⟨ha|ha,hb|hb⟩
  · rw [alone (by decide) (.inl ha), ha]; exact next_h_empty _ _
  · rw [alone (by decide) (.inl ha), ha]; exact next_h_empty _ _
  · rw [alone (by decide) (.inr hb), hb]; exact next_v_empty _ _
  · rw [ha, hb, clear (by decide), on_z]

def QuietOrOther (u : Op) := u = 1 ∨ u = y ∨ u = other

theorem distinct_stream (p : Region w s (train y t)) (hs : Common z s) (i j : Nat) :
    w.h i j = s i ∧ (w.v i j ≠ 1 ↔ t j ≠ 1) := by
  have labels := p.closed (P := fun x => x = 1 ∨ x = z) (Q := QuietOrOther) hs
    (fun j => (only y t j).elim Or.inl (fun h => .inr (.inl h)))
    (by
      rintro a b (rfl|rfl) (rfl|rfl|rfl)
      all_goals first | rw [show step 1 _ = _ from next_h_empty _ _]
                        | rw [show step _ 1 = _ from next_v_empty _ _]
                        | rw [yz.2.2.1] | rw [yz.2.2.2]
      all_goals simp [QuietOrOther])
  have ny : y ≠ 1 :=
    fun e => (by decide : (4 : M) ≠ 0) (congrArg (fun q : Op => q 0) e)
  have no : other ≠ 1 :=
    fun e => (by decide : (3 : M) ≠ 0) (congrArg (fun q : Op => q 0) e)
  have advance (l n : Nat) : w.h l (n+1) = w.h l n ∧ (w.v (l+1) n ≠ 1 ↔ w.v l n ≠ 1) := by
    change (out w l n).1 = _ ∧ ((out w l n).2 ≠ 1 ↔ _)
    rw [p.law]
    rcases labels l n with ⟨a|a,b|b|b⟩ <;> rw [a,b]
    all_goals first | rw [show step 1 _ = _ from next_h_empty _ _]
                      | rw [show step _ 1 = _ from next_v_empty _ _]
                      | rw [yz.2.2.1] | rw [yz.2.2.2]
    all_goals simp [ny,no]
  constructor
  · induction j with
    | zero => exact p.south i
    | succ j ih => exact (advance i j).1.trans ih
  · induction i with
    | zero =>
      rw [p.west]
      unfold train
      split <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true]
    | succ i ih => exact (advance i j).2.trans ih

theorem positive (hs : Common z s) (ht : Common d t) :
    Follows 1 2 s (train z t) (tailNet (world turn s t)) :=
  bridge (downstream sizes.2.2.1 forward_clear.1 marks.2.1 yz.1 hs ht) hs (only _ _)

theorem negative (hs : Common z s) (ht : Common d t) (i j : Nat) :
    (tailNet (world turn⁻¹ s t)).h i j = s i ∧
      ((tailNet (world turn⁻¹ s t)).v i j ≠ 1 ↔ t j ≠ 1) :=
  distinct_stream (downstream sizes.2.2.2.1 forward_clear.2 marks.2.2.1 yz.2.1 hs ht) hs i j

/-- Only reverse the initial 3-cycle. No changes in positions, supports of input
permutations, incoming pulse count or local prices. Compare actual coexistence. -/
theorem contacts (hs : Common z s) (ht : Common d t) (i j : Nat) :
    (Meet (tailNet (world turn s t)) i j ↔
      s i ≠ 1 ∧ t j ≠ 1 ∧ before s i = before (train z t) j) ∧
    (Meet (tailNet (world turn⁻¹ s t)) i j ↔ s i ≠ 1 ∧ t j ≠ 1) := by
  constructor
  · rw [partners (by decide) (by decide) z_ne hs (only _ _) (positive hs ht)]
    have h : train z t j ≠ 1 ↔ t j ≠ 1 := by
      unfold train
      split <;> simp_all [z_ne]
    rw [h]
  · rw [Meet, (negative hs ht i j).1, (negative hs ht i j).2]

end Contact.Square.Six
