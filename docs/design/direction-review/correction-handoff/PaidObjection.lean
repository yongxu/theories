import Dao.Core.Observation
import Prefix
import Funded

/-!
Two different obstructions to a paid handoff.

1. Can the parties agree, before any work, on a rule for the histories
   under consideration?  The two contributors may see different records.
2. At a particular offer, how much can each pay without sacrificing the
   already affordable right to a personal reading?  One temporary advance
   changes the price split. It cannot guarantee its own repayment.

Currency is in ticks. These are conditional results about a specified rule.
-/
namespace PaidObjection
open Dao.Core.Observation.Response

section Decision

variable {S Q L R : Type}

/-- A positive answer is needed exactly where refusing would violate a
requirement. A decidable finite search over the admitted histories suffices. -/
def required (xs : List S) (q : S → Q) (ok : S → Bool → Prop) (z : Q) :=
  ∃ s ∈ xs, q s = z ∧ ¬ok s false

theorem binary (xs : List S) (q : S → Q) (ok : S → Bool → Prop)
    [DecidablePred (required xs q ok)] [∀ s, Decidable (ok s false)] :
    Shared (· ∈ xs) q ok ↔
      ∀ s ∈ xs, ∀ t ∈ xs, q s = q t → ¬ok s false → ok t true := by
  constructor
  · rintro ⟨f, h⟩ s hs t ht eq no
    have a := h s hs
    have b := h t ht
    rw [← eq] at b
    cases e : f (q s) <;> rw [e] at a b
    · exact False.elim (no a)
    · exact b
  · intro h
    refine ⟨fun z => decide (required xs q ok z), fun t ht => ?_⟩
    change ok t (decide (required xs q ok (q t)))
    by_cases w : required xs q ok (q t)
    · rw [decide_eq_true w]
      obtain ⟨s, hs, e, no⟩ := w
      exact h s hs t ht e no
    · rw [decide_eq_false w]
      by_cases a : ok t false
      · exact a
      · exact False.elim (w ⟨t, ht, rfl, a⟩)

/-- A joint yes requires two separate yes votes. If each voter sees a
record on which they must sometimes agree, the pair must be allowed to
agree here, even when the two witnesses come from different histories. -/
def consent (xs : List S) (left : S → L) (right : S → R) (ok : S → Bool → Prop) :=
  ∃ f : L → Bool, ∃ g : R → Bool, ∀ s ∈ xs, ok s (f (left s) && g (right s))

theorem twoVotes (xs : List S) (l : S → L) (r : S → R) (ok : S → Bool → Prop)
    [DecidablePred (required xs l ok)] [DecidablePred (required xs r ok)]
    [∀ s, Decidable (ok s false)] :
    consent xs l r ok ↔
      ∀ s ∈ xs, required xs l ok (l s) → required xs r ok (r s) → ok s true := by
  constructor
  · rintro ⟨f, g, h⟩ s hs ⟨a, ha, ea, na⟩ ⟨b, hb, eb, nb⟩
    have u := h a ha
    have v := h b hb
    have w := h s hs
    rw [ea] at u
    rw [eb] at v
    cases e : f (l s) <;> rw [e] at u w
    · exact False.elim (na u)
    cases d : g (r s) <;> rw [d] at v w
    · rw [Bool.and_false] at v
      exact False.elim (nb v)
    · exact w
  · intro h
    refine ⟨fun z => decide (required xs l ok z), fun z => decide (required xs r ok z),
      fun s hs => ?_⟩
    cases e : (decide (required xs l ok (l s)) && decide (required xs r ok (r s)))
    · by_cases no : ok s false
      · exact no
      have p : required xs l ok (l s) := ⟨s, hs, rfl, no⟩
      have q : required xs r ok (r s) := ⟨s, hs, rfl, no⟩
      rw [decide_eq_true p, decide_eq_true q] at e
      contradiction
    · obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
      exact h s hs (of_decide_eq_true a) (of_decide_eq_true b)

end Decision

section Pool
variable {A V : Type} [LinearOrder A] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- All three decisions have the same action set and break ties in the
same order. These are exact additive losses, before floating rounding. -/
def pick (loss : A → V) (a : A) :=
  ∀ b, loss a < loss b ∨ (loss a = loss b ∧ a ≤ b)

theorem pooled (f g : A → V) (a b c : A)
    (l : pick f a) (r : pick g b) (both : pick (fun i => f i + g i) c) :
    (if a = b then a else c) = c := by
  split
  · rename_i eq
    subst b
    have hc : f c + g c ≤ f a + g a := (both a).elim (fun h => h.le) (fun h => h.1.le)
    rcases l c with lf | ⟨lf, left⟩
    · have rg : g a ≤ g c := (r c).elim (fun h => h.le) (fun h => h.1.le)
      exact False.elim ((add_lt_add_of_lt_of_le lf rg).not_ge hc)
    rcases r c with rg | ⟨rg, _⟩
    · exact False.elim ((add_lt_add_of_le_of_lt lf.le rg).not_ge hc)
    rcases both a with less | ⟨_, right⟩
    · exact False.elim (less.ne (congrArg₂ (· + ·) lf.symm rg.symm))
    · exact le_antisymm left right
  · rfl

end Pool

section Payment

/-- x and y are each net of G and any personal reading. The poorer person
pays k-d; the other pays k+d. No positive d is requested when x ≥ k. -/
def fits (k x y m d : ℤ) : Prop :=
  0 ≤ d ∧ d ≤ k ∧ m ≤ x-k+d ∧ m ≤ y-k-d

theorem interval (k x y m d : ℤ) :
    fits k x y m d ↔ max 0 (k+m-x) ≤ d ∧ d ≤ min k (y-k-m) := by
  unfold fits
  omega

def advance (k x y : ℤ) := min k ((y-x)/2)
def slack (k x y : ℤ) := min x ((x+y)/2-k)

/-- Exact capacity and the least advance achieving it on a refused equal split. -/
theorem best (k x y : ℤ) (hx : 0 ≤ x) (short : x < k) (enough : 2*k ≤ x+y) :
    0 ≤ slack k x y ∧ fits k x y (slack k x y) (advance k x y) ∧
    (∀ m d, fits k x y m d → m ≤ slack k x y) ∧
    (∀ d, fits k x y (slack k x y) d → advance k x y ≤ d) := by
  unfold slack fits advance
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro m d h; omega
  · intro d h; omega

theorem room (k x y : ℤ) (hx : 0 ≤ x) (short : x < k) :
    (∃ d, fits k x y 0 d) ↔ 2*k ≤ x+y := by
  constructor
  · rintro ⟨d, h⟩; unfold fits at h; omega
  · intro h
    obtain ⟨a, b, _⟩ := best k x y hx short h
    exact ⟨_, b.1, b.2.1, a.trans b.2.2.1, a.trans b.2.2.2⟩

/-- At settlement each is credited the same actual earnings j. Return
as much as the borrower can afford, without touching their protected funds. -/
def repay (k x d j : ℤ) := min d (x-k+d+j)

def earnings (k x y d : ℤ) (rows : List (ℤ × Bool)) :=
  Stake.income 1024 (Prefix.run true rows (Stake.allowance 1024 (min (x-k+d) (y-k-d))))

theorem settle (k x y d : ℤ) (can : fits k x y 0 d) (rows : List (ℤ × Bool)) :
    let j := earnings k x y d rows
    let a := repay k x d j
    0 ≤ a ∧ a ≤ d ∧ 0 ≤ x-k+d+j-a ∧ 0 ≤ y-k-d+j+a ∧
    (a = d ↔ k-x ≤ j) ∧ (d-a = max 0 (k-x-j)) := by
  have h := Prefix.retained true rows (x-k+d) (y-k-d) 0 0 can.2.2.1 can.2.2.2
  simp only [sub_zero] at h
  let j := earnings k x y d rows
  have jx : 0 ≤ x-k+d+j := h.1
  have jy : 0 ≤ y-k-d+j := h.2
  have hd := can.1
  let a := min d (x-k+d+j)
  change 0 ≤ a ∧ a ≤ d ∧ 0 ≤ x-k+d+j-a ∧ 0 ≤ y-k-d+j+a ∧
    (a = d ↔ k-x ≤ j) ∧ (d-a = max 0 (k-x-j))
  unfold a
  omega

/-- Forwarding all of the income cannot guarantee repayment even when both
personal options are perfectly safe. No stochastic assertion is needed. -/
theorem canDefault (k x y d : ℤ) (short : x < k) (ts : List ℤ) :
    repay k x d (earnings k x y d (ts.map Prefix.against)) < d := by
  have h := Prefix.noFreeOpening true ts
    (Stake.allowance 1024 (min (x-k+d) (y-k-d))) (k-x) (by omega)
  unfold repay earnings
  omega

/-- The poorer balance alone ceases to be an adequate test after unilateral payment. -/
theorem restoration (a b gain cost : ℤ) (nonneg : 0 ≤ cost) :
    (a ≤ a+gain-cost ∧ b ≤ b+gain) ↔ cost ≤ gain := by omega

theorem initialOffer :
    advance 25088 9439 43059 = 16810 ∧ slack 25088 9439 43059 = 1161 ∧
    (∀ d, fits 25088 9439 43059 0 d ↔ 15649 ≤ d ∧ d ≤ 17971) := by
  refine ⟨by decide, by decide, ?_⟩
  intro d
  rw [interval]
  omega

/-- Both accounts must regain their own opening balance. A comparison of
minima can hide a loss only in the account that started strictly higher.
The two closing balances may include any unpaid transfers. -/
theorem minimumMiss (a b x y : ℤ) :
    (min a b ≤ min x y ∧ ¬ (a ≤ x ∧ b ≤ y)) ↔
    (b ≤ x ∧ x < a ∧ b ≤ y) ∨ (a ≤ y ∧ y < b ∧ a ≤ x) := by
  omega

/-- Specialize to a common net gain and one fee paid by the first account.
In particular, equal opening balances make this interval empty. -/
theorem feeBand (a b gain cost : ℤ) (nonneg : 0 ≤ cost) :
    (min a b ≤ min (a + gain - cost) (b + gain) ∧
      ¬ (a ≤ a + gain - cost ∧ b ≤ b + gain)) ↔
    max 0 (cost - (a - b)) ≤ gain ∧ gain < cost := by
  rw [minimumMiss]
  omega

end Payment

/-- Apply the inherited PC1 price rule to each wallet separately.
Only a per-wallet check survives a private charge and a temporary advance. -/
def path (a b reserve : ℤ) (l r : List ℤ) (x y : ℤ) :=
  Funded.clears l (a-reserve) ∧ Funded.clears r (b-reserve) ∧
  a + l.sum = x ∧ b + r.sum = y

def check (a b reserve : ℤ) (l r : List ℤ) (x y : ℤ) :=
  Funded.check l (a-reserve) && Funded.check r (b-reserve) &&
    decide (a + l.sum = x ∧ b + r.sum = y)

theorem checkPath (a b reserve : ℤ) (l r : List ℤ) (x y : ℤ) :
    check a b reserve l r x y = true ↔ path a b reserve l r x y := by
  simp only [check, path, Bool.and_eq_true, Funded.fromPrice, decide_eq_true_eq, and_assoc]

#print axioms checkPath
#print axioms binary
#print axioms twoVotes
#print axioms pooled
#print axioms best
#print axioms room
#print axioms settle
#print axioms canDefault
#print axioms restoration
#print axioms minimumMiss
#print axioms feeBand
#print axioms initialOffer
end PaidObjection
