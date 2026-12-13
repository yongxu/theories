import Price

/-!
A bill can be moved from the first rebuilding to the second. Fix the total
and an upper bound on the first payment. We expose the two payments separately;
all other costs, including the review, remain on their original batches.
-/
namespace PaidConcepts.Settlement

/-- The hypothetical terminal balance is only used when the segment was funded. -/
def finish (cap : Nat) : List Bill → Int → Int
  | [], r => r
  | b :: xs, r =>
      finish cap xs (min (cap : Int) (max 0 (r - b.toll 0 + b.flow)))

def funded (cap : Nat) (xs : List Bill) (r : Int) : Prop :=
  0 ≤ r ∧ survives cap 0 xs r

def plan (cap : Nat) (first middle last : List Bill) (r : Int) (x y : Nat) : Prop :=
  let a := finish cap first r - x
  funded cap first r ∧ funded cap middle a ∧ funded cap last (finish cap middle a - y)

theorem nonnegative (cap : Nat) (xs : List Bill) (r : Int) (h : 0 ≤ r) :
    0 ≤ finish cap xs r := by
  induction xs generalizing r with
  | nil => exact h
  | cons b bs ih => rw [finish]; exact ih _ (by omega)

/-- Saving d on an earlier payment can increase the later balance by at most d.
    Also valid with a lower clip at zero and a finite upper clip. -/
theorem limited (cap : Nat) (xs : List Bill) (r s d : Int) (hd : 0 ≤ d) (h : r ≤ s + d) :
    finish cap xs r ≤ finish cap xs s + d := by
  induction xs generalizing r s with
  | nil => exact h
  | cons b bs ih =>
    rw [finish, finish]
    exact ih _ _ (by omega)

def plain (xs : List Bill) : Prop := ∀ b ∈ xs, b.delivery = false

theorem plainPart (cap fee : Nat) (xs ys : List Bill) (r : Int) (h : plain xs) :
    survives cap fee (xs ++ ys) r ↔
    survives cap 0 xs r ∧ survives cap fee ys (finish cap xs r) := by
  induction xs generalizing r with
  | nil => simp [survives, finish]
  | cons b xs ih =>
    have hh := h b (by simp)
    have ht : plain xs := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have htoll : b.toll fee = b.toll 0 := by simp [Bill.toll, hh]
    rw [List.cons_append, survives, htoll, ih _ ht, survives, finish, and_assoc]

theorem paidPart (cap fee : Nat) (b : Bill) (xs ys : List Bill) (r : Int)
    (hb : b.delivery = true) (h : plain xs) :
    survives cap fee ((b :: xs) ++ ys) r ↔
    funded cap (b :: xs) (r - fee) ∧
    survives cap fee ys (finish cap (b :: xs) (r - fee)) := by
  have htoll : b.toll fee = (fee : Int) + b.toll 0 := by simp [Bill.toll, hb]
  have hn : 0 ≤ b.toll 0 := by unfold Bill.toll; split <;> split <;> omega
  have pos := b.positive
  rw [List.cons_append, survives, htoll, plainPart cap fee xs ys _ h, funded, survives, finish,
      show r - ((fee : Int) + b.toll 0) = r - fee - b.toll 0 by omega]
  constructor
  · rintro ⟨hg, hxs, hys⟩
    exact ⟨⟨by omega, by omega, hxs⟩, hys⟩
  · rintro ⟨⟨_, hg, hxs⟩, hys⟩
    exact ⟨by omega, hxs, hys⟩

/-- The uniform-price case is the original, clipped, running-floor account. -/
theorem original (cap fee : Nat) (first mid last : List Bill) (u v : Bill) (r : Int)
    (hr : 0 ≤ r) (h₀ : plain first) (h₁ : plain mid) (h₂ : plain last)
    (hu : u.delivery = true) (hv : v.delivery = true) :
    survives cap fee (first ++ ((u :: mid) ++ (v :: last))) r ↔
    plan cap first (u :: mid) (v :: last) r fee fee := by
  have endPart (a : Int) :
      survives cap fee (v :: last) a ↔ funded cap (v :: last) (a - fee) := by
    simpa [survives] using paidPart cap fee v last [] a hv h₂
  rw [plainPart cap fee _ _ _ h₀, paidPart cap fee _ _ _ _ hu h₁, endPart]
  simp only [plan, funded, hr, true_and]

/-- Charge as much as the middle generation can fully pay, capped by the
    permitted first instalment. Zero is a candidate, never an automatic pass. -/
def upfront (cap upper : Nat) (middle : List Bill) (a : Int) : Nat :=
  match required cap 0 middle with
  | none => 0
  | some m => min upper (a - max 0 m).toNat

theorem greatest (cap upper x : Nat) (middle : List Bill) (a : Int) (hx : x ≤ upper)
    (ok : funded cap middle (a - x)) :
    x ≤ upfront cap upper middle a ∧ funded cap middle (a - upfront cap upper middle a) := by
  obtain ⟨m, hm, hle⟩ := (PaidConcepts.exact cap 0 middle _ ok.1).mp ok.2
  have := ok.1
  simp only [upfront, hm]
  refine ⟨by omega, by omega, ?_⟩
  exact (PaidConcepts.exact cap 0 middle _ (by omega)).mpr ⟨m, hm, by omega⟩

theorem canPostpone (cap total upper : Nat) (first middle last : List Bill) (r : Int)
    (hu : upper ≤ total) :
    (∃ x ≤ upper, plan cap first middle last r x (total-x)) ↔
    let best := upfront cap upper middle (finish cap first r)
    plan cap first middle last r best (total-best) := by
  let a := finish cap first r
  let best := upfront cap upper middle a
  have hbest : best ≤ upper := by
    unfold best upfront
    split <;> omega
  change _ ↔ plan cap first middle last r best (total-best)
  constructor
  · rintro ⟨x, hx, hf, hm, hl⟩
    have hg : x ≤ best ∧ funded cap middle (a - best) := greatest _ _ _ _ _ hx hm
    have hfin := limited cap middle (a-x) (a-best) ((best : Int)-x) (by omega) (by omega)
    have hle : finish cap middle (a-x) - ((total-x : Nat) : Int) ≤
        finish cap middle (a-best) - ((total-best : Nat) : Int) := by omega
    exact ⟨hf, hg.2, Int.le_trans hl.1 hle, cheaper cap 0 0 (by decide) _ _ _ hle hl.2⟩
  · exact fun h => ⟨best, hbest, h⟩

def affordable (cap : Nat) (xs : List Bill) (r : Int) : Bool :=
  decide (0 ≤ r) && (required cap 0 xs).any fun m => decide (m ≤ r)

theorem checkFunded (cap : Nat) (xs : List Bill) (r : Int) :
    affordable cap xs r = true ↔ funded cap xs r := by
  by_cases h : 0 ≤ r
  · rw [funded, PaidConcepts.exact cap 0 xs r h]
    unfold affordable
    cases required cap 0 xs <;> simp [h]
  · simp [affordable, funded, h]

def testPlan (cap : Nat) (first middle last : List Bill) (r : Int) (x y : Nat) : Bool :=
  let a := finish cap first r - x
  affordable cap first r && affordable cap middle a && affordable cap last (finish cap middle a - y)

theorem checkPlan (cap : Nat) (first middle last : List Bill) (r : Int) (x y : Nat) :
    testPlan cap first middle last r x y = true ↔ plan cap first middle last r x y := by
  simp only [testPlan, plan, Bool.and_eq_true, checkFunded, and_assoc]

/-- This finite calculation handles *all* instalments between zero and upper. -/
theorem checkedChoice (cap total upper : Nat) (first middle last : List Bill) (r : Int)
    (hu : upper ≤ total) :
    let x := upfront cap upper middle (finish cap first r)
    testPlan cap first middle last r x (total-x) = true ↔
      ∃ y ≤ upper, plan cap first middle last r y (total-y) := by
  simp only [checkPlan, canPostpone cap total upper first middle last r hu]

end PaidConcepts.Settlement
