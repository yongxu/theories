import Funding

/-!
Post-score question for fixed tapes. Allow any principal d up to the ordinary
rebuilding price p. Repay k at the next gate and d-k after the last operation.
All transfers follow the local rebuilding and review tolls. The stored opening
of a last segment is net of its ordinary price, before the review or repayment.
-/
namespace SharedLearning.Terms
open PaidConcepts PaidConcepts.Settlement

/-- A failing recorded prefix suffices. No bills have to be invented beyond it. -/
def blocked (cap p : Nat) (a b : Segment) : Bool :=
  !affordable cap b.bills b.opening ||
  (!affordable cap a.bills (a.opening-p) && !affordable cap b.bills (b.opening-p))

theorem noDivision (cap p : Nat) (a b : Segment) (h : blocked cap p a b = true)
    (x y : Nat) (sum : x + y = 2*p) : ¬ (makes cap a x ∧ makes cap b y) := by
  rintro ⟨ha,hb⟩
  have h0 := (checkFunded cap b.bills b.opening).mpr
    (by simpa [makes] using lower _ _ (Nat.zero_le y) hb)
  unfold blocked at h
  by_cases e : p ≤ x
  · have g := (checkFunded cap a.bills _).mpr (lower _ _ e ha)
    simp [h0,g] at h
  · have g := (checkFunded cap b.bills (b.opening-p)).mpr (lower _ _ (by omega) hb)
    simp [h0,g] at h

/-- With finite storage, one cannot in general cancel an old transfer against
a new one. Equality at the two endpoints certifies the whole interval. -/
theorem parallel (cap : Nat) (xs : List Bill) (l r x c : Int)
    (hl : finish cap xs l = l + c) (hr : finish cap xs r = r + c)
    (xl : l ≤ x) (xr : x ≤ r) : finish cap xs x = x + c := by
  have := limited cap xs x l (x-l) (by omega) (by omega)
  have := limited cap xs r x (r-x) (by omega) (by omega)
  omega

def till (s : Segment) : Int :=
  match s.bills with
  | [] => 0
  | b :: _ => b.toll 0

def send (cap : Nat) (a b : Segment) (amount : Nat) : Prop :=
  till a + amount ≤ a.opening ∧ till b ≤ b.opening ∧ b.opening - till b + amount ≤ cap

def shift (a : Segment) (dx : Int) : Segment := ⟨a.opening + dx, a.bills⟩

def next (cap p : Nat) (a : Segment) (price : Nat) (tail : List Bill) : Segment :=
  ⟨finish cap a.bills (a.opening - price) - p, tail⟩

/-- The payer is on the left at the first gate, on the right at the second.
The two calls to send check pre-transfer solvency as well as receiving capacity. -/
def settles (cap p : Nat) (a b : Segment) (sa sb : List Bill) (d k : Nat) : Prop :=
  let u := next cap p a (p+d) sa
  let v := next cap p b (p-d) sb
  d ≤ p ∧ k ≤ d ∧ send cap (shift a (-(p:Int))) (shift b (-(p:Int))) d ∧
    makes cap a (p+d) ∧ makes cap b (p-d) ∧ send cap v u k ∧
    lasts cap u v k ∧ clearsLast cap d u v k

/-- Check the exact entry threshold and whether running balances respond
one-for-one throughout the range of feasible openings. -/
def band (cap : Nat) (bs : List Bill) (lo hi delta : Int) : Prop :=
  0 ≤ lo ∧ required cap 0 bs = some lo ∧
  finish cap bs lo = lo + delta ∧ finish cap bs hi = hi + delta

theorem permit {cap : Nat} {bs : List Bill} {lo hi delta : Int}
    (h : band cap bs lo hi delta) (r : Int) : funded cap bs r ↔ lo ≤ r := by
  obtain ⟨hl,hreq,_⟩ := h
  constructor
  · rintro ⟨hr,ok⟩
    obtain ⟨z,e,l⟩ := (PaidConcepts.exact cap 0 bs r hr).mp ok
    rw [hreq] at e
    injection e
    omega
  · exact fun e => ⟨by omega, (PaidConcepts.exact cap 0 bs r (by omega)).mpr ⟨lo,hreq,e⟩⟩

theorem outcome {cap : Nat} {bs : List Bill} {lo hi delta : Int}
    (h : band cap bs lo hi delta) {r : Int} (l : lo ≤ r) (u : r ≤ hi) :
    finish cap bs r = r + delta :=
  parallel _ _ _ _ _ _ h.2.2.1 h.2.2.2 l u

/-- x,y are the two nonrefundable inquiry charges. At each gate the local
tolls, then the charges (first gate only), must be covered before the transfer.
The feasibility test below only uses the certified bands and the payment
guards. In particular it also checks the final cash and capacity conditions. -/
theorem fromBalance (cap p : Nat) (a b : Segment) (sa sb : List Bill)
    (ma mb na nb ga gb ha hb : Int)
    (A : band cap a.bills ma (a.opening-p) ga)
    (B : band cap b.bills mb b.opening gb)
    (U : band cap sa na (a.opening-p+ga-p) ha)
    (V : band cap sb nb (b.opening+gb-p) hb)
    (x y d k : Nat) :
    let ax := shift a (-(x:Int))
    let by' := shift b (-(y:Int))
    let left := ax.opening - (p+d : Nat)
    let right := by'.opening - (p-d : Nat)
    let u : Segment := ⟨left + ga - p, sa⟩
    let v : Segment := ⟨right + gb - p, sb⟩
    settles cap p ax by' sa sb d k ↔
      d ≤ p ∧ k ≤ d ∧ send cap (shift ax (-(p:Int))) (shift by' (-(p:Int))) d ∧
      ma ≤ left ∧ mb ≤ right ∧ send cap v u k ∧
      na ≤ u.opening+k ∧ nb ≤ v.opening-k ∧
      u.opening+k+ha+((d-k : Nat) : Int) ≤ cap ∧
      ((d-k : Nat) : Int) ≤ v.opening-k+hb := by
  dsimp only [settles, next, shift, lasts, makes, clearsLast]
  simp only [permit A, permit B, permit U, permit V]
  refine and_congr_right fun hd => and_congr_right fun hk =>
    and_congr_right fun _ => and_congr_right fun l => and_congr_right fun r => ?_
  rw [outcome A l (by omega), outcome B r (by omega)]
  simp only [and_assoc, hk, true_and]
  refine and_congr_right fun _ => and_congr_right fun u => and_congr_right fun v => ?_
  rw [outcome U u (by omega), outcome V v (by omega)]

end SharedLearning.Terms
