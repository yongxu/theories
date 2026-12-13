/-!
Two separate capped accounts. Amounts are integer millionths.
A scalar upper bound is sufficient when an actual split attains it
at each admitted batch of the prefix.
-/
namespace SharedReserve

structure Cash where
  s : Int
  t : Int

def total (x : Cash) := x.s + x.t

structure Batch where
  fee : Cash
  need : Cash
  flow : Cash

def available (u : Int) (b : Batch) := u - total b.fee

def bound (c u : Int) (b : Batch) := min (c + c) (available u b + total b.flow)

def close (c : Int) (b : Batch) (x : Cash) : Cash :=
  ⟨min c (max 0 (x.s + b.flow.s)), min c (max 0 (x.t + b.flow.t))⟩

/-- On the input rows, passing either gate prevents its lower clip
from silently cancelling a negative balance. -/
def Guard (b : Batch) :=
  0 ≤ b.need.s + b.flow.s ∧ 0 ≤ b.need.t + b.flow.t

/-- before = true means the only transfer must precede both fees. -/
def Test (before : Bool) (c u : Int) (b : Batch) :=
  total b.need ≤ available u b ∧
  b.need.s ≤ (if before then c - b.fee.s else c) ∧
  b.need.t ≤ (if before then c - b.fee.t else c)

/-- x is the post-fee split at the gates. Reallocation is free.
Fees and needs in the ledger are nonnegative. -/
def Legal (before : Bool) (c : Int) (p : Cash) (b : Batch) (x : Cash) :=
  total x = available (total p) b ∧
  b.need.s ≤ x.s ∧ b.need.t ≤ x.t ∧
  x.s ≤ (if before then c - b.fee.s else c) ∧
  x.t ≤ (if before then c - b.fee.t else c) ∧
  (before = false → b.fee.s ≤ p.s ∧ b.fee.t ≤ p.t)

theorem upper {before c p b x u} (g : Guard b) (cash : total p ≤ u)
    (h : Legal before c p b x) :
    Test before c u b ∧ total (close c b x) ≤ bound c u b := by
  obtain ⟨paid,s,t,cs,ct,_⟩ := h
  have funds : total x ≤ available u b :=
    Int.le_trans (Int.le_of_eq paid) (Int.sub_le_sub_right cash _)
  refine ⟨⟨Int.le_trans (Int.add_le_add s t) funds,
    Int.le_trans s cs,Int.le_trans t ct⟩, Int.le_min.mpr ?_⟩
  refine ⟨Int.add_le_add (Int.min_le_left _ _) (Int.min_le_left _ _),?_⟩
  have hs := Int.le_trans g.1 (Int.add_le_add_right s b.flow.s)
  have ht := Int.le_trans g.2 (Int.add_le_add_right t b.flow.t)
  unfold total close
  dsimp only
  rw [Int.max_eq_right hs,Int.max_eq_right ht]
  refine Int.le_trans (Int.add_le_add (Int.min_le_right _ _) (Int.min_le_right _ _)) ?_
  rw [← Int.add_assoc,Int.add_right_comm x.s b.flow.s,Int.add_assoc]
  exact Int.add_le_add_right funds _

def Paid (before : Bool) (c : Int) (p : Cash) : List Batch → Prop
  | [] => True
  | b :: bs => ∃ x, Legal before c p b x ∧ Paid before c (close c b x) bs

def Screen (before : Bool) (c u : Int) : List Batch → Prop
  | [] => True
  | b :: bs => Test before c u b ∧ Screen before c (bound c u b) bs

/-- At the first rejection, the witness can stop. -/
def Matched (before : Bool) (c : Int) (p : Cash) : List Batch → Prop
  | [] => True
  | b :: bs => Test before c (total p) b →
      ∃ x, Legal before c p b x ∧ total (close c b x) = bound c (total p) b ∧
        Matched before c (close c b x) bs

theorem necessary {before c p u bs} (g : ∀ b ∈ bs, Guard b) (cash : total p ≤ u)
    (h : Paid before c p bs) : Screen before c u bs := by
  induction bs generalizing p u with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨x,hx,hrest⟩ := h
    have ok := upper (g b List.mem_cons_self) cash hx
    exact ⟨ok.1,ih (fun a e => g a (List.mem_cons_of_mem b e)) ok.2 hrest⟩

theorem exactPrefix {before c p bs} (g : ∀ b ∈ bs, Guard b)
    (m : Matched before c p bs) :
    Paid before c p bs ↔ Screen before c (total p) bs := by
  refine ⟨necessary g (Int.le_refl _),?_⟩
  intro ok
  clear g
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨now,later⟩ := ok
    obtain ⟨x,hx,eq,next⟩ := m now
    rw [← eq] at later
    exact ⟨x,hx,ih next later⟩

#print axioms upper
#print axioms necessary
#print axioms exactPrefix
end SharedReserve
