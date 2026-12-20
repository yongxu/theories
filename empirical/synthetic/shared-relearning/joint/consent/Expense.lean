import CheckPrice
import Dao.Core.Kernel.Observation

/-! Work with completed, fixed bills. The additional fee is reserved twice,
before the two ordinary rebuilds. A copy and a shared service may have
different base prices. The recorded limits are verified independently. -/
namespace Consent
open PaidConcepts Dao.Core.Kernel.Observation

structure Account where
  bills : List Bill
  base : Nat
  room : Nat

def accepts (a : Account) (extra : Nat) :=
  survives 3300000 (a.base + extra) a.bills 3200000

def certified (a : Account) : Bool :=
  a.bills.length == 90 && feasible a.bills (a.base + a.room) &&
    !feasible a.bills (a.base + a.room + 1)

theorem limitIff {a : Account} (h : certified a = true) (extra : Nat) :
    accepts a extra ↔ extra ≤ a.room := by
  simp only [certified, Bool.and_eq_true] at h
  have yes := (justified _ _).mp h.1.2
  have no : ¬ survives 3300000 (a.base + a.room + 1) a.bills 3200000 :=
    fun ok => by
      have nah := h.2
      rw [(justified _ _).mpr ok] at nah
      contradiction
  exact (PaidConcepts.boundary _ _ _ _ yes no (a.base + extra)).trans
    Nat.add_le_add_iff_left

/- Each claim protects one completed book. Losing a partner does not cancel it.
The report assigns one split to all claims carrying the same information. -/
structure Claim (Q : Type) where
  report : Q
  first : Bool
  book : Account
  verified : certified book = true

variable {Q : Type} [DecidableEq Q] (p : Nat)

def fits (s : Claim Q) (x : Nat) :=
  x ≤ p ∧ accepts s.book (if s.first then x else p-x)

/-- For each report charge the first payer just enough to cover the largest
shortfall of any second payer, including in a different continuation. -/
def askLeft (z : Q) : List (Claim Q) → Nat
  | [] => 0
  | s :: tail => max (if s.report = z ∧ s.first = false then p - s.book.room else 0)
      (askLeft z tail)

theorem askIff (z : Q) (cases : List (Claim Q)) (n : Nat) :
    askLeft p z cases ≤ n ↔
    ∀ t ∈ cases, t.first = false → t.report = z → p ≤ n + t.book.room := by
  induction cases with
  | nil => simp [askLeft]
  | cons t ts ih =>
    simp only [askLeft, Nat.max_le, ih, List.forall_mem_cons]
    by_cases e : t.report = z <;> cases t.first <;> simp [e] <;> omega

/-- The two most constrained payers for a report may be in different orders.
A lone payer needs no fictional bill for a partner who did not finish. -/
theorem splitIff (cases : List (Claim Q)) :
    Response.Shared (fun s => s ∈ cases) Claim.report (fits p) ↔
    ∀ s ∈ cases, ∀ t ∈ cases, s.first = true → t.first = false →
      s.report = t.report → p ≤ s.book.room + t.book.room := by
  rw [Response.sharedIffCommon]
  constructor
  · rintro ⟨f,hf⟩ s hs t ht sl tr eq
    have l := (limitIff s.verified _).mp (hf t.report s hs eq).2
    have r := (limitIff t.verified _).mp (hf t.report t ht rfl).2
    simp only [sl, tr, Bool.false_eq_true, if_true, if_false] at l r
    omega
  · intro enough
    refine ⟨fun z => askLeft p z cases, ?_⟩
    intro z s hs e
    have bound := askIff p z cases
    refine ⟨(bound p).mpr (fun t _ _ _ => Nat.le_add_right _ _),
      (limitIff s.verified _).mpr ?_⟩
    split
    · exact (bound _).mpr (fun t ht tr et => enough s hs t ht ‹_› tr (e.trans et.symm))
    · change p - askLeft p z cases ≤ s.book.room
      have r := (bound _).mp (Nat.le_refl _) s hs (by simp_all) e
      omega

def covers (cases : List (Claim Q)) : Bool :=
  cases.all fun s => cases.all fun t => decide
    (s.first = true → t.first = false → s.report = t.report → p ≤ s.book.room + t.book.room)

theorem tableIff (cases : List (Claim Q)) (limit : Nat)
    (yes : covers limit cases = true) (no : covers (limit+1) cases = false) :
    Response.Shared (fun s => s ∈ cases) Claim.report (fits p) ↔ p ≤ limit := by
  rw [splitIff]
  simp only [covers, List.all_eq_true, decide_eq_true_eq] at yes
  constructor
  · intro h
    by_cases small : p ≤ limit
    · exact small
    have ok : covers (limit+1) cases = true := by
      simp only [covers, List.all_eq_true, decide_eq_true_eq]
      exact fun s hs t ht a b e => Nat.le_trans (by omega : limit+1 ≤ p) (h s hs t ht a b e)
    rw [ok] at no
    contradiction
  · exact fun lo s hs t ht a b e => Nat.le_trans lo (yes s hs t ht a b e)

#print axioms limitIff
#print axioms askIff
#print axioms splitIff
#print axioms tableIff

end Consent
