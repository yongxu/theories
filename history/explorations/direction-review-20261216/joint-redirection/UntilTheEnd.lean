import ThroughZero
import BeyondTwo

/-! A criterion for unboundedly many actual changes. A reference
execution is used to compute the first time, including when that time
is zero, at which the actual activity can no longer move. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
    {r : Relay I K} {s : ℕ → I} {m : I}

def ongoing (r : Relay I K) (s : ℕ → I) :=
  ∀ n, ∃ t, n ≤ t ∧ run r s (t+1) ≠ run r s t

theorem afterEmpty (h : History r m) (n : ℕ)
    (ok : ∀ j, j < n → value (r.run s j) ≠ 0)
    (zero : value (r.run s n) = 0) (t : ℕ) (le : n ≤ t) :
    run (charged r) s t = charged (r.run s n) := by
  induction t,le using Nat.le_induction with
  | base => exact beforeEmpty h s n ok
  | succ t _ ih => rw [run,ih,empty _ _ zero]

theorem hasValue (h : History r m) (go : ongoing (charged r) s) (n : ℕ) :
    value (r.run s n) ≠ 0 := by
  classical
  intro zero
  have e : ∃ j, value (r.run s j) = 0 := ⟨n,zero⟩
  have ok : ∀ j, j < Nat.find e → value (r.run s j) ≠ 0 := fun j less => Nat.find_min e less
  obtain ⟨t,le,diff⟩ := go (Nat.find e)
  exact diff ((afterEmpty h _ ok (Nat.find_spec e) _ (Nat.le_succ_of_le le)).trans
    (afterEmpty h _ ok (Nat.find_spec e) _ le).symm)

theorem reallyChanged (h : History r m) (i : I) :
    charged (r.offer i) ≠ charged r ↔ r.offer i ≠ r := by
  constructor
  · exact fun ne e => ne (congrArg charged e)
  · exact fun ne e => (h.moves ne).2.2.2.1 (show (charged (r.offer i)).stock = (charged r).stock from
      congrArg Relay.stock e)

theorem ongoingIff (h : History r m) :
    ongoing (charged r) s ↔ beyondTwo s ∧ ∀ n, value (r.run s n) ≠ 0 := by
  have same (all : ∀ n, value (r.run s n) ≠ 0) :
      ongoing (charged r) s ↔ continues r s := by
    have e (t : ℕ) : run (charged r) s t = charged (r.run s t) :=
      beforeEmpty h s t (fun j _ => all j)
    have c (t : ℕ) : run (charged r) s (t+1) ≠ run (charged r) s t ↔
        r.run s (t+1) ≠ r.run s t := by
      obtain ⟨_,past⟩ := h.reached s t
      rw [e,e,Relay.run,reallyChanged past]
    simp only [ongoing,continues,c]
  exact ⟨fun go => ⟨h.exact.mp ((same (hasValue h go)).mp go),hasValue h go⟩,
    fun ⟨many,all⟩ => (same all).mpr (h.exact.mpr many)⟩

end Division.Return.Amount
