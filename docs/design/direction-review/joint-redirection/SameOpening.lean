import OneFork

/-! A separation on the very same structural event. -/
set_option autoImplicit false
namespace Division.Return.Amount
open JointDecision.Field Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {s : Stock I K} {m b a : I} {v : Values I}

theorem threeSites (h : Hub s m) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b)
    (three : ∀ i, i ≠ m → i ≠ b → i = a) (originates : Distributed s v) (nz : v m ≠ 0) :
    (∃ p : ℕ → Pulse I K, p 0 = structural h bm ∧ ∀ n, triggered (p n) (p (n+1))) ∧
    ¬ ∃ seq, ongoing (starts s m b v) seq := by
  constructor
  · rw [triggered_forever,← FreshRelay.one_iff relay_laws]
    have openA := (heard (structural h bm) a).mp ((candidate h bm a).mpr ⟨ab,am⟩)
    obtain ⟨f,right,_⟩ := openA.next
    exact ⟨f,right⟩
  · rintro ⟨seq,go⟩
    obtain ⟨many,ok⟩ := (fromInput h bm nz seq).mp go
    obtain ⟨k,_,im,ib⟩ := many 0 m b
    have all : ∀ i, i ≠ m → i ≠ b → ∃ t, t < k+1 ∧ seq t = i := fun i l r =>
      ⟨k,by omega,(three _ im ib).trans (three i l r).symm⟩
    obtain ⟨j,_,tie⟩ := byLast originates m b all
    exact ok j tie.1

end Division.Return.Amount
