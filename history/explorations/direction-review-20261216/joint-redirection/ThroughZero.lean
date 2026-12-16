import SignalDirection
import WhichCanAct

/-! One-step agreement with the unit reference up to exhaustion.
A cancellation really stops propagation: neither a new direction nor
a fresh stimulus can be recovered from a zero packet by these trials. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {m b i : I} {r : Relay I K}

theorem onHit (r : Relay I K) (i : I) (e : 0 < (probe r i).x * (probe r i).y) :
    attempt r i = arrive r.stock r.holder i r.data
      ((push (recoverHere (r.stock r.holder) r.packet))⁻¹ (probe r i)) := by
  dsimp only [probe] at e
  simp only [attempt,e,if_pos,probe]

theorem reached (h : Hub s m) (bm : b ≠ m) (im : i ≠ m) (ib : i ≠ b)
    (v : Values I) (ne : pass s v m b b ≠ 0) :
    attempt (charged (landed s m b v)) i = charged (landed (step s m b) b i (pass s v m b)) := by
  have hit := (positiveIff h bm v ne i).mpr ⟨ib,im⟩
  have u : recoverHere (step s m b b) (times (pass s v m b b) (during (s m) (s b))) =
      step s m b m := by
    rw [target _ bm.symm,source]
    exact found (h.link _ bm) (h.unit _ bm) ne
  have more := h.continueAt bm im ib
  dsimp only at more
  rw [onHit _ i hit,probe_eq h bm v ne]
  change arrive (step s m b) b i (pass s v m b)
    ((push (recoverHere (step s m b b) (times (pass s v m b b) (during (s m) (s b)))))⁻¹ _) = _
  rw [u,unpushLinear,more]
  exact arrival ((h.moves bm).forward ib) ne

theorem tillZero (h : History r m) (i : I) (nz : r.data r.holder ≠ 0) :
    attempt (charged r) i = charged (r.offer i) := by
  obtain ⟨s,b,v,hub,bm,rfl⟩ := h
  by_cases active : i ≠ b ∧ i ≠ m
  · rw [hub.liveOffer bm active.2 active.1]
    exact reached hub bm active.2 active.1 v nz
  have idle := mt (positiveIff hub bm v nz i).mp active
  have keep : (landed s m b v).offer i = landed s m b v := by
    by_contra ne
    exact active ((hub.fresh bm).mp ((hub.becomes bm v i).1.mp ne)).2
  rw [stays _ _ idle,keep]

def run (r : Relay I K) (s : ℕ → I) : ℕ → Relay I K
  | 0 => r
  | n+1 => attempt (run r s n) (s n)

def value (r : Relay I K) := r.data r.holder

theorem beforeEmpty (h : History r m) (schedule : ℕ → I) (n : ℕ)
    (ok : ∀ j, j < n → value (r.run schedule j) ≠ 0) :
    run (charged r) schedule n = charged (r.run schedule n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,past⟩ := h.reached schedule n
    rw [run,ih (fun j lt => ok j (by omega)),tillZero past _ (ok n (by omega)),Relay.run]

theorem stopped (r : Relay I K) (zero : value r = 0) (schedule : ℕ → I) (n : ℕ) :
    run (charged r) schedule n = charged r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,empty _ _ zero]

end Division.Return.Amount
