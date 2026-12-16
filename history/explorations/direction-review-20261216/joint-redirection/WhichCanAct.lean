import ThroughOffers

/-! The last sender is an existential witness in the proof. Neither
the offer rule nor any state projection has a sender field. -/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I]

def History (r : Relay I K) (m : I) :=
  ∃ (s : Stock I K) (b : I) (v : Values I), Hub s m ∧ b ≠ m ∧ r = landed s m b v

variable {r : Relay I K} {m i : I}

theorem History.changes (h : History r m) (i : I) :
    r.offer i ≠ r ↔ i ≠ r.holder ∧ i ≠ m := by
  obtain ⟨s,b,v,hub,bm,rfl⟩ := h
  rw [(hub.becomes bm v i).1]
  change New s (step s m b) b i ↔ _
  rw [hub.fresh bm]
  exact and_iff_right rfl

theorem History.moves (h : History r m) (active : r.offer i ≠ r) :
    History (r.offer i) r.holder ∧ (r.offer i).holder = i ∧
      React r.stock r.holder i (r.offer i).stock ∧ (r.offer i).stock ≠ r.stock ∧
      (r.offer i).data = pass r.stock r.data r.holder i := by
  obtain ⟨ib,im⟩ := (h.changes i).mp active
  obtain ⟨s,b,v,hub,bm,rfl⟩ := h
  have acts := (hub.becomes bm v i).2 active
  refine ⟨?_,?_,acts⟩
  · exact ⟨_,_,_,hub.moves bm,ib,hub.liveOffer bm im ib v⟩
  · rw [hub.liveOffer bm im ib];rfl

theorem History.reached (h : History r m) (s : ℕ → I) (n : ℕ) :
    ∃ x, History (r.run s n) x := by
  induction n with
  | zero => exact ⟨m,h⟩
  | succ n ih =>
    obtain ⟨x,now⟩ := ih
    rw [Relay.run]
    by_cases ne : (r.run s n).offer (s n) ≠ r.run s n
    · exact ⟨_,(now.moves ne).1⟩
    · rw [not_ne_iff.mp ne];exact ⟨x,now⟩

/-- No change in the state throughout a trial interval. -/
theorem sameUntil {s : ℕ → I} {n t : ℕ} (le : n ≤ t)
    (none : ∀ k, n ≤ k → k < t → r.run s (k+1) = r.run s k) :
    r.run s t = r.run s n := by
  induction t, le using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [none t ht (by omega)]
    exact ih fun k l u => none k l (by omega)

def continues (r : Relay I K) (s : ℕ → I) :=
  ∀ n, ∃ t, n ≤ t ∧ r.run s (t+1) ≠ r.run s t

def beyondTwo (s : ℕ → I) := ∀ (n : ℕ) (i j : I), ∃ t, n ≤ t ∧ s t ≠ i ∧ s t ≠ j

theorem History.uses (h : History r m) (s : ℕ → I) (many : beyondTwo s) :
    continues r s := by
  intro n
  obtain ⟨x,now⟩ := h.reached s n
  obtain ⟨t,le,a,b⟩ := many n (r.run s n).holder x
  by_contra fail
  have fixed : ∀ k, n ≤ k → r.run s (k+1) = r.run s k :=
    fun k lk => Classical.byContradiction fun ne => fail ⟨k,lk,ne⟩
  have eq := sameUntil le fun k l _ => fixed k l
  have idle := fixed t le
  rw [Relay.run,eq] at idle
  exact (now.changes _).mpr ⟨a,b⟩ idle

end Division.Return
